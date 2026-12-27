import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2577808 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 15704342630) (lf 548875) (lf 548875)) (lf 132504104607919) (lf 8929188018558074372242) (lf 8657838145)) (node (lf 7674638247921714299016) (lf 66524816023577) (lf 68725718491165) (lf 13087473688)) (node (lf 14832607389) (lf 4362592303) (lf 68726792478797) (lf 113261375242286)) (node (lf 58827026554891) (lf 99740291233316286277107722) (lf 136905641074869) (lf 827459))) (node (node (lf 10134610055) (lf 102816485367955) (lf 3468384250458863616022) (lf 3326259)) (node (lf 954848893111279762) (lf 136902151184537) (lf 576514084926357584) (lf 105563585773596)) (node (lf 12953297041) (lf 106115490054320) (lf 7584210991) (lf 113261912113206)) (node (lf 8633913991695749628042) (lf 14832738507) (lf 576527280542384184) (lf 119860592590926))) (node (node (lf 11476885643) (lf 16443187381) (lf 66526963769417) (lf 3342701)) (node (lf 14429642887) (lf 103916399648939) (lf 2007269) (lf 12214255651)) (node (lf 1417385) (lf 1876169) (lf 132507057856721) (lf 117660227125306)) (node (lf 4058562945784431853582) (lf 114363102478534) (lf 8255266875) (lf 131955757547606))) (node (node (lf 96216999387271) (lf 12416639127) (lf 121510733373595) (lf 119856431841296)) (node (lf 102814874558611) (lf 35738221912093) (lf 1925227) (lf 1876131)) (node (lf 819747502366670982) (lf 7047094345) (lf 16443662563) (lf 12885688384)) (node (lf 35737416622121) (lf 132505178595473) (lf 1007727) (lf 15704342624)))) (node (node (node (node (lf 1335431) (lf 1015910) (lf 1335431) (lf 1335431)) (lf 132504104607913) (lf 14832804051) (lf 3293443)) (node (lf 12013707411) (lf 136901614297269) (lf 121510666272924) (lf 10201333784)) (node (lf 1269903) (lf 11732417495893935570990) (lf 110016382146554406048989228) (lf 11677769774)) (node (lf 96218878664843) (lf 129207314800843) (lf 2040051) (lf 1597542))) (node (node (lf 13355901063) (lf 133603213598867) (lf 14430134471) (lf 3195205)) (node (lf 47832446984199) (lf 9150449853405433594008) (lf 63229100089443) (lf 117658213859356)) (node (lf 352291) (lf 680003) (lf 7449927759) (lf 12214640694)) (node (lf 7315365933) (lf 15906513101) (lf 16712016089) (lf 13825261646))) (node (node (lf 42333143965709) (lf 1499191) (lf 136903762026649) (lf 3187075)) (node (lf 12416393367) (lf 846779546229620890) (lf 495453140528414758) (lf 1597475)) (node (lf 1876141) (lf 1026937276964864194) (lf 132506990739664) (lf 15369453626)) (node (lf 97318524510351) (lf 1712209) (lf 68727329366109) (lf 14630518874))) (node (node (lf 11745222795) (lf 12282290327) (lf 120960977551514) (lf 128652524994576)) (node (lf 120409073885339) (lf 68723570745373) (lf 4501501009324950503466) (lf 16107044899)) (node (lf 12416524455) (lf 13490512009) (lf 16309313715) (lf 131954281152576)) (node (lf 62125695688721) (lf 1080978823225868432) (lf 909375) (lf 1015904)))) (node (node (node (node (lf 1597579) (lf 15704490090) (lf 1597579) (lf 1597579)) (lf 1466419) (lf 14564368533) (lf 3260709)) (node (lf 14161207443) (lf 101717107875993) (lf 6510338127) (lf 131951596797976)) (node (lf 1286297) (lf 576496490592567352) (lf 130307900154029) (lf 131953073193006)) (node (lf 102816082649227) (lf 8043708269824413548682) (lf 1990839) (lf 16107724912))) (node (node (lf 900812294652559497) (lf 7852171315) (lf 972895731106496662) (lf 3162439)) (node (lf 10268893319) (lf 1531963) (lf 8929278099347788546210) (lf 10469818396)) (node (lf 1400995) (lf 1728707) (lf 62129856946257) (lf 131953610063926)) (node (lf 12685025453) (lf 1695823) (lf 8389615731) (lf 136353267253326))) (node (node (lf 1171471) (lf 279253966913945622) (lf 1117012018962432152) (lf 10939924496)) (node (lf 1269787) (lf 102816283967642) (lf 66528037642343) (lf 13825761358)) (node (lf 56628540153895) (lf 56630687948871) (lf 132506722107568) (lf 133053390143546)) (node (lf 96768768688294) (lf 53331750412305) (lf 4722929499901061333052) (lf 128657491050586))) (node (node (lf 13892706439) (lf 35737953558569) (lf 68725987057755) (lf 9664692240)) (node (lf 14698111115) (lf 103916399665309) (lf 129207851638955) (lf 16644333688)) (node (lf 15637815465) (lf 15638143177) (lf 2007157) (lf 13825065027)) (node (lf 62126769446953) (lf 63228026183699) (lf 8658067569) (lf 15705350250)))) (node (node (node (node (lf 1105927) (lf 136355683172466) (lf 1105927) (lf 1105927)) (lf 92484965266054652776169490) (lf 52232775720983) (lf 3244331)) (node (lf 7748434236364146507923) (lf 136902151184565) (lf 53332690051161) (lf 10940022812)) (node (lf 1581209) (lf 106115557171377) (lf 1080994217999302828) (lf 102266795671606)) (node (lf 6862972516324592599178) (lf 6241787981) (lf 66528306077785) (lf 16644595832))) (node (node (lf 13624254603) (lf 12148170901) (lf 66526963769431) (lf 3260771)) (node (lf 118207768879239) (lf 4501284810151336230938) (lf 958565) (lf 136349911810076)) (node (lf 10773348927599370633250) (lf 1679555) (lf 4722875450107926216784) (lf 105565599039546)) (node (lf 8707709976289488486540) (lf 4058707078016750108686) (lf 8255332459) (lf 14362124374))) (node (node (lf 9731956875) (lf 101717107957911) (lf 4501428942933745877018) (lf 105562780467216)) (node (lf 10537361555) (lf 35738222026781) (lf 108807456308923179341512744) (lf 14631067738)) (node (lf 100616656707719) (lf 927851487757353094) (lf 63228563054643) (lf 13087801408)) (node (lf 96218677297294) (lf 53331750363153) (lf 1056891) (lf 14630748250))) (node (node (lf 1187857) (lf 66524279136297) (lf 53332555767837) (lf 100065759117336)) (node (lf 8043618171440365453450) (lf 851282596235411612) (lf 129758144315562) (lf 102266258800686)) (node (lf 32438747504683) (lf 58829979639883) (lf 68727597867061) (lf 14630469699)) (node (lf 132503030849709) (lf 133605361377491) (lf 8658034785) (lf 16242221170))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 16107044966) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 132503030849681) (lf 8929206034056095482002) (lf 3162371)) (node (lf 1204243) (lf 66524279021593) (lf 121510733455517) (lf 113259898847256)) (node (lf 121508719730837) (lf 4228341815) (lf 68726792478765) (lf 117659421818926)) (node (lf 90067113590792198824411146) (lf 120410416455883) (lf 1117027414004498612) (lf 1876035))) (node (node (lf 11208351879) (lf 133603213615283) (lf 423386749323591702) (lf 3162431)) (node (lf 954862087519248530) (lf 136901614182553) (lf 576514084926324816) (lf 10469531676)) (node (lf 12953264273) (lf 1597507) (lf 7449960551) (lf 117659958689846)) (node (lf 3020251149) (lf 15906480331) (lf 576527280542253112) (lf 13825212494))) (node (node (lf 13624369291) (lf 12685058197) (lf 66526963769369) (lf 3285391)) (node (lf 14429905047) (lf 103916399648923) (lf 57731273482311) (lf 12215148598)) (node (lf 1482921) (lf 1745101) (lf 132507057856689) (lf 119859250413626)) (node (lf 4058562945784431820814) (lf 114363102478478) (lf 8255135803) (lf 133055269191766))) (node (node (lf 11745239183) (lf 100617327796375) (lf 120410684874907) (lf 9664462864)) (node (lf 120407060603027) (lf 68723839311917) (lf 59930565173323) (lf 1335398)) (node (lf 1384489) (lf 14027399367) (lf 16443662547) (lf 15369502784)) (node (lf 26941189333009) (lf 132505178579089) (lf 1007711) (lf 16107044960)))) (node (node (node (node (lf 1597575) (lf 131957099724906) (lf 1597575) (lf 1597575)) (lf 132503030800529) (lf 16443416787) (lf 3350935)) (node (lf 14161191059) (lf 106115288719529) (lf 121510263619740) (lf 15369175064)) (node (lf 1237135) (lf 1581121) (lf 110016824881924623227781164) (lf 15369355310)) (node (lf 129204361732267) (lf 120410416439435) (lf 2040023) (lf 15704342595))) (node (node (lf 13356032135) (lf 8929043885775664726162) (lf 118211661586583) (lf 3227973)) (node (lf 10268893331) (lf 9150418326558640242840) (lf 106994141370980030466244642) (lf 119857237147676)) (node (lf 417827) (lf 811075) (lf 7449927727) (lf 15369420854)) (node (lf 11879686315) (lf 15906611405) (lf 16712016057) (lf 128656685744206))) (node (node (lf 918820095555379338) (lf 31339772698647) (lf 136903761928345) (lf 3219847)) (node (lf 12416393353) (lf 103366643826858) (lf 495453140528185382) (lf 1335363)) (node (lf 1876149) (lf 1630279) (lf 132506990739632) (lf 12483084346)) (node (lf 97318524477583) (lf 53331750412365) (lf 68727329366077) (lf 14630559834))) (node (node (lf 13892706443) (lf 828762948696850582) (lf 120410617757850) (lf 131951059927056)) (node (lf 12550627475) (lf 106115557187765) (lf 4501501008774590709802) (lf 16107462768)) (node (lf 11342766217) (lf 14564335817) (lf 16309182643) (lf 133053792796736)) (node (lf 35737416605713) (lf 1728595) (lf 778303) (lf 835685)))) (node (node (node (node (lf 1335443) (lf 133057014022256) (lf 1335443) (lf 1335443)) (lf 63225610018867) (lf 16443482325) (lf 3309861)) (node (lf 12013756563) (lf 136901614297257) (lf 6376087639) (lf 133051108442136)) (node (lf 1286289) (lf 576496490592567344) (lf 132507057627309) (lf 133052584837166)) (node (lf 129205167055019) (lf 8634004080183119200394) (lf 1761463) (lf 16241279043))) (node (node (lf 2885787659) (lf 4094107701) (lf 1777753) (lf 3162443)) (node (lf 12282175639) (lf 33539064487979) (lf 827491) (lf 128653330300956)) (node (lf 1466531) (lf 1859779) (lf 62129856946225) (lf 133053121708086)) (node (lf 15906250925) (lf 4058707078566841499718) (lf 8389615723) (lf 13825441870))) (node (node (lf 25839664226315) (lf 279253966913847318) (lf 1117012018828214424) (lf 95667175669776)) (node (lf 32437539397651) (lf 1548349) (lf 62129454243913) (lf 14362001443)) (node (lf 56628540203047) (lf 98531217785703672605851654) (lf 1085497268139327664) (lf 136351925076026)) (node (lf 792729753094504590) (lf 62127843434513) (lf 4722929499901061201980) (lf 131956025983066))) (node (node (lf 113811198697607) (lf 35737953558553) (lf 53332555816989) (lf 85772107743256)) (node (lf 14698373275) (lf 103916399599773) (lf 129758144512202) (lf 1015843)) (node (lf 15637881001) (lf 15638012041) (lf 68727597867123) (lf 13826023502)) (node (lf 62126769446929) (lf 120410953392339) (lf 8658067553) (lf 16107044965)))) (node (node (node (node (lf 4764917767) (lf 16241361010) (lf 4764917767) (lf 4764917767)) (lf 92487031319405306755432466) (lf 52232641470487) (lf 3309867)) (node (lf 1220629) (lf 136901614280857) (lf 53332555800657) (lf 95667980976156)) (node (lf 1581201) (lf 12953559225) (lf 7584211051) (lf 105565330604086)) (node (lf 8633913991695816810658) (lf 7315529805) (lf 66528306077753) (lf 1015875))) (node (node (lf 10403045515) (lf 16443154611) (lf 53332287348761) (lf 3211625)) (node (lf 12282159251) (lf 4501284810151336165402) (lf 1876195) (lf 10469998620)) (node (lf 1384611) (lf 1745091) (lf 4722875450107926216752) (lf 12482797626)) (node (lf 1433647) (lf 114912858300615) (lf 8255332443) (lf 15369683030))) (node (node (lf 96216999387275) (lf 12416639155) (lf 4501428942933745811482) (lf 13087408144)) (node (lf 10537361547) (lf 68723839311931) (lf 136905372803273) (lf 786467)) (node (lf 100617059360903) (lf 963880284776317062) (lf 549502933931933778) (lf 113262583201856)) (node (lf 1450033) (lf 62128917192721) (lf 1056879) (lf 827488))) (node (node (lf 11879456911) (lf 66524279136281) (lf 68725987057741) (lf 102264782405656)) (node (lf 1286173) (lf 864795044384964764) (lf 129207784521898) (lf 105564793733166)) (node (lf 58827026571307) (lf 50033081278475) (lf 112434528969722038816768052) (lf 14631329882)) (node (lf 106114751783081) (lf 120410953375891) (lf 8658034753) (lf 16644874360))))) (node (node (node (node (node (lf 1138823) (lf 16241279078) (lf 1138823) (lf 1138823)) (lf 132504104607917) (lf 7852466261) (lf 3187075)) (node (lf 1812127763) (lf 106115288719541) (lf 121510733389981) (lf 117657945423896)) (node (lf 8117414155484147122316) (lf 4228341807) (lf 68727060930637) (lf 119858445107246)) (node (lf 90068884478223274941366282) (lf 129206509478091) (lf 1103514964915290292) (lf 1876163))) (node (node (lf 13355835527) (lf 102816619585683) (lf 423386749323493398) (lf 3350935)) (node (lf 1237015) (lf 7084382990303170461848) (lf 576514084792107088) (lf 13087506460)) (node (lf 105563586494608) (lf 581699) (lf 7449960527) (lf 119858981978166)) (node (lf 7315234859) (lf 13758980237) (lf 576527279736946744) (lf 13825253454))) (node (node (lf 13624500363) (lf 16443220149) (lf 119311441764505) (lf 3309941)) (node (lf 7896026202252887867526) (lf 103916399583387) (lf 61029808136231) (lf 12483584058)) (node (lf 1876137) (lf 1876173) (lf 132507057660081) (lf 12483035194)) (node (lf 4058562945234340462606) (lf 114363102445710) (lf 68727732084797) (lf 136353804124246))) (node (node (lf 13892722831) (lf 12282388647) (lf 120960977617098) (lf 15369109520)) (node (lf 102814874558603) (lf 68723839311901) (lf 4501501009324950700106) (lf 15704342563)) (node (lf 7046897705) (lf 14564270279) (lf 16443662515) (lf 12885737536)) (node (lf 35737416622097) (lf 132505178546321) (lf 1007679) (lf 16241279072)))) (node (node (node (node (lf 1204363) (lf 133056611369066) (lf 1204363) (lf 1204363)) (lf 7084346957107568115856) (lf 14295916693) (lf 3178789)) (node (lf 10403111059) (lf 106115288719513) (lf 6510338139) (lf 10201382936)) (node (lf 10403111055) (lf 35738356260921) (lf 132507057873101) (lf 11677777966)) (node (lf 102815948431499) (lf 129206509461643) (lf 2039991) (lf 15705071722))) (node (node (lf 7305658333200028598407) (lf 8929061900174174208146) (lf 14430134423) (lf 3293509)) (node (lf 100615582834835) (lf 9150449853405433495704) (lf 1053967672365564066) (lf 10469769244)) (node (lf 811043) (lf 1630403) (lf 7449731119) (lf 12214648886)) (node (lf 12684992683) (lf 14832738445) (lf 136905641238713) (lf 131955220676686))) (node (node (lf 918828891648401546) (lf 30239992635415) (lf 1117012018962530504) (lf 83572547584016)) (node (lf 14564139161) (lf 103366643826842) (lf 495452590436827174) (lf 1597603)) (node (lf 1026919682631073954) (lf 47834058006599) (lf 1085497268139327664) (lf 128655343566906)) (node (lf 96218744414351) (lf 53331750412361) (lf 68727329235005) (lf 15369715802))) (node (node (lf 113811198697611) (lf 1515577) (lf 1810525) (lf 133050571571216)) (node (lf 14698111123) (lf 106115557187757) (lf 130307900334283) (lf 16241279011)) (node (lf 15637749927) (lf 15638077641) (lf 133605898215603) (lf 136352327729216)) (node (lf 62126769446957) (lf 63228026200147) (lf 576527829895462974) (lf 1876070)))) (node (node (node (node (lf 1597587) (lf 136355548954736) (lf 1597587) (lf 1597587)) (lf 63225878470707) (lf 9003002018649834406036) (lf 3326245)) (node (lf 14161240211) (lf 136901614297241) (lf 6376087631) (lf 136349643374616)) (node (lf 1581213) (lf 576496490592534576) (lf 1080994218402152652) (lf 136351119769646)) (node (lf 129204361715851) (lf 8634058123378647646346) (lf 136355683942582) (lf 16241942642))) (node (node (lf 2885902347) (lf 12416622771) (lf 53332287348821) (lf 3342667)) (node (lf 14429659287) (lf 67624059232307) (lf 860261) (lf 131951865233436)) (node (lf 1859747) (lf 11953940565911115726914) (lf 62129856716849) (lf 136351656640566)) (node (lf 15906349229) (lf 4058707078566841499662) (lf 8389615707) (lf 119861129461846))) (node (node (lf 25839664226311) (lf 279253416822489110) (lf 1794139) (lf 100065222246416)) (node (lf 32437539397643) (lf 35738222026805) (lf 66527500755017) (lf 14362632278)) (node (lf 100617059377319) (lf 113812943986823) (lf 1990771) (lf 12483264570)) (node (lf 96768768688270) (lf 53331750395921) (lf 4722929499900524331068) (lf 133055537627226))) (node (node (lf 13892968591) (lf 66524816023607) (lf 68725718605853) (lf 10939990040)) (node (lf 120409073868947) (lf 106115557138589) (lf 129758144512170) (lf 1335420)) (node (lf 8560118009301034123400) (lf 1663051) (lf 66528306159701) (lf 14362001475)) (node (lf 106114751783085) (lf 133605361361107) (lf 8658067521) (lf 16108003440)))) (node (node (node (node (lf 11208302727) (lf 16644014200) (lf 11208302727) (lf 11208302727)) (lf 102816619602099) (lf 52232641372183) (lf 3326251)) (node (lf 99516071190675) (lf 106115288604825) (lf 4722803383716721393744) (lf 100066027552796)) (node (lf 10537345169) (lf 12953559217) (lf 7584211047) (lf 12214362166)) (node (lf 8633859947400709554314) (lf 7315628109) (lf 66527500640313) (lf 1597564))) (node (node (lf 11476787339) (lf 12685090997) (lf 66526426882073) (lf 3244397)) (node (lf 14429642899) (lf 4501275802401721630746) (lf 1908965) (lf 11677319203)) (node (lf 1417379) (lf 1679561) (lf 4722875450107926020144) (lf 13087752250)) (node (lf 61026184060971) (lf 114912858300559) (lf 8255332411) (lf 14362132566))) (node (node (lf 113809185431691) (lf 101717107859607) (lf 4501428942383386017818) (lf 113259361976336)) (node (lf 12550643867) (lf 68723570860061) (lf 136905372803241) (lf 1335392)) (node (lf 819750800968704162) (lf 1646665) (lf 549502933931933746) (lf 117660629778496)) (node (lf 35737416622125) (lf 132505178595533) (lf 1056863) (lf 1876064))) (node (node (lf 14026940559) (lf 66524816023605) (lf 53332555702301) (lf 105563317338136)) (node (lf 414364153013288980) (lf 4362592315) (lf 1941613) (lf 11677491246)) (node (lf 58827831877675) (lf 99739700883462732043010058) (lf 136905641320629) (lf 786499)) (node (lf 132503030849705) (lf 133605361344659) (lf 8657969249) (lf 1015909))))) (node (node (node (node (node (lf 1204359) (lf 16643981414) (lf 1204359) (lf 1204359)) (lf 132503030833297) (lf 14564368595) (lf 3285391)) (node (lf 3422740499) (lf 101717107974297) (lf 121510666338460) (lf 119856968712216)) (node (lf 1269911) (lf 4228309039) (lf 68727060930605) (lf 11677728814)) (node (lf 102816082665643) (lf 129207314784459) (lf 1117027413064843444) (lf 835651))) (node (node (lf 11208417415) (lf 133603213631667) (lf 423386199232135190) (lf 3178821)) (node (lf 47832447000599) (lf 9150449853405433594024) (lf 1859683) (lf 113260167282716)) (node (lf 1335331) (lf 614467) (lf 7449960495) (lf 12214599734)) (node (lf 7315267629) (lf 14832771277) (lf 16712114409) (lf 15369617486))) (node (node (lf 7453250302387237781643) (lf 9002857885867424759956) (lf 119311441666201) (lf 3252619)) (node (lf 1253401) (lf 102816351084699) (lf 495453140528414790) (lf 12886237248)) (node (lf 1482925) (lf 1876181) (lf 132506789224625) (lf 12483076154)) (node (lf 97318524510375) (lf 113813011087502) (lf 68727731888189) (lf 14362312790))) (node (node (lf 113811198713999) (lf 12282388631) (lf 120960977617050) (lf 9664512016)) (node (lf 120407060603019) (lf 68723570810909) (lf 4501501009324950700074) (lf 15704809578)) (node (lf 11879653543) (lf 15638012103) (lf 16309313747) (lf 128655746220096)) (node (lf 62126769446959) (lf 941365585509941392) (lf 909407) (lf 16643981408)))) (node (node (node (node (lf 1335435) (lf 136355146301546) (lf 1335435) (lf 1335435)) (lf 8855301943827363070096) (lf 14832836821) (lf 3227941)) (node (lf 12013723795) (lf 136902151184567) (lf 6510338135) (lf 128653061865496)) (node (lf 10335993998) (lf 35738222010417) (lf 132507057873069) (lf 128654538260526)) (node (lf 129205167038635) (lf 129207314768011) (lf 1990871) (lf 16107044931))) (node (node (lf 900812294115631238) (lf 1482805) (lf 14430036119) (lf 3342661)) (node (lf 118207768879251) (lf 9150449853405299277976) (lf 1089996469384528034) (lf 15369207836)) (node (lf 1368227) (lf 1663171) (lf 1974385) (lf 128655075131446)) (node (lf 15906218155) (lf 15906480269) (lf 1121530463204868280) (lf 133054732320846))) (node (node (lf 918828892453707914) (lf 279253966913945638) (lf 1117012018962530456) (lf 85771570872336)) (node (lf 7969822186296669536392) (lf 103366643761306) (lf 1908841) (lf 13825064995)) (node (lf 1368103) (lf 56630151028807) (lf 132506990543024) (lf 131953878499386)) (node (lf 792729753094504590) (lf 62128917192783) (lf 4722929499901061333084) (lf 14630568026))) (node (node (lf 11745222791) (lf 35737953558581) (lf 53332555817045) (lf 136349106503696)) (node (lf 12550627467) (lf 106115557187741) (lf 130307900137643) (lf 16241680498)) (node (lf 12416589993) (lf 14027399305) (lf 1099011914909499570) (lf 12885917760)) (node (lf 35737416572945) (lf 63228026216531) (lf 8658067577) (lf 15704342629)))) (node (node (node (node (lf 873787397950750854) (lf 16107143280) (lf 873787397950750854) (lf 873787397950750854)) (lf 63225610002451) (lf 1761367) (lf 3162411)) (node (lf 14161436819) (lf 106115288703129) (lf 6376054863) (lf 10201563160)) (node (lf 1253521) (lf 576496490458316848) (lf 1067481769849749676) (lf 11677958190)) (node (lf 129205167022219) (lf 6241755211) (lf 2039929) (lf 16643981379))) (node (node (lf 5033517067) (lf 12685058227) (lf 53332287348809) (lf 3318163)) (node (lf 100615582834823) (lf 4501284810151336230954) (lf 893029) (lf 133051376877596)) (node (lf 434221) (lf 1646787) (lf 62129722695761) (lf 12214829110)) (node (lf 15906218125) (lf 4058707078566841466894) (lf 8389615675) (lf 14362083414))) (node (node (lf 43433863553039) (lf 101717107957927) (lf 4501428942933745877066) (lf 102264245534736)) (node (lf 50031738724379) (lf 35738222026797) (lf 66527500754985) (lf 14630469667)) (node (lf 96218610196615) (lf 118211393151111) (lf 67627817787443) (lf 12885450816)) (node (lf 96768768655502) (lf 62128917192777) (lf 4612235521360850026556) (lf 136354072559706))) (node (node (lf 7600842263877932630150) (lf 31339772715033) (lf 68725987057749) (lf 95667712540696)) (node (lf 120409073868939) (lf 106115557073053) (lf 1062978719843958954) (lf 100067235512366)) (node (lf 1400875) (lf 50033081294923) (lf 66528306159669) (lf 14362894422)) (node (lf 97318524526737) (lf 120410819158163) (lf 8658034801) (lf 16241279077)))) (node (node (node (lf 13355786375) (lf 100617462112403) (lf 423386749323591750) (lf 3277107)) (node (lf 99516339626131) (lf 136902151184553) (lf 576514084926357592) (lf 102265050841116)) (node (lf 12953297049) (lf 12953526449) (lf 7584211023) (lf 13087719478)) (node (lf 8633913990596238000266) (lf 14027432139) (lf 576527280542384216) (lf 117661569302606))) (node (node (lf 13624270987) (lf 12416622741) (lf 66526963769429) (lf 3309933)) (node (lf 12282159239) (lf 4501284809600976371738) (lf 1941733) (lf 11678277678)) (node (lf 1482915) (lf 1745097) (lf 4722875450107657584688) (lf 113262180548666)) (node (lf 4058562945784431853606) (lf 113813078204559) (lf 8255266907) (lf 128657222615126))) (node (node (lf 9731956871) (lf 12416639143) (lf 121510733439179) (lf 117657408552976)) (node (lf 14698127515) (lf 68723839311925) (lf 1117020815994978472) (lf 1876003)) (node (lf 783718705347707014) (lf 5436416071) (lf 549502383035138098) (lf 119859653066816)) (node (lf 26941189365777) (lf 132505178595529) (lf 1056831) (lf 835680))) (node (node (lf 14027202705) (lf 66524816023593) (lf 68725987057693) (lf 10201096216)) (node (lf 414364153013288972) (lf 4362592311) (lf 68727060930667) (lf 13087653934)) (node (lf 58827831894059) (lf 99740291179273090748661770) (lf 134706483601589) (lf 1597536)) (node (lf 106114751783057) (lf 8043744303020015894674) (lf 8657969217) (lf 1876092))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x207e0f481f30df5 0x207c32981e70cb1 0x147c24883b2903f 0x147c3d44821879e) (w 0xdac1a448238a3a 0xf1c1b183c2904b 0x200c290870c904f 0x147429587109053)) (q (w 0x79418a48299052 0x20b60a984cc9057 0x20be3ef84d10fcd 0x1344418c4430d19) (w 0x1f8c22186909067 0x20c43ef4835902a 0xdac2294831900e 0x111e223834888a7))) (q (q (w 0x1bda41bc4d10b3d 0x17b241cc30105fe 0xf6c333483b8b86 0x14742f6483d9006) (w 0xbfc13a824e907f 0x210e1c484649083 0x762422c39f1049 0x54c0df48478326)) (q (w 0x212e0bb82ce9093 0x1ad2426c1e70629 0x1ad2427c7d308e6 0x133c2cf485185b2) (w 0x21561ed84a290a7 0x1d0a42bc3050df5 0x1c6242cc5bf0b82 0x200a42dc2fd05fe)))) (q (q (q (w 0x1ed242ec51b0a46 0x1f2242fc48d091e 0x218642f87b70926 0x218e18082fd0df1) (w 0x1aa2432c4390945 0x1ed434284730222 0x128c25084390886 0x128c2ce853e90cf)) (q (w 0x8a400b459d862a 0x30c08748698266 0x21b61b384de90d7 0x21be18281e7037d) (w 0x148c438c4d10995 0x21d626885a490e7 0xf741a448778bde 0xc4243cc36306b2))) (q (q (w 0xbbc3aa487b85b6 0x1b5400b487d8ede 0x1d4390487f8eee 0x1a400b48818dee) (w 0x220e37b871f0d86 0x5a442c2fd0625 0x1d52443c0e301ce 0x1fa2444c7430b6a)) (q (w 0x221c3a1488b8bea 0x5a443c73d0d8a 0x394446c77b0db2 0x221e44380e901c2) (w 0x223e37a879d002d 0x1b1e3ac86c7002d 0x224636e877f002d 0x224e39e86c5002d))))) (q (q (q (q (w 0x185419a860b0c5d 0x225e1fd8016912b 0x1e82222c445088d 0x1e82223c70500ea) (w 0x1e8a44cc88d00d6 0x5a44dc89100d6 0x1ddc36a879f00d6 0x1eda44ec89b091e)) (q (w 0x227444fc491092e 0x22861df8430913b 0x228e3d180750e0d 0x94a44bc89708d5) (w 0x123c3ae48a584da 0x1d438148a78ec2 0x22a6451848f0f3e 0x1192370c6e1002d))) (q (q (w 0x1f32455c32f0662 0x1f62456c7dd091a 0x1f9a457c7e9091a 0x85412a48b18b46) (w 0x1c7c36180169167 0x1c8c13a87c4916b 0x10e439a48b78eba 0x1f9a45cc7270e46)) (q (w 0x22ee393876104ea 0x53245ec075021d 0x1b5438182eb03f6 0x22fe0d887410f76) (w 0x1c5c460c1f50299 0x752461c7ff0dea 0x16c42e948c580ea 0x86c303861e918f)))) (q (q (q (w 0x7ec38b46078c22 0x1b540a646119186 0x189c19a48c38f76 0x1ffc37a814c9193) (w 0x233613481d89197 0x182e09c860b0c29 0x230230ac09108cd 0x3cc08748c183f6)) (q (w 0x1d142478740919f 0x1c1c0c8889091a3 0x235603586c691a7 0x235e03580690e01) (w 0x3cc07780eb1119 0x236e0c981d091b3 0x3bc46ec069021d 0x235646a875a91bf))) (q (q (w 0x1d4470c3070df5 0x2202471c75b0e36 0x238e471830105fe 0x239607780eb002d) (w 0x1c9a473c19309f1 0xc82474c76105fe 0x123c25048eb8402 0x23be1f7845891db)) (q (w 0x23c62f985ef0fcd 0x1f42479c32d06b5 0x216642c874d0b86 0x23d63c4851d0f21) (w 0x23de036835b0789 0x23e616d82d90d75 0x1ac247dc5b10bd9 0x76247ec74b05b2)))))) (q (q (q (q (q (w 0xb9438b48ff8322 0x1bfc00b49018d36 0x14a43de49038d7e 0x1b4400b49058f3e) (w 0x12a43f046d18ee6 0x1b40c881d4920f 0x21e643c85509213 0x137a0afc12f02bd)) (q (w 0x242e2a7854b06da 0x2436291851d1015 0x243e0aa81fb03ad 0x2446175821d0595) (w 0x244e1b583710aa1 0xf1c1b5839f07d1 0x149c3884915878a 0x146c38749179016))) (q (q (w 0x1c5248bc9170a42 0x1f8248cc7030872 0x1f2248dc7070a4e 0x247635687e908ea) (w 0x247e0d681b509f1 0x248625f83a90a31 0x248e19f834307d1 0x14e2492c5730b45)) (q (w 0x29c1294927905e 0x53c12f87271253 0x1774493492b83ae 0x1c9a493c4ff0bce) (w 0x17ac0a7825f04a6 0x83a496c48f04da 0x75c0ec816f0356 0x1a2408b8119125a)))) (q (q (q (w 0x1d43f3843d0832 0x14bc24b848f0f46 0x9b443b87de8833 0x106624787e70832) (w 0x49413080df021d 0x5bc1008203055a 0x9b42f586891256 0x1d43f484190fc6)) (q (w 0x218424784970f46 0xb941884419882e 0x229c496c6ad1257 0x177420c81190222) (w 0x1fa420b826d0bd6 0x20ac4534419891e 0x45c08c8663125f 0x24c613685eb0bba))) (q (q (w 0xb74499c17f0575 0x3cc06f87450d5a 0x24d62f585e301a2 0xaa615681430551) (w 0xab60a081470555 0x15442a583dd0a2e 0x20bc3f182a9063e 0x133c2b987e50b22)) (q (w 0x1a2421e85a50b46 0x105c13685dd1262 0x1f7424b87a30fce 0x123c20c87070fd2) (w 0x1a2408c892e8833 0x20aa497c5a3087a 0x1ab2498c5eb0bba 0xc4449bc2e50222))))) (q (q (q (q (w 0x17ac2ee87610552 0x10643db859304da 0x24c11549398fd2 0xae249dc2cb059e) (w 0x178c2ae493d842a 0x1f843ef84a9127f 0x25063f387e90ae6 0x250e1e3839f0729)) (q (w 0xac3d18945878a 0x4243e481d7092a 0xab40ce80f311ca 0xc7c36e877f0232) (w 0x1d1416682cb0082 0xc6c4a08211042a 0x1f942c987271272 0x24e620c87b70b1e))) (q (q (w 0x13f427f854b0fc5 0x17ac2ee8314928f 0x252e13681db1293 0xa9c0a080dd05f5) (w 0x253616582d1047a 0x133c2e784fd0a95 0x17742d185a10932 0x44417d44998bc6)) (q (w 0x2546166823d129f 0x15442a583a90a2d 0x15424a9c14502e6 0x145c19e83a909be) (w 0x254c153814b1216 0xd5c1e249558b26 0x3cc47284470f42 0x124424680f30ef6)))) (q (q (q (w 0xd5c4a149578376 0x236422387a10ef6 0x134429c494381e6 0x250c4ab495989fe) (w 0x1234020819d0376 0x24e44a881310922 0xa9a4a1c5930552 0xe4a4a8c141028e)) (q (w 0x119c23589578742 0x6ec223807512b7 0x5a40ce81d712bb 0xa9c006801502de) (w 0x8d41158097058e 0x24e4248848d1286 0x164c4a8858f0262 0xf405a810e9287))) (q (q (w 0x25444a1819f0082 0x250e09885930552 0x43c13080c90189 0x257e002800d007a) (w 0x43c13080c90551 0x258611282cc84c3 0x6740d081ad12a2 0x984038807510fe)) (q (w 0x75a4afc13112be 0x6ac4a8807504be 0x104079819f0342 0x250c430879f12be) (w 0x24e424884190262 0x234447c83109287 0x218445380f301be 0x257e13685eb0bba))))))) (q (q (q (q (q (q (w 0x118c1e383150eb5 0x1c01580f90862 0x7540b481db02c2 0x9b42f585dd03b2) (w 0x5bc10649638b26 0x54c0bf886e92cb 0x1c0439f87ab0f5a 0x179c3ad87210f52)) (q (w 0x259e0b4815c90df 0x10c24b4c3570059 0x21ca4b5c32d0662 0x1c1421881530696) (w 0x1f443eb87cf0fa6 0x5c07680950e4a 0x2554437896712d2 0x1244246896312ca))) (q (q (w 0x32c4a889431272 0x3344b58111022e 0x257c2c982a9016a 0x4ec09f82a690e7) (w 0x3ac11a822a92c7 0x164c4b1858f129a 0x1aac495875e929b 0x253443980f1115e)) (q (w 0x164c154811112c6 0x9b42f585dd12be 0x21ce4a18939091a 0x111c03289310cc1) (w 0x124424687a10ebe 0x25541f483c092bf 0xcb419783370672 0x1d4032801712ca)))) (q (q (q (w 0x164c4b1895100e2 0x25944aa886e866f 0xcdc368806f00be 0x21cc01d89390922) (w 0x164c4a88943129a 0x21bc076895e90df 0x21be439893904da 0x1e7c0768071002d)) (q (w 0x21bc43086d50eee 0x124420c88730076 0x20ac32f486f9272 0x17ac2ee88a71152) (w 0x24e4248841904da 0x21ce437826100ca 0xfec23580cd1141 0x164c19b82a9017a))) (q (q (w 0x21bc130806b10e6 0x11fc17288c6819b 0x4442b986a7066f 0x164c2c782a90f5e) (w 0x1d6c3cf87b10f66 0x1f3a439c4910bba 0x1d7a450c72502a6 0x33438286611262)) (q (w 0x984439807500ca 0x123420c826d10de 0x111421840cd9272 0x2bc2358383077e) (w 0xfac2ad426187f6 0xcde2ee833690df 0x173a439c4430b45 0x8542ae494389fe))))) (q (q (q (q (w 0xd5c1e3494d8bc6 0x258e108855c92ab 0x22ac23580df0915 0xcbc19883390676) (w 0x4fc08c82aa8677 0x226419d80170276 0x33449c8491091a 0x25962c9807100d6)) (q (w 0xefc245840f0861 0xfec23584670706 0xb2a1dfc0bd01da 0xab418d8211033a) (w 0x25343a181190aba 0x1f3c3ea85730952 0x178c1df87d10e4a 0x1ac0668939091a))) (q (q (w 0x4c2c7859300ea 0x2596066811512ca 0x13fc1ed81e90a79 0xef428b854f0f82) (w 0x1eec2f385dd0706 0x24943e149678f7e 0x259c23583fd12d7 0x22a413685dd055a)) (q (w 0x110c032865f0922 0xc7c08c89390d0a 0x259443f886101da 0x33403580710832) (w 0x259c2c8896a92cf 0x259408c86850886 0x24e420c826d0bba 0xf44ab4965819a)))) (q (q (q (w 0x3cc168846b08ce 0x84410a83eb0e7e 0x12a43b9855d0ab6 0x1c843d487af0ae6) (w 0x1e843d585930b1e 0x10642f189650f3e 0x255e49c8491091a 0x15cc08c88730d05)) (q (w 0x17743cf858f0f5e 0x5a4b2c49104da 0xe2c4b3c0c1017a 0x168a4b6c46b021e) (w 0x163c409496f8bba 0x163c32f49718f82 0x12f443649738cda 0x25c44a9855110db))) (q (q (w 0x25d61e483c507b6 0xf744bbc4bf0a2d 0x20124bcc5510a96 0x25624bdc7bd0b1e) (w 0x145a4acc5e70bba 0x12f426f890b067a 0x203228bc95312f2 0x25c44ac87bf0b1e)) (q (w 0x25cc4ba897b0a2e 0x9b4156896f0ae6 0x16442c9896a92df 0x177408d831f12de) (w 0x3344ab896504da 0xaea4abc4191272 0x110c4ab496b85ba 0x8f4166496f9272)))))) (q (q (q (q (q (w 0x20cc2d04971846a 0xc7c4ab8517106a 0x163c15686930ae6 0x17744b786850b26) (w 0x24e4066896504da 0x20ce06681190832 0x110c28b8875102d 0x4641568697063e)) (q (w 0x12443d9826d0bba 0xefa4abc8090b26 0x255c3e34965822a 0x33449c84191066) (w 0x1c44b280169067 0x10b44b6495780d6 0x118c2184965821e 0xd5c1e3896d922a))) (q (q (w 0x3b40788107002e 0x46c18f851712ca 0x164c4ab8119055a 0x1e643d887c50fae) (w 0x124406688330de2 0x33620c8939091a 0x234420cc2dd0ba9 0x177427e81af1276)) (q (w 0x61c0ea45178bc6 0x7a416e87030e82 0x178c2ee853d0baa 0x1f041ed84ff0bce) (w 0x1aa423f85170a96 0xc7c18d81150cbe 0x1f1c3df88c30236 0x16242c687b70daa)))) (q (q (q (w 0xa7c14c858b0b56 0x75c3834517819a 0x94c419c14f02a6 0x22ca4b7c5eb1273) (w 0x24ec383874502a6 0x25bc18c81ab03ea 0x1f94344814d014e 0x1b743ee87270fbe)) (q (w 0xa6414f8517091e 0x163413685eb0542 0x133218cc0cd0b12 0x252c419896f083a) (w 0x1c9c3ef87e50952 0x9b42f3848f0fc2 0xc6445385890b1a 0x234220ec0cd0b16))) (q (q (w 0x177408780f310f6 0x8aa28bc8610bd6 0x3cc4b882cd011e 0x1b5416982db0e82) (w 0x10743e385170622 0x17ac2ee8319114e 0x21842c4858d04da 0x71218cc0cd0b16)) (q (w 0xbb449d841d82ee 0x71228bc5eb0bce 0x145c468893b82fe 0x229c14c829f029a) (w 0x54c032865f1262 0x1b543df879f0e46 0x17ac2f387bd0f76 0x1442c4858d04da))))) (q (q (q (q (w 0x145e2c5889f1152 0x252e2f585e71275 0x6724b7c5eb049d 0xb341688973835a) (w 0x1d144b7821112eb 0x1c444880ed1296 0x1f7c3d1815300d6 0x123c36e87e10e4e)) (q (w 0x14445481bb0a2e 0x162c44f88610632 0x33613680cd0b1a 0x1e8c079806b12e9) (w 0x1b7420b849710c2 0x1c447289748633 0xf44b9451780d6 0x1f224b7c2cd05a2))) (q (q (w 0x3cc4b9c7a3092a 0x1b744b7877f0a2e 0x25f6324860292df 0x60409c80030c1a) (w 0x25bc3a2417b82f6 0x8440dd80511296 0x1db42c588a68303 0x1cfc032865692ff)) (q (w 0x236402f86609303 0x12344c082d101e6 0x42416849818922 0x23424c1c1770422) (w 0x1ce439e86c512ae 0x1244246873f0e86 0x5dc4c089311306 0x17ac2f3894b038a)))) (q (q (q (w 0x6060c0821100a2 0x8543d585170e99 0x1e34373880d0922 0x8440dd81810fc2) (w 0x1a142b888728303 0xff445381190ade 0x1c432f80171262 0x1e7c256806b00ca)) (q (w 0x123c3e287bb0daa 0x218444f85890bba 0x24ec3a2494b8b1e 0xcec4a587e112de) (w 0x8440c0858f10c2 0x6ec02885eb0bce 0x252e1de85508303 0x93a4b7c9570ed5))) (q (q (w 0x256a0c0c5eb0302 0x1f2444880ed07f6 0x125444f806900de 0x1dfc45187070762) (w 0x3b41fd895c92b7 0x111c380806f0da2 0x21cc33b495d91ae 0x5c2b980ed04c2)) (q (w 0x1c2c35f87170e2a 0x257403a80710e26 0x235c2c5858f0676 0x123424888a9088e) (w 0x17740c0844792b6 0x54c2ee84468303 0xc643a241818302 0x1f7a18cc211042a)))))))) (q (q (q (q (q (q (q (w 0x1d428b44478302 0x1b543bb879f0e82 0x1d9246bc48f0922 0x255c38686671056) (w 0x1e243e7807500ca 0x17ac2ee87a90dc6 0x123c3de8491091a 0x1c6a0c0c181088e)) (q (w 0x1944ab86551056 0x1b0c39287211102 0x17ac2ee85930e3e 0x111e248848d0302) (w 0x4640ed8315114d 0x110c3e086850932 0x17742d085a309a2 0x1ef42b9848f0bd6))) (q (q (w 0x16342c887c50f86 0x123c22387c70e46 0x53c26644478302 0x19449786628933) (w 0x1edc45485730f46 0x164c3f387e5113e 0x1fa4393858d0b22 0x17ac2ee8181088e)) (q (w 0xc4c49b86888303 0x17ac2ee81e50502 0x145e1128516888f 0x13f423483bd0a91) (w 0xb7446385d108da 0x1f8c26785170e8a 0x1ab421e88370b3e 0x1d8408c81150d12)))) (q (q (q (w 0x17742aa8595088e 0x1edc36e877f0bc6 0x19433188a90376 0x1ac038889101da) (w 0x165c430889f0f46 0x46413d8688888f 0x164445d8727125f 0x111e2cb84470fca)) (q (w 0x22a40dd83190f6d 0x1f942c68727113e 0x12a42ae83198b12 0x111c3f385890fca) (w 0x157a223c7e10bc6 0x54c12a85e30836 0x1f9c2c683190e4e 0x1f842f584a90ae6))) (q (q (w 0xc6644f88a90f6e 0x22ec393892f0fcd 0x24de2c885890837 0x9243f3892f1175) (w 0x1f9418c8446925f 0x106a18cc7df126e 0x1fa418c85930b16 0x1dcc4ae43198302)) (q (w 0x1a0c1df86868837 0x19f21dfc119022a 0x1d6c3af876304c2 0x19d21dfc015077e) (w 0x1b4436389570232 0x46434144478676 0x111c46a806b126f 0x1d6a1dfc3bf1132))))) (q (q (q (q (w 0x4241df8071126e 0x9d418c8491091a 0x165c2ca818104f6 0x1dba1dfc5550492) (w 0x1e7437a87c712ae 0x1a12223c8af0f66 0x226645b86f58232 0x24de403858b0f79)) (q (w 0x178c4a6896311ad 0x123c1df89370952 0x1e644ab495b8632 0x162c3eb87b10de2) (w 0xc64248848d12b6 0x3b4130495b877e 0x1a54038806b002e 0x1fec3d886f10f32))) (q (q (w 0x70a4aec7d70f8a 0x54c32f896383ca 0x162c3cf88a900ca 0x256c4bf827312ba) (w 0x17ac2f383bf126e 0x1244246818100a2 0x1d9a1dfc319091e 0x162c4ab880f04ea)) (q (w 0x1b9c3df87ab0fa2 0x9d4223495b8f1a 0x255c4bf44478ae6 0x1ec4378879904e6) (w 0x1f14223895d0fae 0x13744bc4447888e 0x1d0411b82ed029a 0x5fc19087c111ae)))) (q (q (q (w 0x70c0e281db03d2 0x14406685eb0bce 0x197c45486d50f76 0x162c248879f00ca) (w 0x25fa46bc319091e 0x54c32f88d712c6 0x24dc3cf88a900ca 0xefc22385970b16)) (q (w 0x256c02885eb0bce 0xc642468491091e 0x162c3e143bf8302 0x163c3e244478b12) (w 0x25ba46bc4471032 0x1bbc3d787d50f2a 0x9d413d88990b1e 0x9241df844711ae))) (q (q (w 0x123c248848d0302 0x16443e143bf8632 0x163c39948998e46 0x19e244cc8990b26) (w 0x1c6c076828104c2 0x1c40358957002e 0x1b0c39287210e6a 0x164c2c5871f0e56)) (q (w 0x179c0f281c084c3 0xb7446349578bd6 0x454354847f12b7 0x23440bf8957114e) (w 0x197c3e285170ae6 0x194035858d10fe 0x22a4391807500e2 0x1b543bb87c70f3e)))))) (q (q (q (q (q (w 0xefc44c82610f7e 0xc642468491091e 0x6062ee80510302 0x98630286030005) (w 0xf1c1e1836311e5 0x141dfc38b0633 0x2fc05d80169153 0xbb40d5832092af)) (q (w 0x9524aec1a1033a 0x2942f582d10422 0x85446b49638e46 0x2344129825504f6) (w 0x1ef40a9895d12c6 0x1a1406685eb0376 0x22a44ab8723014a 0x43c44f879f0232))) (q (q (w 0x218419d86d50302 0x9c0b6816092c7 0x1f04100854b03ae 0x25be36a84fd09fe) (w 0x1f044c0c3db0a79 0x179c2ee81db0402 0xc8416985d49307 0x178c2ee896f1306)) (q (w 0x260e13d887292df 0x197c4b1896f0e05 0x43c454811b12ae 0x227c3cf87bf019a) (w 0x1aa423f833b0daa 0x1f1c0c08861022a 0x178c49949638f6e 0x13fc4c049338bd6)))) (q (q (q (w 0x17740ed82010f82 0x6b40cf496f8bce 0x25bc4c0c1d50642 0x46c32f89330e06) (w 0x3c406886d50f7e 0x1aa43e382dd01e6 0x8042a8496f822a 0x261e2b985d2930b)) (q (w 0x258c079896f11a1 0x60443080cd0f6e 0x5b44a385d492c7 0x22a40cf82eb029a) (w 0x75c0ea8321035a 0x1b7443085e30bba 0x227c3d187e10fba 0x25be27f85d4928f))) (q (q (w 0x17744a382010fc6 0x119a4a3c7e10bc6 0xe0c491848b0802 0x224401483c7078a) (w 0x43c45482210446 0x80446080f3059a 0xb7419087450236 0x1ab43f487dd05a6)) (q (w 0x262619d86dd022a 0x248c4c5c0290789 0x88411184011122 0xbac166810f08ce) (w 0x1b74454819f01e6 0xf141e4853c931b 0x1e8c2f385dd0056 0x8043f181db113e))))) (q (q (q (q (w 0x1854087498f891e 0x7d44c6461581da 0x75c0ec82011182 0x1f7408780270236) (w 0x185436e88a91122 0x13fc4c781d89323 0x23040fa87e3131a 0x46c3f087dd0402)) (q (w 0x251c23686151122 0x218444f87a31152 0x3cc4c0848f0dba 0x26244a3846d1322) (w 0x1b7445487e9019a 0x258c24787a30676 0x23060c08861113e 0x123c3f4893510c1))) (q (q (w 0x17ac2f182ba928f 0x77c0f181389303 0x180c302860d037e 0x260406980d50006) (w 0x1df436d85eb0bce 0x5fc3ef88330fb6 0x123c11782eb0e8a 0x15ac11540d385a6)) (q (w 0x1c9c06982f905a2 0x251c087846712ae 0x1c1c08a86ad0fc2 0x224400c88c112ba) (w 0xcec36e88a90c2a 0x604430889f0f46 0x33408d86630642 0x1f8a069c963091e)))) (q (q (q (w 0x242c13d843d10ee 0x3563ef87dd0fce 0x16243f28215056d 0x17ac2f180d503bf) (w 0x1f8a06ac17f091e 0x1f7c2b9843d106e 0x16443f3890b0fca 0x1d1406a87270b1a)) (q (w 0x34c0a082ed036a 0x3342ee832105a6 0x1a243f087e90fba 0x123c08c88c10e0e) (w 0x24d408740d392c6 0xb3a06ac861017e 0x94a0f1c0f3063a 0x21243ef494784f6))) (q (q (w 0x78c3a2817f1313 0x34c0ed80d50e4e 0x17ac2f386151122 0x257438387e10fd2) (w 0x227c3d188a91182 0x123c36e818110c2 0x2622069c0cd12c6 0x5fc24785eb0bce)) (q (w 0x263607688909313 0x1c9c4ab80d5021e 0x76c0f187451312 0x123c3d186dd1152) (w 0x1f9206ac861113e 0x16342c887e7130e 0x78e24785e30bba 0x262605385eb128d))))))) (q (q (q (q (q (q (w 0x20cc4c481df0fcd 0x17ac2f1817f0fbe 0x9ec49c41df891e 0x8ac2c487e70fbe) (w 0xb44175810f011e 0x29c0ef874501e6 0xc8416981e30e4e 0x2574069846d01aa)) (q (w 0x1a2445488c10e0e 0x1fa43f087a30232 0x17ac4b1848f0dba 0xcec44f8181019a) (w 0x9cc12940d390c2 0x43c05285eb01ab 0x22420efc86101e6 0x78e05580b1077e))) (q (q (w 0x3cc08781df0d12 0x77e44f87a310c2 0x1c1c0ea81770575 0x78c08780d1126a) (w 0x1e8c43085eb0bc6 0x77c3a282db113e 0x77e45387271066 0x1a241dfc2731251)) (q (w 0x229c2f5883303be 0x67a0efc7270f6e 0x177444248338356 0x230645382db03b6) (w 0x78c34482731291 0x23043a280f3021e 0x21840c081df03b6 0x1f843f480d3114e)))) (q (q (q (w 0x1f7c393889f0f46 0x78e454895683bf 0x50c0ac822d04d5 0x13f427f87e31216) (w 0xb6c18985d103b6 0x3cc07688910e8a 0x15cc0f1810f01e2 0x16342c887e70fca)) (q (w 0x1fa43f087a303be 0x178c2ee86dd0fba 0x227c0c080cd0bd6 0x34c45388610676) (w 0x77e2b9833682b3 0x9242c688990f8a 0x740eb48c1891e 0x16a40f280cf0e06))) (q (q (w 0x1f0408b854b0cbe 0x76c27e84ff0d0a 0x175404d88b704e6 0x177407e83110626) (w 0x1c8c16d85eb0bc6 0x76441981d68137 0x9c499870301fb 0xb6c23f88c10136)) (q (w 0x37c00b88d10d52 0x34407880f301da 0x1f1c36a87bf019a 0x56406988a7091e) (w 0x26e430833b0302 0xe9c499c4090915 0xe2c1e1846b08d2 0x44405880ab10fe))))) (q (q (q (q (w 0x76c1894935821e 0x17ac2ee887a9273 0x9424a4c27310f7 0x1b542f589750422) (w 0x17ac0a7825292af 0x76c18a495d814a 0x1d044ab895d03ae 0x1a1445482731292)) (q (w 0x2940f18723126a 0x1f1c3cf809b021e 0x229c0ac848f0daa 0x227c430833b01a6) (w 0x26e0c085eb0bba 0x34e097813103b1 0x25643b440fd81fa 0x1d9c4bf876f0eca))) (q (q (w 0x9cc13a869482b3 0x85416d82bc83c7 0x178c46b881d0ea6 0x1a7a49ac58b082e) (w 0x252643d875103be 0x206c4abc4a909d5 0x25244aec8111012 0x178c0ac81e3126a)) (q (w 0x26c2c7858b0bce 0x1c6c140894882b3 0x56439b87350cf2 0x26c2c7858b0b26) (w 0x1f8449387e282b3 0x242c19081590fd2 0x67c41981ad035e 0x26c2c580cd02ee)))) (q (q (q (w 0x4941008914924f 0x55c49381d500fe 0x10c4229834701fa 0xf141ba84630792) (w 0x37c00b8357078e 0x34407880f301da 0x6040698965020e 0x114e19d809b0b16)) (q (w 0x25320aec12f02b9 0x1bbc36284a90ae6 0x1bc437386c30dc6 0xc2361c88f002e) (w 0x5760ae896906de 0x50c10482f90641 0xf840ae46c58282 0xd5c1e286c50182))) (q (q (w 0x3c407980ed0d86 0x163c2c58593019a 0x454229833b0136 0xb4436140cd8302) (w 0x2f400781310266 0x249e08789650182 0x163c2c585930302 0x25b249ac33b0136)) (q (w 0x3041ab83c70236 0x3cc07680cd0d86 0x164c0c0893501e2 0xcec04d858f0b16) (w 0x1c344ac8710819b 0x1d2c4ac874e926b 0x1c5249ac93502fe 0x1bea4a4c75302fe)))))) (q (q (q (q (q (w 0x25224acc6f704ea 0x77c4074935926a 0x24d440687670d66 0x26c2c7858b02b2) (w 0x22ec43d8744926b 0x164c49a887b8ec2 0x56249ac09b0b16 0x20443aa871702fe)) (q (w 0xf241f089350fd2 0xf1c1e2812506ea 0x3b406f86c306ae 0x60406880f101e6) (w 0x26c2c7858b0b26 0x249c06684530676 0x163c2c585930302 0x1ffa066c33b0136))) (q (q (w 0x1fec35787f903be 0x10c422287630fba 0xd5c1e3838308c6 0x3cc07680df0d86) (w 0x46405a810f01e2 0x162c2c98181019a 0x33619d809b0b1e 0x12443ad83370d4d)) (q (w 0x12443d741598ae6 0x124439041df8fca 0x12443d844538e4e 0x12443f446c38fce) (w 0x3cc23349278f66 0x1d8445d892c926b 0x164c2f585dd02b2 0x163c0ef858b0d86)))) (q (q (q (w 0x2526254894c925b 0x258e3f087df0e8a 0x1eac3d489490e7d 0x11416789630922) (w 0x11ac08084850726 0x37c087842d08ce 0x15cc2c98453125a 0x163c0ef858b0d86)) (q (w 0x12444c18682925b 0x11aa4a4c5730bba 0x10b44488963808a 0xb4408780c1017a) (w 0x84410a874501e6 0x24b408c89491282 0x77c22986c3124e 0x164c0c0833b019a))) (q (q (w 0x33604d858f0b16 0x25cc24684910f41 0x114e4c1868683bf 0x164c39285dd0232) (w 0x1f542c587d70ae6 0xb42361c58f091a 0xf1c4468211008a 0x10bc06080bd127e)) (q (w 0x163c3ea80dd021e 0x24b44a68742925b 0x1b0c3af83370d56 0x1f543eb84a90ae6) (w 0x12343e887250f9e 0x1b0e2c7858b0b26 0x162c3f38573127d 0x1f943ef87e10952))))) (q (q (q (q (w 0x22bc0ef86c30b1e 0x24b60c0809b019a 0x239407783571289 0xf1c0228890927f) (w 0xb4421780c1017a 0x24b4108893f021e 0x12a42b9894d0e8a 0x1c9c3f387df0fca)) (q (w 0x1b0c3bf86dd0fc2 0x60406688af03be 0x26c2c7858b0b26 0x336169884a8137) (w 0xd220c0c27b0b45 0xf0428c86c387be 0x11a421483f30756 0x85415f442988d6))) (q (q (w 0x712425c5eb0bc6 0x11b42e7492d82a6 0x250627e85d4927f 0x11fc4a2c2dd0ba5) (w 0x1ec24a4c5e30bba 0x225a4a6c79f0b16 0x1d6a44bc38900e2 0xb7416d86a7022a)) (q (w 0x26c01e8897124e 0x259619d81310922 0x258e2168963002d 0x259408780c1017a) (w 0x1d7a4b2c1310676 0x25b616d86ab022a 0x12344b288af05ba 0x1aa408a88a692cb)))) (q (q (q (w 0x25943e382dd05b6 0x85442582b701a2 0x5dc24785eb0bc6 0xeac25784f29097) (w 0x25c16681010916 0x11ac23484090802 0x1e7c3a0838901e6 0x26c43087bb0eee)) (q (w 0x5624b2c48f0922 0x64c03b811b0226 0x225c49387b10e7e 0x1c00680bd021e) (w 0x25942c584910136 0xcec09885551096 0x1bc496870082b3 0xf444b80170f52))) (q (q (w 0x17ac2f3810f00a2 0x25940bb84910136 0xcec09885551096 0x3044b1489782b2) (w 0x212c4b28159112e 0x56619d81310aaa 0x5c1c4807112a9 0x3cc02080ed0e7e)) (q (w 0x124404d833b02b2 0x4c42aa884b12ca 0x46419b875e82b3 0x37435589830d0e) (w 0x12343eb85730bba 0x9d44af43378b16 0x2d408781190ebe 0x114c246858b0fae))))))))) (q (q (q (q (q (q (q (q (w 0x1d0c2b9833708a7 0x162c0ac88af0fae 0x12342ee884b12ca 0x1c920acc5550262) (w 0x2552425c8610b26 0x66400b889780ea 0x10a4079804101da 0x12bc1c484f3035e)) (q (w 0x164c395872112ab 0x804490495f8262 0x23041e181d7114e 0x21fc354807502b6) (w 0x10407680df0332 0x6bc4b282b10f8e 0x4c439184af09e6 0x257c3cf83890f76))) (q (q (w 0x123c24885550676 0x26c24681591096 0x2ec45e8198914f 0x11a42048401001a) (w 0x13cc0d788a708d6 0x1c8c1c482b1095e 0x257c3dd879f12ca 0x15540ac884b0676)) (q (w 0x123c248848d0136 0x1c444e41598262 0x14641a483df0786 0x159c27981af0756) (w 0x11ac23483fd07ea 0x229e04d83890676 0x37c468896b0d51 0x1f0c45380d101e6)))) (q (q (q (w 0x178c3dd87c70f3e 0x5640bb84910bd6 0x1fe44aa48c1891e 0xcec460858f0f5e) (w 0x56409884910136 0x21842c787d49183 0x12340ac88c112ab 0x230625784fa82b3)) (q (w 0x1fe4377895f8712 0x106435449638f5e 0x3cc06f846d11a2 0x159c27e846b08ca) (w 0x1e7c1c484fb09f2 0xcec4b1858f0f8e 0x26c2f185dd12aa 0x5642478491091a))) (q (q (w 0x1b544af879e8833 0x123c248809b0f76 0xcec20c855502b2 0x4d425d84ae8dab) (w 0x45416d875a91a3 0x11fc16786a70e7e 0x17742e885cf05a6 0x15cc27a84fd0bc6)) (q (w 0x249c248858b0f62 0x1b5446884fb0712 0x26c0ac85550676 0x252435349558832) (w 0x255407980df0e7e 0xe2449387b10ae6 0x1b542c588d109f6 0x564248809b0676))))) (q (q (q (q (w 0x25b236ac4190aaa 0xcdc3a185d11292 0x1f5c2b985e30bba 0x13f4229848d0b16) (w 0x12bc3eb84f50ae6 0x1dec36c884b0b16 0x1b5443088ad115e 0x12340ac84190aaa)) (q (w 0x13d20acc09b0bba 0x17742e784fd083a 0x26c2f585e70bc6 0x1f9c2b9877f11a2) (w 0x163c3f287e90b16 0x164c39387df02a6 0xb443a2433782b2 0xcda20cc211042a))) (q (q (w 0x24c43b08115123a 0x1944518663125e 0xec42c5810f00a2 0x21842c9872703be) (w 0xe341e3433782b2 0x30405e89671136 0xec436e877f085e 0x10402184fa883b)) (q (w 0x24744ad86ac88a7 0x23943a2889101b2 0x1fa436e877f0bba 0x37408a887a8dab) (w 0x162c04d841d066e 0x21840ac85930fd2 0x14c0e246d983be 0x180c12782170006)))) (q (q (q (w 0x9ec09c860d0c0a 0x1a24331815302c6 0x46408d870702ba 0x13d43b081770326) (w 0x13f40d482e705ca 0x1ab407c85cf0ba6 0x17741e286d9123a 0x1b6c2f585e70bc6)) (q (w 0x1c3ef87db0efa 0x114c36a83570032 0x107419b877f11a2 0x162c3f385730136) (w 0x1c9c2c787e50fd2 0x21840ef81590b26 0xcdc22986d500e2 0x23443f28573083a))) (q (q (w 0x77c2c5858f0fce 0x1fa43bf809b10c2 0x178c49e415d82b2 0x10f445841638bd6) (w 0x1d820efc7e70bba 0x77c34481190622 0x163c2c487b7125e 0x17ac2ee81630fca)) (q (w 0x15140eb416382b2 0x77e0d781991242 0xf0c27d84f30056 0x1e8c1c48071078e) (w 0x16442c988d1113e 0x56436e877f0136 0xe241e3433782ba 0x13ec0ef84f2883b)))))) (q (q (q (q (q (w 0x5dc4a084f883bf 0x159c232846d1302 0xf0c01581df095e 0x227c3d18389078e) (w 0x1dfc04d85e30bba 0x5743f487dd0dba 0x1f920efc1590e8a 0x162c2c787e70ae6)) (q (w 0x1e8c03881de8c07 0x1c9c0b18603113e 0x1ab444882dd066e 0x3b406f80f10e8a) (w 0x5740ac87e901e6 0x6bc214416381a2 0x23441c484fb09e6 0x24c43b041df8b1e))) (q (q (w 0x1bc08a86630e0e 0xeac448848b00be 0x11a427983fb07e6 0x24bc2c788d108d6) (w 0x58c2c987270b16 0x56404d877f02ba 0x178c2ee893e866f 0xfce0ac87e90c06)) (q (w 0x1f942c984190e4d 0x1c1c0a9824f0b1e 0x119c1fd889100de 0x17ac27e84ef07e6) (w 0x1c9c2c5892f0fbe 0x26c0ae81630b26 0x1c1a1f9c33702b2 0x8543a28193038a)))) (q (q (q (w 0x1442f585e7049e 0x1c9c2c5892f0fca 0xfcc27a81770b26 0x1dfc2c788d10136) (w 0xdb41f3442982b2 0x1682302c54b0a9e 0x72430287e3105e 0x10a40a9870700c6)) (q (w 0xcdc1c383f309ea 0x1fa430185dd125e 0x162c3f385930e4e 0x77c2c788d10fbe) (w 0x1dfc3ee815d02c6 0x13ea19bc1590136 0xcdc1f9c03d007e 0x1dfc04d858f11a2))) (q (q (w 0x1dfc460433782b2 0x11ac1fe87dd0dba 0x22740b1809b0712 0xcdc44f87a300e2) (w 0xb32214c15902ba 0xeac0cc848b0202 0x10a446884f3035e 0x11a41fe809707ee)) (q (w 0xe24035889d08d6 0x227c3d1807500e2 0x1b743bf809b066e 0xcde0b1815d02b2) (w 0x227c20088a70f45 0x1dfc087842d0122 0x102419b81590fba 0x5740b1846b08d2))))) (q (q (q (q (w 0x13ec2b384008853 0x1024214842d0122 0x1dfc04d846b08d2 0xcdc087815d02b2) (w 0x227c3d1442982c6 0x10a41c7838912ce 0x5740b18337021e 0x26c0ac877f0dba)) (q (w 0x56613a83148137 0xc420aec02b03ad 0x64c0ea416385b2 0x10a610a824e866f) (w 0x177626883db0a7d 0x1b56393858d0fcd 0x1b662c6858b0e45 0x12ba36ec2150abd))) (q (q (w 0x1644257484b8b12 0x16662cc855a90c3 0x11aa43dc1e90381 0x70a44ec0f507f6) (w 0x854128489f82a6 0x22b607a8466914f 0x22be0d781b303a9 0x22c60d681b103a9)) (q (w 0x582460c16703a9 0x7540ec8167004e 0x3f402081d891cb 0x5c0698902924f) (w 0x43c216846a9263 0x22dc13d86f49283 0xa2c19046f58492 0x25561ef83c49293)))) (q (q (q (w 0x257e49b84a911ad 0x12924b1c86f08cd 0xb4c18944a587b6 0x259e07982d092cb) (w 0x11aa4b5c4fd0a91 0x168a4b6c32f0662 0x133c26349738ae2 0x18ce324863292ff)) (q (w 0xdf619a837d0c4e 0x1eca4c0c0a704a1 0x1d448149898ae6 0xe24235498f80e2) (w 0x264e26785a49323 0x25d24cac0ed1125 0x5d24bac2d10262 0x19aa0bac36906ce))) (q (q (w 0x79c4cbc71103ca 0x207c4cb49998376 0x266e03883c6932f 0x43a4cec27b0ed9) (w 0x43a4cfc071004e 0xfe423549a188c6 0x269627f853c9347 0x1a824d3c14105f5)) (q (w 0x13442d049a985ba 0xf0a4d6c27b1357 0x1c446a49af80ea 0x3b408748d58eb6) (w 0x26ce0a3820e9363 0x137a4a2c5731289 0x26d62a4854f02e2 0xaba4dbc5730ab5))))))) (q (q (q (q (q (q (w 0xe8423349b98282 0x26ee27e85ce8743 0x1ce24dec5730b41 0x134429d49bf859a) (w 0x270e0ca81d89383 0x5a4e2c075078d 0x189a33ac6810cea 0x189e19a800312fa)) (q (w 0x5a2c3c2450b0d 0x7a40e1413b8276 0x89c16841c38cbe 0x25f617682ce8d03) (w 0x1c0a44ac8950271 0x1aa24e3c701092e 0x1c124e4c7b501ae 0xd6a4e5c7030926))) (q (q (w 0x12ec25649cd82ea 0x17cc300876e895b 0x121c1a18488939f 0x122616c8884890f) (w 0xf024e8c5890e29 0x10ec24f49d38712 0x4e22f1c5e30bb2 0x8c611885570c0e)) (q (w 0x11aa303c46d093d 0x17cc2f643a18742 0x12ba4ebc48d13ab 0xdec31344af8b1e) (w 0x17d4495437786ee 0x189e2fd831086f7 0x17b2495c0f30599 0x13c416849d98bfe)))) (q (q (q (w 0x2776079846b13b7 0xed24efc2090a95 0x13924f0c51f079e 0x278e2d9851b09fe) (w 0x16940ed84cf0aa1 0x13aa4f2c281062a 0xea427b49e786f2 0x21161b588450692)) (q (w 0x27a611d82450595 0x16924f5c3d10945 0x27be26889ed8886 0x116a109c2131129) (w 0x7624f8c5b508e2 0xec1e148c19182 0x14b42f649f38086 0x27de41485ec93eb))) (q (q (w 0x14e24fcc0650789 0x14e2269c4d307ae 0x29c21249fb879e 0x27fe052842493fb) (w 0x127a500c5ef0e2d 0x16d438b4a0388e6 0x281e1e684a2940b 0x127a504c443093d)) (q (w 0x283638b8a0b88e2 0x57a507c3d10ca5 0xd442124a1182ce 0x285623f849e9427) (w 0x285e38685290bd9 0xcd250cc4710e2d 0x16dc2f6462f8c5e 0x287641b87109437))))) (q (q (q (q (w 0x20a450fc4d1098d 0x43a510c70d0e22 0xf242504a2380d6 0x289e2da85ec944b) (w 0x181a514c19710d1 0x28743864a2b9232 0x28b61a883b2943b 0x1c12517c9190e0d)) (q (w 0x1c1c2c789cb1416 0x35c15c4a318e2e 0x28bc5184a3385ba 0x286a518c5890b1e) (w 0x1c0251ac6f90606 0xf0251bca2106a2 0x1272012c3c3004a 0x10f40c04a398792))) (q (q (w 0x28ee23a845a8303 0x1194383809b1455 0x28ae51885890b1e 0x28d4079860708cd) (w 0xc8251ac6f71232 0x28d43834a3d8412 0x1c044e385290e2e 0x16245188a2b0712)) (q (w 0x28ae38685910b1e 0x27465158a0113a1 0xd6e1e0802506b5 0x27ea515c433093d) (w 0xd4420f49fb8bfa 0x28fe24684569463 0x20da520c47f0941 0xdd422b4a438ae2)))) (q (q (q (w 0x291e48c849e948b 0x28c2315c62b0669 0xd6c38089c7145e 0x1c3437f83a30752) (w 0x11c451f49c78e06 0x13ec38b83750b6a 0x1c1c3858519035e 0x271c1a483f50e0a)) (q (w 0x159c1f586ff0e16 0x159e2c4858f13a2 0x1c5450089191415 0xfd438289cb0e0e) (w 0x159c28687170692 0x1c2c4e8858f0b12 0x123c24e45678dfe 0xe141ad49c7879e))) (q (q (w 0x18b631683349397 0x1c041c28a3906b5 0x28e6140831093a3 0x28fe26885f70b3d) (w 0x11aa524c5f90939 0xd444104a4b81ee 0x170c06b845a9043 0x293e2da89f6949b)) (q (w 0xd6c1e3806507d1 0x294e0bb82b694a3 0x292252ac0f310c5 0x8140a64a499432) (w 0x292252bc9df0a96 0xf1252cc701079e 0x43c08d802907d2 0x28a41638229131e)))))) (q (q (q (q (q (w 0x13d4279856f008a 0xb4406889f09453 0xd2c528837509e2 0x28a425385691442) (w 0x20e418186fb0df2 0x29642c886f70dfe 0x1c541a189190e22 0x1c1c2b3858f0b12)) (q (w 0xb324f8c717149e 0x28a606e8a2185de 0x1c1c48c83c91491 0x16244da858f0e2a) (w 0x27c64f8870b0ace 0x16244148a350e2d 0x1c1438385910b1e 0x246425149f193e2))) (q (q (w 0xf242c78589146b 0x1c2c38389f1136a 0x27424f8c5890ace 0x1c0c37f8a19138e) (w 0xd6c51b49c78e22 0x13cc23284a7074e 0x1bfc4e38705070e 0x1c124e3c7030e1a)) (q (w 0xe7c1d384651492 0x24644e389b50792 0x1c2c4f883490e0e 0x1c542c785670dfe) (w 0x295c4ac49c78b12 0x15fc2cf85a3099e 0x1c444da839f0692 0x13cc38389191486)))) (q (q (q (w 0x1afc4e385710ac2 0x1c342b386ff0e16 0x26c2c487150b22 0x162438a8a010b1e) (w 0x159e13983148ac3 0x23422bfc33311a1 0x4d425646bf865a 0x8b6099822c895b)) (q (w 0x16121ffc33107fd 0x4d425845858982 0x8ae099822a8963 0x66a0ccc1310331) (w 0x4c40cf419b8262 0x676098819c833f 0x10021c8c32f0721 0xcc420144018662))) (q (q (w 0x58609781608807 0x160a1acc32d06b1 0x4c40d045838982 0xe5619783948343) (w 0x14621c9c32f0725 0x12fc28a4519897e 0x137e25e84de8a2b 0x263a468c30b132d)) (q (w 0x4d4425495980d6 0x20ce09888329097 0x161a430c13510c1 0x4d425745878826) (w 0x6160948184895f 0xe0226cc4b509b1 0xc9c1bf4381864e 0x15ee25c857a86ff))))) (q (q (q (q (w 0x86210dc12b0435 0x12dc28542198256 0x142625b85088a17 0xd4a0c1c1290305) (w 0x4b42554353864a 0x12ae2fc8982825b 0x21524c1c0691385 0x1bd43e2498f8bfa)) (q (w 0x34e06988e48deb 0x20da454c06b1151 0x25b40ef48378bf6 0x239619689cc83bf) (w 0x8c24cbc5b513ad 0x217c43342318972 0x219e00888f690bf 0x10920bdc12902f5))) (q (q (w 0xc9c1bb48f7891e 0x270e2da845686ef 0x128a4e3c601093d 0x123450549cd8922) (w 0x275e246845893a3 0x23ea43cc32d10f1 0x4c28b48fb8bea 0x27be2fc89ee8a2f)) (q (w 0x16724f8c43b13f9 0x17f4252459d8bf6 0xe3048002894b 0x4e2304c60d0271) (w 0x184c09c460d8c1e 0xc2631183088273 0x18c219ac6290669 0x192430b460f8c92)))) (q (q (q (w 0xc2632483088c27 0x183219ac64b0669 0x191c315460d8c8e 0x188e32186388c2f) (w 0x18b2001c6370005 0x189430e46298c6e 0x188631286208c3b 0x5a097c12f002d)) (q (w 0x4d400b413f827e 0x49e0938016826b 0x5a098c131002d 0x4f400b41338266) (w 0x18963658016827b 0x5a315c6e3002d 0x1bac00b462d8dde 0x18de34c80168c63))) (q (q (w 0x5a31cc6f1002d 0x194400b46438dce 0x26004814c802f 0x532007c00f0299) (w 0x1b340a640138026 0x12cc195812c829b 0x12ce3c286e0825b 0x12c2323c3330959)) (q (w 0x5b443644b18976 0x192e199884a8c93 0x161a328c33310c1 0xccc25745878982) (w 0x4d61998134895f 0x1892093c6c9024d 0x1e140a646258646 0x18ae3c4862a829b)))))))) (q (q (q (q (q (q (q (w 0x18c2316c7950c59 0x1a9431b46318f22 0x18e63cc86388c6f 0x5a321c78d0c85) (w 0x12444f040178cb6 0x4ae09582308cb7 0x219a118c5f910bd 0x17cc4e84699800a)) (q (w 0x145e03a85168d93 0x1b2e29183791459 0x6cc0a084df0aa1 0xc3c2d046cd92ee) (w 0x4ca370c53b0ba2 0x17b2371c00f0012 0x16fc2f646e78a46 0x1bbe1bc84568dd7))) (q (q (w 0x1bc626a84d71129 0x212e006809512e9 0x117242fc2db1109 0x29c211486186f2) (w 0x21b61c1835a90cf 0x1baa4f0c3eb0add 0x14942f646eb8a4a 0x15440d9897693fb)) (q (w 0x278c3884a018a92 0x2ec09a4a2d8e1e 0xf40ce4a37817e 0x4c00489029487) (w 0x1c07c4a49801e 0xdde1f88376949f 0x1c2c14c829f1491 0x175427e854e87e3)))) (q (q (q (w 0x156c27185ce94a3 0x35c22c44e388ae 0x296627e853894af 0x16ec23a82e50ba5) (w 0x2ec4814a5b8ae6 0x6bc28c4a5d817e 0x298627984fb14bf 0x2872531c5bb13ed)) (q (w 0x8c0974a1d8ae6 0x299e2dd85ec94cb 0x1c5a50eca1d0e2d 0x18a431f4a698ae6) (w 0x29ae0d4863f8a12 0x28fa518c3ef1461 0xfac20f4a6d8ae6 0x27cc012890294df))) (q (q (w 0xbc0674a7188c6 0x1c5c2d88a1694e7 0x148c3864a758e26 0x1c3c2dc8a778bda) (w 0x29ee27f85d094f3 0x22524adc47512b5 0x1c5a283c5070a0a 0xe2453048958b62)) (q (w 0x29f6287854a94c3 0x292253fc5bb08ad 0x59426c4a498e16 0x1366305864082cb) (w 0x1422320c5730b9d 0x6a62e788c70352 0x25aa284c63d0a11 0x18f40d44a81899e))))) (q (q (q (q (w 0xd8c2a441a98c2e 0xdb42a5461786ce 0xe8c1c9436d8a9e 0x167c0b285a28c7b) (w 0x13ca0b2c3350c76 0x139219ac50d070e 0x11a21cbc39d072e 0x128a1cec0f7071e)) (q (w 0x9b4188463b879e 0x1be42db87169507 0x2732542ca17126a 0x122c48c8113141e) (w 0x1c3c2b0833d067e 0x1c5c5428a750b66 0x1c341a88a6f142e 0x1c122b0c9190e06))) (q (q (w 0x15862b08a17140a 0xb3c502c2370455 0x29d250bc2d1141f 0x27ba2b0c5610b1e) (w 0x3941674a8584f6 0x2542004a87832e 0x13f42a94a8988d2 0x212e04b884a8aa7)) (q (w 0x13ec279818f0a31 0xbb40c782ce9517 0x15862b08706951b 0x1692547c39308d1) (w 0xde41da4a9184da 0x121424183489527 0x13ec1d58a5e8907 0x18640c2448589e6)))) (q (q (q (w 0xf3c25046198c1a 0x2a56147832094bf 0xd2254bc50d09e5 0x1040cc4a9989b6) (w 0x144627984fb0a22 0x2a6e23b84350939 0x112622584490691 0x112e20783a71049)) (q (w 0x1192412c16f1491 0x24c1154a899512 0x60a54ec2cb059e 0x16120c1c6090c26) (w 0xfb41bb4613848a 0xfb61e4855086ef 0x25aa54fc3a70691 0x16d424e85cf0792))) (q (q (w 0x143c412496b88e2 0xc82412c5490aa2 0x162453a4aa185da 0xd0c54445618ac2) (w 0xdf253aca61090a 0xfbc20f437d806e 0x2a9620388429547 0x662515ca2b0e0d)) (q (w 0x10ec4334aa7835e 0x2aa61ed84a090cf 0xb3253ac38914e9 0x2924075823b048a) (w 0x240c1f882090b5e 0x2aae2b885ae87e3 0x1bec18a85cf04da 0x21e40cc81db07e2)))))) (q (q (q (q (q (w 0x136c27e850f007a 0xf041e18025067e 0x1bfc1ad84f309f6 0xfc62b087010e16) (w 0x23cc014801f019d 0x192c52283f0803f 0x298c1f785bb0e16 0x289438b858b0e06)) (q (w 0x1c3c2918a6687e3 0x16ba1f8c70d07e2 0x122c17888250b0a 0x11ac04b82cd14c2) (w 0x240c544819901ea 0xcf419f8367007a 0xd6c1e083c3004a 0x13ec27981af0dfe))) (q (q (w 0x120c23448258712 0x1c04512882490f3 0x1c2c325858b0ac2 0x1c4c51583f10e0a) (w 0x29e438943f18e0e 0x6c1a943f187e2 0x25aa00dc423083e 0xf0a1a9c57310a6)) (q (w 0x20961c684fb007a 0x2a5a429c40f1549 0x2274481496b870a 0x6bc41280250332) (w 0x20961c484f309f6 0x210c234809514e1 0x15cc463489d8712 0x1c141a98716918f)))) (q (q (q (w 0x1c0424e83c9104a 0x1c2c2578a1d0ac2 0x26ee4dd871686a7 0x1c4c1f883530e29) (w 0x9e428343538e0e 0x174c2e785a10466 0x1bf438487170ae6 0x11042c986f70d7a)) (q (w 0x1c3438884d1087e 0x13cc1e48a58943b 0x16ec3828389104a 0x1c4441484d1143a) (w 0x1c2c25785610e02 0xe6c25048258e1a 0x1bf438485cf0352 0x1c5438b85730a5e))) (q (q (w 0x209421f844109c2 0x1c4c1f8871506a6 0x6a638988950e0e 0xd4e26b81510991) (w 0x157428185010425 0x1c5c2dc85730b9e 0x127c220843f06a6 0x1bdc38684a90a46)) (q (w 0x1c2437e86bd0b26 0x1c5438381a90e1e 0x173a0d4c71307e2 0x84e2b9849d0a62) (w 0x1c5438885ed0e2e 0xfc40d489190e26 0x26ec2a443538e0e 0x12742cf83c9099e))))) (q (q (q (q (w 0x1c4c38a835314d2 0x1c1c1f881a91232 0x15ea0d4c713112a 0xf0a1a9c6290c8a) (w 0x3d423543f1871a 0xe8c2a444d787fa 0x140e1ee86c28a03 0x1132298c33d1395)) (q (w 0x1b9a226c33d0686 0x1b322bdc70f0b66 0x140450046458746 0x191632289b48a03) (w 0x291a361c22905a1 0x1c1c0d4858f0b12 0x139c269837c8353 0x1bf438484a9145a))) (q (q (w 0x13fc48b85b10ac2 0xdf6386870f0e22 0x3a42bf851114c1 0x11b41be838908d2) (w 0x11fc34d847b08ee 0x6a438b84710e0a 0x1c4c2b087010e0e 0xf24251870686fb)) (q (w 0x1c040d4846d113a 0x143c0cc44d38ac2 0x39c2bf84f309f6 0x11b41c4846901d2) (w 0x11c4382847f0d36 0x158438087070352 0x15862b9859e8a23 0x144438785b114ed)))) (q (q (q (w 0xdf6389837d0e2e 0xdf220ac5830829 0x134c2bd45118b1e 0x1c5c23887050e1a) (w 0x24620d4c1a90e0e 0xdf428881a90b12 0x36404c41a98e0e 0x134e13e860a86fb)) (q (w 0x18ba288c3ef0845 0x1c5a10cc2190c42 0x116a2bdc7070be6 0x15ec0d4458388e6) (w 0x15ee1f78a7e8353 0x174a310c5df0945 0x129c26446cd88fe 0x1b9e2ef8924894f))) (q (q (w 0x132412c5df118d 0x2aa4329404d874a 0x227621d8702912b 0x6a42ef811b1129) (w 0x1a6a44ac7070e22 0x1c5c44a847f022a 0x24409748958e0e 0x16fc3974919804e)) (q (w 0x272e30384689377 0xb3a50ec471138d 0x36445a4a258322 0x28b623f89c69457) (w 0x1282522c2810e69 0x64c1684a5988e6 0x29c6251872694c7 0x128a53bc4430d91))))))) (q (q (q (q (w 0x110c4c74a798886 0x269628d89a494ff 0x128a06dc0db1455 0xb42515c43b091e) (w 0x44c34e4a97832e 0x1c8a552c65508e6 0x2ac05e86790876 0x2abe2db8718955b)) (q (w 0x7524b7c5b312dd 0x79c18949399272 0x9f416f83109563 0x7740f086089567) (w 0x78623989c683bb 0xb424e3c0f308d5 0x2ade1678ab5846e 0x22d255cc5450789))) (q (q (w 0x2aee3958013001e 0x59255ec3d10ca9 0x1cb20b2c47b08ee 0x14743964abf8a52) (w 0x8040e84ac18e62 0x2b1623989d69587 0x1c8255dc0091575 0x23e43664abf957e)) (q (w 0x2b2610181d4958f 0x752565c193059d 0x2f445a4acd8a8a 0x2ac0874acf8182) (w 0x1b41e34ad181da 0x23040b081d895a7 0x2b5e01581d895ab 0x2b66234809508c9)))) (q (q (w 0xf1256dc20303ad 0x15bc2ca4add80ea 0xe7c1ca44ad895a 0x2b8656e83c715bf) (w 0x27324b9c9730959 0x88c1654ae387a2 0x2b9e23a873695cb 0x2ba607780eb1169)) (q (w 0x13ec27a83a30721 0x2bb60ed831695d7 0x113e227833f08a1 0xb32228c72b1575) (w 0x1b6439a4abb8452 0x312577c4430876 0x578c029085e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14942159955973048975366),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(13,807167736690852362737047683144),(15,65289890366482862352572564),(18,114363102478471),(38,914325292021031050),(77,95),(102,102814672461867),(105,819751350858604686),(106,2398355982998258786326),(109,819741454247182390),(126,8633913992245169733770),(147,80273610948643),(149,37178785752499914044407826),(150,194621209395299),(151,873790146729820294),(152,873792345753075846),(153,873796743799586950),(154,124804368777350),(156,14905419600110310195234),(157,873791246241448070),(158,873793445264703622),(159,873797843311214726),(166,107214464712872),(172,4722911454162846146608),(174,896313094615187591),(175,95668787273862),(176,100066833784966),(177,4722659250934244638749),(178,1427417853996346823380293926303540348698820674),(186,7416487435123968778406),(189,2170465435547780508135207559380998),(192,4722911482202070376473),(193,2028384577127457100133599765872650),(194,10994736874783114616842),(204,837765199746654346),(205,1053944579064430763),(206,1053937981860438154),(207,1053944578930204810),(208,1053944579064422538),(212,95663820357678),(225,4340792216068984735397028978540558),(238,117269494144196338226946082),(239,8670996655769483075738),(240,3579091738698311016477),(241,1116976274834137143),(265,174245343525708220499559552772610842132568),(268,16617053857906804222975521130776256530),(269,11289920815357093109778),(277,1089971177462849682),(278,1089973376486105234),(280,981902374631907408),(304,14351864145614343323654),(340,1116998273120780440),(342,1116994424628682904),(388,14351855154360691900462),(396,963884133267914886),(410,1085496717980950733),(411,1058448728581857422),(413,1794243),(425,2434178864865468816033824912195636),(428,113263121064070),(429,7896143326083192258754),(438,132506990485680),(443,2332724719933924086383570313297926),(445,562985691710423069),(446,7748434238013413949587),(447,12175328513094859710474),(448,12175328519691929477130),(456,981897982156300426),(457,1053955576194228362),(458,1053962173263995018),(459,4501501008774590865485),(462,1058466873409495179),(464,120410617782426),(479,3210026236889792823321),(502,132506721845329),(504,1058460275534053515),(505,129207784038539),(511,981902380739747986),(512,1089988771796639890),(513,1089990970954113170),(522,614091407615175588478832771220),(524,6272586602632224104499),(525,70730093475227646187651118),(526,1058466322848465038),(532,4243030392569445408806),(546,8412692696941886718105),(547,16711041110),(548,9187505488733100589209),(549,1026942225639678146),(550,136354006221005),(551,136354006220952),(552,819754099772031030),(553,129207784136843),(577,8412710713539151020189),(578,1080993118353596618),(579,14832844956),(580,576496490391142429),(588,752161617823416390),(594,508960090381549585),(595,1022377595532795942),(597,544999333096251417),(598,614092012594585221007691661490),(599,15302680791),(600,133056612294850),(601,125903880405126),(617,1012671525831125987456742391842),(619,1094495119531794579),(620,13466573562360965169186),(623,136355079848104),(625,21270183535851543102898591488895836242),(640,1085496168627699915),(641,8892357580805304344770),(643,20771479616325677961960456857401491490),(644,14610325769466728251436),(645,13429788193594314162220),(648,4243174525351855054870),(650,131957302051020),(651,70729798273303466803880079),(652,131957301805228),(664,8670933599326849048770),(681,1085495067505197165),(688,4722929499351238377560),(691,4722659250933976137753),(701,4243174525901812195402),(703,1982691),(705,36875816589984887199735834),(706,134706416484532),(707,136355885326525),(716,36876702128283715625492562),(718,2454451369739769748374696365637680),(750,316949224232560306155438866449),(753,553996086655246361),(769,118205889552480),(770,8892393606303452627088),(771,995365892903387224),(772,14315123789751604543522),(773,15089887040847405711394),(774,14647165183078376472610),(775,3187015),(776,869293696008290350),(777,134706416484541),(778,120960977100942),(779,132506990485703),(780,2150183021712667094620374800023562),(782,3350827),(784,436900846807679039),(785,3285347),(786,80273610948675),(787,544971293200973880),(788,14942313105852063088706),(789,80273610948710),(790,1089951383434608754),(791,15052993570294320398402),(792,1080944184179867760),(793,3187019),(795,702641815480746012),(796,1116972981198831736),(797,4722875442960160981071),(798,1067481768373346442),(799,2271899778577775247328590166507564),(800,38690238463192243689586780),(801,1053922586415644778),(802,74962293200718207926231240),(803,1917155),(804,136355079839911),(805,16711975139),(808,15302680759),(813,508960089509019662),(826,684627416971264024),(832,1094477526070542490),(844,7896143326083057836171),(863,16242204871),(865,1094477525197996179),(866,8892199940523017183388),(867,864771402066083904),(868,68725987041368),(869,32342566127358913182040143),(870,38690238463189493702164509),(872,927821796849270862),(874,8053850166),(876,16710811702),(878,4501523521823851372599),(880,21270183535853054297093628317714415681),(881,68915929865480813025755282),(883,4612231017210124427320),(885,4722848419712927916094),(887,36876185524866912287866959),(888,20106703344301110340738612848971055138),(890,1117010361103884343),(1039,864786795631353905),(1040,4169428084752130891850),(1041,13825351791),(1042,4612231017210392862780),(1043,113813011112078),(1044,16107552879),(1045,4722659250934043238417),(1046,4058747620858488348719),(1047,136347026006112),(1048,136349643227225),(1049,1053944579265749130),(1050,1117024659184681049),(1051,4464634545523806371905),(1052,100067235602495),(1053,4722861930511809888315),(1054,1080943082252017745),(1055,4722915984153504366654),(1056,544971292731129894),(1057,1058466873409683663),(1058,581900735574752482063663251626),(1059,1058448728514674830),(1060,33249260347934903160397866),(1061,1053958323832209555),(1062,4722875425365827190831),(1063,8855419025868775497821),(1064,8855139778499468304443),(1065,1058466323519676623),(1066,4722875442960160981009),(1067,864786790262235195),(1068,128657491705979),(1069,102266795728959),(1070,16107036779),(1071,576529476142719024),(1072,36876185524866361928048666),(1073,102266258858047),(1074,4722911471757179936848),(1075,3579091736498885025817),(1076,8965991420966902775942),(1077,118209782169742),(1078,66196584767227030708748482),(1079,950326599370039394),(1080,4464621033075656671270),(1081,4722911482202741473305),(1082,4722911480553876947000),(1083,4612231016111619637304),(1084,68916852301775236653883546),(1085,34156212967058508525740046),(1086,851266649557827642),(1087,963850593868234838),(1088,819733752497750062),(1089,6715272446999947296814),(1090,576496490458341424),(1091,707150362641645626),(1092,119859250683962),(1093,8657829953),(1094,981864992377716826),(1095,80273610948732),(1096,80273610948704),(1097,837749804301860922),(1098,1080970025118711854),(1099,968387732895555719),(1100,7651115062),(1101,657604169670852686),(1102,7895990143215137570841),(1103,33249260347934903160397838),(1104,981884780365078567),(1105,78621524475950),(1106,833200019615301654),(1107,4243030392569445408790),(1108,120410886234251),(1109,14765744323),(1110,990912328639144083),(1111,130303873360014),(1112,103915594293390),(1113,4243030392569378160662),(1114,819735405792378934),(1115,9150548936445525671993),(1116,1117010367546597430),(1117,1116998272918749241),(1118,113811198787734),(1119,64684652643872754857623598),(1120,96218677321870),(1121,963869287847886934),(1122,113811266068650),(1123,4722929499351238279228),(1124,14315123807345938333762),(1125,98967590600828),(1126,824254950485975182),(1127,120409073827982),(1128,1080959577744744497),(1129,6899852479376994861102),(1130,864771402401169472),(1131,8053997654),(1132,102814740168794),(1133,1058448728581857446),(1134,96217603424395),(1135,102816082477195),(1136,864786790262235191),(1137,864791193610469439),(1138,64684873982283097050497158),(1139,1062978718233223343),(1140,105565330866239),(1141,1085473625686343855),(1142,576514084792098896),(1143,36876480672772091640733722),(1144,16644055165),(1145,117661167575174),(1146,16107724911),(1147,436897548205604886),(1148,85766269542459),(1149,4612203992863983804478),(1150,837755299443515453),(1151,842269348726947979),(1152,783712101432008750),(1153,783706608773414958),(1154,117661569507414),(1155,1053905541636317280),(1156,932347939015483531),(1157,9150670557827808231592),(1158,131957099716711),(1159,869295345141883022),(1160,869297544702107818),(1161,132505715417264),(1162,8855414550312466382990),(1163,131957100232815),(1164,950366185211486346),(1165,128654538301536),(1166,119857237196893),(1167,129206173802669),(1168,131957301846188),(1169,131955691233424),(1170,4722929499351238246456),(1171,8633913992245169840270),(1172,3210012722792375828505),(1173,120409141239986),(1174,33249260347934903093248014),(1175,136345884762167),(1176,7157994304219489812526),(1177,121510196510876),(1178,120960977617083),(1179,8053899350),(1180,52896777140706607834316860),(1181,33249407921889691792883726),(1182,36876480528639309231087642),(1183,8154037410059590205548),(1184,986406529451376782),(1185,38690238463189494776291420),(1186,316950433490470860304020889629),(1187,4464391319253728567318),(1188,869298094457880745),(1189,8892375592454631850127),(1190,113257751429198),(1191,864795044384964761),(1192,1116998273120780461),(1193,8892384587557446713513),(1194,1085481323140268174),(1195,36876480744837932821069866),(1196,113809252540462),(1197,38690238436167345779466269),(1198,73148645721424992525697066),(1199,65977879126102),(1200,846779546565034131),(1201,66499000446330310002368610),(1202,851250702679785520),(1203,120409074057386),(1204,64987400504012844940984455),(1205,1085496717980852429),(1206,14698438810),(1207,4722929494952654897212),(1208,102816753819802),(1209,337598992245403313182525045232452460281912),(1210,8633918497494601515146),(1211,130307833036972),(1212,8892384613398050373804),(1213,7651246166),(1214,869297544030929050),(1215,1049399193229869126),(1216,3210012722792375926809),(1217,129204361674891),(1218,1085495067505336495),(1219,38690238463192243689455676),(1220,927808051544481870),(1221,936862532081139847),(1222,986373539807412320),(1223,508960090515767313),(1224,1058466323049865370),(1225,1049409090042396728),(1226,8080511659036887793722),(1227,563010433071145022),(1228,1080943079768596527),(1229,113813011087495),(1230,9150449786876590481433),(1231,113810661916807),(1232,986404330495197326),(1233,1094495120404332698),(1234,4722929494952654798896),(1235,864795044384940188),(1236,7084252354570109820987),(1237,4722911482203815600184),(1238,38690090862213657396699161),(1239,114363102478511),(1240,120406590775438),(1241,8855301946026721869968),(1242,9150670557827808493768),(1243,4612235524110098907218),(1244,9150449853405299318936),(1245,1053942376617959478),(1246,4722929499351238377528),(1247,7084396498901283635258),(1248,38690090848701209583083568),(1249,4612109407376003186762),(1250,113813011087535),(1251,120410617757883),(1252,8043744272225300602907),(1253,66196141802131443843579992),(1254,576514084523606095),(1255,12885958753),(1256,576529478290464856),(1257,1058466322915647686),(1258,4612235518061576962110),(1259,4501442453732627988506),(1260,4501514521222471753790),(1261,8670992143371883397274),(1262,8670992152169519997106),(1263,1085497268139204777),(1264,1099011914909237331),(1265,563012083009732682),(1266,596749967801084720025893847065),(1267,36876296263881448235851818),(1268,134702725243050),(1269,4722803383716452884497),(1270,4722911475605671706649),(1271,4464621029226963206169),(1272,3579091736498079719449),(1273,114363102093451),(1274,4722915973706533027887),(1275,8855220852092679471166),(1276,114363102445713),(1277,4169459615997977436239),(1278,4722915980854365380670),(1279,680095226685743174),(1280,1085496168627699916),(1281,4722803383716654284829),(1282,1089975025887764626),(1283,4722803383716452884553),(1284,4722911471757179977753),(1285,4722929486155689451608),(1286,52592995956620085754003502),(1287,73146911988722182323912850),(1288,97318457368710),(1289,3800452665933491200022),(1290,4722929486155689426973),(1291,8929066404872709161106),(1292,783679667718283310),(1293,4722929493302514794555),(1294,4612122919274396975169),(1295,4464621033075656900678),(1296,869297544366366874),(1297,113809789468811),(1298,846779546028163211),(1299,4722929493302515032126),(1300,106115422896285),(1301,576514084456497177),(1302,4612122919274195460125),(1303,1117010367009726510),(1304,34760417766588171598618703),(1305,37783433278372801751171101),(1306,614082943436941450746662617134),(1307,124806851911818),(1308,4722911454162846187545),(1309,37783433291899544558346266),(1310,1085473625686343849),(1311,544999334170386520),(1312,4722929486155689361437),(1313,1053937981860438159),(1314,9150404751430072582169),(1315,614082943436941450746662715438),(1316,810743601982406702),(1317,986403780672577675),(1318,3468402267055859392541),(1319,8043618171440365387911),(1320,596749969572003696644192960572),(1321,6309335946452093329458),(1322,986383986308161599),(1323,36875705900513246224801821),(1324,4722803383716654219293),(1325,38690238458685343916367901),(1326,824254399454986286),(1327,4722875442960161013839),(1328,8855495625552529318092),(1329,1058448728716075162),(1330,873790146729861258),(1331,4722884457306241327166),(1332,783692863468625966),(1333,2271899778577775247328590166507581),(1334,4612231017211802476632),(1335,950311204327972934),(1336,6715191355265532952630),(1337,4381495706021261461097490666356870),(1338,73148867582310617599099087),(1339,563016480385097753),(1340,4722911471757179879449),(1341,38690238463189494776291388),(1342,1085496718383251629),(1343,4464621025928226742289),(1344,132505110683753),(1345,833236304170303548),(1346,4464621029226963197977),(1347,1058449279075721355),(1348,8929215044004330766538),(1349,8855495625551522644155),(1350,1058452027854921882),(1351,70730278001249820706291850),(1352,833236307928744024),(1353,33249408066022474269712398),(1354,1121502422705299632),(1355,1058448728715903115),(1356,75264524651118265860980930),(1357,38690238350587407719112784),(1358,8929070911221921120426),(1359,8412710709691464351938),(1360,869297544769175725),(1361,4243174525351855054918),(1362,6715051743127529766928),(1363,1067455377946534026),(1364,4722875442960161013777),(1365,1121523865061097589),(1366,6715294967194624663606),(1367,837769594638655542),(1368,4722875425365827223599),(1369,4722929499347882590261),(1370,851283146058317978),(1371,102816485294234),(1372,8892398110452433166478),(1373,1094478076094660755),(1374,6715263414508368551990),(1375,113261912383542),(1376,131953610055734),(1377,1085473624813813926),(1378,4501442453182267760666),(1379,3164372848603151034468179668066333),(1380,1085463728873414798),(1381,1058449279075868826),(1382,8892398111550401233038),(1383,968373985577353270),(1384,120406792102030),(1385,932356186829086859),(1386,819751350858530950),(1387,896312544523829383),(1388,120960977551507),(1389,1085463728604979342),(1390,114363102445743),(1391,1053962173599539338),(1392,70730204160225930346872970),(1393,576514084523597841),(1394,1094478076094881962),(1395,819706265579470877),(1396,842273196279382070),(1397,8670987648019868237962),(1398,797207507151323192),(1399,819708464468508697),(1400,896316391606640786)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577808,get4 s2577808 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577808 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1142579c16d02c1 0xb2a57ac2ed05d6 0x1c9a57bc2cf0126 0x2af257cc65507a2) (w 0x220637b888100c6 0x114255ec37908b5 0xf0257dc297053a 0x13f42734afd87be)) (q (w 0x2bfe0f9853e89cf 0x14fa580c9a50fd1 0x278c3f44b03905e 0x26c605e89b0960b) (w 0xc42583c2730d11 0x8dc17d4b0984e6 0xb42586c1b11617 0x2c460ec8b0f84c6))) (q (q (w 0x2a7a589c08f0265 0x2a7e23584690812 0x2b7c1e24b1586c6 0x2c5e25484cc95bf) (w 0x10642af4b198fca 0x2c6e0c88a168833 0x2c76098812f03b1 0x2c7e196832f1389)) (q (w 0x2b52590c2010249 0x2232591c3c3008a 0x132a592c0c1017a 0x3c44c64b278696) (w 0xb44175822a931b 0x2a9c2794b29859e 0x22dc18a4aa789f6 0xf1c58a83c29657)))) (q (q (q (w 0x2cb61c484fa962b 0x1322597c1e70acd 0xe9c1f44b31899e 0x2cce0a984ca874f) (w 0x1322550c2051541 0x6d428c4b358952 0x3b4048810e966f 0x2fc05d887e9673)) (q (w 0x100420484689677 0x2cfe1c58b3d9496 0x2d06002800d0189 0x10025a1c43d147d) (w 0x54c3ef4b458812 0xd561aa8954968f 0xf7c50083670789 0x2d261ef88f292ab))) (q (q (w 0x2232439c57310e5 0xc4a5a5c0ab0162 0xd9c4794b4d83ca 0x2d46254855c969f) (w 0x13ea26dc4db0a91 0x2bfa5a9c4f50746 0x2bfe28f85ff07a6 0x19725aac351076d)) (q (w 0x238438d4b57879e 0x2d1c39348e19072 0x2d662fe863a968f 0x2d6e40b8a150d69) (w 0x13d25aec2e50d59 0x17c429c4b5f8a1e 0x13d459b82ce8a73 0x17942c14b3796a6))))) (q (q (q (q (w 0x16343a945838bd6 0x2d8e2c8871296c3 0x2d9633681ff0ed5 0x1fe400780090c59) (w 0x7ec0fa800896cf 0x3c004889296d3 0x179422d4b6b8e92 0x15cc4ad4b6d8bd6)) (q (w 0x4c409781d096df 0x2dc60a6800f0012 0x2dce0c8806903a9 0x2dd62f585df0941) (w 0x7540e8803b14c9 0x2dde1f789d694cb 0x160a5bcc01316d5 0x2bdc5324b7b86f2))) (q (q (w 0x2dc60098b7096fb 0x61c5becb7d059d 0x2e061e989a496ff 0x16825c1c25b0595) (w 0x4c3634b858bbe 0x61c0c88009170f 0x177c4d54b898ec6 0x240078b869717)) (q (w 0x7e45324b878ec6 0x2e062ef8b80971b 0x1da25c7c06f0d8d 0x1dac2b98b8b1216) (w 0x1db43b287630b22 0x2e2e5c381b50362 0x2e2a412c47f1049 0x46411e826d0522)))) (q (q (q (w 0x15441d489769717 0x25444a74b918a96 0x253e08c823d1716 0x7424a8c06f1161) (w 0x2e2e0d8895102c2 0xa8c4708b87035a 0x46411e894f052a 0x19645c08768929f)) (q (w 0x76c0fb81f911c6 0x2e1c5c481d103b2 0x1c6c181873911c2 0x13fc26889fa9703) (w 0x2e443b449fb8bd2 0x75c471876113f6 0x5bc0a088e109c2 0x464151876d02e6))) (q (q (w 0x2ac075810e93f7 0x4644fd87649713 0x26f626889bc93f7 0x2a8c4eb89e10ed5) (w 0x1d6c4b4875d0872 0x1d84016834b16f6 0x1d7c35084750196 0x179406880f301ba)) (q (w 0x90427086470bd6 0x8d414d876d0162 0xc0c39c89fb1702 0x4fc16681190e36) (w 0x8d43ac81d90322 0x1ce44a789fb1702 0x464470871b0606 0x1a4037813e8197)))))) (q (q (q (q (q (w 0x2e0447087590196 0xb32065c11913f6 0x2e0411a80cb01d6 0x1c6c181873913f6) (w 0x2092065c94f0232 0x25a6350876105ba 0x1ce42c8876b0222 0xa543b6894f12c2)) (q (w 0x1daa4f0c1190196 0x1a843af859116de 0x3ac06c80ed0e72 0xa543b685df13c2) (w 0x2e3a4f0c1190196 0x1bec49389fb80d2 0x156a5c0c739060a 0x2e04079875f07de))) (q (q (w 0x25a439c4b818bca 0x12a45c082cd0222 0x16443ae876b0ae6 0x4c24b4c4e10b26) (w 0x7440eb818900de 0xf442504b8183f2 0x278412d8968971f 0x1d9406582950eda)) (q (w 0x1d6a065c94f0232 0x1d843af8ae116f6 0x44406880f30d42 0x1bc00284e1021e) (w 0xc0c01587390162 0x464470871b02c2 0x57a4a7c0cb02d2 0x253a4b4c02300ea)))) (q (q (q (w 0x1d72065c0cb04be 0x3bc363494f8872 0x8f44df49e181d6 0x1c6c1538303046a) (w 0x8d412b82a6937f 0x25c2354b9382d2 0x17a41e88a92972b 0x215c39c4b978bd6)) (q (w 0x13d40da82ca90af 0x2e660c7865104b6 0x2e1c06587670ec6 0x1ce44708291050e) (w 0x2e6e08c86fb060a 0x1d845c7847f0ec1 0x17ac2ef81110d42 0x18c32c80750eb6))) (q (q (w 0x1d725cec1191736 0x163c5cfc76506a2 0x22c416787389743 0x1c6c5c383030316) (w 0x46414a829b0546 0x2e765ce810e8547 0x2e1c18182870e35 0x62c0b78ba38e72)) (q (w 0x4640ec81d70326 0x13d426884a6974b 0x2e1c0fc81b30ed2 0x32c3b385e9050e) (w 0x4643b28169029e 0x1ce25d3cb9b038e 0xa9c181823d0596 0x2e6c0e38ba70e36))))) (q (q (q (q (w 0x4645c9876d02d2 0x64c0c58ba2854f 0x28ec3504b938232 0x3cc06e83750ebe) (w 0xc0c0d9873909f2 0xa5414d871b170e 0x3442f585e5054e 0x5a45c981d5173a)) (q (w 0x4640658767174a 0x194457542a79736 0x2e7408482a69477 0x278415189be854f) (w 0xc0c5d2873902d2 0x2ac470871b13f6 0x1d9c15380b30162 0xb2a065c1190196))) (q (q (w 0x5a40e842a3847a 0x32c3b742a782de 0xde41dc40cb8232 0x2e4e2f585e9137f) (w 0x2dda5cdc3d110c9 0xd445c94b9d8bca 0x2e8e20483fe9727 0x11ac1d080750725)) (q (w 0x7640c580fc974b 0xd441e883b6974f 0x1d2c32b87450e7e 0x2ea62f585e90e82) (w 0x2584168818705f5 0x1442c980751752 0x6b41684ba9821e 0x2ea44318a4912c2)))) (q (q (q (w 0x46412d8111022e 0xa1c065830105fa 0x1bc0874ba98522 0x61c45882ce9757) (w 0x21fc5cd8890975b 0x1b4431c80170b26 0x1bc034806312b2 0xc042f585df021e)) (q (w 0x2e6e5d482950196 0x164c2f585df1469 0x2564380870707a2 0x2ea414a81170ca6) (w 0x28d65cd80cb0602 0x2e3a310c5eb0c41 0x28d40874b8f88e6 0x17ac2ef8a58946b))) (q (q (w 0x32c17f83011102 0x1c8c1a8872c9737 0xed41ba846b07f6 0x1442f585e9076e) (w 0x1a744418b9b0e4a 0x44403788e31102 0x20e41808119021e 0x1c9c06582ff146a)) (q (w 0x32406582ff146a 0xa8e11a82a28193 0xa6c25683eb13ad 0x75c0b784510482) (w 0x1c84570802b06ae 0xb1c0c3872f16f6 0x1c7c06885e50326 0x23a4239806f01de))))))) (q (q (q (q (q (q (w 0x1a7408c8ae91072 0x1c64079872501ba 0x32c17f80c905fa 0xbf415187188537) (w 0x28d614d80cb05fe 0x2e6e0b78169039d 0x11445c68aa90e61 0x11cc14d8a351736)) (q (w 0x1a7408b865511d2 0x3ac06e806f0e4a 0x1c6438f8ae901e6 0x4642f585df1072) (w 0x32406582ff05fa 0xf441ed87ac8537 0x11c423986ba9073 0xa6c0ad81d8946b))) (q (q (w 0x1a7c5bd87429553 0x3c45c6c74d0e7e 0x2e325d4c0d101de 0x2e3606880eb01da) (w 0x18dc4498b7b11b1 0x2ea45c686430da2 0x3ac4484b8d81a2 0x195a5d4c74501de)) (q (w 0x1d4c3a7874b0bba 0x177617e85e90bbe 0x7dc12b8ba90596 0x76445881db03f2) (w 0x32c17e8aa903aa 0x42414d82950192 0x164c5234aa98192 0x11cc14a85eb0bbe)))) (q (q (q (w 0xa6c3838a550e0a 0x32443180dd0d36 0x2aa452ac0cb0602 0x3ac3a480129553) (w 0x2ec62398b9c975f 0x1abc3ee87cd0ff2 0x2bb25d9c0090b22 0x4cc1658b7105a6)) (q (w 0x164c4618bb30966 0x2dac07780f301ba 0x2aa40a68a49175e 0xc0417e826d0bbe) (w 0xa1c06480d10196 0x2eca259c29b0522 0x4c45b580f301ba 0xbf40a68baf1186))) (q (q (w 0x2952554c04101a2 0xa442598aa9030e 0x32c064829b050e 0x56c03781d694ab) (w 0x2aa40d58a5510c6 0x32414d82870522 0x280a0d5c4b30196 0x17ac2ef8ba90872)) (q (w 0xa6c14a87410ea6 0x3b43a180d90d3e 0x12cc02081ab1126 0xa5606582fd0192) (w 0xa5407581871205 0x32c1808aa90356 0x10414d8291050e 0xa6c2c980c90966))))) (q (q (q (q (w 0x263c5ab84a28193 0x2b12065c5eb0bbe 0x110c33941ab8bca 0x110c34342878d72) (w 0x218c42b42918fae 0xa6e2218a02852b 0x27aa259c3d3076d 0x110c42bc5eb0bbe)) (q (w 0x1c1c4f7871093d7 0x295638a86770e1a 0x1c6a554c9ef0e9d 0x2b1642d87390606) (w 0x2d5e3a284730d3d 0x231a5b5c4730d39 0x192456e4baf88fe 0xf442a881d70e42))) (q (q (w 0x128c37b83c91102 0x110c39689ef0e62 0xc7c08d86550e4e 0xc0c18286790e6a) (w 0x32413685eb0bbe 0x2ece2c58593158a 0x744037816902c1 0x24943aa4bb583aa)) (q (w 0x9b42ef858f0ea2 0x19ec2c587530886 0x2ecc3a280c91766 0x18c03480169767) (w 0x46c3634bb780de 0x2ee645a801705fe 0xa9411a823d0591 0x6445cd81d5063e)))) (q (q (q (w 0x30406181071772 0xa965db8bb30192 0x324154c58b0551 0x162c504866e9737) (w 0x193c23985eb0bbe 0x198c079866101ba 0x3245cd811b0c9a 0x2ecc5db82a5021e)) (q (w 0x73416842a58b26 0x17ac2ef8a02976f 0x11ac1d083929773 0x110c5dc86611777) (w 0x162c166866f012e 0x193c33182cf0326 0xbfc32c81150636 0x18c32685930caa))) (q (q (w 0x3ac05e810f00ea 0x2ecc06482a5001a 0x2ef60608baa854b 0x4c41fd8ba51361) (w 0x644079896d177a 0x164c15449b18326 0x2e96166831b0553 0x1f543f28b970f5d)) (q (w 0x1a1c4f587d6977f 0x17a42f289e70b16 0xa6c35349eb8192 0x2534341841b1783) (w 0x3242f585df13d6 0x279c3e4441b882e 0x1794254841b0f46 0x106e0288bbf0bd2)))))) (q (q (q (q (q (w 0x1f3c3d48b970fbd 0x29e220dc0510836 0x1a3c3f089eb87a2 0x162c20d87ab101e) (w 0x6ec06485eb0bbe 0x26c40c98177054a 0x2e9443480751766 0x4c405e810f0192)) (q (w 0x106e5d98191177a 0x17ac2ef8b8f0efd 0x1dec58f87730d4a 0x26c4152841b0d4b) (w 0xbfc574441b9766 0x29e607585930d8e 0x225cdc5931735 0x1f5a5d2c299053e))) (q (q (w 0x1f3c3e98ba513de 0x9b43e686870f92 0x1f445c787e0977f 0x17ac2ef87ab0d66) (w 0x2dec14389cc971f 0x1f7a5e1c5df07a2 0x2c662f48bc31632 0x1f5448584a909cd)) (q (w 0x17a42f287cf177e 0x2f043d144e78192 0x139c58c894d0d06 0x3242f585df171e) (w 0x1e8c5e087a089cf 0x17ac2ef894d0d06 0x27b4349494d8192 0x177c25484c30fca)))) (q (q (q (w 0x1f7a261c0c904da 0x257c26186b116f6 0x17a42f2837909d6 0x1f5a261c58f082e) (w 0x130c34387c913d6 0x3242f585df129a 0x275a261c58b082e 0x11cc1a7858306ee)) (q (w 0x1f443f08801101a 0x1b943f787ab0d66 0x163c00c85e50986 0xaac570814b09ce) (w 0x75c0a781690056 0x3242c9858f0b16 0x6440bb82a5082e 0x2ecc4d88193030e))) (q (q (w 0xd3c3528130869f 0x4240758b9b063e 0x644152841b01a2 0xaa2152cbb31362) (w 0xa9606482a5022a 0x1bc4fd82ff1105 0x11c44eb42a98376 0x75408482ce869f)) (q (w 0xa945cd831f0636 0xc0452442a59766 0x280c3504377970e 0x130e07982ce8837) (w 0x43a273c22b0599 0x1b9658986a580ee 0x1f843d189bf0f91 0x139a3f7c5eb0bd2))))) (q (q (q (q (w 0xc1c39244e792e2 0x21cc38948838e0a 0x177c33b87170e2a 0x22d2439c0c904da) (w 0x1c9a4a6c903060e 0x139a4dfc707060e 0x253407789eb8b1e 0xc6c1528bb30b26)) (q (w 0x11fc504494d9736 0x1a7439a87371493 0x17ac2ef83070cf2 0x3ac4b04b198192) (w 0x26fc58c887296f7 0x25340758abb16f6 0x4542c582a51766 0x1f62439cb9b0636))) (q (q (w 0x253651a86ab08fe 0x127a4c4c9890f5d 0x15cc3364a35929a 0x177c2d14abb8ce2) (w 0x1b9e22186e69633 0x19dc34d829b0e29 0xa6e06485eb0bbe 0x19e434e8aef1405)) (q (w 0x26fc441829b060e 0x3242f585df0b26 0x2e6c08a858b054a 0x3cc2c989ea8537) (w 0xc6c43980070536 0x1c4214dcb9b1766 0x1c0a152c731060e 0xeda439c723060e)))) (q (q (q (w 0x1624115488380ae 0x194c183865493d7 0x2bae0c98aea9407 0x2dee5c382ff08a1) (w 0x2db61bc80d116d9 0x2db65b684750edd 0x211a5c7c19309f5 0x29c47b4b9b804e)) (q (w 0x195417f86589767 0x2f0621d88f6977f 0x282248ec94d1239 0x29225e1c5eb0bbe) (w 0x2e42524c5eb0bbe 0x75a5e2c1d10326 0x2d7a5e3c021004e 0x148429f4bc98316))) (q (q (w 0x2f2e1a183e68a7f 0xc4252bc5c314ad 0xfbc52b4bcd8c02 0x2f463008566979f) (w 0x119a1f2c3e50691 0x26c50e4bd381d2 0x2f5629085ec943b 0x20725ebc3890785)) (q (w 0x2f6647887e90bf2 0x222e4e7888b0ec1 0x164c38a843d0e05 0x273e37b86770b1a) (w 0x2f6e33c85930d09 0x164c3e284430f6d 0x2f7e577872697bb 0x19e25edcbdb17ba)))))))) (q (q (q (q (q (q (q (w 0x1f9a5eec735087a 0xc0c5ed843b087a 0x1a5421c868897c3 0x2f6e1818bdb17c2) (w 0x2f6c2c68bdf0cf1 0x10f431c4bdb8606 0x56c0164bdf8cea 0x1a22016c06f017e)) (q (w 0x1f9a5f0c439087a 0x2f8e5f086950876 0x2f963db84430d09 0x132a5f3cb550eb5) (w 0x256c3af4be986a2 0x2fae4e2875a92b7 0x2fb607680f1025d 0x2fbe5f18be50f89))) (q (q (w 0x1e7a52bc47314ad 0x21fa5f8c6830876 0x10ec3474bf38b26 0x10ec3f24bf58fc2) (w 0xf40e84bf78d26 0x164c4a7876c97f3 0x2b143b0894f8b1a 0x2f6c17e82b10232)) (q (w 0x2c8e0368b2297b7 0x75a5fccbf903ad 0x2c725fdc17102da 0xcf44aa4bfd817a) (w 0xcf41ca882692ab 0x300626e8b9097ff 0x2ec1128bb7021d 0x3cc5758b8c976f)))) (q (q (q (w 0xd4447b4b8d8562 0x3016077810e9807 0x4bc09a8b1f1719 0x45408780eb1752) (w 0x21825c6cc050562 0x1e32602c5eb0bca 0x1e541f78c0515d6 0x2c7c3b98ae90b22)) (q (w 0x4bc09a887f05fe 0x236407589e114f2 0x43c06880f301de 0x2c7c3684a79971a) (w 0x6445894b8d825e 0x1d72603c2cd059e 0x702604c72305fe 0x11c43198381006e))) (q (q (w 0xc9c54d849d1192 0xe0630e8634806f 0x14f425a8505006d 0xedc1a685fd0a7e) (w 0xde1e78491076a 0x14fa1a6c039009d 0xb6418945058bfa 0x12c619984b08c3b)) (q (w 0x1942319c4bb0c95 0x12ec25746358976 0x192e1988918895f 0x132209c4130c25) (w 0x30c59d40398072 0x184e1468afa809b 0x2f92328c02b02c1 0x17d442f491997c2))))) (q (q (q (q (w 0x26962f889a49537 0x1b8a556c0bb1559 0xf7c26d46e38026 0x231e2f788c689b7) (w 0x144257dc5f112dd 0xaa44704b3b8926 0x1b2e24a86ca8553 0x28c2519c5b51465)) (q (w 0x26c44a4a31892a 0x2ace2f78ab2912b 0x297a5ccc1491731 0x5428b4a5f8bfa) (w 0x27c624789f08a2f 0xd4a5f2c5ef1249 0x1459143538972 0x2a7e4b68a9e8973))) (q (q (w 0x3002591c2ff165d 0x17bc2f64b2f8282 0x21b619e886c9803 0x174a52dc5ef14b5) (w 0x12dc2834c0b8bea 0x28e62fc8a388a0f 0x1282606c49308b9 0x16fc2754c0f891a)) (q (w 0x304e2f986cc9823 0x159a60ac3010381 0xbf450d4c1785fe 0x25be2fe896e9833) (w 0x2c5a25ac4b50de1 0x125c20f46f18a46 0x306e2fc84a2962f 0x21325e8c2ff17a1)))) (q (q (q (w 0x179c1094c1d8602 0x179e2f786e08427 0x2d62370c5fb13c9 0x148401b49e58922) (w 0x2d66246849e806f 0x13cc27a80450721 0x1b8e0a686e2983f 0x2a8a433c48f10cd)) (q (w 0x124452f4aa38926 0x2c6e0068b1a94bf 0x3002591c5ff1645 0x14944f34c018b62) (w 0x1bae24a86ea93cf 0x217a520c5f31481 0x1d4570485f8c02 0x30662fa8c1895c3))) (q (q (w 0x3072249c4930af5 0x176c109457b8bfe 0xd441e888828427 0x15a42bf4883891e) (w 0x2de63a48b78983b 0x287a605c2e51815 0x177c5384a1f8a3a 0x29c61818bdb0bd6)) (q (w 0x119a610c475118d 0x35c5bb4c2388da 0x145274b778bca 0x30961c48b14949f) (w 0x1c9a613c2ad0641 0x19543988c2987b6 0x75c615c1ff0402 0xac418286f7158a)))))) (q (q (q (q (q (w 0x2be2616ca710606 0xc0c1588ac50236 0xac5794af994e2 0x46c6148654985f) (w 0x30bc56285510e62 0x1c8453883c9078a 0x30b4158830315f2 0x1bdc1588ac51856)) (q (w 0x2be65388303060a 0x29c457c88810e4d 0x2852538c303060a 0x1c5c57cc5eb0bbe) (w 0x4545ed87070d36 0x19c2615c3051853 0x1a9a616c7b307a2 0x2be4618c64f07a2))) (q (q (w 0x67a619cbdb185a 0x7542778045035e 0x137a61ac075135e 0x158436a4c378b1a) (w 0x2f6c2ef85910fca 0x1fa42678a710606 0x153c6158c351866 0xac408d81150aa2)) (q (w 0x2f6c57c43038792 0x30ce14283209857 0x30d6145828516e1 0x6d461cc33d12ed) (w 0x97c2c6832109be 0x4400a86c684bf 0x1dac518875c9877 0x30f65ed85910b26)))) (q (q (q (w 0x1daa61fc2dd118d 0x2f6c2ef85910ac2 0xc0c17e876f14e2 0xbf4181876d099e) (w 0xc0e53883ed0b1a 0xfb6028814f03ad 0x12762f585df0939 0x49204fc09f06f9)) (q (w 0x43c04e837d80c6 0x158605d809f0132 0x1a842b080ed12b5 0x2e1c3b78573013e) (w 0x2ec2ef815504ca 0xac414a86351792 0x16343b685910ed6 0x2f9a04fc2fd14e2))) (q (q (w 0x75c132c05100ea 0xc0c2f585e9013e 0x1d743b282b1052a 0x27e17e8a710b26) (w 0x99604a8265021d 0x164c3b2875d013e 0xc0c17e85eb0bd2 0x29c405d82b1052a)) (q (w 0x17ac2f48264813f 0x1d9405d82b1052a 0xbf453885930eba 0x2eec518875e84cb) (w 0x158608780750eb6 0x256e03a8a310eb5 0x5540cf81af1215 0x1d7c4ad81d703aa))))) (q (q (q (q (w 0x1d74132856101da 0x16342c987650ed6 0x1d8c1818bdb0b22 0x2ec00682b1052a) (w 0x27e17e809f14e2 0x43a132c4711739 0x2f6c2f5835113fe 0x104435875d0eca)) (q (w 0x7540eb815b0d8e 0xa5404f89fb14e2 0x27122b0c2fd0562 0x1d6a4adc9af1692) (w 0x114435895b0ac2 0x7540ad86c70082 0xa5404f89fb03ae 0x27e53882fd0562))) (q (q (w 0x75a2b0c5eb0849 0x27fe0878a7104d2 0x12ec1a284bf183d 0x22c454a890a9693) (w 0x243c0ea8149035e 0x194c42b8706952b 0x2f6c18289ff0236 0x30ac35349ff813e)) (q (w 0x27fc08a87b30f46 0x12743f249ff813e 0x29043e3449d87de 0x11625f3c6a90f6e) (w 0x11662f585e5093a 0x1aac3e48a410fb1 0x2f6c2f5891d08b2 0xcec5f6445981a2)))) (q (q (q (w 0xc0c2f58be708b2 0x164c538859102b6 0x27c53881d7022a 0x2f6c310445993fe) (w 0xc143838303093b 0x2b7222cc45913ff 0x2e422a0c6490a82 0x242c4ad854109de)) (q (w 0xbe40a5858d0b26 0x56c54a890f03aa 0x152a2a0c1d7022a 0xc82615c4bd097e) (w 0x2a546158c350a82 0x29c4158845913fe 0xd4458b4459813e 0xfac24e88a30fbe))) (q (q (w 0x28ec19d813f0132 0x1bc03a8bdb060a 0x2e422a0ca7100d2 0x242c5f3854104be) (w 0x164c135858d039a 0x42408582370486 0x51c1428321022a 0x11641818a710bd6)) (q (w 0x30da121c09f1856 0x29c40da854b06da 0x90e615824316e2 0x97e3d983511011) (w 0x12744518b550fbd 0xc8408a829b17ce 0xc142f585e90486 0x116404f80510606))))))) (q (q (q (q (q (q (w 0xc0e08a82f88487 0x50c0a0828b0642 0x27c53882b10486 0x90e0a1815e813f) (w 0x137a04fc09f13fd 0x177c36644599872 0x2d543ae449d8bca 0x27fe42b86588a83)) (q (w 0x23ca259c3510965 0x2a565708a3b97fe 0x29c25aac0450631 0x11cc5bb4be78b1a) (w 0x32c41c866a96ef 0x2ffe2f585df0946 0x273215ec5e50579 0x30ec0994c35879e))) (q (q (w 0x75c0ea815b0082 0x3032049c09313f6 0x1d8261bc3c306ea 0x16443b583ef0356) (w 0x30e63ae82fd14e2 0x36435082fd0ebe 0x1d40ea80410d8e 0x2fb43af8a310eb6)) (q (w 0x3445ed815b1876 0xac414a85930eba 0x29c43b285910ed6 0x2a441354c4185fa) (w 0x177c3b284d11882 0x1da4049876d17b6 0xac414a8be7013e 0x2992049c2fd14e2)))) (q (q (q (w 0x30ec3638a918082 0x29c404980bf0176 0x24e17e82b1052a 0x15841a5835117d5) (w 0x1b1c0ea80450eca 0x30c05d875d13f6 0x29c45ed80a5017e 0x2fae17e82b1052a)) (q (w 0x1502620c093021e 0x17ac2f487650b26 0x22f43ad83d314e2 0x196417e82b1052a) (w 0x2fac620805100c6 0xac43b482950126 0x1eda049c09f05fa 0x17a433188a30966))) (q (q (w 0x12ce02883050bd6 0x150604f8bdb17fe 0x15043d489e50fbd 0x215c3f1454197b6) (w 0x1d42a0866b0f5a 0x75c04f8bdb00c6 0x19ba2a0ca710b26 0x2f6c42b4beb90ae)) (q (w 0x284e2f58a1297ff 0x310640484d11039 0x1e8c593cb2715b9 0x20bc3ef866307a6) (w 0x15040a78be70bd2 0x310e1e480930236 0x19bc32e84d1164d 0x310c41e83cf07b6))))) (q (q (q (q (w 0x53c5f3809f0bd2 0xf24049811b0a82 0x2ddc2c88812964f 0x164c07687c10fa6) (w 0x11431880bb117a 0x20e403a89af03aa 0x2c9c35a87e30cd6 0x15040ad809f0792)) (q (w 0x24c08d811514e2 0x27c25187e2964f 0x2c9c2f585df17b6 0x209c43588f29887) (w 0x31160228041078e 0x2474310845b0f91 0x164c076831906ea 0x4bc05d810f01a2))) (q (q (w 0x1d458f81d5188a 0x56c5ed85eb0bca 0x24c08a8a710a82 0x2fa43db4621964e) (w 0x17a441787df0f46 0x17ac2ef85930946 0x15040a78be717b6 0x18846218b2714e2)) (q (w 0x27c44a80928a83 0x662049c541060a 0x27e27a84f3008a 0xd520ccc1db1349) (w 0x30a437d454180e2 0x2c72182c30505fa 0xe2430a892702b6 0x2ddc3af846188c2)))) (q (q (q (w 0xac445e81130d42 0x1dac1828b1f00c6 0x29c42c9875d0b22 0x2fc58e461585fa) (w 0x29c430a86218176 0x18561828b1f00c6 0x27cc02288cd1179 0x18c4d78615164f)) (q (w 0x29c417e86590eb6 0x1d45934615860a 0x11843304b27935e 0x22f408a864f16ee) (w 0x19b432f8b270c42 0x29c415885910b26 0x7fc4d78b1f00ea 0x7fc32e83050126))) (q (q (w 0x24c1ed83cf0c2a 0x3f2230c3c9060a 0x16343b646158712 0x118417e876096ef) (w 0x198c1e987a297cf 0x2c9c5f381ff17d3 0xf24182809314e2 0xfbc6064b2788c2)) (q (w 0x249a606c5e517cf 0x1f241c4898d02b6 0xdd445e80d1181a 0x2fa458f89af0c42) (w 0x1f7c3f284b30f6e 0xc1404982b103fe 0x164c2c884610792 0xbf43b08b2714e2)))))) (q (q (q (q (q (w 0x1cc4c5446188c2 0xfa41c488268967 0x17a42ef8b02924f 0x1634230809303b6) (w 0x29d43eb4b0394e2 0x177c2518b02964f 0x11862308bdb0bd6 0x2c0e27a8b530a31)) (q (w 0x30a640284d11031 0x3c621c0131639 0x7d40fd814d16d2 0x56c05f826a988b) (w 0x3c0098638988f 0xc62624c7fb0012 0x2c52625c005071a 0x2cec3db4c4d8716))) (q (q (w 0x23da627c7e50f92 0x15cc3e348f78696 0x2f6c2b04c518f86 0x29c4435875d06a2) (w 0x43a2b0c2fd0eca 0x256c3ad8561014a 0x21ac2308769060a 0x23322b0c2fd14e2)) (q (w 0x43c466c621008a 0x30ec1828a710ac2 0x160c350456185fa 0x1d8407680d90ebe) (w 0x27141ba8043163a 0x34417e8c3b060a 0x164c4ad4c538ac2 0x11843b48a710776)))) (q (q (q (w 0x314e62982fd060a 0x1d7c35085931871 0x27cc58e80ed01b2 0xc14538875b18a6) (w 0x158406882fd1876 0x314e5ed8aa29873 0x314c62ac5910ed5 0x3b43ae875f06a2)) (q (w 0x1d945388b1d0b26 0x158417e8c3b060a 0xd446294c3b9872 0x315e2c9875c98a7) (w 0x30ec0788c3d0ebd 0x158417e876514e2 0x314c3af45619872 0x26261cc2fd01da))) (q (q (w 0xd443b58c3914de 0x9ac3ae823f0b22 0x2ec10f85930eb6 0x15844fd80750396) (w 0x1d945388bdb0bd6 0x1da40fe81f9170e 0xbf4049830508c2 0x9ac10882bc843f)) (q (w 0xb742b98b1904da 0x1dac0ec817717b6 0x16343b686a101a2 0x164405f810f05fa) (w 0xc140378a7102b6 0x8fe17e876f043e 0x1d845ce84710edd 0xaf606880df0ebe))))) (q (q (q (q (w 0x8fa2b0c54509e5 0x43c3b5875d057a 0x1bc05f85910b26 0xc1453882fd043e) (w 0x56c53a80fc843f 0x18c431a85910b26 0x80403a80f101da 0x204c5ce87c0847f)) (q (w 0x1f8c2c8859308e6 0x24c18284610402 0x8fc3e9821f14e2 0x118410082b10d6a) (w 0x87c5388093060a 0x8fe10f811501a2 0x1ad41c58bb90fa5 0x188408a83190fc6))) (q (q (w 0x8fc435810f017e 0x29c45ed8075163e 0xc1410f820108c2 0x2ffc3f1423f8126) (w 0x8fc3d681ff0cd6 0x24c182821f0402 0x110c58c409388c2 0x8fe615890a843f)) (q (w 0x2be215ec37909d1 0xe7c32242fd8872 0x11862ef89ec860b 0x223a1d7c3af009d) (w 0xb2a132c62d04ca 0xbac5b849ed84ae 0x23416649fb85da 0x2526104894894e3)))) (q (q (q (w 0x1a6c38388250e2d 0x264e4c98550973b 0x284a5edc5930e05 0xf4c4d24a13887a) (w 0x30e62c6871497ff 0x1fec3fc85730ffd 0x223c2b98b669877 0x2400780130c72)) (q (w 0x12c0dc4c3d9876 0x2bdc31c404b8a2a 0x14564f681ce8373 0x1b8a4f6c4d11669) (w 0x102c2c24b35843a 0x19b41e987ae98a7 0x316e254855e98b3 0x317640b85731025))) (q (q (w 0x1f5a57dcafb1019 0xc8262fc6b908ea 0x31861758911038e 0x2dd2631c5e516a1) (w 0x5741e34b7587b6 0x15cc39a415d80e6 0x7ec1904c658e66 0x2f743914c67853e)) (q (w 0x17ae2f5842697bb 0x27ae1658af713d5 0x2e5607a8b950599 0x2a2a634c19316f9) (w 0x2a2e199832f0672 0x11a2635c47f14bd 0xe3c5254c6d81d2 0x2cd417982ce9497))))))))) (q (q (q (q (q (q (q (q (w 0x8741644c6f85a2 0x10ec57c4c7185e2 0x31d65f7849e98e7 0x13d2638c0e518e1) (w 0x2e4263bcb030366 0x10f45f2445988b2 0x31ee1f58c2298f3 0xd6a63ec0f514c9)) (q (w 0x31fe1c489d3065a 0x1742640c5b50ba5 0x9ec4944c838ae6 0x10402289a29253) (w 0x302e2b98c0a9347 0x321605d80bf0ce9 0x1a2c00780130ce9 0x190a643c68b0012))) (q (q (w 0x1fc4009800f0012 0x322e0c38af69913 0x323600980090261 0x200215dc0930575) (w 0x1be2647c52b0a4e 0x1d2a648c1a90126 0xde43e44c939462 0x16f449e4c958f46)) (q (w 0x325e51887c8927b 0x10a264cca310e7d 0x2cea64dc30702a6 0x1eba64ec0a70876) (w 0x16e43a64c9f80ae 0x17e42f64ca18b7a 0x28262fc8a089947 0x329604d87450cf6)))) (q (q (q (w 0x26c3f28a090d25 0x4c00488909413 0x24c2144ca7801e 0x8c0cf81d48853) (w 0x1f746534ca9800a 0x32ae02b83b4994f 0x3c00980090c55 0x4c5b34cad8fda)) (q (w 0x32be04d85ec96cf 0x1b562f785f30da9 0x6fa658c0930571 0x54c4944cb382ee) (w 0xae401a8184996b 0x4c265bc093056e 0x17b2057c0af0172 0x207c3b440b98a56))) (q (q (w 0x18c564481f9332 0xd4429483b69333 0x26e60a389b89973 0x75a65dc5c308b5) (w 0x11dc3144cbd82ae 0x32fe0da8b7c8c53 0x330623d84770c5d 0x281a661c38f09f5)) (q (w 0x11ec3144a078882 0x5e60bc81be88f7 0x167a0dfc8b70621 0x18a622084a306c2) (w 0x141a662c0e110fd 0x6540ea4cc784fe 0x332e03681d49993 0x3f2666c38915b1))))) (q (q (q (q (w 0x56c0eb4ccf80e6 0xe240124cd180e6 0x33561c583c299a7 0x21bc5e9405d80ba) (w 0x335e0e68a7890df 0x189a66cc589037d 0x24c66dc7c5116e 0xc4266ec75d05b6)) (q (w 0xb6c2fa8cdf8126 0x142630685088beb 0x230a306c58919b9 0x17b266ec1fd03f2) (w 0xd9c4e94ce18126 0x33962c488b699c7 0xae615c81111391 0x256c279854502b9))) (q (q (w 0xae403a838917ae 0x1f042fa82730d0a 0x1ef42bf89050a3a 0x85416d85b70126) (w 0x1efc30687230f86 0x148c3de42b98eba 0x2f1a15cc2b90c1b 0x26c60c49c983b6)) (q (w 0x58260cc75d0e82 0x9d42fa4ce782ce 0x1d0415c8c1899d3 0x306628e87bc8573) (w 0x33b61008ceb8f82 0x33be04d89d50f6d 0x294e0498a5303a9 0xae2678c5f1195d)))) (q (q (q (w 0x24c6784ced99da 0xae410087c10b6e 0x2412676cced0e82 0x13bc6544cf380ea) (w 0x19440b0890b138a 0x7540eb89050b12 0x1eec0a1814719e6 0x1efa485cc190f82)) (q (w 0x230c0c5860d8c1a 0x5a417c88ea9953 0x7540eb8ca90282 0x30643e0811519e6) (w 0x294a485c2b91216 0x45435482dd19e6 0x242c3e182150b6e 0x33b415c87230e82))) (q (q (w 0x16dc0498cee8573 0x154215cc2b90e82 0x8d4475490b86c6 0xdbc2a84235846e) (w 0x15544bd436f86e6 0x744011816094a7 0x18041894c1983aa 0x33b60118af29953)) (q (w 0x1872677c5c319c1 0x24c49e461d8c02 0x209c1d383c2927b 0x26ae2fb89aa874f) (w 0x1f1a679c5bd0f85 0x336c3ae42b98572 0x244c1d5834899b7 0x14ac3de43ab8a9e)))))) (q (q (q (q (q (w 0xae615c870319eb 0x85415bc093056d 0x1edc2f98a1a99ef 0x1d04049809b0f8e) (w 0x33d42f642b98572 0xeae20783aa9437 0xae215ac2b51081 0x189c3e2440f8b22)) (q (w 0x33e623888c699eb 0x1f1c16d809319e9 0x10458a4cf58e82 0x33e267dc4fb07e6) (w 0x18a46604cf985b6 0x2a6c2e881a70c16 0xb6c2db8601118e 0x26c36987b90eea))) (q (q (w 0x1f0c3e287410f6e 0x9fc13e840f18a2 0x103e3e387c519ea 0x153c2a885131531) (w 0xf8e1f183e48a27 0x1d7415c858d081d 0x103e26c850a87cb 0x152a26cc093107d)) (q (w 0x296c354450b82e6 0x2a662918ce08c53 0x33d635b85730d75 0x243642e890d1001) (w 0x33f640685250f5d 0x33fe2d985b50fa1 0x23b2680cb0d059d 0x127c21c87b107a2)))) (q (q (q (w 0x34162d887d49a07 0x341e40e84710fad 0x1142420c2111081 0x2e42228c2f105e6) (w 0x7940ac4d09830e 0x34360528b3a9a17 0xb3416881ad05f5 0xd44378880e9a1f)) (q (w 0x344e03981d69a23 0x34561928329084d 0x18ba68bc193165d 0x10d621b843507aa) (w 0x10de13881ef0629 0x320268cc06d1181 0x2e44044c8188e2 0x34162da8d049a37))) (q (q (w 0x34762d985b11019 0xb4268fc3511059 0x34860c982cf1616 0x19aa691c07303b1) (w 0x10e43374d2594be 0x1eb2681cd03093e 0x2192693c5250a36 0x2192694c6b91862)) (q (w 0x34a423f881d185a 0xf3c33548659a06 0x206a41cc8390cba 0x340e68287d90b76) (w 0x1ea2682c5b10c59 0x34ae2968d298a56 0x127c1ed84391029 0x11fc5ba4d2d8942))))) (q (q (q (q (w 0x34c62d987e09a5f 0x1f8a699c5b30e6d 0x27d46944d358be2 0xf443d049f58bda) (w 0x34a624f84a308e2 0x34de0c381f703a9 0x29160f18a450cf1 0x26760f1899d0cf9)) (q (w 0x1a1a69cc18f16bd 0x19da69dc6970d92 0x323269ec67d0602 0x17b2646c14d001e) (w 0x14ac44f4d3f991e 0x81c10586e2913f 0x82e2398b58840f 0x299c40c4d418d66))) (q (q (w 0x351613a884c9a87 0x2d9a0e2c0510389 0x14843d64b678ff2 0x9d432a4d478a5a) (w 0xc440f28d498cde 0x13bc31e4d4b8626 0x15c32c463d808a 0x34444034d4d8eb6)) (q (w 0xc043834d119032 0xc043634d4f8ec2 0x28c438649039206 0x354638287010e26) (w 0x1f4a6a9c471181d 0x19826aac81708e2 0x1f0a6abc67108e2 0x11e43174d598b62)))) (q (q (q (w 0xb4c541447988fa 0x18be17288c688fb 0x1a7a541c5b70fb1 0x182c21a4d5b942a) (w 0x174c1cd8a6a886b 0x171c313439b8b9e 0x3960728cc494d7 0x203c3e884391a81)) (q (w 0x30560bb8c14998b 0x1d3a11dc23b0dc5 0x2a0a6a0c8170b6e 0x17ec6a24a838b86) (w 0x357618085ec9a8b 0x202a6afc883100d 0x20426b0c8170b66 0x33fe67f87d90b7e))) (q (q (w 0x1f4a6b1c2230599 0x230a6b2c8170b6a 0x4c31b4d6785e2 0xc4a6b4c00f0012) (w 0x4c3184d6b8602 0x2e426b6c00f0012 0x1d7a6b7c54b036a 0xa542f64d719676)) (q (w 0x35d62de87389ae7 0x2032688cd110f61 0x35de65087510b82 0x35e63e185b90f7d) (w 0x203a6bdc5b91021 0x1f5a6bec7530b82 0x1d326bfc80f0b7e 0x28546184d818b6e))))))) (q (q (q (q (q (q (w 0x1d526c1c4a3185a 0x205a6c2c5c10b66 0x1cba6c3c5fd0be6 0x26926c4c7190b82) (w 0x2a0c4444d8b879e 0x16f42db881a9113 0x1d542d887509507 0x16d43e74a839506)) (q (w 0x331666287be9b1b 0x363e39285c30e31 0x4c00780091119 0x35b63fa8d6c9b23) (w 0x364e34184430f61 0x364255ec5bf1579 0x110c3a94d918f9a 0x19bc221864c9b2b))) (q (q (w 0x127c2508d9307a2 0x1a5c221881c9b2f 0x36566ca867a9b33 0x1eca6cdc47f0d71) (w 0x30b26cec6a708fe 0x367e251849f08e2 0x368640b847f0d69 0x368e24f8d9d0c76)) (q (w 0x35566ab898f1aa9 0x36966cb84711b31 0x369e34b843b0f8d 0x367a6cdcd9b1039) (w 0x149c6624da59b4a 0x364c1e78834998b 0x31d26d4c49f0942 0x10ec3464dab923a)))) (q (q (q (w 0x1e8402b86609b5b 0x36c66008b669b5f 0x357e3378d5f0f89 0x2a9a6c0cd851b01) (w 0x14dc2cf4db38712 0x17043a745378b9e 0xfcc6254db59016 0x36e61c48aa71b6f)) (q (w 0x347668e8d7b1035 0x27444044d7b8bda 0x20426dec7cf1b77 0x34a26c0cd851b02) (w 0x36946ab87d90522 0x82459742919b2e 0x232c6d88c489a53 0x1ebc1e8866c9b0b))) (q (q (w 0x205c60088129b63 0x1d540bf88109b7f 0x164c2c687c49b83 0x366c090866e9b87) (w 0x1ec4251849f07a2 0x371e6df88149b8b 0x20f43358abb147d 0x65c27d4dc98cde)) (q (w 0x1d4c554874a9b97 0x2d5e5ab87429553 0x17b26e6cd9b093d 0x2f5440a4dcf9506) (w 0xf6c0f4853e97ab 0x31745a841e989a2 0x29ea29fc8131016 0x202440288010ae6))))) (q (q (q (q (w 0x2d145254a7b9006 0x2d466818d1d073a 0x232a6e8c13109f5 0x37565b38dd38b62) (w 0x3682357c6af1ad1 0x127c2518dc907b6 0x1f0467887c69ad3 0x36862cb8d690872)) (q (w 0x11aa6ebc2eb0641 0xb14499c4691266 0x2a226ecc38909f6 0xe1e1a18387090a) (w 0x1d5434f8a490ea5 0x27d2524c0930cf6 0x6ec6d58db99b72 0x29246edc57f1506))) (q (q (w 0x16442c9858d022a 0x30b423f8c309493 0xa1a6eec4a31863 0x360c6cb8d9908fe) (w 0x2de66708b789bbf 0x11fc1ba8dc112b9 0x167c19f8cf51512 0x21b450084cf09be)) (q (w 0xcec2368d9b0792 0x377c6d5849f0946 0xcee5f78c8f1506 0x164c2c681150d8a) (w 0x1f02436c5911492 0x1ad24aec6910876 0x20e2524c64f07b6 0x1efa544c3c9078a)))) (q (q (q (w 0x10ec3a04bf597ea 0x28545244ddf8cf6 0x215440b4a498946 0x263c3a748558ce2) (w 0x292442a4de18cae 0x19cc21d86a89493 0x110c0f4864c9bc7 0x7a65ea8831106a)) (q (w 0x2a0c436858d1ad2 0x1d3a5eac1150b22 0x1d5432b869f1a5e 0x263c40b4de58126) (w 0x37945ea4de78ce2 0x231a436c86d022a 0x18dc31c8bd588fe 0x21b26f2c62d111e))) (q (q (w 0x19ea436c1190236 0x32943a94aa99552 0x37a60498c00994b 0x128c6cd83c91325) (w 0x1b9c3a94993893e 0x24c33d87550ea2 0xa2c6ed833a9bd7 0xa3c2c881151bd6)) (q (w 0x164c436826d051a 0xcec0f48a488677 0xa3413681151bd6 0x1644541886d051e) (w 0x144444641e98236 0x2ec052862d009a 0x19bc02b87b0851f 0x21b664f866c8677)))))) (q (q (q (q (q (w 0x321c6248c3d043d 0x18e4373888e993f 0xeba373c62d0cea 0x6ec40f41b7836e) (w 0x207e0598c84875f 0xafa642c11911c1 0x24c18442bf8126 0x28ce0498a328613)) (q (w 0x295a24bc4971971 0x16fc4f34a57891a 0x14c619c853093cf 0x220a538c08f14e1) (w 0xbfc58448838a5a 0x21362ff884c9973 0x2702248c491140d 0xc0441549c18bee))) (q (q (w 0x10de17f84369057 0x2d42503c5291a3d 0x4a40c14b51801a 0x2ede0758bb68307) (w 0x142231fc4b70c7d 0xc046854509896e 0x227e183889e9a17 0x103a68fc3071a89)) (q (w 0x25b443c440f896e 0x21e62fc85a2896f 0x144a0acc2ff02b1 0x17cc64045138292) (w 0x34b62478d2c9903 0x357a288c48d0a21 0x149c49d4d458a5a 0x12362468a589277)))) (q (q (q (w 0x219252cc5b918b5 0x347453d448f891e 0x29ee291895690cb 0x1242453c093114d) (w 0x14744e044918bf2 0x125624a8abc9383 0x342a55ecb511505 0x17841094b518bf6)) (q (w 0x31861428c608427 0x56230ec0930c39 0x30ac1d541598bf6 0x14fe6b0853e8757) (w 0x29ea1c3c335070d 0xf1c6c145fb8b72 0x32344728de5008a 0xb4c18e82eb1856))) (q (q (w 0x9a413382d1059a 0x16345f7811b022a 0x41c08581190b22 0x7a455080bb017e) (w 0xc6c12c82cc91cb 0x9660f4810711ca 0x11b423483891bb9 0x29ee6a287b091cb)) (q (w 0x46c07988e5093d 0x7a42c68bef022a 0xfc59e48e58232 0xd0c4bb86049a17) (w 0x1c45dd840112ef 0xc741128d0b0266 0x239452182cf05a2 0x1644079810f12da))))) (q (q (q (q (w 0x2a8412c811b0376 0x12fc371425983d2 0x239648884f50596 0x2fbc08a82591469) (w 0x2f2a12cc1190b1a 0x96c1664911867e 0x96612c831b03d2 0x45412c80f31469)) (q (w 0x4640f4858d17de 0x45452441e98b26 0x163408c8bef0236 0x2ec09841e983d2) (w 0x262451f4259817e 0x200a550c7ad0f52 0x372229fc8150a7e 0xd0c5474bcb87b6))) (q (q (w 0x2a3e5dd84010812 0x193a0f4c59303d1 0x32326a2c66108e6 0x2d5c5e14d5f835e) (w 0x2f0e04987530cf6 0x167a6e4c4ff0fc1 0x1fa42b987e7105e 0x1edc5f187e50fce)) (q (w 0x7a43f181e90232 0x325c3d14ddb8b22 0x37760068d0a992f 0x37b620f83eb1776) (w 0x138a6f4cde90e89 0x1f2448e83ef0b62 0x1f2464a8c1089c7 0x5dc0228b3d0632)))) (q (q (q (w 0x2ec133889105a2 0x12a40858107017e 0x1eda608c7e50fbe 0x1f943f4857309c6) (w 0x145c038889089c7 0xd446f645179152 0x3cc46785170f46 0x1edc3f08c1109c6)) (q (w 0x2a5c44844e38fbe 0x41c05f80bb04ce 0x96c51e8b348a2f 0x2a3446382d3059a) (w 0x1f2448e88ef01a2 0x22a63f485b10fba 0x1c46ec8b951135 0xee251ec3b10712))) (q (q (w 0xd44537846b06ea 0xe1c0288a3d0f46 0x145c45480f3119e 0x4645f1811509c6) (w 0x18d43f387e50f6e 0x1f7c2958de90fbe 0x7a43f487e70fca 0x20120f4c5911bb6)) (q (w 0x145e2f684e38a56 0x19a2454c0e91441 0x198251ec6710b66 0x125a537c6570b86) (w 0x16340f44c1180ae 0x270627f89c083d3 0x1a7a6ecc2dd1841 0x1d4a6edc74308ea)))))))) (q (q (q (q (q (q (q (w 0x2f3e3eb8c5f179e 0x90e11b824304d5 0x2f3e35c8bcf1039 0x31062d28c011881) (w 0x1f943f4891d118d 0xbdc6244de98fce 0xbac5b34ded85ea 0x30043f44def85da)) (q (w 0xa146c24df18fca 0x2cec1a887ce9b0b 0xf4c24b4df3884a 0x37de68a87749beb) (w 0x246648c882f0b49 0x1a3a6fcc1b51605 0x1c326fdc7bf087a 0x1c4438a870f1382))) (q (q (w 0x50c0ed81fb0c22 0x37fe085826a9bfb 0x7440cf8e018582 0x22540aa890f17f2) (w 0x7a46fe83210282 0x7ec44a4bf98516 0x64c1814dfd83d2 0x50c44a815503a2)) (q (w 0x7a414583210282 0x1d125fccdfd17f2 0x15cc29b4bc39786 0x1fa43f187e1134a) (w 0x34740ed8d691412 0x2fbc08a891d0236 0x89409945378232 0x12c16483391bfb)))) (q (q (q (w 0x1454034810900de 0x327c6c2404b830e 0x2f0a19cc26d194e 0x24646df4bc38126) (w 0xce40258bc31ad2 0x14dc619832104da 0x24340f4889517f2 0x4645f781150236)) (q (w 0x14dc52487e68a6f 0x45408c811b17de 0x1f14696866e8a6f 0x318c3f649198fce) (w 0x84459a8c3b0ff2 0x1f844e087de9787 0x31724e0c7e90fc6 0x129658c8abb094a))) (q (q (w 0x30ce61e821f190d 0x1f7a252cd550949 0x1fa43f287e314da 0x72412c88ce9877) (w 0x3cc261896d0322 0x34746d080931bc2 0x318e0ed89c1121a 0xb3459a8bc30fe1)) (q (w 0x17b40498de101d2 0x34745f789c118c6 0x7fc0fa81db121a 0xc840ff8a489787) (w 0xf6c29c4a49823e 0x1ef432f84ff09a2 0x10e43e387c10f7e 0xc840ff890d1492))))) (q (q (q (q (w 0x234c05b826a8a73 0xb341658c6101ea 0x1f746538745166a 0x225419081f50a72) (w 0x24c6d089c0816f 0x2fe45e1811f016e 0x76c29b890d1a3a 0x7a444a832103fe)) (q (w 0x263c08f8be2816f 0x205433789191b36 0x7fc05b87e70f8a 0x2de0f488950642) (w 0x36846f5804b1865 0x12e136890d1a3a 0x3a416781871865 0x36fa29cc0931552))) (q (q (w 0x12c29c84a31796 0x12e5f7826d121a 0x145402d80610dcd 0x9b419c81871916) (w 0x9b46f5828d050a 0x347402585ed051a 0xa3418f8285121a 0x30044178b848097)) (q (w 0x1fa43f287e30ae6 0x12e136890d0096 0x128c6cd81211795 0x12c3f38815093e) (w 0x14dc05b828d17de 0x12e0f4889517f2 0x1d1205bc19311c9 0x24c3a78657131e)))) (q (q (q (w 0x145628e8dbc8673 0x128c2388bcb0fa5 0x2fbc29bc49f10aa 0x1b9e5f78c3b0a73) (w 0x21563a084390e89 0x33aa19cc0930672 0x2a0c6d08a350872 0x1d145b786ac91a7)) (q (w 0x234c3f487e50f92 0xce4373811f11a7 0x200c29487ac8dcf 0x29d42f688e59046) (w 0x15fc19c86e71233 0x136440343399506 0x1b9e3a9881509b3 0x7fc05b8a830672))) (q (q (w 0x2de2bf832103ea 0xce60c98a8b16f9 0x27066538b990e89 0x27046198b991bd5) (w 0xa34142826d0126 0x15fc48c85389383 0x147460045399506 0x1fa43f287e30fbe)) (q (w 0x36ac53a8da29493 0x270452485390242 0xce41468bef0afe 0x12c5fc80b7063e) (w 0x2c9a4e0c1e9112a 0x1f9c40e8dc50d92 0x2dc1468bef1382 0x7a444a8bf90afe)))))) (q (q (q (q (q (w 0x10e459d404b8096 0xa362b98b42816f 0x270668e890d0bd9 0x29262d28c411851) (w 0x1d2a545cce10ea5 0x1d543a8874f051a 0xa363a9867b0e82 0x30f4465849d0bd9)) (q (w 0xbac1768ca70d5e 0x1a7a357c2d305de 0x1d043aa874505fa 0x347448685ed0126) (w 0xbd417b8b7885fb 0x243468e86af05fa 0x1f9c6cd85d485fb 0x203c27f8ded103a))) (q (q (w 0x347417e881d102a 0x209434f42fd85a6 0x1abc3aa87510e8a 0xb4c04985e50bd2) (w 0xbb40c98b028d5f 0x29d46de87de8e83 0x15fc2f688230a3a 0x208c5ad87e29047)) (q (w 0x234a411ca8317de 0x1abc41181231232 0x14e2091ca830afe 0xbdc1468ca70126) (w 0x48c08f812105ea 0x297c53a87b08247 0x1f1440c8d9b179e 0x48c3f38ded102a)))) (q (q (q (w 0x22542bf82fd0e82 0x12e0258bf903d2 0x15cc3048283043d 0x1c4c38486bd0e0e) (w 0xb22091c2e705d2 0x7440ea82570212 0x8fc6158b71035e 0x25244758201050a)) (q (w 0x6a418481228507 0x19dc34d85731826 0xa0c38987170e0e 0x1f9a091c30b0492) (w 0x1794091428d9b9a 0x45414181a90e2a 0x48e0f4804b0232 0xa0e0498deb0e89))) (q (q (w 0x1bc2173c9931be1 0x2494408880904be 0xb9e1738cfd120a 0xa0c1738d110f89) (w 0x53c5f7811512d2 0x203429188048507 0x2044291880885cf 0x74414181d485d3)) (q (w 0x30ac5b881af0a1e 0x8041368285047e 0x25240918c9111d6 0x48e0f4804b0232) (w 0xa0e3898b9d0351 0x5544878e0103a1 0xc7418d8c2b13f6 0xa141418714850b))))) (q (q (q (q (w 0xbbc169804b03d2 0x116411f42858246 0xbf66ff81d685ef 0xc266c1898d1bd1) (w 0x11663ef85290f45 0x43a29cc5290f65 0x13bc4ad82690612 0xc260f48c91039a)) (q (w 0x360c3f48c830fc9 0x2a0c18481d500ea 0xbf427e81e91922 0x7a4648811b188e) (w 0xbe411a82f7051a 0xc74169823f036a 0x1b145f781e91922 0x12c091831b050a))) (q (q (w 0xdbc017404b822a 0x12e08c804a805f 0x18b2091cb4f0aa1 0x1b462541e995b2) (w 0xa365248dc6850b 0xbe63aa8d5b0e89 0xbf63f484390f8d 0x1d2a025c5910095)) (q (w 0x1aca184c74d0a46 0x1f421b7c6b10a46 0x205a357c7cf0a46 0x1c2640986bd8b62) (w 0x20643a0c5b11039 0x20961ed8d569047 0x19ec3a28a7f0cad 0x243e16982ba91a7)))) (q (q (q (w 0x1ea248ccd3f0351 0x164c02549258a4a 0x14e629c88088097 0x25263f1851d0fbd) (w 0x329a4b4c177056d 0x26364618c490872 0x264e3a285bd0fc9 0x1d3a524c46d1085)) (q (w 0x10e43f14a7f8b7a 0x1d4a554c8150f82 0x2152593c8190b7a 0x264c593843919e6) (w 0x2d3e42a87529687 0x1f825adc4730fad 0x32325b7c7450b82 0x14744034b79830e))) (q (q (w 0x2f2c2514b85902a 0x1d4c469874e9733 0x1d2c536875091a7 0x1f4a5cec7550e9e) (w 0x16c6644bc39902 0x20d44de86929797 0xa3422188311b32 0x3bc0898d00937b)) (q (w 0x2fe6140857a979f 0x304e36386310cea 0x19d636382810ce9 0x263c32c4c29851a) (w 0x2952619c3010ed2 0x34f461986fb0502 0x1dbc50a86a094ab 0xc0448082829877))))))) (q (q (q (q (q (q (w 0xa0e52a81131876 0x17b452acabd1a09 0x253261dcbef1bce 0x44c24f8da3167e) (w 0x29b43b54b3f81de 0x2cfc6094c418ede 0xa0c0d488291876 0x306a59fc04b17de)) (q (w 0x6b40ce8a751072 0x14dc07a82d1059a 0x269a29bc00d0afe 0x44c0af82cd0286) (w 0x89405d80eb04d6 0x2cfc112804b0a6e 0x3c4234453797de 0x31043b449a78716))) (q (q (w 0x29b43494b3f8eca 0x1a4434b868d1827 0xa3459f8c3b8502 0xa0a620c829052a) (w 0x14dc13689bd0096 0x2fbc02588291882 0x14de13382d08507 0x64403480ef021e)) (q (w 0x2fbc02584a50cea 0xe2c06544a58506 0x5a065c0f3167a 0x12945f780cb131e) (w 0x1a4414088788197 0x12c065876918ba 0x44c51a40cb97de 0x2f3c0e744a597de)))) (q (q (q (w 0x43c0c882d104c6 0x25b4087862100c6 0x32c03184a501e6 0x9aa065c2830096) (w 0x129611280bb176e 0x21e455d898f18b9 0x3ac136810f00c6 0x2fbc06584a50176)) (q (w 0x64c59b40cb8506 0xa0469d4675921a 0x2aee5f78b3f137a 0x219429f8c130d2d) (w 0xe3c10882d30502 0xb441678b3f137a 0x19d45f78191167a 0x19d455d8c290afe))) (q (q (w 0x2992432c57f17de 0x243447a819318ee 0x2aec07b8c2891eb 0x15fc5f7886511ea) (w 0xb440c98d7a90cb 0x2bda33ac57f0cea 0x13d458188f5836a 0x3d455d890d0326)) (q (w 0x32c43282250cea 0x32e141857f0096 0x234c50a81130d3d 0x32c5f780930eaa) (w 0x2fbc61d89bc8507 0x219616d8c808ceb 0x145440b8c5d0fa6 0x19d448688e514ea))))) (q (q (q (q (w 0x2fbc1418b9d167e 0x1644065804b0afe 0x6cc49040cb8b26 0x1b40ea84f90786) (w 0x18aa0d9c195071a 0x1c42141c6310a3a 0x194c34d87171a5e 0x145608b81111866)) (q (w 0x18ac4478573106d 0x129446f86c70c5a 0x19d628a80c90166 0x20de25288df0c61) (w 0x145433a80c90166 0x28ba28ac04b0196 0x19d62c9894f0602 0x1c463b483010e21))) (q (q (w 0x2cc25288df17e5 0x32428a84390cea 0x223a28ac0cb0096 0x234e316862b14da) (w 0xb32490cabd13b1 0x27dc68180f512ca 0x20a449088d3044a 0x12c59f81e70b26)) (q (w 0x20a46df85150352 0x114c59b49218a2a 0x15fc0c889c1137b 0x32b404e80ce9383) (w 0x23cc438836506d2 0x55469b83c50696 0x2a841358067029e 0x2e6431d826d0792)))) (q (q (q (w 0x2b4112828d1836 0x24844e088d30b26 0x36f204ec0cb0a2a 0x14740c984fb0712) (w 0x2742bf890d11ca 0x6444de409d9242 0x2c0c47a8630851b 0xa36146819309ea)) (q (w 0x274146890d1b7d 0x27628a857f1242 0x164c44c85b105f9 0x164c554428d8492) (w 0x179c66385a086d3 0x1ef46288ab309a2 0x253c17e86d30eea 0x10fc21c804b0b26))) (q (q (w 0x164c3de45e78882 0x10e414685e70a3a 0x164428a809d06d2 0x12c14a89f6813b) (w 0x1772146c09d1506 0x1d3c08b865703e6 0x1f3a1b4c0930e72 0x84c2368471199a)) (q (w 0x6cc404880511a6 0x17b448688e50a3a 0x27414683691506 0x2b62109c04b0196) (w 0x2f0c28ac389090a 0x243447281b30c62 0x205c62e82db0bda 0x15fc5ce8b3f0426)))))) (q (q (q (q (w 0x27414683691506 0xf92065c04b0196 0x32c109c4390b26 0x2762c8809d0096) (w 0x2c72065cbb10d41 0x237c43f428d963e 0x2fbc06480b3094a 0x43a1b4c5930872)) (q (w 0x89409845dd80ca 0x18da2f3c2cf059a 0x223231dc0eb01ba 0x3152469c8930b86) (w 0xa0441548f58b7a 0x23d647a87389243 0xb424dec1951985 0xc524e0c193044a))) (q (q (w 0x18b229ac4a30a6a 0x27de44685bb0b22 0x25b4099813105a1 0x170c3af49f793ee) (w 0x16f439f45c38e72 0x14d629a85ec94db 0x1d9c3af88610eb5 0x29d616c8a3890c3)) (q (w 0x20fa550c6071085 0x1db440a87150602 0x20fe04e88070096 0x144455dc5911031) (w 0x1f1405280b317de 0x2742c988df157b 0x300c3d84b3f907e 0x294059838b17de)))) (q (q (w 0x164c46f87c5167a 0x6441688227001a 0x2744038b3f0fae 0x18c5f54b3f907e) (w 0x22f40878bef0f62 0x164c25280bb0192 0x18e45cec5ed1733 0x2054403851d167e)) (w 0x274373883f013a 0x107f 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14942159955973048975366),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(13,807167736690852362737047683144),(15,65289890366482862352572564),(18,114363102478471),(22,891813343278465159),(23,8892123369431062618246),(27,170159960956085298622668619511475581870094),(28,111611974123661),(37,1116998822741934174),(38,100615448510550),(46,986402681496150155),(73,516155),(77,95),(78,614090801786837377805076668510),(79,8707921672960638042284),(87,7932973744041330139274),(91,4464630033127280664598),(92,4722915978655341985839),(100,12416393279),(101,3894608915953574152189928341495834),(102,102814672461867),(105,819751350858604686),(106,2398355982998258786326),(109,819741454247182390),(114,7896048723000072126550),(126,8633913992245169733770),(145,8892294528210826559622),(147,80273610948643),(149,37178785752499914044407826),(150,194621209395299),(151,873790146729820294),(152,873792345753075846),(153,873796743799586950),(154,124804368777350),(156,14905419600110310195234),(157,873791246241448070),(158,873793445264703622),(159,873797843311214726),(166,107214464712872),(172,66524816007216),(174,932356185352691847),(175,95668787273862),(176,100066833784966),(177,4722659250934244638749),(178,1427417853996346823380293926303540348698820674),(186,7416487435123968778406),(188,33247747701406211737231398),(189,2170465435547780508135207559380998),(192,4722911482202070376473),(193,247605539200129040543652315146),(194,10994736874783114616842),(204,797205861105492048),(205,1053944579064430763),(206,1053937981860438154),(207,1053944578930204810),(208,1053944579064422538),(212,95663820357678),(213,3579078222949948563482),(217,1080993117078151307),(219,130302598029450),(220,74960337634145321691955320),(223,5030567478077582940749641472786492),(225,4340792216068984735397028978540558),(226,5276264235127957438502),(238,117269494144196338226946082),(239,8670996655769483075738),(240,3579091738698311016477),(241,1116976274834137143),(244,73148129640476875603099762),(259,8892357563211104788625),(261,576514084724998173),(265,7084387494448593641561),(268,16617053857906804222975521130776256530),(269,11289920815357093109778),(271,4464634536725028732953),(277,1089971177462849682),(278,1089973376486105234),(280,981902374631907408),(282,1085473625216540847),(285,1103507265045233832),(287,1117025214578163880),(289,57128534202868602909147270),(300,873798944500670602),(303,113258019872839),(304,14351864145614343323654),(306,4908704644288060514651163515674650),(321,1080944184179867759),(322,1058463574069207179),(323,9150287705671201398812),(326,7637740256724423622790),(327,599228872223481500737922121816),(328,614084153543460798325110612062),(330,105565599940671),(333,14429921343),(337,102816753819818),(338,1080963977804906559),(339,101716571013289),(340,864791193812328511),(342,1116994424628682904),(346,37178933357983199677308966),(347,549472143847866410),(348,117660227911766),(349,549472143847800858),(350,36876296268389995665547306),(351,549471593488007194),(371,133056611369071),(372,15704490095),(379,9150670556724806910120),(380,6862891427336876130362),(382,117656066662489),(385,869298644415053996),(386,74962293200718207724904648),(388,128655343607866),(396,963884133267914886),(410,1085496717980950733),(411,1058448728581857422),(412,8855495604659660652719),(413,9150512881256066572303),(422,918845935957803149),(423,4612235510914348630042),(425,297140974714950986839901093940),(426,1085481323139809415),(428,113263121064070),(429,7896143326083192258754),(436,5030500626595120208705690708680767),(438,132506990485680),(439,128653330341916),(443,7084360467906450227263),(445,562985691710423069),(446,864787346192793743),(447,12175328513094859710474),(448,2711851),(451,8929282601847367581901),(456,981897982156300426),(457,1053955576194228362),(458,1053962173263995018),(459,4501501008774590865485),(461,1427417854162500322854617336213607913999630402),(462,1058466873409495179),(464,120410617782426),(467,8855432564711244300430),(469,8892326058356624605360),(471,1080969473349263407),(479,3210026236889792823321),(497,8892357580805304238225),(498,117660630597718),(502,96768767614991),(504,1058460275534053515),(505,129207784038539),(511,981902380739747986),(512,1089988771796639890),(513,1089990970954113170),(519,307042983687456028022492430370),(521,134706416558269),(522,614091407615175588478832771220),(524,420946161502607978513719509047),(525,475416127915354379815731527744),(526,1058466322848465038),(532,517946396499173414),(538,136129065463174158265326177157794008154129),(539,576496490122649617),(546,8412692696941886718105),(547,16711041110),(548,9187505488733100589209),(549,1026942225639678146),(550,136354006221005),(551,136354006220952),(552,6973711533059362496566),(553,129207784136843),(556,13825335392),(560,4464580493529500287001),(572,123314123386407213708361757),(573,122408351372412926619615298),(574,851282042989060158),(577,8412710713539151020189),(578,1080993118353596618),(579,14832844956),(580,576496490391142429),(582,576514084724932637),(583,74961001577306092464775255),(584,66526963687497),(585,517964540790104138),(586,481935743771074586),(587,463918595744325646),(588,752161617823416390),(590,4612208489314705178653),(594,842274297670394003),(595,1022377595532795942),(597,544999333096251417),(598,614092012594585221007691661490),(599,1859799),(600,16242262243),(601,936862533691826311),(602,2454431560583041301546289728946210),(603,8412701696994047139994),(604,936862534161784971),(609,120409141239978),(617,1012671525831125987456742391842),(619,1094495119531794579),(620,74958123732095011297935419),(621,1121528814205788361),(623,136355079848104),(625,133048558280751),(627,73146948904731627220058258),(640,1085496168627699915),(641,8892357580805304344770),(642,4169432588351288246319),(643,2535581007851665260734022372622370),(644,277331515939561726010775109666),(645,1085497264984948905),(648,4243188036150737166358),(649,75264524556531677361733805),(650,8855495625552529318035),(651,73144735002669767725662255),(652,131957301805228),(664,1058463574136578253),(666,2596450520792732942902645236416568),(667,842273747041992855),(668,13825441903),(671,9150675063626860986418),(672,132505044328583),(681,1085495067505197165),(688,8892389113699277291697),(691,4722659250933976137753),(701,62126769504303),(703,1982691),(705,3579078218551902052378),(706,134706416484532),(707,136355885326525),(716,36876702128283715625492562),(718,2454451369739769748374696365637680),(737,981890284366291008),(750,113809789468817),(753,553996086655246361),(755,58639839069354975732777094),(757,391858252256108566),(762,68723839295544),(765,517972787932512298),(769,118205889552480),(770,8892393606303452627088),(771,995365892903387224),(772,14315123789751604543522),(773,15089887040847405711394),(774,128657222656086),(775,3187015),(776,869293696008290350),(777,869296444452053046),(778,542280306608377477140784988298),(779,132506990485703),(780,2150183021712667094620374800023562),(782,436884901942657053),(784,7158160955548516860042),(785,3285347),(786,80273610948675),(787,544971293200973880),(788,529885489533338745404964651073),(789,80273610948710),(790,1089951383434608754),(791,4612231017210392879133),(792,1080944184179867760),(793,2040035),(794,1859767),(795,702641815480746012),(796,1116972981198831736),(797,842258351731556380),(798,130305953980587),(799,277331515939597768003812868140),(800,38690238463192243689586780),(801,1053922586415644778),(802,74962293200718207926231240),(803,1917155),(804,136355079839911),(805,116009685147786),(808,109413622153383),(813,508960089509019662),(826,74960485190085709130309695),(832,1094477526070542490),(844,7896143326083057836171),(850,62266099870727869073277062),(855,128657491091546),(862,131949650665584),(863,16242204871),(865,1094477525197996179),(866,8892199940523017183388),(867,864771402066083904),(868,68725987041368),(869,3948067152569081397327),(870,38690238463189493702164509),(872,927821796849270862),(874,8658067510),(876,16710811702),(878,4501523521823851372599),(880,72845455022300008735555609),(881,1026919683100868776),(882,510089935692546072168654520454),(883,74962256091002297039913054),(885,576519582283063358),(887,36876185524866912287866959),(888,517972787932479526),(890,1117010361103884343),(900,133057014095984),(904,1080969475363045439),(928,136347697217651),(1015,70730204155666248579407886),(1039,100615448510488),(1040,4169428084752130891850),(1041,136355683197048),(1042,8043428996612623147089),(1043,113813011112078),(1044,16107552879),(1045,576496490189807633),(1046,4058747620858488348719),(1047,136347026006112),(1048,136349643227225),(1049,1053944579265749130),(1050,1117024659184681049),(1051,594267742928275589939755794544),(1052,1080977169931051089),(1053,4722861930511809888315),(1054,1080943082252017745),(1055,5030631848238509695767584183165022),(1056,806210858115325990),(1057,1058466873409683663),(1058,581900735574752482063663251626),(1059,1058448728514674830),(1060,33249260347934903160397866),(1061,1053958323832209555),(1062,508942496181977135),(1063,8855419025868775497821),(1064,8855139778499468304443),(1065,1058466323519676623),(1066,963872582959571002),(1067,436897547668676625),(1068,128657491705979),(1069,102266795728959),(1070,16107036779),(1071,563003284097818672),(1072,4746623651378383114372056873435162),(1073,102266258858047),(1074,4612208489316584267835),(1075,436896998114123801),(1076,8965991420966902775942),(1077,118209782169742),(1078,8929151952371149299727),(1079,544759812873980637689794158690),(1080,4464621033075656671270),(1081,963870387493060671),(1082,4722911480553876947000),(1083,4612231016111619637304),(1084,544999333096521784),(1085,34156212967058508525740046),(1086,851266649557827642),(1087,963850593868234838),(1088,6715258910908740976686),(1089,3800466176182080364561),(1090,576496490458341424),(1091,707150362641645626),(1092,14631256187),(1093,1572993),(1094,981864992377716826),(1095,80273610948732),(1096,80273610948704),(1097,837749804301860922),(1098,131954348769326),(1099,968387732895555719),(1100,7651115062),(1101,657604169670852686),(1102,7895990143215137570841),(1103,463901001410535438),(1104,981884780365078567),(1105,78621524475950),(1106,833200019615301654),(1107,517946396499173398),(1108,986394433817034909),(1109,14765744323),(1110,990912328639144083),(1111,130303873360014),(1112,103915594293390),(1113,4243030392569378160662),(1114,819735405792378934),(1115,9150548936445525671993),(1116,1117010367546597430),(1117,1116998272918749241),(1118,113811198787734),(1119,64684652643872754857623598),(1120,96218677321870),(1121,963869287847886934),(1122,113811266068650),(1123,563016481593065532),(1124,14315123807345938333762),(1125,98967590600828),(1126,7490251892870847062158),(1127,120409073827982),(1128,1080959577744744497),(1129,8043618165941666365563),(1130,864771402401169472),(1131,8053997654),(1132,102814740168794),(1133,1058448728581857446),(1134,96217603424395),(1135,102816082477195),(1136,105565331505215),(1137,864791193610469439),(1138,16107815023),(1139,1062978718233223343),(1140,105565330866239),(1141,1085473625686343855),(1142,576514084792098896),(1143,36876480672772091640733722),(1144,16644055165),(1145,117661167575174),(1146,864793395318448192),(1147,896269658066968598),(1148,85766269542459),(1149,4612203992863983804478),(1150,837755299443515453),(1151,842269348726947979),(1152,783712101432008750),(1153,7084333430913241235519),(1154,117661569507414),(1155,1053905541636317280),(1156,932347939015483531),(1157,1085495067035623600),(1158,16108044399),(1159,851247403742085146),(1160,117112015798416),(1161,132505715417264),(1162,8855414550312466382990),(1163,131957100232815),(1164,8633859923208164851774),(1165,128654538301536),(1166,14631010397),(1167,129206173802669),(1168,4722911454161839267857),(1169,131955691233424),(1170,113257147621478),(1171,594282251329500161835642519694),(1172,4464503913093844484121),(1173,120409141239986),(1174,33249260347934903093248014),(1175,136345884762167),(1176,7157994304219489812526),(1177,986400482137440410),(1178,120960977617083),(1179,8053899350),(1180,52896777140706607834316860),(1181,3947882487389488463886),(1182,517946946456313882),(1183,8154037410059590205548),(1184,986406529451376782),(1185,38690238463189494776291420),(1186,316950433490470860304020889629),(1187,4464391319253728567318),(1188,16107036768),(1189,8892375592454631850127),(1190,119857237205085),(1191,864791740279365696),(1192,103915594293383),(1193,8892384587557446713513),(1194,1085496166949920910),(1195,36876480744837932821069866),(1196,113809252540462),(1197,8892294527661272064134),(1198,8855401009271242760281),(1199,65977879126102),(1200,846779546565034131),(1201,66499000446330310002368610),(1202,851250702679785520),(1203,120409074057386),(1204,770182610516664370),(1205,1085496717980852429),(1206,14698438810),(1207,4612194984015663169596),(1208,102816753819802),(1209,337598992245403313182525045232452460281912),(1210,8633918497494601515146),(1211,72846414667387885986349200),(1212,8892384613398050373804),(1213,7651246166),(1214,869297544030929050),(1215,1049399193229869126),(1216,3210012722792375926809),(1217,129204361674891),(1218,1085495067505336495),(1219,38690238463192243689455676),(1220,1089984367642452046),(1221,936862532081139847),(1222,9150548929847785488473),(1223,508960090515767313),(1224,1058466323049865370),(1225,133053390217312),(1226,8080511659036887793722),(1227,563010433071145022),(1228,132502896590993),(1229,113813011087495),(1230,1116998270905163831),(1231,113810661916807),(1232,986404330495197326),(1233,1094495120404078731),(1234,563012083009585200),(1235,120960977592459),(1236,7084252354570109820987),(1237,544999334170386488),(1238,38690090862213657396699161),(1239,114363102478511),(1240,986406528444915883),(1241,8855301946026721869968),(1242,9150670557827808493768),(1243,4612235524110098907218),(1244,1116998273120706712),(1245,1053942376617959478),(1246,1058470171944280203),(1247,100067235856447),(1248,8670811988390866796691),(1249,4612109407376003186762),(1250,113813011087535),(1251,120410617757883),(1252,96217401974833),(1253,66196141802131443843579992),(1254,576514084523606095),(1255,783709904019308590),(1256,576529478290464856),(1257,1058466322915647686),(1258,4612235518061576962110),(1259,4501442453732627988506),(1260,4501514521222471753790),(1261,8670992143371883397274),(1262,8670992152169519997106),(1263,1085497268139204777),(1264,864793943195304000),(1265,563012083009732682),(1266,62128917250127),(1267,481939042305957930),(1268,134702725243050),(1269,9187325328253854843050),(1270,36574249303446723945619494),(1271,4464621029226963206169),(1272,436896997308817433),(1273,114363102093451),(1274,7600635086197156724783),(1275,56524034268949507839410299),(1276,114363102445713),(1277,68915893012529460567990440),(1278,4722915980854365380670),(1279,58033752440692976405446719),(1280,1085496168627699916),(1281,819750799357239312),(1282,1089975025887764626),(1283,3800470679781707800623),(1284,1089954680828477532),(1285,4722929486155689451608),(1286,52592995956620085754003502),(1287,73146911988722182323912850),(1288,97318457368710),(1289,36573806464478319221088278),(1290,4722929486155689426973),(1291,8929066404872709161106),(1292,783679667718283310),(1293,64682254265356367849570351),(1294,563003285842886721),(1295,544997684231815238),(1296,869297544366366874),(1297,113809789468811),(1298,846779546028163211),(1299,4722929493302515032126),(1300,106115422896285),(1301,576514084456497177),(1302,4612122919274195460125),(1303,1117010367009726510),(1304,4243215057748501389391),(1305,562999985160208413),(1306,8043483048054488809560),(1307,124806851911818),(1308,4464548950739855573017),(1309,579421832738865784024302960774),(1310,128652525133840),(1311,544999334170386520),(1312,563003286044147741),(1313,1053937981860438159),(1314,1116992773347090489),(1315,614082943436941450746662715438),(1316,1058466323049865309),(1317,1058466323049701515),(1318,3468402267055859392541),(1319,981886983818403975),(1320,596749969572003696644192960572),(1321,16308289622),(1322,8929187982269022707835),(1323,436899197137412125),(1324,517972787932577842),(1325,4612231017210325770269),(1326,824254399454986286),(1327,62128917282895),(1328,8855495625552529318092),(1329,1058448728716075162),(1330,7158129430352400441490),(1331,4722884457306241327166),(1332,783692863468625966),(1333,37783470306985980824371256),(1334,927843786075037774),(1335,981886983012835344),(1336,103366643605651),(1337,4381495706021261461097490666356870),(1338,36573585004460896787079193),(1339,563016480385097753),(1340,56523739179593322934091839),(1341,74961296950391252649254959),(1342,1085496718383251629),(1343,1080966173405634672),(1344,132505110683753),(1345,16241868923),(1346,4464621029226963197977),(1347,1058449279075721355),(1348,8855328947281171587153),(1349,74960263581430259351666782),(1350,1058452027854921882),(1351,599233709255209296722970951818),(1352,7158129430351393734795),(1353,33249408066022474269712398),(1354,579421832738865770830163427462),(1355,1058448728715903115),(1356,4722915980854969483323),(1357,68723839295536),(1358,8929070911221921120426),(1359,8412701700842472407194),(1360,581898014901317456606035427416),(1361,517963990832963654),(1362,6715051743127529766928),(1363,8670987639222433071242),(1364,1117024663345430617),(1365,1121523865061097589),(1366,680124364347875382),(1367,837769594638655542),(1368,4722875425365827223599),(1369,563016478237376565),(1370,851283146058317978),(1371,102816485294234),(1372,8892398110452433166478),(1373,136351723749490),(1374,74961296846812309510430811),(1375,113261912383542),(1376,131953610055734),(1377,1085473624813813926),(1378,105565600006207),(1379,3164372848603151034468179668066333),(1380,1085463728873414798),(1381,1058449279075868826),(1382,8892398111550401233038),(1383,968373985577353270),(1384,120406792102030),(1385,932356186829086859),(1386,819751350858530950),(1387,896312544523829383),(1388,120960977551507),(1389,1085463728604979342),(1390,114363102445743),(1391,70730204160228680669446282),(1392,8634058125027579388042),(1393,576514084523597841),(1394,1094478076094881962),(1395,819706265579470877),(1396,842273196279382070),(1397,71032730812578761746538634),(1398,797207507151323192),(1399,819708464468508697),(1400,896316391606640786),(1401,128105319817350),(1402,7121294495598012334134),(1403,103366643761299),(1404,563003285641355293),(1405,73148645725924194308030524),(1406,1085481323207401670),(1407,508963937799643153),(1408,4722875448457853272112),(1409,1080993118353195178),(1410,508965588342407242),(1411,684599924280991799),(1412,4722659250934311739417),(1413,864795044317855900),(1414,864795044317896860),(1415,6899906535768877908119),(1416,56524034363538295227605134),(1417,873796744135131270),(1418,68916852324294334302339214),(1419,396364601467985990),(1420,544999332492337208),(1421,8929066404873044705419),(1422,7158124910807975280774),(1423,13893132463),(1424,8892127876879786115216),(1425,508942495712141337),(1426,981902926401323098),(1427,1117025760978100344),(1428,73147133372170714242826386),(1429,5030567478077582940749641472786480),(1430,1058470171944542378),(1431,1121528814071316649),(1432,1049399193229869094),(1433,4058752127206894788655),(1434,8412557571359201657000),(1435,8855495625550381531290),(1436,120410684416142),(1437,517963990832963606),(1438,599229175598864247485581377675),(1440,963870386017198219),(1441,9150675049329988690009),(1442,1089992620221554834),(1443,100062000963623),(1444,129207985979598),(1445,981868841540862042),(1446,4722659250934311673873),(1447,1117010367815032890),(1448,544971292731105297),(1449,129207784546474),(1450,7896138802688328556678),(1451,981886983817895994),(1452,576514084792131672),(1453,9150566911255912357917),(1454,702630267789516861),(1455,1085496717980573866),(1456,102266863288378),(1457,100616991817774),(1458,8929021365024385925136),(1459,1089970077414260850),(1460,8412584591307564245127),(1461,6715317457704702402614),(1462,475415824909109195216723107869),(1463,128655343706208),(1464,8412526042313250930856),(1465,102816149790859),(1466,508960090381344785),(1467,105565398171712),(1468,8412557569709665771688),(1469,7084369478404239851583),(1470,7158183480145401471146),(1471,7158183480145401471149),(1472,8892204438074592379026),(1473,846779546699489450),(1474,136355548954735),(1475,864790096045736000),(1476,102814606057614),(1477,6973689011213270597800),(1478,6457112607209724887118),(1479,1058470170803527855),(1480,1085496168627437740),(1481,32342566113845914739662862),(1482,986399381686542483),(1483,32342344752912631104413710),(1484,5030500626595120298791978450821183),(1485,8670811983991209574535),(1486,2765546966237894338111654151697483355617239134),(1487,963875878675734592),(1488,1094480267869478976),(1489,995415378779332754),(1490,9187505475537685807239),(1491,6862977020473640075402),(1492,85221144526906),(1493,96217603424391),(1494,842269349196808334),(1495,38690238458685344318980125),(1497,3579064714900315496473),(1498,833265998434263210),(1500,436899197540098077),(1501,8634062630277010899082),(1502,118209245298823),(1503,864791193677455376),(1504,436896997308571670),(1506,72846340763301508094984358),(1507,96768768532615),(1508,1085496717980590253),(1509,1058442681200550027),(1510,436884902144081976),(1512,436884901674221593),(1513,990912328639144093),(1514,4612231017210728382493),(1515,1058466322915647630),(1516,2031745),(1517,100616991588398),(1518,9150548930945954291766),(1519,74959009283906837427200087),(1520,83571004612695),(1521,136349643120727),(1522,563016481593032760),(1523,4501523517975896342554),(1524,927820695659610193),(1526,986394982230483078),(1527,136353804386393),(1528,7896134288640320413774),(1530,1053959970750283865),(1531,1089954680358510679),(1532,544997681681260569),(1533,128104850071694),(1534,64986920929199874894807174),(1535,4612194984014454849553),(1536,4612231017211601076286),(1537,3800466176732373311510),(1538,3948013104425213616154),(1539,58639839069350577686372486),(1540,963875885588070463),(1541,37783433413509929845137437),(1542,4243161012353009967130),(1543,576514084792131664),(1544,3800421136337515962385),(1546,6309281904905026920462),(1547,576496490122706969),(1548,819751900950118568),(1549,544988887534731344),(1550,1859763),(1551,8707921672962785788108),(1552,4612231017210325729309),(1553,120410617364573),(1554,71032804604059206437519502),(1555,74960522106096258035064984),(1557,16175112368),(1558,927820696397815889),(1559,128106460790951),(1560,7600761199081552584785),(1562,576522881220673615),(1563,515045623493308057539496787994),(1564,100616991866926),(1566,9150675030637351862389),(1567,4612231017210392829981),(1569,4624869764775942602002249773301894),(1570,8412584591307564245134),(1571,828762948696924295),(1572,1116991675178483832),(1573,1058463574068936843),(1574,68916852324289933571375243),(1575,8929206034048377094166),(1576,1089988765688963158),(1577,134706416476340),(1578,105565398122560),(1579,105565397893184),(1580,8929151952371149840465),(1581,4501523526773063172146),(1583,9150566931049000927325),(1586,9150675031733708955702),(1587,1121502422705234089),(1588,8670843516337842946223),(1589,563012082338488349),(1590,990912328102273181),(1591,68915671624569631903293594),(1592,6899906541816393212043),(1593,4612122915424226746393),(1594,74961296707188075134697564),(1595,1080993118353236138),(1596,4612231017210057261081),(1597,120406858768467),(1598,66195846802871445708161179),(1599,8670956120623587909832),(1600,563013731606028348),(1602,100067236323391),(1604,1053941280395296874),(1605,846779546028318867),(1606,1026919682631098536),(1607,15704383535),(1608,102266259095598),(1609,56219293773093160262164538),(1610,981897975645864011),(1611,65894057745526246796361815),(1612,510087515479403811263564406842),(1613,4243215040154167599151),(1614,4243188036150669795353),(1616,128655343706227),(1617,4501550550019692281918),(1618,1116994972370567226),(1619,98967590600800),(1620,436884902144081968),(1621,33248928387619565565501457),(1622,98967590600806),(1623,70376932360254),(1624,549472143847866394),(1625,6309281903255759478822),(1626,36573806464468972835561497),(1627,737849139562564882072722587692),(1628,576496490458308633),(1629,3468402267055859392538),(1630,792729753027199111),(1631,71636012991137276994363562),(1632,123315045737123898500644930),(1633,1058470171944239243),(1634,5030617003538352901200326882500655),(1637,932341891634380939),(1638,1058466873409659027),(1639,70729798237268071574225031),(1640,932345739992227975),(1641,1058466322915647623),(1642,986402681496125579),(1643,56523739197617067829280831),(1644,4929155430059324588629905216356412),(1645,74961296887361746305007676),(1646,8892294512816187367510),(1647,576496490458341432),(1648,576527829895462971),(1649,8671019173767150166217),(1650,8966081495708430155833),(1651,100067437764742),(1652,563016478237351991),(1654,128105319817359),(1655,576521231751929915),(1656,563017031214809150),(1658,1089956879851757596),(1659,4501523500931586908202),(1660,37783396492990288990052411),(1661,581900735574761486513669161099),(1662,1089999766509469807),(1663,15705260155),(1665,16242131067),(1667,1117012562409168989),(1668,72846414752945833545949355),(1669,599229175598796675348692066443),(1670,680106771759169623),(1671,7084391996402779259034),(1673,932341891634348167),(1674,51682885525526),(1675,75264524443924093216317609),(1676,932341341543014539),(1677,4722924996299957190703),(1678,16242262139),(1679,544997681681326127),(1680,71031476294353117611524250),(1681,932341341542989959),(1682,8855085727059414736912),(1683,131955220668523),(1684,1121528814071455913),(1685,13825335343),(1688,128651250065504),(1689,100063813394486),(1690,131950053400672),(1691,842269349196734606),(1692,1085496717980688557),(1694,864786796167815192),(1695,8633652754324891615279),(1696,131953878589552),(1697,614091404220542276719413518398),(1698,8043483056850581823504),(1699,131955220668463),(1700,9150404794861318774800),(1701,614073270923579871696358178863),(1702,7600923328665922953231),(1703,105564793995327),(1704,73148055794938389090459694),(1705,576529478290464848),(1707,981863890114289680),(1708,1089988765957447766),(1710,4722915982503632707631),(1711,1067478468093370536),(1712,131957099815024),(1713,1094478076094881946),(1714,131956026073200),(1715,64684505060910222651138134),(1717,576496490458251311),(1718,1080962878159519856),(1719,1085496168627544240),(1720,65893541236683935987531798),(1721,58035302313994332433924190),(1722,864793391291850816),(1723,133056611958907),(1724,1089999767046414422),(1726,1117021362931589240),(1727,1117021365079072888),(1728,15704998011),(1729,62265435742893121473331288),(1731,16107184225),(1732,1053944579600900150),(1733,4612194984015663063088),(1734,119855157043302),(1735,981886985562972214),(1736,981883686357368922),(1737,9150512885652569923662),(1738,9150422813660022513722),(1739,614080524773717556881762533468),(1740,1116976278793887833),(1741,1116978477548707933),(1742,927827291655610446),(1743,62264992948960715774582872),(1746,614080524773717556881762533467),(1747,963853891463290969),(1748,614090802635468669987398074460),(1750,684603224963620951),(1751,8043708236831480209423),(1752,8929151952371149709393),(1753,71032730817082911062605962),(1754,1080992565912625264),(1755,1058470171608998027),(1756,319902980038940677286982284683156264566831),(1757,576516833906745432),(1758,981855094356844632),(1760,1053944575707963435),(1761,12281905238),(1763,74962330121164174857584702),(1764,1053911039865626720),(1765,1058470170803527819),(1767,8929061871582240817214),(1768,71032730740514567887077510),(1769,810742502201974899),(1770,1089970077414260859),(1771,869297544769216688),(1772,4612231017210325721117),(1773,8043618171438351753274),(1774,73148092724462484783751307),(1775,7896044216647773003834),(1777,7895909108658951888924),(1778,614091405253677053833307234364),(1780,9150675051526998458428),(1783,8929093430319905046642),(1785,65890700343520992541925398),(1786,4169428079254035374094),(1787,117654052954134),(1788,8855504637700055998634),(1789,8634040080387332194393),(1790,7158178974346951868550)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577808 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd6259fc06910d5 0x2ec45e4bb186c6 0x2f0e2dd8aba976f 0x2cf42dc838f101d) (w 0x1f5c00685911032 0x16dc40e4bcf9786 0x2f3e5e78beb8ea6 0x1c525e1cbc30fad)) (q (w 0x16e455d4bf39562 0xb4c5f989c1101e 0x18e42f287990bce 0x12c3b6883f179e) (w 0x1ec255dc09d102a 0x11ac236838914be 0x35f459383fd08ce 0x2f3c31c8bc31576))) (q (q (w 0x164c41f809d102a 0x1d4a55dc0ef107f 0x27440a8abb09b2 0x1364075863889b3) (w 0x274373883f013a 0x3ac077863889b3 0x2745e184d88dcf 0x3d407b86389577)) (q (w 0x20fe41f809d1576 0x136441f8591164d 0x3434087409d813a 0x2e7c58b44d980d6) (w 0x1d741f784d90eb6 0x1dac3af875d0872 0xc046628ca289b3 0x2cc092483f948e)))) (q (q (q (w 0x291e0c888df1332 0x1adc1b7830114cd 0x3572533c4730d36 0x20fc53387050d5e) (w 0x20fe0258a470b22 0xb441678b5f1615 0x15fc025883f032e 0x1444381483f8b22)) (q (w 0xc0469f4a478e26 0x4440528bef148e 0x2d9a523c06b021e 0x29463888c30a22) (w 0x43c0228d1903f2 0x1ac18c8a4716e6 0x136441f811117de 0x367c04e804b0b22))) (q (q (w 0x20fc0888bef0226 0x274025859109b2 0x299e1a887ae948f 0x15fc5238db70521) (w 0x136441f81110226 0x291e04e804b0b22 0x230463881f91b21 0x2aee0c8806916e6)) (q (w 0xa0455d882b0e09 0x44452386870cc2 0x12c26c883f0226 0x13662c98591013a) (w 0x20fe24f847105d1 0x291e3b285230ecd 0x18ba02dc05b1591 0x18be3ec86ab123a))))) (q (q (q (q (w 0x2832121c9710485 0x21f220dc41b0602 0x231c38b487d9416 0x21f418087131432) (w 0x19d42f382d30836 0xac40258903002a 0x21f626c85ed0837 0x14ac3de84391b79)) (q (w 0x106c0d4859310fa 0xb946f2441b89b2 0x129444786c70c6e 0x43c03181250192) (w 0x1eca147c04b051e 0x44c5db8d5710ae 0xa3c24f8471111e 0xa3e20d84d906d2))) (q (q (w 0x4ca0e3c1c705ed 0x64c16884fb065e 0x20fc2f6487d9382 0x10e430685ec907f) (w 0x148c321483f907e 0xa3c41f4a0d8c56 0x13642bf841b10fa 0x1982147c5910b26)) (q (w 0x1e84087806310ae 0x1c141b48bb70176 0x14ac600441b8602 0x106c38287d90cc3) (w 0x1d7c26c888d0f9e 0x286614787d50096 0x167c2ae84d50431 0x1f642b98ab308ee)))) (q (q (q (w 0xac4124849f072e 0x12a404187cb0ef2 0x164c3da42198f9e 0x1f4435782190872) (w 0x15fc3ea8a1910fa 0x1d7c26c888d0836 0x8662c8828f0096 0x43c1f780a50845)) (q (w 0x2cfc03483e5169e 0x12c04982950ea2 0xe5e5338804851f 0x864648828f1a7d) (w 0x14b46db87a88837 0x32442bf85ed0a56 0x864147841b0b26 0x2dc05288dc8837))) (q (q (w 0x164c1f285ed05ce 0x106c10c828f0096 0x10e41428d9e816f 0x2b3427b428f87ca) (w 0x6541c6806d0786 0x16c2c9828e89ab 0x12c20d80b7032a 0x196205bc219013a)) (q (w 0x2da147c75b1106 0x33e440440b78b22 0x1d943a588050837 0x8646488d730a56) (w 0x2c6226cc5910096 0x15cc640830d861a 0x24c39c87510eaa 0x1d445db8c9889ef)))))) (q (q (q (q (q (w 0x10e4049874b1126 0x18b467c888e8f97 0x1d52441c6c71126 0x1d6a50cc4391416) (w 0x2edc3d9898910ca 0x17b450c88830a52 0xf9405b84d90f96 0x1d9205bc2190096)) (q (w 0xf9450c80b70836 0x206a05bc2190096 0xf9421c80b71416 0x1d5205bc04b0432) (w 0x164c05b441b8d92 0x1366364888e816f 0x12d205bc591016d 0x2acc2cf85d1034e))) (q (q (w 0x11dc2b982db1536 0x24c251849f0732 0x7f40aa81d0834f 0x1d7c0d387d888ef) (w 0x1d0c3e786d70ef2 0xf9421c86d78faa 0x164c10c80b70096 0x8661af84ca816f)) (q (w 0x340a05bc591016d 0x2cf205bc0b70b22 0x130c2f38045001a 0x28942f3435f92da) (w 0x1f2e236886e8997 0x12a450a849f0d42 0x12c3b587650ece 0xe2403b8b3890cb)))) (q (q (q (w 0xe7423486c710df 0x1a842368bd30226 0xd7c169849d0ba6 0x282e1c78b3c9313) (w 0x2e250cc9c110fa 0x15cc50c86fb1312 0x2dc43285930ed6 0x1dac2b987650afe)) (q (w 0x12c3b7894f0096 0x174c3e5869a8173 0x1c342548573093a 0xc04389870f0e2e) (w 0x11458888de8f97 0x21960068b3d007e 0xc124c4c10b0c41 0x11a41c9833d068a))) (q (q (w 0x25b44328989117a 0x49406484a4860b 0x18c18281011bca 0x1f2c4328989021e) (w 0x274025835f05a6 0xc1605c80b712da 0x18ac3168661111d 0x174426785528f97)) (q (w 0x5540e345538b3e 0xb44136818704d6 0x283411280910c4e 0x27405c84670bda) (w 0x2dc4b684cb05a6 0xc1448c88650c0e 0x21bc48141c7816e 0xe7423384690226))))) (q (q (q (q (w 0x174c24e846d0d36 0x1c5c1af857305a6 0x282a182c3010e26 0x1984316449d801a) (w 0x28442a5459f8c56 0x13bc135815f02da 0x11b423384690122 0x15cc31385d304da)) (q (w 0x167c28b822505a2 0xb4c24e8d1b0352 0x286418281a906be 0x15fc04e804b038e) (w 0x2e62c980b9016e 0x2e402586751231 0x71e236896282bf 0x31443df88c70952))) (q (q (w 0x164c17e87bd0f86 0x25b40af84cb05a6 0x57e05c8439016e 0x286a182c3690ce9) (w 0xc140d485930872 0x330a05cc04b0172 0x2e4182c87d0326 0x2e605b857f02be)) (q (w 0x13cc23484fd127d 0xd1c19f864482bf 0xa5469f8c9086d3 0x36e224ec04b0172) (w 0x145e14a8c910afe 0x11a41fd838f0f95 0x127428b860708ce 0x2dc05c82951922)))) (q (q (q (w 0x12c10942958096 0x57a14ac0b9052a 0x291c294875b0712 0x1ce404987650bda) (w 0x15fc3b5876f0ae6 0x15cc1868986893b 0x15cc25481c7061b 0x1d2c3a887550e9a)) (q (w 0xdc406741c78126 0xd242818a0106e6 0xdc604883f70116 0x1eac1c1838b0c86) (w 0x148c29487f10d1e 0xe2c1b88a0c86e7 0x1a3429287a90706 0x11a41b987ed1002))) (q (q (w 0x11b4136828108ce 0xc2416d849f0c4e 0xdc60e3896d1802 0x4e40a7821908f5) (w 0x13a40bb817d03a2 0x9fc2e4859b06ea 0x2acc188855308d2 0x128c0ed846d0792)) (q (w 0x203416d8a9b093e 0x1fdc3c986ed05ce 0x71c1b88751100a 0xc4413f840e8433) (w 0x13942bb82b302fa 0xdd42ad855f09d6 0xe64233846907d6 0x127c25184a908da))))))) (q (q (q (q (q (q (w 0x206c3aa82e91022 0x71c10c88090de6 0xf4432b417d8a5e 0xe2439f8113139a) (w 0x11b423f84690d3e 0x24c3a88755061a 0x1d2c294873e838f 0x7ac08e865c8433)) (q (w 0xd74660860b1536 0x1a0c36883f70692 0x1dc46ce87a70d9e 0x592159c5290f4a) (w 0x18ac1fb834906ba 0xacc3c387eb0fda 0xb6c4c385730a5e 0x9fc1408c230432))) (q (q (w 0xb6c4c3862704fa 0x57c1c783890432 0xcd44b685731802 0xe2408e8db082bf) (w 0x1adc51c84690d26 0x127c2518a1508da 0x15fc0af875105b6 0x47624e817d038e)) (q (w 0xfec28181230781 0x11a444781c90812 0x135458a846b09f6 0x17b429487b30712) (w 0x71c08e88090ffe 0x12742bf896d02fa 0x27405b80b9052a 0x2e402582130096)))) (q (q (q (w 0x4765cf875a8173 0x2e20afc9251001 0x5bc13540b98b22 0x5141a4836d1422) (w 0x90c0d684ef1baa 0x89404883f705a2 0x11a41ce85e713ee 0xcd4541896d08ce)) (q (w 0xbea0b2c57f1a3a 0x6b404c82430206 0x31d204cc22505a2 0x164c4fb8099015a) (w 0x34744b68a4b0bce 0x2e40b2846d1506 0x266025809d016e 0x2bf412f85b1072d))) (q (q (w 0x1f1a056c41f0696 0x10e405641039ab2 0x12fc25b85930206 0x117c20484f30916) (w 0xcd40b2809907d6 0x2dc04e80b91a3a 0x2a0c68e83050afe 0x16442bf80b9016e)) (q (w 0x2b628183c08133 0x21fa05bc0e11469 0x344075888d04ca 0x1f54443862e8173) (w 0x347405c883f0ebe 0x26205cc5930562 0x26402580b901de 0x24c27b87428173))))) (q (q (q (q (w 0x5f6441888c82cb 0x2e40b28d1d107d 0x347436b41658096 0x71c2c98164838f) (w 0x2e410980b90096 0xb945ea40b98096 0x18dc316888f0d8e 0x59607480f501ee)) (q (w 0x71e3b7847f0d41 0x9966478ce105f1 0x128c6c183c913e5 0x39c1328c9100b6) (w 0x24c4ca405b8082 0x18ac09381a681cf 0x18b444786c70c4a 0x69e68e81279126))) (q (q (w 0x291c1b78573158d 0x17b417382e90612 0x16c07381a701c6 0x59410981651a3a) (w 0x26404e804b0172 0x21fc1f7834e80b7 0x340c446862d111e 0x15fc22980d1016e)) (q (w 0x1d7431487c2816f 0xbf421c87b501ca 0x16c0258593016e 0xb945d740b78132) (w 0x18dc316888f0d8e 0x114c05b80e901ea 0x16c2bf80990096 0x15fc2298098816f)))) (q (q (q (w 0x36451a40b980b6 0x12c05b80b902fa 0x2dc02582130132 0x3964558dd08173) (w 0x2512093ca83024d 0x1dac3b786a1038e 0x1b320b2ca830e72 0x29242e9417d85ca)) (q (w 0x1a7c29488f90d4e 0x33d20bec17d0d62 0x5f6541817d142a 0x20242948aa10f65) (w 0x38c6e7816502fa 0x114c0738127012a 0x2dc05c82130afe 0x16e04c804b00b6))) (q (q (w 0x57c29185290f55 0x10c01d83188133 0x16e2c8805a816f 0x1eca05cc3bd0721) (w 0x2fbc59d40e38b6e 0x43c073c0a50166 0x164c3e28a7b00d6 0x1c5431c87d71032)) (q (w 0x782093c59100b6 0x45c43586b917de 0x1db409380590226 0x16c31c87d70096) (w 0x2cfc55e88dc824f 0x16c3eb8639024e 0xc046a187d6824f 0x1c54295804b0eda)))))) (q (q (q (q (q (w 0x57e2c8805b100e 0x16ec54585291739 0x16c40385291032 0x57c5db87b10b22) (w 0x49e02d87d7024e 0x1db418088230bd9 0x201c38a852b0096 0x203a0afc59100b6)) (q (w 0x26f43a98b271532 0x2cfc403857f10ca 0x16c31c815f0b22 0x11f42f34127824e) (w 0x1db43cc84a51732 0x33820b2c00d0096 0x14a40b28753164e 0x57c5db87b1100e))) (q (q (w 0x49e2c8805b024e 0x1720afc37512ad 0x56c667405d87c2 0x7640b78b7882cb) (w 0x1d4146417d83ae 0x7860c882d0834f 0x84e00680f71679 0x996196832f0781)) (q (w 0x140213ec4a9143d 0x1522146c645097a 0xd6214ac4bd097e 0x1ac1f842b386ce) (w 0xc161fd88ac85f3 0x84a186c1e51ad5 0x26c4168432d8716 0xd765a0810e869f)))) (q (q (q (w 0x1c4a1b3cc0b1011 0x291418a436d94d2 0xdce139882a86e3 0x3f40cf81410ca1) (w 0x3ac07786308723 0xe660c88ad4872f 0xe763fa87910691 0x43a1e0c0a7114d)) (q (w 0x102606083f180e2 0x103e0c98c77066d 0x1c6a23ec3a909e5 0x147c405449d933a) (w 0x26c25044b79a4e 0x293227bc3d10943 0x26c24f45178136 0x154e0608b12893f))) (q (q (w 0x1ecc6168cab0ce1 0x26c67045778136 0x1d6c29487648b37 0x1e8429487ce8b3f) (w 0x172604d89d48b77 0x5a2f6cdc90fc5 0x26c6d4460780ae 0x18a604d8cee8c17)) (q (w 0x1da216cc2d919bd 0x2ffc32c462f90a2 0x19861808ab08c8b 0x19d611181870dc5) (w 0x1b363d186eb0fc1 0xb32148c09b0521 0x196233ac2cf0cea 0x21a44ba46d789ee))))) (q (q (q (q (w 0x1f2e0fe8cbc8ddb 0x1eca22bc09b08ad 0x1fa23f5c7a30be6 0x64409847f78bda) (w 0x76c1698b7c8fff 0x26c4fa483f8622 0x200c0a9873090a3 0x361c69a87e890cb)) (q (w 0x4ae09585a090d7 0x1232437c09b1945 0xc52441c5510792 0x347c3f1483f907e) (w 0x26ec39248878fce 0xdf61be810e9233 0x1bbe04d85bf0ddd 0x128a20fc09b083d))) (q (q (w 0x26c4c744a38136 0x116e04d845a924b 0x109a212c09b0849 0x26c21144278136) (w 0x117604d845c8847 0x1672210c09b0841 0x26c1da459d8136 0xede04d83b6876b)) (q (w 0xee21d9c09b0765 0x26c47d43b98136 0x24fe04d89c291f7 0x29024a2c09b1801) (w 0x26c0d449638136 0x6e04d801a8353 0x306a4c3c09b1459 0x26c65d49898136)))) (q (q (q (w 0x265604d8a26931f 0x345241dc09b1075 0x26c4fe49bb8136 0x275604d8d969387) (w 0x27624fac09b1b49 0x26c6e349d98136 0x23be04d88ee93ef 0x37ca4fec09b1525)) (q (w 0x26c50a4a018136 0x284604d8df69417 0x16a025c09b0095 0x26c430405b8136) (w 0x27604d809c90c3 0x272a29ac09b0a69 0x26c09349cb8136 0x4cc01081d88137))) (q (q (w 0x32ba093c22504c6 0x17cc40d4a158a46 0x286e24b88049433 0x289661582010351) (w 0x1092513c4750a2d 0xd2c2124a2d814e 0xefe0a983be946b 0xeca289c2050a25)) (q (w 0xdd41da4a4186ea 0x29361a88a2c9493 0x152a533c051092d 0xa645b84a698b56) (w 0x33b40ea4a7b853e 0xfbc2134a8b83a2 0x11d43774a9386a2 0x206c23f84f68ddf)))))))) (q (q (q (q (q (q (q (w 0x2a8623f84a09533 0x11b42504ab18d6e 0x2af623884f69577 0x1c4a563ca9b1035) (w 0xdd449f4ac98af6 0x2b360748c6e927f 0x18b257ec4330945 0x2d9a588c0b10156)) (q (w 0x206a14bc29d052e 0x17dc657429d8b92 0x2c665418cae962f 0x32ba593c52d195d) (w 0x16340254b3d9a06 0x2a5e0778a968097 0x2762548c00d1521 0xb9c65749d98602))) (q (q (w 0x1986172866096f3 0x276205cc39f0171 0xd944e94b998a42 0x294212436586d6) (w 0x34406e80ca973b 0x16c05f88bd0197 0x1ce42c9875d0bbe 0x2e7e2c6876d0126)) (q (w 0x2fc3108b5503b1 0x2e7c3b0426984d2 0x99c54b4b9f8ebe 0x18d457588df175f) (w 0x17ae1a885ea976f 0x179408780d110c1 0xee2430c0a508aa 0x17a44308bc380a2)))) (q (q (q (w 0xd4427083790762 0xf241d945eb8bd6 0x2f3e079846890c3 0x2ec05f8baf0d8d) (w 0x17c4ff88d4975f 0x16343b6805b000e 0x2ebc2ef810f129e 0x27fe21d849e929f)) (q (w 0x2ee25d7c15b108d 0x3cc3af87610876 0x19f25e9c0930e72 0x1da25e9cbd3022e) (w 0x2e5c32c4bd5924a 0x2b7e56f83c697e7 0x2ffe07a80911775 0xeda5bbc43d16ed))) (q (q (w 0xfbc2f543d387a6 0x302e02d876c9803 0xfbc2f58aeb0ecd 0x1d6c049873908aa) (w 0x96e12d82d08bd7 0x2b520e7cb0d039d 0x1d942f58a950326 0x238420b80930e72)) (q (w 0x27fc3b04b0d8ebe 0x22b4236867d0bbe 0x24c39c80ab0122 0x1dac2588b0c9827) (w 0x298c2c4800d000e 0x24c39c88e101d6 0x177c3ac89728963 0x127421e876d082e))))) (q (q (q (q (w 0x298c33e84b10eda 0x24c39c80eb11c2 0x25ce23887608963 0x2ac0858c130961) (w 0x42e05d808f0122 0x179422bc3ef08ad 0x1db2258c76706f2 0x1dac3b285891426)) (q (w 0x1d7c05289730962 0x2b843ad80b10cfa 0x238408586c70052 0x2eb400744b18ede) (w 0xb441118b0d9182 0x1ce40c887631827 0x23842588b1b0126 0x1ce4083810b0552))) (q (q (w 0xd545dd44b18126 0x8e4082845f0906 0x2410782f1059a 0x24c39c87590ec6) (w 0x7f45ea42398072 0xaa45d68bc70472 0x1ce40838b1b0d8e 0x49432c88e10126)) (q (w 0x41c58d86c70162 0x1d8447080930e72 0xe4c1a184008473 0x8e403f8add1776) (w 0x1d8421d89cb178e 0x19f401484170bbe 0x12c458d86c70162 0x23840498739020e)))) (q (q (q (w 0xfd449a42398216 0xf24515876097ab 0x19f447085df0966 0x306e08586c70162) (w 0x29420b811d084d 0x12c40838bbb07d6 0x64458644b19836 0x12c40c88c12961b)) (q (w 0xaa447087630472 0x24c39c81070216 0x2814111800e8473 0x2eb44608027025e) (w 0x64c4238acb14c6 0x238415481070472 0x24c39c87590ec6 0x12c62c882398216))) (q (q (w 0x8e40598b770cf9 0x2ddc1098d7096ef 0x2fc36380a5082e 0x24c39c82390216) (w 0x14da109c4b10ed6 0x1b1c4f08213008a 0x1ce411c810b017e 0x342c099410b8126)) (q (w 0xd7c0d682d1044a 0x253c3b0421381e6 0x42c0878071151e 0x24c39c80f3000a) (w 0x1d8211cc417000e 0x177c11c858d1816 0x33c1be42398b22 0x2e1c2d485ab05e2)))))) (q (q (q (q (q (w 0x1da45978b91005e 0x1bc47180511bea 0x2eec04580630cb2 0xaa447088bd00d2) (w 0x42c079810f0472 0xff42ca80930e72 0x298c0c381c91776 0x1a415482d1059a)) (q (w 0x105c3b288e1117a 0x1ce4079810f0472 0x2c2a017c10b0126 0x2b2c27a8101036a) (w 0x15fc4568bbb0326 0xaa40178229012e 0x238445e810f00d2 0x1ce4079810b0472))) (q (q (w 0xed2017c75f0126 0xf443b040cf8bd2 0x8e61ba80cf819e 0x13f43b789730c81) (w 0x23821afc5e50bbe 0xd7c47384f30c6a 0x1d9c01780930e72 0x8e4067802f06f2)) (q (w 0x2f8410586a0819f 0x177c08b81130ec2 0x29e44c1420b805e 0x30042f580050ece) (w 0x24c39c87650afe 0xec42aa802f0216 0x1446a686fb0473 0xec41058659019e)))) (q (q (q (w 0x105c5cf8594819f 0x165c01784550aaa 0x179c1218d0e8417 0x6ac350435f844a) (w 0x1c408780d101ba 0xbc08580930e72 0x82c47087611816 0x177c2cb80cf0eb6)) (q (w 0x2382067c02f07de 0x32c39c41ab8b1a 0x32e3b0802f0126 0x15fc11c80690bd5) (w 0x1d6c2aa802f0eca 0x42c0d580cb117a 0x29e2065c0cf0eda 0x2f4c36b40cf82b6))) (q (q (w 0x177c06e86a108e6 0x43c01780930e72 0x16243b541ab8216 0x424361420b8196) (w 0x23840c981ab0552 0x1d842c880930e72 0x1440318bf28357 0x42c08788e10473)) (q (w 0x6ac3b38761005e 0x1a820d5c0cb0ed6 0x24c39c80dd1772 0x1d8421c85910356) (w 0x1dac017820b0eda 0x10e45dc41ab8196 0x1dac2c4876d0ec2 0xbc06e86a10196))))) (q (q (q (q (w 0x2382017c0930e72 0x1d6c01788bd0b22 0x42c065876b0356 0x2cda065cc57005f) (w 0x1b1a085c4f50a1e 0x1d740d5c0c1017a 0xdf60f0820b805e 0x154c083858f1635)) (q (w 0x238404987390eb2 0x12c6017875d0186 0x1d7c57583790ecd 0x22f446f837508d6) (w 0x238447180970afe 0x12c408782a90452 0xed404987390196 0x238c031865907a2))) (q (q (w 0x1d842f4810f00a2 0x8a625880cb11c2 0x1d7c06e8b6d0d41 0x24c39c822901e6) (w 0x1d9c60e8aea8553 0x238446f83b10552 0x8a407984b10196 0x160a154c0930e72)) (q (w 0xd5c258c9c506ea 0x1a843af82a90eb6 0x3444f080dd01e6 0x1d7406588e10452) (w 0x1d840498739005e 0x1a84258875e8197 0x278406e80f306ae 0x1d84049873901a2)))) (q (q (q (w 0xbc3ae859311c2 0x2dec17881248453 0x12e416481b100fe 0x82c0c88d191212) (w 0x238c114810f016a 0x238404987390eb6 0xbc3ae80cb0b26 0x82c11c87608417)) (q (w 0xd3c3af8a630ece 0x1d74065859311c2 0x8a60498739005e 0x1ce4114837d021d) (w 0x32c2c988e10126 0x82a065c02f0eba 0x1a8423980d1092a 0x32c079875f01ba))) (q (q (w 0x8a63b080930e72 0x1d9c11cc4af15d5 0x32c07780f30452 0x164c470820b0762) (w 0x24c39c802f0eba 0x1dac21d8aa2805f 0x82e23a88ee8197 0x1002114c37917cd)) (q (w 0x2f1c08742a99672 0x3c0048c4286fb 0x140368b548963 0x2d520cdc19b033e) (w 0x12e60ce8a43000a 0x136c28185310691 0x1c6c64e867c8aa7 0x17ae1518a9c8b53))))))) (q (q (q (q (q (q (w 0x22f2320c63309e9 0x18d425646d781a2 0x29c38d44ad8ade 0x291424e46fb8cfa) (w 0x238e6bb8cae893b 0x1ab2473c06b19a9 0x222c3b0874502c6 0x25ce4458cae929f)) (q (w 0x6a24c1c5230fc1 0xe7c60f49e191c2 0x7e45bf4a4389e6 0x2d566c68808948b) (w 0x6125b6c193107d 0x32ba0c2c37f0702 0x26543da437f9a8e 0x2dde2c88ce48703))) (q (q (w 0xb3a5bfc6011575 0x11b424f4b9f85de 0x2cae595875c97a7 0x1a12179c2f31acd) (w 0xf6c2504be19646 0xbb40fa8b7c97e7 0xbb44614c01830e 0x30d43db4c1385d6)) (q (w 0x308e2d98cae9837 0x1232614c5b319e1 0x2aec4d34c338bfa 0x3cc08780b110fe) (w 0x15c3cf8c330f6a 0x1aa408b865f07b6 0x1c8c5f081111712 0xae42fe80510e06)))) (q (q (q (w 0x128423f87c6934f 0x1aa408d865f07b6 0x1d7455dc5fd022a 0x40c65749a7934e) (w 0x30ce60b868497c3 0x227a4d3c9a70f6d 0x1c0c391875d03ce 0x269c0e189a70236)) (q (w 0x1484439872302a6 0x8aa0e1c7bd0e06 0x7b409549a7812e 0x1f14268831503e2) (w 0x1ef43e180870b12 0x1474657824f04a6 0x306a095c2b10f7a 0x2ddc09541ed8866))) (q (q (w 0x222c15c87230f86 0x2c0a095c75d1812 0x2e2c54e41f18c66 0x64c0f881470282) (w 0x22dc15c81c30a5e 0x24dc4af8b3083e3 0x11ec3db495f8b5e 0x14f429d813906c2)) (q (w 0x250c2e8830f05c6 0x146c27f895f0ae2 0x1b4c3dc81f10f7e 0x22dc136888b0eea) (w 0x1c8c137827104ea 0x155408187c70eba 0xe0c63641398256 0x127c3da86a908da))))) (q (q (q (q (w 0x1edc3cf89d11416 0x4e4219844903da 0x1eec3bb82b90f8e 0x9cc34288b71116) (w 0x32ba09cc75d0e46 0x147465741ed8a36 0x1efc6bc81ec83e3 0x155409c877716da)) (q (w 0x222c604875d0256 0x1eda095c2b90386 0x4ae09581399576 0x26b20f6c51b1851) (w 0x16cc3e342e38bee 0x4e46048972861f 0x31da187c30f0a36 0x64c0e8852f0c66))) (q (q (w 0x4ac18787bf029e 0x2db2095c2b90386 0xc3c3df812b116e 0x4e44458c090eba) (w 0x4ae3bb82b90386 0x4e62a58cbf1721 0x1d4570864903ad 0xc3e2cb85948387)) (q (w 0x1edc2248bd10d09 0xa8c4f485430b5e 0x1eec3bb8b5309ea 0x32ba1b0ccdd03b6) (w 0x64c1b0447b8c1a 0xd863e287c108f6 0xdd43cf89050769 0x14427d83c9077a)))) (q (q (q (w 0x2a2c0ea8b2f0aa2 0x4ac3e0853b9832 0x19240c9847a8c93 0x222c604875d06c2) (w 0x40c09582b90e46 0xc82081c30f0f8a 0x61c5978a7b1826 0x14ec10087bb0326)) (q (w 0xc3c3e281030402 0x15fc09587c10572 0xc3e13d88788207 0x32ba1b0c2750c4d) (w 0x14ac5f0453b8a4e 0x40c38188730f7a 0x189e2f987b68207 0xaf2081c1030f8e))) (q (q (w 0x40a15ec5250b7e 0x13740df464999b2 0x4ac3e087c70c4e 0x188c30f41bf8eba) (w 0x1324043821b025a 0x21e0a9824f04a6 0x1aa43ae837b0f8d 0x40c0df8b7705e6)) (q (w 0x1bd2096c2d30572 0x1c8c09587c109ba 0x16842bc8086837f 0xac439181bf0a56) (w 0x1f1c31381030aaa 0xae426e87c5099e 0x308c09587c10f7a 0x4b460987bd0a56)))))) (q (q (q (q (q (w 0x4b615c87c70c4e 0x64c3df860d1845 0x189c15888bf1516 0xae409681a90f8e) (w 0x1384313847a825b 0x19220dfc7c70b66 0x1d7416987c70c4e 0x1bd4230412d825a)) (q (w 0x137434287b70f8a 0x4b46048c130232 0x4ac3e082b90e46 0x6fc3df412d899e) (w 0x86e0c982f6837f 0x29145be817314f6 0x3024439820111d6 0x4ac3e087bb0eee))) (q (q (w 0x1aa2127c12d0572 0x4543db8bef1416 0xbce3e386270232 0x197c1bd81130d51) (w 0x93c3e386271056 0x2df21bdc8b70eba 0xdec0d48a450436 0x4ac3e0877705e6)) (q (w 0x86e127812d0572 0x1ddc5be8193037d 0x6fe127812d0572 0x189c179c52b195d) (w 0x6fc381824f0f8e 0xb7c04341bf8f7a 0x1efc634870319b6 0x22dc0df85e10b66)))) (q (q (q (w 0x5cc3de83210eba 0xac439187770436 0xae43e381030aaa 0x21e127812d099e) (w 0x21c0dfc5890205 0x86e61187be810f 0x25ec16fc52b1091 0x230c11182cb02ee)) (q (w 0x1c8c1bd820508c3 0x4ac3e081030aaa 0x76c127812d0572 0x4b60df808702e2) (w 0x4b40d482011655 0x93c04381db037e 0x4ac3e087c70c4e 0x16240ac87c4810f))) (q (q (w 0x1f0439182010eba 0x4b60ed81030256 0x8241028c1308c1 0x1f0408185550e46) (w 0x21cc0ed82b90256 0x30ca0b8c12d0e06 0xc4c17286a90222 0x21cc0b8875d037f)) (q (w 0x189c39181db025a 0x189c0df412d8f8e 0x5c639187c7060e 0x1edc1c08b7f17a9) (w 0x1ddc2a883c907c6 0x6fe32f86270f76 0x1f0415c817103ca 0x21c3e381030256))))) (q (q (q (q (w 0x1c8c2958307025a 0x1f1c313821a82e3 0x2fbc5d288688437 0xbbc08f8a870642) (w 0x1284251847f0d52 0xf242a5821b0a1e 0x5c43ae87b70aa2 0x189c08187bb0eee)) (q (w 0xae409587c10f8e 0x14ac183812d010e 0xc340df41718e46 0x1aa40748a210eba) (w 0xf2425085c708fe 0x32bc2da87b50aa2 0x1f043e386270206 0x4b404382b90256))) (q (q (w 0x1edc391852b060e 0x3a60818a5302e2 0x299209ccd090271 0x15a41f9417181d6) (w 0x8c0b88a6310d2 0x4e40c981d103aa 0x1f043bb8103010e 0x3a4381812d0256)) (q (w 0x17bc39b40878572 0x13b41ad40e98e6a 0x12ec1998647136a 0x2c4a081c4af0c66) (w 0x4ae4238a63004e 0x1cdc096c5f31415 0x1c9c57781150d3a 0x1cda0dfc1190cf2)))) (q (q (q (w 0x2bbc24f821b8be6 0x93e39381190cf2 0x1cdc15cc2db0575 0x21c25784fb02ee) (w 0x8fa1bdc8990b7a 0x1c6c10088eb0a16 0xaec169873705b6 0x16f436c817709de)) (q (w 0x2ed4475423f9132 0xb4c16d871b0402 0x13f439b8c650ba2 0x21c257858f09ea) (w 0x22642de86d901d2 0xbcc37b423f847e 0x1cb436c80e9047e 0x8fe44c85bd0126))) (q (q (w 0x1c9a1c0c90f0641 0x184c33c85a30886 0x804632838104da 0xdec0bb871b0e6e) (w 0x3a439a858f09f6 0x21c2578bc90db2 0x3a611f88990b7a 0x3a40688acf1179)) (q (w 0x3a604384af09aa 0x30405e8b1b1169 0x644069423f8b1e 0x2a542c3893486f7) (w 0xe0603a8589095a 0x1cb418c852302bd 0x1ccc2dc82d102ee 0x2c4c45a80910702))))))))) (q (q (q (q (q (q (q (q (w 0x4ac397823f180e 0x2ba445e807506f6 0x16e44ab415f8e3e 0xe0639685230e66) (w 0x7f409284510ce9 0x21dc39b43e38e56 0x2f7424e83e30e62 0x1cb41c085890e6a)) (q (w 0x1c7c09581bf0e5e 0x1fc1e38375117a 0x28ac39341bf80ea 0xf2433c80871116) (w 0x93c573869c8703 0x10743928381022a 0x348c0bb81bf01fa 0x2c40148bc70966))) (q (q (w 0x1d445e899f0182 0x3cc30a41bf800a 0x287439b438180ea 0x1c9c38d867915de) (w 0x1c9407c81150222 0x211c0df8007000a 0x122438d43e380ea 0x15ac12343f39116)) (q (w 0x119415480a10ac6 0x2da418f83a71246 0xfcc100831d0232 0x2f5c34e835700fe) (w 0xf8c1c480df083a 0x75c42381db0e32 0x1d40df80070e56 0xb2c60e8c768143)))) (q (q (q (w 0xcdc57a8201063f 0x1408a80f90326 0x1c9a1f1c157000e 0x222c39283c9091a) (w 0x37434e841d07c6 0x2840158add037e 0x2bbc25143f380ea 0x3e408887270cf2)) (q (w 0xf241f1888b07e6 0x2840158add083a 0x1d40df8007000a 0x1cdc2e487268143) (w 0x3624049872d0a46 0xf8e050872f0e32 0x1cdc39386d50941 0x37434e83c915ce))) (q (q (w 0x6fc1f180f30e4a 0xdd4573845a87e7 0x1a742df83f30786 0xf8c07980dd0e4a) (w 0x6fc06880a10e5e 0x1d456a40a180ea 0x624217819a837f 0x6fc1c880411446)) (q (w 0x626050815f00ea 0x67c07e814102c1 0x1d40c483c7008a 0x1d456a80a102be) (w 0x2840df41898142 0x116c1ba8318837f 0xe463928473082e 0x1cc4396851d10dd))))) (q (q (q (q (w 0xe4436c80e90e6a 0x363c06887190126 0x36c34e815f01da 0x6240df8195116a) (w 0x36e39380750142 0x93a074c88b0945 0x1c94074811516d6 0x22f43938aad184a)) (q (w 0x1c7c39583c901b6 0x6fc0ca88b500ea 0x21a06dc0a10312 0x29405e8aad084a) (w 0x145a074c34b116a 0x1c9434e824f88e6 0x3a445e43918e4e 0x1c64393839101b2))) (q (q (w 0x2840ca88b502be 0xf0c1ba8bd7078a 0x6240df807501b6 0x21c5ee84248143) (w 0x3a62948cae81b7 0x16f4657415f8e5a 0x6fe1fe8bba8313 0x128c24f83d11549)) (q (w 0x114c58d43918436 0x1b2c38c872f15d6 0x45c32a83d10c52 0x1cb42bf86790a52) (w 0x1c8422a839115de 0x1554393821b0142 0x14a45208bce8723 0xf8e050872106a2)))) (q (q (q (w 0xf8c38c8ac50311 0x19541e888ed08da 0x19e42948119022e 0x2843908aef0e5a) (w 0xe4439287270436 0x28457187208313 0x6260c487270436 0x2c6c0958bff151d)) (q (w 0x57a1f1c0f3119e 0xf8c38c8ac50b7a 0x62432a811b00c6 0x1c8438f83910e4a) (w 0x1554393821b0142 0x29d438d415f882e 0x24c08b811b0cf2 0x7ac0f784d28313))) (q (q (w 0x46438d848902c6 0x128457784790cf2 0x62432a83d10946 0x1c7439480930922) (w 0x1cba0b1c21b0d82 0x1c945758473092a 0x1c9c0b1871901e6 0x1c8436c8735095e)) (q (w 0x43c06880050142 0x1bc0af80870182 0x2bbc1e889888313 0x44408986790caa) (w 0x1cd439381890d3a 0x284390815f0db2 0x19545778ae28313 0x86c08881130cf2)))))) (q (q (q (q (q (w 0x7be05087210e4e 0x11b423983050e49 0x22d408788810942 0x1c645748b1b047e) (w 0x6240f7869d02c6 0x57c04386d90e6a 0x28439081bb0aaa 0x36a0afc7270436)) (q (w 0x22045c4810f014a 0x1cbc0df87250d96 0x3407586c30326 0x163c2c487270376) (w 0x1c84399872d06a2 0x36e0af88990142 0x204089833d009d 0x22d40ab801d09be))) (q (q (w 0x80c0c881d70aa2 0x19543988d371332 0xf2444083d1079e 0x1c9c05087210376) (w 0x36c0af87330b12 0x1c9c10d89cc809f 0x1ccc2c785891172 0x36e0af80a10e42)) (q (w 0x1b8438d404f809e 0x1cc408b811b0cf2 0xf241e883cf0caa 0x162445c87350e4e) (w 0x28439087330b1e 0x13c38c809302be 0xf64464404f81b6 0x243465740a187aa)))) (q (q (q (w 0x35b411e883681b7 0xe5a0aac15b02aa 0x1c2406d415f82b6 0x1eb45c987d282c7) (w 0x22f43e080510426 0x202c0b18593021e 0x57c340857f09ea 0xbb40da81ad1116)) (q (w 0x200c0ad879102aa 0x56c3c884ca82ab 0x5560ad839702aa 0x74415381b11ad9) (w 0x58e0aa815f847a 0x8f414582ed1ad9 0x8f42c682ae8313 0x16c3f141898312))) (q (q (w 0x58c162810f00de 0x3240c48293102a 0x1bc0ec41638bbe 0x9ac11282c10c62) (w 0x58e46f815502c6 0x211c4018c5b1015 0x844112863100de 0x1f4c1f785e511be)) (q (w 0x164c3e081630986 0x6260aa85911026 0x6240f7cb8304d5 0x18c20b1c16302aa) (w 0x237c11282c71756 0x10f45f288168313 0x3242c68691102a 0x58c0c4826b04da))))) (q (q (q (q (w 0x164440985930f82 0x1bc423416382aa 0x16442c682110a7e 0x237c112863102aa) (w 0x9ac0af81ee8313 0x27da0aac1550312 0x16340aa8193121a 0x7820aac59102c6)) (q (w 0x2ec05f8631072e 0x1a4093415f82aa 0x1e440af826303b2 0x64412c412782aa) (w 0x49e09381550f22 0x5563a982750e71 0x283a0afc8e9195d 0x57a0b1ca97032e))) (q (q (w 0x16cc3ef85230b22 0x4542c488f10fc2 0x62448e845a8313 0x16fc1ba80d10fd2) (w 0x13a20f7c7e10f92 0x62448e85d5019a 0x26d43f48bd90bda 0xe5419e839f0746)) (q (w 0x148c2c483750fba 0x1f843e485bf0fbe 0xc745b940cd83de 0xb3c5ec8caf137e) (w 0x16240f780cd008a 0x16fc3ef85230b22 0x57a066c7e10f92 0x1f242df80cd1116)))) (q (q (q (w 0x1f843ef85230b22 0xb342c38466819b 0x57e2c485650ac6 0x1f7a0c4c5ab0641) (w 0x17c40f841ef8a46 0x8fe21e8a2c8427 0xa2e3a28a2b0cf5 0x127a153c50d0aa5)) (q (w 0x33f465742af8872 0xe461c48cfa858b 0x2eea1f1ca1b0f85 0xfce00680f51096) (w 0x10be102820916cd 0x74a228cbf70945 0xd444f841d382ae 0x7540b3884688c3))) (q (q (w 0x210439941678326 0xfe01f80b888f3 0x2e62ec85570301 0xeaa0c0ca71021d) (w 0x7e437143ab8896 0x87423b81d10897 0x12264148cae88f7 0x1932246c9070fbd)) (q (w 0x31ec21144918876 0x16c43494495893e 0xe941a644c98d2e 0xe96180802e869b) (w 0x134e69e8d4f113a 0x135644583a5195d 0x1f8a276c06b11fd 0x2764389450b92ba))))))) (q (q (q (q (q (q (w 0x1dba287c8130ed6 0x1d8228bc81703ce 0x2fa43f1453f96ba 0x134c24f45579072) (w 0x158e0c984f489a7 0x32ba2b2c5110fa5 0x20222bccd810132 0x29622d0c74b0b6e)) (q (w 0x9943b945a387de 0x5a44b88c8c8b57 0x46c10083a682d3 0x3b4449802b03ae) (w 0x11ac4e3846501e2 0xe9e03a89c50126 0x119633d8ddf1765 0xd5c04381190e8a))) (q (q (w 0x1d2458a80f11126 0xbfc01782490126 0x2bc445e45b98696 0x2ce42dc80f30232) (w 0x271458f8249074e 0xe9e03a82ff005e 0x4545ab84a10e89 0xbfc01785df0126)) (q (w 0x16e61d389af0792 0x12822e3c0290731 0x26bc1e485df123a 0xbfc0178115074e) (w 0x1f8458087e28bdb 0x75c42381db0402 0x177c0498ba90056 0x26bc1e489c500ea)))) (q (q (q (w 0x61c53d83208bdf 0x2a522f8c1d513f6 0x171c58e812b017a 0x17b42f788bd0052) (w 0x9244e283a70b72 0x1d458f82ff005e 0x27ec5fd8138874f 0x24d42458c071246)) (q (w 0x4ac56e8adf073e 0x301a2dccb1f00ea 0x122c49a45c7963e 0x7ec49186750552) (w 0x4ac56f839f0402 0x30401484b3178e 0x1d458f85c7000a 0xaa608381150236))) (q (q (w 0x75c4848bc71719 0xd141f445ed80ea 0x171c15484b30682 0x46c2f68201063a) (w 0x31cc3ec42a9820e 0x2a521f4c6ab0d0e 0x2c7c03a81070256 0xd1c47985b88257)) (q (w 0xe0c456848b067e 0x244538831d0256 0xaa4003800d017a 0xbc08a811b020e) (w 0x116c1f4410785fe 0x124c3f2412b8bca 0x4ac3e480cd0553 0xac0438847123a))))) (q (q (q (q (w 0x344124837506ae 0x8040c9831e819b 0x2b7c0c988c5063a 0x3cc0758b1d019a) (w 0x464083810f11be 0x2c7c17f802f022a 0x45452740cd80ea 0xe241c68893133e)) (q (w 0x26943aa41078126 0x1d3c0ed874507b6 0x1d340ff86570402 0x24c17f802f020e) (w 0x3041458086820f 0x293c3a288bd07b6 0x20cc1c481150232 0x41c0ec80451126))) (q (q (w 0x1d3c03a82490bbe 0xbc0ff86570402 0x1d0a083c09305fe 0x24c06880ed0b06) (w 0x2f46ef84a28257 0x464095c12b117a 0x4543a2869f07b6 0x1d3c1ba85df020e)) (q (w 0xbc0ff86570402 0x1d52083c09305fe 0x1d141e4869f1542 0x224c0158add022a) (w 0xbfc01785df0126 0x41c0ea804503ae 0x30bc2a8431f80ea 0xf6c1e2874f07d3)))) (q (q (q (w 0x195c34f812b0792 0x1d1408d81150232 0x33408381d7063e 0x24c03a83a706ea) (w 0xbfc01782490bbe 0x177c6ce84a0819b 0x1e8c08d8839022a 0x1eca083c2ff005e)) (q (w 0x1a9c6c985df1416 0xbc08c87a3022a 0x322c53d412b85fe 0x27ec03788eb0da2) (w 0x1e9c0958b2f0be2 0xbfc017820116e6 0x4ae08380930e7e 0x25c24588ad15d5))) (q (q (w 0x298c48883a9183a 0x4242a8854b0da2 0x7440ea8a8b0046 0x8045b9812b0326) (w 0x1cfc08d8115020e 0xbc1248093019a 0xf7408140cd85fe 0x5d2081c33d12d6)) (q (w 0x2b41a48551185e 0x282c34d40ad8a06 0xbfc0178707022a 0x87a083c5df060e) (w 0x162c38a827b06da 0x92464286770b1e 0x41c38b412b860e 0x4ac043843b060e)))))) (q (q (q (q (q (w 0x9243838c850cee 0x12a066c0cd060e 0x163404d41078bbe 0x164c47787028257) (w 0x1c4c38b84750bca 0x1c1406e869b0b22 0x1be437b80d101e6 0x273c68641758126)) (q (w 0x1be42aa832d0e0a 0x297406187030126 0x87e37b8b630dee 0x353c2c6805b0e29) (w 0x177c10f810f00e2 0xd7c4ac421f8dee 0x2cc511810f00e2 0x5d4083821f0222))) (q (q (w 0x1be437b87010dfe 0x32120bac0cd0126 0x87e1d285df0096 0x1cda083c1070749) (w 0x1c9c577869d15f2 0xe9408a821f0cf2 0x41e0668175020e 0x14444eb80a50dad)) (q (w 0x5d62f2843b07de 0x33608380cd009d 0x188210fc0cf108d 0x1d458f80c3050a) (w 0x1d458f8268863f 0x64429b42698186 0x2c3c276435f81de 0x33431080ef0322)))) (q (q (q (w 0xdb60838075163e 0xe9e03a8b1f1199 0x377c1d388f71389 0x2cc1b6874507ca) (w 0x33404980a50186 0x1405b436d820e 0xe9e2a2820e816f 0xe0411684f30286)) (q (w 0x75c07e8ba717ae 0x1c0ad8a4f188e 0x163431a875300b6 0x32408880b70b22) (w 0x1d445e85df0126 0x5d4238875487bb 0x37c3a185910ea2 0xf941ee81250cf6))) (q (q (w 0x164c0498745117a 0x3241638c4682eb 0x2c74092815b1a46 0x5d446f80eb01ba) (w 0x2c7c066836d117a 0x177c025810700ea 0x1fc4f94175819a 0x164c6ef436d9522)) (q (w 0x2ea434f87431772 0x24c0ad8a7917da 0x2ea42c6809c87bb 0x127a249c5df0126) (w 0x16341c08bef123a 0x1d445e83dd0bbe 0xe2407c4381963e 0x30343f2419b8336))))) (q (q (q (q (w 0x16441c087b70f92 0x764068819b01e6 0xdd41ee8493000e 0xd5c58f8075117a) (w 0x26bc56e88bd0926 0x45c0fb807f0406 0x9a445e836d0226 0xf740eb419b963e)) (q (w 0x22f408b81130336 0x2c7c03a817504d2 0x1eca0bac0cd020e 0x1a0c3d8843d17ca) (w 0x311c13680c90b1a 0x7642c882c70f5e 0x1dcc0758b1d02b6 0x24c39f85930f3e))) (q (q (w 0x43c0ba8107019a 0x1ec402d88a28337 0x177c0cd806f0b1a 0x33408381750376) (w 0x5d439f810711be 0xd7c39f419b8126 0x2fc05d86d10126 0x5d408380cd0336)) (q (w 0xf12083ccaf019b 0x12a0bac3c7073e 0x1144e5404b97b2 0x7de21c84a28337) (w 0xd3a134cbf90f61 0x3dc316434f81e6 0x1764186435f81ea 0xdb626e8550861b)))) (q (q (q (w 0x1bc1c0c0bf021d 0x203a249c0f307bb 0x12fc6af44ed8b1a 0x16e621c88788b07) (w 0x171e39c85c10ecd 0x34722f6c5911a39 0x16cc64445ef8b12 0x17c60dd861103f6)) (q (w 0x184632185b3111d 0x18ea25bc3b1096d 0x44548461381de 0xb7e18382de8c2b) (w 0xf4a2fec5fd17e5 0x2e5c06643d38a3e 0x188e42b80cc8c3f 0x24ea313c52b1665))) (q (q (w 0x147443846298126 0x16e2fc805a8c77 0x6fa2fcc5ff0cc1 0x16344f541bf801a) (w 0xeae61583aa8bff 0xd6a324c2951369 0x284c066426584ca 0x1986295892c86b7)) (q (w 0x12c2342c88b1815 0x4a430c414d829a 0x12c660280cc8253 0x352a30cc0ef1619) (w 0x340b143018602 0x14d6300853482c7 0x1806185888b0625 0x21d202dc59700b5)))))))) (q (q (q (q (q (q (w 0xc1c33045f78bee 0xe4600883908cc3 0x1862360c0f71bb9 0xbc4b9461980d2) (w 0x42e0c9810a8da7 0x279236acd330e5d 0x57c2b746d79b4e 0x1b660398cbc82bf)) (q (w 0x34744d889a312e9 0x360467f80f305a2 0x1a5c584876e8dc3 0x1be60588baa8deb) (w 0x33fc07981910c22 0x34c43f446ff9b02 0x16cc18887668e03 0x17942ec899d0dea))) (q (q (w 0x24d42c384ac8623 0x3cc4b6892b1a3a 0x17bc3708cff1b02 0x203c2d9881c8b0f) (w 0x17640cd89748deb 0x360467f80f305a2 0x21c2f786f50872 0x66e38085ed0dc2)) (q (w 0x1bc17585f106f9 0x64437f86110622 0x17bc2c383fd0336 0x24ac16882d3035a) (w 0x360467f86d501e6 0x190a0cdc5ed1a3a 0xc4607588d90b7e 0x74a1bec5bf1001)))) (q (q (q (w 0x170439d41d380de 0xccc2b745878f16 0x16fc3c644ad895a 0x3dc0f045f18ef6) (w 0x1cc44f2872683c3 0x1bfe06882ba8dc3 0x12a384c0d70d59 0x17246d3404b8b1a)) (q (w 0x16dc3a2471f8946 0x79433147238fd2 0x128c618849e8e4b 0x369c23886868e53) (w 0x105c25184a10876 0x1e4663b81d48eef 0x1cda3dcc5b50e6d 0x1fa440e86970956))) (q (q (w 0x20ce0c58c188f77 0x1e8c3f087f70579 0x55438c42bd8f92 0x1fde41a887882ab) (w 0x196e1da865b17d1 0x165c3a18d950d91 0x205441a89888b2f 0x1eb41348682906f)) (q (w 0x1f242da87e884d3 0x1a7c17287549073 0x1ee4450484991f2 0x112a3dccb5502a6) (w 0x14a4403444b83fa 0x163c68148578f62 0x54c1be88a090e3 0x340c0cd82271232))))) (q (q (q (q (w 0x2d14235422790b2 0x160c27d437d88d2 0x3b4363485989e6 0x12843b0487381e2) (w 0x291c369487588da 0x1dba369c5b309c2 0x3cc2e38a470b92 0x268243bc761005e)) (q (w 0x220603a83c30966 0x1b4e3b386d30edd 0x21d243bc8771322 0x21dc5eb88430792) (w 0x1b4a43ac0751116 0x1b1c45e8029083a 0x1b4e43a80751672 0x5bc0518afd003d))) (q (q (w 0x222c491820f0286 0x15fa00fc7610792 0x151428184f307ea 0x2e9c03f8125003e) (w 0xd5c01581d701fa 0x118c4408827078e 0x37c43980f110ea 0x1d8c3ac80f301da)) (q (w 0x3134369401f80ea 0x1d43b18759003e 0x28e293859a803f 0x1d92369c5550afd) (w 0x21de3b488758a3a 0x211c075802b1719 0x15861dd85609103 0x227638c85bd0e65)))) (q (q (q (w 0x1dba450caaf0e6d 0x12c04348a38b6e 0x16dc33d43e587ca 0xf3c3ad48ad8d2e) (w 0x38c39f48b78ed2 0x1e742db873c81c7 0xdb60fe836c8e7b 0x1cfe32b85b70ce1)) (q (w 0x200a45cc5891505 0x279a24bc7ad092e 0x347465748bf82ee 0x1fb628e87ec9193) (w 0x2b7a466c5290d05 0x35c22d48ed800a 0x9f61a8827c91e3 0x23de34382730ebd))) (q (q (w 0x23e635c81130cdd 0x64c199832f09f5 0x198c23f8d2491ff 0x16cc29285c8920b) (w 0xa6c47549078cc6 0xdb421d89fb0cbe 0x12841e489f5093e 0x195c10081190c9a)) (q (w 0x12c48380931406 0x11fc2f983b10cca 0x19b2326c9050cc6 0xde42d9859108ae) (w 0x11d45df85930cbe 0x115c44586ea88af 0x5e430444578c9a 0x5e6137827103ba)))))) (q (q (q (q (q (w 0x77668e82230335 0x173a111c343054d 0xac47642a78be6 0x173e03a81d915aa) (w 0xd9642983650691 0x20b2304c4af09f5 0x3b44c8465f8a56 0x19963ad88d507fa)) (q (w 0x17840288ba1076d 0x1bae3b0865907a2 0x214e43489dd02bd 0xff442988a30e71) (w 0x17c02c86c710e6 0x32ba02cc7590dd6 0x1bae017888b0b3e 0x19923acc6650762))) (q (q (w 0x298a02cc75900b2 0x228c657466590d2 0x1ce43acc02f1116 0x21ce221887890a7) (w 0x1dac451c5b10edd 0xbcc3b248d58b1e 0x222c46a8cae91db 0x23563b2852b005e)) (q (w 0x2b92482c2eb1ac5 0x7dc3b6490785d6 0x291c65749099116 0x1d9c2e380a2921f) (w 0x2622051c7391116 0x12c05145c78872 0x28c0b281a88147 0x12c36383b1019a)))) (q (q (q (w 0x24b605f83f08147 0xfbc62a493b81a2 0x1d7c2e1893b08ba 0x12c36383750712) (w 0x1644065445d8146 0x3e4088867d0ec2 0x2fc4e288bd0696 0x1174025875f0d8e)) (q (w 0x21dc31a85608197 0x32c5eb841d195e 0x75c44583b1019a 0x12c363807302b6) (w 0x32e02588f50146 0x23b222ec6351b65 0xec406681a91116 0x117402585c30096))) (q (q (w 0x2eba051c0a30196 0x228c65740cb80e6 0x1dac44587650a56 0x33406581a90b22) (w 0x1d7405186c70762 0x347448740a38096 0xec406680a30b22 0x24b2051c04b1116)) (q (w 0x1234582445d81e6 0x1ac22e1c7e30fc2 0x107a31ac80905ca 0x10e46dd441f8872) (w 0x1b1e3e788070fbe 0x222c06680cb01b5 0xec42c88d030096 0x222c066848908ba))))) (q (q (q (q (w 0x164422e8d030096 0x1b1c3de40db8762 0x1226025888b0a56 0x1ef440381f70fbd) (w 0x3342448cae83ef 0x1644681804b1116 0x6a42c6845d0762 0x92244c3b1019a)) (q (w 0x26246534025851a 0x9ac10e8c49131a 0x12c445831504da 0xa41aa80250792) (w 0x76c0fe80cb15be 0x61c06d807303ae 0x1174244815b1a46 0x33400280070146))) (q (q (w 0x1352012c58d0762 0x844c540cb9052 0x10ec179868c8043 0x164411640db87ca) (w 0x140b2422d84d6 0xa360f3850482cb 0x2a0a179c5930049 0x1a5a179c2f30b22)) (q (w 0x1f921aac6870b6a 0x208c02d87e90b62 0xbce2c882f30b1a 0x236048808d1321) (w 0xe6222ec5f31021 0x13521ccc00500da 0x13dc32744899a8e 0x1b1e0a189b28a0b)))) (q (q (q (w 0x5822e6c5cd093d 0x7600e816b00b6 0x5ae05d80bf0c6d 0x175231bcdf909e9) (w 0x2ad2299c5f30a66 0x1d7660386190322 0x1f7a15fc177057d 0x13c47048a39b5a)) (q (w 0x23a455e8bbe91c3 0x134c6a748e98226 0x1d12269c1110bbe 0x177c0898657157a) (w 0x313a476c093019a 0x2942c68bef0136 0x644340811111ba 0x164c06e85df000a))) (w 0x11bb 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,14942159955973048975366),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(13,98531217830747915955060808),(14,91818415824993),(15,986402130733948992),(16,114363102060679),(18,963884132261617799),(22,891813343278465159),(23,12885426239),(27,170159960956085298622668619511475581870094),(28,111611974123661),(31,119860794843279),(37,1581239),(38,100615448510550),(39,12215246902),(44,8966176086144683466816),(45,100614307520609),(46,1085487920612253835),(67,14362787926),(70,1058466322848080019),(73,516155),(76,15705161839),(77,9150409303963135377505),(78,9150666025084814098529),(79,8707921672960638042284),(80,117269494288329120636485649),(81,7896138809285666750528),(86,328070089010047953694159316127429619482793),(87,7932973744041330139274),(91,117661636976779),(92,37178933583177474428526617),(100,12416393279),(101,1080969475363127343),(102,639039),(103,56524034363536645691654207),(105,819751350858604686),(106,2398355982998258786326),(109,4340896214819975693518239359811631),(113,113262180917326),(114,581900130890490747562029564038),(115,74961296846812309174837335),(116,576527829425578046),(126,8633913992245169733770),(129,132506923425997),(131,70376932360270),(133,8670987630975357657242),(142,963883582840430656),(145,8892294528210826559622),(147,1080966727188471920),(148,262473513392659557448776220682),(149,824243403197775969),(150,68725987016733),(151,873790146729820294),(152,873792345753075846),(153,873796743799586950),(154,124804368777350),(156,72846414752949682574852271),(157,873791246241448070),(158,873793445264703622),(159,873797843311214726),(166,8412526041763293757582),(170,9150449853955188408377),(172,66524816007216),(174,932356185352691847),(175,73450582456313818746601626),(176,100066833784966),(177,8929282580404407320715),(178,8634008573885799587975),(179,1058448728514699406),(180,68915671633577930871070874),(181,824244503850336284),(184,7158178970498392998043),(186,113813212414094),(188,528136512374640449199211136474513553014818),(189,2170465435547780508135207559380998),(190,68915671633582329186009230),(192,846779544618819726),(193,247605539200129040543652315146),(194,262466865186225998015146319882),(196,1121524413273440432),(204,797205861105492048),(205,15704932475),(206,1053937981860438154),(207,1053944578930204810),(208,1053944579064422538),(211,932341339932147846),(212,11677450286),(213,968379483135492160),(217,1080993117078151307),(219,130302598029450),(220,74960337634145321691955320),(223,8966171582545995710611),(225,614088990243160709035369816202),(226,5276264235127957438502),(227,864776896872423488),(231,475426103435285418582207594638),(233,792729753094529159),(238,128655411290235),(239,8670996655769483075738),(240,986391134678147211),(241,1116976274834137143),(244,73148129640476875603099762),(246,68727060914238),(247,7449960544),(248,576527830096863294),(251,1117010363922825296),(259,8892357563211104788625),(261,37783433386475137605541914),(265,563017031214751806),(268,113262180819002),(269,100064215965750),(271,71031291808897980530016319),(273,616566986015747811327707029698),(275,1053962167826898983),(276,36876480731318336772235290),(277,1089971177462849682),(278,56221839838157080735432850),(280,981902374631907408),(282,1085473625216540847),(284,71032435651162783511601290),(285,1103507265045233832),(287,544983388365709337),(289,467997858884264306003884032134),(295,436899196600541213),(300,873798944500670602),(301,842274847426166938),(303,113258019872839),(304,14351864145614343323654),(306,963884683359764680),(308,74962256181087480773615663),(318,36574249303445074409611343),(321,1080944184179867759),(322,1058463574069207179),(323,9150287705671201398812),(325,6862873412937896820794),(326,4169432588351288385583),(327,510089329938044392780948045871),(328,74961444524348241983045729),(330,16175112400),(331,8929093428119875035250),(333,14429921343),(334,8928773633509507735614),(337,102816753819818),(338,1080963977804906559),(339,4612235521360850067548),(340,8928656527823293046858),(342,1116994424628682904),(343,576527279267217495),(345,128106930692230),(346,37178933357983199677308966),(347,549472143847866410),(348,4612235493320014774298),(349,549472143847800858),(350,8855491117553982111786),(351,770182610449481754),(354,73148646090723461310595134),(364,576496490391207965),(367,463901001410535466),(369,4464634545523806101529),(371,133056611369071),(372,15704490095),(377,13893034107),(379,9150670556724806910120),(380,129206576603275),(382,117656066662489),(384,74960116079538558556667951),(385,869298644415053996),(386,990912328974688403),(388,128655343607866),(390,553978492321390609),(391,4464634536726706446361),(392,8633918484847801712763),(396,963884133267914886),(399,1058459724167897239),(406,8929210537655454359691),(410,1085496717980950733),(411,1058448728581857422),(412,8855495604659660652719),(413,9150512881256066572303),(422,111611974221965),(423,986406528444940463),(425,297140974714950986839901093940),(426,119856968982552),(428,113263121064070),(429,4464575984432314523670),(430,7896026203352466571403),(431,8929210522808557289586),(432,544971293200973879),(434,71032804604064704868483266),(435,36876702128282065955201053),(436,9150670556727290233035),(438,1121528812326477993),(439,128653330341916),(440,74960116115567355575648304),(441,4722659247085148381201),(443,7084360467906450227263),(445,6899902034916955766923),(446,8929210537655118545042),(447,8855364967280755064879),(448,100615649869959),(451,8929282601847367581901),(456,8670996659618042208395),(457,1053955576194228362),(458,1053962173263995018),(459,1080966725309087856),(460,932347939418136715),(461,1427417854162500322854617336213607913999630402),(462,1080980472493310064),(464,120410617782426),(466,12885418031),(467,71636566415978035972210832),(469,1085489020795371696),(471,1080969473349263407),(473,495439944778072134),(474,495439944778072078),(475,495439944778039310),(476,495439394686681102),(479,31133049881313591041581081),(480,4243142982560129671193),(489,508950193299922958),(494,100617059254407),(497,8929187964673212407822),(498,14362820694),(500,8892267501664119160999),(502,96768767614991),(504,113809789468807),(505,8634062628076712738963),(511,981902380739747986),(512,1089988771796639890),(513,1089990970954113170),(516,118211392782471),(519,8855495625550381572238),(521,134706416558269),(522,614091407615175588478832771220),(524,420946161502607978513719509047),(525,837722863112486970),(526,1058466322848465038),(527,544988887064920134),(528,396364601467912214),(529,48384350765078),(530,48384350666774),(531,47834259308566),(532,517946396499173414),(535,8929309605300572397682),(538,136129065463174158265326177157794008154129),(539,576496490122649617),(546,8412692696941886718105),(547,16711041110),(548,9187505488733100589209),(549,8892357563211104788655),(550,136354006221005),(551,136354006220952),(552,73145620473406903749894224),(553,129207784136843),(555,43525941674080270886871056),(556,13825335392),(557,549489738181591066),(558,128651518361697),(560,3800466176182080430105),(562,529894557473001933318461538359),(571,1085468127255675049),(572,73146727507738756750254118),(573,596756014607177867081553363110),(574,1058470171273437386),(577,8412710713539151020189),(578,1080993118353596618),(579,14832844956),(580,1080977173152481327),(582,128650578780256),(583,74961001577306092464775255),(584,5608458770086332391440),(585,986391135013691527),(586,66194370797589734380724246),(587,8855364958482313379854),(588,752161617823416390),(590,1116998272919207993),(591,70375254491224),(592,70375254491216),(593,70375254458448),(594,842274297670394003),(595,1022377595532795942),(597,544999333096251417),(598,74962403921718345767469234),(599,1859799),(600,481935193411149850),(601,936862533691826311),(602,2454431560583041301546289728946210),(603,131957099716687),(604,8634040110627459268779),(609,120409141239978),(612,133051108515864),(613,58639839069354977142194310),(617,7896071250344191688767),(618,105561304449071),(619,1094495119531794579),(620,5387070839945555566680),(621,1121528814205788361),(623,136355079848104),(625,133048558280751),(627,73146948904731627220058258),(630,128655142355050),(635,576514084792033297),(640,1085496168627699915),(641,8892357580805304344770),(642,47153420203777850956439580),(643,2535581007851665260734022372622370),(644,277331515939561726010775109666),(645,1080981568514555993),(647,73148867388627239809466478),(648,4243188036150737166358),(649,75264524556531677361873069),(650,8855495625552529318035),(651,1080969472007086127),(652,131957301805228),(664,1058463574136578253),(665,309521886228307428464094838833),(666,36876406899304394916347960),(667,842273747041992855),(668,13825441903),(669,576527829693874223),(671,864776898751496253),(672,132505044328583),(681,5050916749743495842771508758438082),(683,131955220938833),(688,72846451619424479909306545),(689,1062978719843836079),(690,594277109557407122685283721238),(691,4722659250933976137753),(699,62264992930953464291868719),(700,1053955574985654334),(701,62126769504303),(703,1982691),(705,130304208887976),(706,134706416484532),(707,128655343706179),(715,65893320042408580932706362),(716,36876702128283715625492562),(717,70376932360251),(718,299615645720186729164557500464),(719,113262583472192),(720,12483256422),(721,4243233078744281964594),(724,475423986818706656885985697856),(725,13960241230),(732,544999333096513592),(733,119860592762970),(737,1080992561147674698),(739,66526963753040),(740,563017031013376062),(742,4722929497151007031357),(743,8634058125026505646250),(750,113809789468817),(753,553996086655246361),(755,58639839069354975732777094),(757,8929070911222122463402),(758,15704973435),(759,16712024187),(760,128657491779707),(762,68723839295544),(763,544997684231733304),(764,563012080190742557),(765,517972787932512298),(766,62128917282833),(767,1121499673859096746),(768,35738289143856),(769,118205889552480),(770,8892393606303452627088),(771,44131105699797614385815567),(772,129207046324394),(773,74962256181087484129321052),(774,128657222656086),(775,3187015),(776,1053922586415644795),(777,102814740168732),(778,96768768565387),(779,132506990485703),(780,1026923531458699403),(782,436884901942657053),(783,3948040130969706045454),(784,7158160955548516860042),(785,53332220043281),(786,80273610948675),(787,468430990793433135),(788,481917598876090382),(789,80273610948710),(790,1089951383434608754),(791,8855301932278463569979),(792,1080944184179867760),(793,2040035),(794,85768752603197),(795,1080993118353334442),(796,1116972981198831736),(797,544997684231585830),(798,130305953980587),(799,277331515939597768003812868140),(800,136905037275306),(801,1053922586415644778),(802,475412501027287136226008105008),(803,1917155),(804,1117025214578426056),(805,116009685147786),(806,477888381105830866381948821520),(808,109413622153383),(813,62264992881413867182833678),(815,463924642386993199),(816,463901001343385614),(818,601709890642776143012215996550),(826,73450656103665879947215002),(832,1094477526070542490),(834,9150449852302700060736),(844,7896143326083057836171),(850,62266099870727869073277062),(855,128657491091546),(862,131949650665584),(863,16242204871),(864,8929210537654111821963),(865,1094477525197996179),(866,8892199940523017183388),(867,1080969475833340048),(868,68725987041368),(869,3948067152569081397327),(870,8634004038394495852606),(872,927821796849270862),(873,1859699),(874,128655075270710),(875,7895891078868353425487),(876,932341891634372743),(878,4501523521823851372599),(880,1080963972033273910),(881,1026919683100868776),(882,510089935692546072168654520454),(883,1116995522328051832),(885,113262583562304),(886,601709588411321238805166506118),(887,4612167953620799184925),(888,517972787932479526),(890,136355146326136),(892,96217603448967),(893,7084369463005371957271),(895,698125016478736426),(896,15704481888),(900,702614324535320603),(904,1080969475363045439),(911,529884280718204096069298159678),(913,12483256416),(914,648571127261962287),(916,7600761199083632992344),(926,13087752315),(927,102264246067216),(928,136347697217651),(940,105560498765883),(942,564559297716255213043665952902),(955,8043465033655979270224),(968,8855495625549576224910),(988,981884782579671079),(989,1116992773347573876),(997,1085463728806281351),(1013,13825482830),(1014,15368855663),(1015,70730204155666248579407886),(1019,614090800643080691842254905400),(1023,7158178969948368552070),(1039,100615448510488),(1040,4169428084752130891850),(1041,136355683197048),(1042,8043428996612623147089),(1043,113813011112078),(1044,16107552879),(1045,576496490189807633),(1046,4058747620858488348719),(1047,136347026006112),(1048,136349643227225),(1049,8670789466544439402664),(1050,1117024659184681049),(1051,9150666008040907219024),(1052,14630740064),(1053,576521231550365755),(1054,1080943082252017745),(1055,480377258981920638682880524344),(1056,806210858115325990),(1057,1058466873409683663),(1058,581900735574752482063663251626),(1059,1058448728514674830),(1060,102265050898493),(1061,1053958323832209555),(1062,508942496181977135),(1063,8855419025868775497821),(1064,927811900170289199),(1065,105565599416384),(1066,963872582959571002),(1067,136353267253359),(1068,1058470170803470504),(1069,102266795728959),(1070,16107036779),(1071,563003284097818672),(1072,941312800562167878),(1073,102266258858047),(1074,1080963973643624487),(1075,436896998114123801),(1076,8965991420966902775942),(1077,1966209),(1078,8929151952371149299727),(1079,549505682375450686),(1080,14631493755),(1081,544999333096259609),(1082,105560700477504),(1083,131954281144384),(1084,544999333096521784),(1085,34156212967058508525740046),(1086,581900129672843494267743715462),(1087,963850593868234838),(1088,581891969423525055727873900622),(1089,72846340713735518679687197),(1090,576496490458341424),(1091,9150665977251427180591),(1092,14631256187),(1093,1572993),(1094,981864992377716826),(1095,80273610948732),(1096,80273610948704),(1097,837749804301860922),(1098,131954348769326),(1099,968387732895555719),(1100,7651115062),(1101,657604169670852686),(1102,1089973376619864118),(1103,463901001410535438),(1104,102266796204086),(1105,83569729544279),(1106,833200019615301654),(1107,517946396499173398),(1108,986394433817034909),(1109,14765744323),(1110,102264782938136),(1111,130303873360014),(1112,103915594293390),(1113,4243030392569378160662),(1114,819735405792378934),(1115,8855365002463449587776),(1116,16711630971),(1117,1116998272918749241),(1118,113811198787734),(1119,770174366729855055),(1120,96218677321870),(1121,963869287847886934),(1122,113811266068650),(1123,563016481593065532),(1124,1089999761274945598),(1125,98967590600828),(1126,927825093571960856),(1127,120409073827982),(1128,1080959577744744497),(1129,8043618165941666365563),(1130,118210385412143),(1131,8053997654),(1132,102814740168794),(1133,1058448728581857446),(1134,65893357075535807007252543),(1135,102816082477195),(1136,105565330595894),(1137,8929278076251399897150),(1138,16107815023),(1139,120410483581067),(1140,475423987003232659811399753791),(1141,1085473625686343855),(1142,837755850743046207),(1143,4501523518525920698394),(1144,4501419935183594283037),(1145,117661167575174),(1147,8043645190834743615543),(1148,136347495137296),(1149,563013182722416702),(1150,837755299443515453),(1151,129205704024239),(1152,783712101432008750),(1153,7084333430913241235519),(1154,1094480824873951386),(1155,1094480824873951402),(1156,9150449805020545810496),(1157,1085495067035623600),(1158,16108044399),(1160,117112015798416),(1161,132505715417264),(1162,8855414550312466382990),(1163,131957100232815),(1164,1053962171786944566),(1165,128654538301536),(1166,14631010397),(1167,129206173802669),(1168,4722911454161839267857),(1169,131955691233424),(1170,62128917250065),(1171,594282251329500161835642519694),(1172,4464503913093844484121),(1173,120409141239986),(1174,113811735658631),(1175,136345884762167),(1176,7157994304219489812526),(1177,986400482137440410),(1178,120960977617083),(1179,8053899350),(1180,52896777140706607834316860),(1182,517946946456313882),(1183,914299450007707730),(1184,986406529451376782),(1186,563016481593212990),(1187,4464391319253728567318),(1188,16107036768),(1189,8892375592454631850127),(1190,119857237205085),(1191,7084387479603508658232),(1192,103915594293383),(1193,8892384587557446713513),(1194,1085496166949920910),(1195,36876480744837932821069866),(1197,8892294527661272064134),(1198,8855401009271242760281),(1200,846779546565034131),(1201,68725986951197),(1202,851250702679785520),(1203,120409074057386),(1204,770182610516664370),(1206,14698438810),(1207,4612194984015663169596),(1208,102816753819802),(1209,105561304449086),(1210,8633918497494601515146),(1211,72846414667387885986349200),(1212,8892384613398050373804),(1213,7651246166),(1214,869297544030929050),(1215,1049399193229869126),(1216,3210012722792375926809),(1217,128650310377568),(1218,1085495067505336495),(1219,563003285641371677),(1222,9150548929847785488473),(1223,414381198463688730),(1224,1058466323049865370),(1225,133053390217312),(1226,576529479162880062),(1227,563010433071145022),(1228,132502896590993),(1229,113813011087495),(1231,113810661916807),(1234,563012083009585200),(1235,1089987120515678387),(1236,7084252354570109820987),(1237,544999334170386488),(1239,114363102478511),(1240,986406528444915883),(1243,4612235524110098907218),(1244,1116998273120706712),(1245,5839020054),(1246,1058470171944280203),(1247,100067235856447),(1248,8670811988390866796691),(1249,576527829694013502),(1250,113813011087535),(1251,120410617757883),(1252,96217401974833),(1253,8080583716080498516056),(1255,783709904019308590),(1257,1058466322915647686),(1258,74961001559291693955293276),(1261,8670992143371883397274),(1263,1085497268139204777),(1264,105565331505198),(1265,563012083009732682),(1266,62128917250127),(1267,481939042305957930),(1268,134702725243050),(1270,36574249303446723945619494),(1271,4464621029226963206169),(1272,436896997308817433),(1274,74961001559291693955293275),(1276,114363102445713),(1277,68915893012529460567990440),(1278,4058765631409378418702),(1279,576514084792098841),(1280,8043298378478862852118),(1281,819750799357239312),(1282,1089975025887764626),(1283,3800470679781707800623),(1284,1089954680828477532),(1286,1053922586415644783),(1288,14361845782),(1290,576527829694210110),(1291,8929066404872709161106),(1292,133049564938337),(1294,563003285842886721),(1295,544997684231815238),(1297,113809789468811),(1298,1085493417230188590),(1299,562999986166915101),(1300,106115422896285),(1301,576514084456497177),(1303,1117010367009726510),(1304,4243215057748501389391),(1305,562999985160208413),(1306,109407313256470),(1307,124806851911818),(1308,4464548950739855573017),(1309,579421832738865784024302960774),(1310,128652525133840),(1311,544999334170386520),(1313,8707921672962785812686),(1315,128655746261056),(1316,914291202865094670),(1317,1058466323049701515),(1318,3800425643785434095641),(1319,981886983818403975),(1320,596749969572003696644192960572),(1322,8929187982269022707835),(1323,436899197137412125),(1325,4612231017210325770269),(1326,824254399454986286),(1327,62128917282895),(1328,8855495625552529318092),(1329,1058448728716075162),(1330,7158129430352400441490),(1331,644071377401937999),(1332,1121528814205608112),(1333,37783470306985980824371256),(1334,927843786075037774),(1335,981886983012835344),(1336,103366643605651),(1337,4381495706021261461097490666356870),(1339,563016480385097753),(1341,75264044855604722401665196),(1342,1085496718383251629),(1343,1080966173405634672),(1344,132505110683753),(1345,16241868923),(1346,4464621029226963197977),(1348,8855328947281171587153),(1349,1049438780548047018),(1350,1058452027854921882),(1351,599233709255209296722970951818),(1353,4243215057748434214934),(1355,129205167079563),(1356,73144734966631623850958865),(1357,68723839295536),(1358,8929070911221921120426),(1359,8412701700842472407194),(1361,517963990832963654),(1363,8670987639222433071242),(1364,1117024663345430617),(1365,1121523865061097589),(1368,73145768047365541881192528),(1369,563016478237376565),(1371,102816485294234),(1372,8892398110452433166478),(1375,113261912383542),(1376,131953610055734),(1377,1085473624813813926),(1379,1089933786349002800),(1380,8929007820690332065848),(1381,1058449279075868826),(1382,68916852234211894783967389),(1384,120406792102030),(1385,932356186829086859),(1386,819751350858530950),(1387,896312544523829383),(1388,120960977551507),(1389,1085463728604979342),(1390,114363102445743),(1391,8634058125027579117706),(1392,8634058125027579388042),(1396,842273196279382070),(1397,71032730812578761746538634),(1398,797207507151323192),(1399,819708464468508697),(1401,128105319817350),(1403,103366643761299),(1404,563003285641355293),(1405,73148645725924194308030524),(1407,508963937799643153),(1409,1080993118353195178),(1411,684599924280991799),(1413,864795044317855900),(1416,1089955232597753970),(1417,873796744135131270),(1418,68916852324294334302339214),(1419,549505682576883774),(1420,1089973372995878974),(1421,8929066404873044705419),(1423,13893132463),(1424,8892127876879786115216),(1425,508942495712141337),(1426,981902926401323098),(1427,576527827814826031),(1428,73147133372170714242826386),(1430,1058470171944542378),(1431,1121528814071316649),(1434,8412557571359201657000),(1435,8855495625550381531290),(1436,120410684416142),(1437,517963990832963606),(1438,1089990965181923390),(1439,968374536943911051),(1440,963870386017198219),(1441,9150675049329988690009),(1443,100062000963623),(1444,129207985979598),(1445,981868841540862042),(1446,4722659250934311673873),(1447,1117010367815032890),(1448,544971292731105297),(1449,129207784546474),(1450,14630740070),(1452,576514084792131672),(1453,9150566911255912357917),(1455,1085496717980573866),(1456,102266863288378),(1458,8929021365024385925136),(1459,1089970077414260850),(1463,128655343706208),(1464,8412526042313250930856),(1465,102816149790859),(1466,508960090381344785),(1468,8929278044365160071230),(1469,7084369478404239851583),(1472,8892204438074592379026),(1474,136355548954735),(1475,864790096045736000),(1476,102814606057614),(1477,6973689011213270597800),(1479,1058470170803527855),(1480,1085496168627437740),(1482,986399381686542483),(1484,67077793128495),(1485,8670811983991209574535),(1486,83019034189894),(1487,869297543829495962),(1489,995415378779332754),(1491,6862977020473640075402),(1492,85221144526906),(1494,842269349196808334),(1496,114912791158918),(1497,3579064714900315496473),(1498,833265998434263210),(1499,8670951612624504545455),(1500,436899197540098077),(1501,8634062630277010899082),(1502,118209245298823),(1504,436896997308571670),(1505,644075225155715142),(1506,72846340763301508094984358),(1507,96768768532615),(1508,1085496717980590253),(1509,1058442681200550027),(1510,436884902144081976),(1511,120960977551547),(1513,121504625598552),(1515,1058466322915647630),(1516,2031745),(1517,100616991588398),(1519,74959009283906837427200087),(1521,136349643120727),(1523,4501523517975896342554),(1525,136351925100664),(1527,136353804386393),(1528,7896134288640320413774),(1530,1053959970750283865),(1531,1089954680358510679),(1533,128104850071694),(1534,64986920929199874894807174),(1536,873804443132747949),(1537,3800466176732373311510),(1539,58639839069350577686372486),(1543,576514084792131664),(1544,3800421136337515962385),(1546,6309281904905026920462),(1547,576496490122706969),(1548,819751900950118568),(1551,8707921672962785788108),(1552,4612231017210325729309),(1554,71032804604059206437519502),(1555,74960522106096258035064984),(1557,16175112368),(1558,927820696397815889),(1559,128106460790951),(1563,515045623493308057539496787994),(1564,100616991866926),(1566,9150675030637351862389),(1567,4612231017210392829981),(1570,8412584591307564245134),(1572,1116991675178483832),(1573,1058463574068936843),(1574,68916852324289933571375243),(1577,134706416476340),(1580,8929151952371149840465),(1583,9150566931049000927325),(1587,1121502422705234089),(1588,8670843516337842946223),(1589,563012082338488349),(1595,1080993118353236138),(1596,4612231017210057261081),(1598,66195846802871445708161179),(1599,8670956120623587909832),(1602,100067236323391),(1606,1026919682631098536),(1607,15704383535),(1609,56219293773093160262164538),(1610,981897975645864011),(1611,65894057745526246796361815),(1613,4243215040154167599151),(1614,4243188036150669795353),(1616,128655343706227),(1618,1116994972370567226),(1619,98967590600800),(1620,436884902144081968),(1622,98967590600806),(1623,70376932360254),(1624,549472143847866394),(1625,6309281903255759478822),(1626,36573806464468972835561497),(1627,737849139562564882072722587692),(1628,576496490458308633),(1637,932341891634380939),(1638,1058466873409659027),(1639,70729798237268071574225031),(1640,932345739992227975),(1641,1058466322915647623),(1643,56523739197617067829280831),(1649,8671019173767150166217),(1651,100067437764742),(1652,563016478237351991),(1659,4501523500931586908202),(1662,1089999766509469807),(1663,15705260155),(1665,16242131067),(1667,1117012562409168989),(1670,680106771759169623),(1671,7084391996402779259034),(1673,932341891634348167),(1675,75264524443924093216317609),(1678,16242262139),(1680,71031476294353117611524250),(1681,932341341542989959),(1684,1121528814071455913),(1685,13825335343),(1692,1085496717980688557),(1694,864786796167815192),(1696,131953878589552),(1698,8043483056850581823504),(1699,131955220668463),(1700,9150404794861318774800),(1702,7600923328665922953231),(1703,105564793995327),(1704,73148055794938389090459694),(1705,576529478290464848),(1712,131957099815024),(1714,131956026073200),(1719,1085496168627544240),(1722,864793391291850816),(1726,1117021362931589240),(1727,1117021365079072888),(1728,15704998011),(1733,4612194984015663063088),(1738,9150422813660022513722),(1740,1116976278793887833),(1741,1116978477548707933),(1747,963853891463290969),(1751,8043708236831480209423),(1752,8929151952371149709393),(1753,71032730817082911062605962),(1754,1080992565912625264),(1760,1053944575707963435),(1761,12281905238),(1765,1058470170803527819),(1769,810742502201974899),(1771,869297544769216688),(1772,4612231017210325721117),(1773,8043618171438351753274),(1775,7896044216647773003834),(1777,7895909108658951888924),(1780,9150675051526998458428),(1783,8929093430319905046642),(1786,4169428079254035374094),(1789,8634040080387332194393),(1790,7158178974346951868550)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577808 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4aa47aca930c59 0x374087806f0bbe 0x16345f7412b91da 0x4ac3db87e5192e) (w 0x164c06683b10b22 0x23d2095c11108aa 0x2ec05f804d0b22 0x2374066812b014a)) (q (w 0x27fa095c45511da 0x335c16848dd88e2 0x3342ef88e891db 0x177c46e87de91d3) (w 0x4ac088868d0f7a 0x43a095c8e90b26 0x33246ec5e91786 0xd4446e46ef8dde))) (q (q (w 0x1bba46ec0cd06f2 0x1644321862d07de 0x115451b804d15d6 0x2fc05d80cd0762) (w 0xb4413181ce8ddf 0x1a40c880ef0996 0x5aa0e7c0bf0022 0x5ae09581cf0dde)) (q (w 0x21fc31685a30c85 0x73e10882250c56 0x25c413581cd021d 0x2bac0e782d11a1e) (w 0xec422a85910afe 0x18e20e7c593019a 0x18b461082638b1a 0x4ac0e780eb0b22)))) (q (q (q (w 0x73e01782e502d6 0x9ac1368aed03ad 0x1bc0ad802f0bbe 0x168c16381d88b47) (w 0x1bc0ad802f05ca 0x1bc087816b039e 0x1aca0e7c16b039e 0x16442bf8aeb11ba)) (q (w 0x1aa446f83b108aa 0x168e06686b10b26 0x87c35b82290d65 0x344309806f0b22) (w 0x237c0e786a90b46 0x3342da859302d6 0xbc17f804f0256 0x73e1e48a8082d7))) (q (q (w 0x2d82114ca5f0e89 0x216c2c887510ae6 0x174c049816b005e 0x24c6ed85df0b6a) (w 0x4ac0b5884908aa 0x308461c412b805e 0x1c4c01789010d36 0x4ac1d289e10b22)) (q (w 0xe945ed89e082d7 0x4ac2388d4e8b47 0x5ac2d1841709a6 0x13dc501412b8256) (w 0x45408d89bf123a 0x12c06685df08aa 0x177c4ff416b8256 0x168e18e89fa89a7))))) (q (q (q (q (w 0x4ac08c84d30d19 0x162c4fa461388e2 0xec42ef811b0232 0x19ea34dc12b019a) (w 0x12c38c81190956 0x24c3a887530ae6 0x184c34d80868d53 0x1aa2309c12b0096)) (q (w 0x1a6e095858b0b1e 0x1c6408c809308c9 0x1a6c04383510126 0x4ac02580cd0c26) (w 0x1e44483857e88cb 0x64c19b8201188a 0x42419986648c27 0x1a40378aeb0afe))) (q (q (w 0x11542328b490c26 0x5ac09580cd0762 0x2244361857e88cb 0x1a4037810915d6) (w 0xec45a486130326 0x11542328745019a 0x11960b5812b0126 0x115a34dc1ad1515)) (q (w 0x46c365869f07a2 0x1d34066874b022a 0x4ac025808708ca 0x115e14d80930e8a) (w 0xa2c354c58b010d 0x177c1e7804b0232 0x1d14049812b019a 0x35bc475428b8126)))) (q (q (q (w 0x24c145874f0402 0x115c095846502d6 0x162c30a835c8517 0x1a6c08c819f007a) (w 0x80447584dd1832 0x376c114435d8096 0xa2c1ae874f022a 0x4ac066845508ae)) (q (w 0x8a6049846502d6 0x1d1434f8d9515f1 0x4ac04981150232 0x26943f042298452) (w 0x46c297855708ca 0x297c09580cd0762 0x115408a891d03b6 0x752145c12b019a))) (q (q (w 0x27f4274805102ee 0x155c0b585e90b6a 0xa2c1d8811b0a5e 0x4ac06684ff06f2) (w 0x1f845ba86688517 0x45448e84650516 0xa2e095811b08aa 0x1194066864d0cd1)) (q (w 0x177c27b812b0236 0x4ac08a891d019a 0x3342ef850508aa 0x4ac08a891d0236) (w 0xffc256435d88aa 0xa6411a824101d6 0x168c5b888eb0cea 0xd443f742358402)))))) (q (q (q (q (q (w 0x8d45fd87df00a2 0x105c3ee80cd0762 0x8043bf81391802 0x3341d88c0112ee) (w 0xaa4100877f0236 0xde422a8115123a 0x1f8c06684650fc2 0x5ac145822906ba)) (q (w 0x180c2e941398256 0x21c14d88eb05a6 0x16d41ae87e30272 0x45448e816b0bbe) (w 0xa2c22a812b0096 0x5040c38c188257 0x1b3209cc04b1722 0x2f645b981c313ea))) (q (q (w 0x46422a81390256 0x23ac0c38a7a82d7 0x5ac59785a31832 0xbda0b5cc2b0096) (w 0x4e40b98c2b14f6 0x8a60c38a8a8387 0x70e09c804b0386 0x2fec5ec807d14a1)) (q (w 0x23ac16985a309ba 0x5ac090891d0386 0x30ac2da84550272 0x4e604e87e68243) (w 0x46c33684f70fc9 0x45435b416b8bb2 0x5ae40d816b08fe 0x5ac3d780f303bd)))) (q (q (q (w 0x347468187f91506 0x3a4402416b8fca 0x18dc63b83388387 0x9062bf82358326) (w 0x203428d8d1d12e5 0x1ccc2c983e28553 0x1ebc62c82a905fe 0x1dac028807500c6)) (q (w 0xe043ca84ca8553 0xce63b582ff0e66 0x1ccc12c82a9021d 0x143c17f8a6303c2) (w 0x17a42f287950ed6 0x24c3a882d10a5e 0xaa640d828b0faa 0x298c23f896f1019))) (q (q (w 0x1adc18388950fca 0xaa40258a290e66 0xb34169852f1036 0x18b2154c0930ea2) (w 0x1a4a1aec06f00d2 0x294059881906b6 0x20141ae810f0b1a 0x1ccc2c982250f86)) (q (w 0x1dac1d282ff0e26 0xd6e15480930ea2 0x25c50b89b1151d 0x1c4c1208b1b1776) (w 0xd6c0258733060e 0xaa440d828b0faa 0x1d4429780cd0762 0x4ac40d428b8126))))) (q (q (q (q (w 0x1d44154c0f30faa 0xa2e145835b8126 0x1f541a784d30f85 0x1adc40d812b08fe) (w 0x45438987e50d26 0x12c39983070232 0x2d9a1a7c0930ea2 0x6b44b881c912a6)) (q (w 0x2a3c16884a51672 0x1f5449581e11776 0x3341d8881b0256 0x1dac17f87330b26) (w 0x1c4c531828b1026 0x24c3a8834f074a 0x78604987510552 0x112c19c82c103a9))) (q (q (w 0x12c112821d06ba 0x78404987510ff2 0x786145881306b6 0x1f9435b8a990cd9) (w 0xbfc3b581150236 0x3342ef81e10e66 0xe94025873283c3 0x7860f08713060e)) (q (w 0xe241de8b2f06d1 0x37bc245811b00ee 0x24d44e383a1173e 0x282440c421d8986) (w 0x2a345b3828b89ba 0x15442a783a3072a 0x105201fc42f007e 0x18cc18d80ad089e)))) (q (q (q (w 0x143454e8b670c12 0x1fe454684f909f6 0x2b6217804b0f2a 0x2b440685270b91) (w 0x46c2438077007e 0x1c4c0f08119022a 0x1f943ea84711a06 0x1c217821d1036)) (q (w 0x22408780eb001a 0x269c11580eb011e 0x2fdc46b403f8096 0x2864044c49f1412) (w 0x4643f284730fca 0x45426186b70faa 0x32ba01fc03f05d6 0x264468140ad83c2))) (q (q (w 0x26044bd421d9a3a 0x23c08780510cc2 0x1c4c0f0826d09ce 0x5dc108804b0e66) (w 0xb0408c8693058e 0x138c38942a9807e 0x11fc27b87ae8673 0x5ac1be881b0712)) (q (w 0xce40568d1d1a06 0xaa4190842f0442 0x45408d86b70cda 0xb1c16087e51432) (w 0x21b443d403f807e 0x204c29081e10cda 0x2ca2110c713007e 0x1b94110800702ee))))))) (q (q (q (q (q (q (w 0x347468180f302c6 0x8863ca811b0096 0x309404b80710c59 0x3cc0b18221043a) (w 0x1e543fc8d1d1a06 0xa743f242218096 0xfc40985210442 0x32ba01fc71303c2)) (q (w 0x10e4096422182d6 0x884295897a853b 0x19b2110c1e10f86 0x206c23f85fd0236) (w 0xfc3f28a290d6e 0x340c05642a99026 0xce623f881a8583 0xb0638984e30581))) (q (q (w 0x12841e4828b0aa1 0x11c440d428b8fca 0x1f0c0b58b26869f 0x127a1adc1e117ee) (w 0x4643f2835b0672 0x11fc14543398e26 0x22a435b81190fca 0xb346f782091036)) (q (w 0xa2e15482c1007e 0x3474154c53b1019 0xf24228435b83c2 0xce43d78cd30442) (w 0xa2c1af835b0fca 0x1c4c16088a90d6e 0x1f9201fc119007e 0xfe01f82219432)))) (q (q (q (w 0xb02145c1e1164d 0xa2c38942c18442 0xa2e01f8a831432 0xce60f08a191631) (w 0x36ca145c28b0fc9 0x2864056435b8722 0x14ac1ad88e286bf 0x7843fc88050afe)) (q (w 0xa2c3d7803f0e26 0x2b2201fc2210582 0xa2e01f876b0502 0x334c3168bd315b1) (w 0x7a2160cd1d0712 0x11b4154838919a6 0xf8402e82c1093e 0xfc445871303c2))) (q (q (w 0x17614588130886 0x206a0f4c88b0159 0x7a443c8a390b8a 0x110c02e87af0a5a) (w 0x1a4c38981e10502 0x201202ec03f0ed6 0x163446b8733077e 0xfc3b5871303c2)) (q (w 0x176349805d1032 0xfc445834f0111 0x1cca02ec05d0faa 0xdcc3b540898b1a) (w 0x224389803f1116 0x1dac33689211032 0x174389803f1116 0x11aa02ec7e50d26))))) (q (q (q (q (w 0x45c02e40899492 0xb9408886b683d3 0x17602e803f0ed6 0x7840f48b4d0cd9) (w 0xfc3b5888b0e26 0x298a01fc81b00ba 0x1e543168b1301d6 0x1bc5cd405d807e)) (q (w 0x17601f805d03d3 0xa2e0eb8adb1641 0x784657805d05cd 0x17602e8d1d1432) (w 0x1401f87950eb9 0x17602e80ef0ff2 0x1daa154c1e10589 0xb9c05642c18626))) (q (q (w 0x482056cd1d1432 0x80c40941218402 0x17602e87e4858b 0xb021a7c2810be9) (w 0x14a440243698402 0x11fc3f243738f5e 0x24e21c0c6b71036 0xb740f082bb02ee)) (q (w 0x10e44c34391807e 0x1f5461282e68747 0x1fe41c880d101ae 0x1adc54182210f2a) (w 0xfc03a881b0ea2 0xf241f483c48723 0x75c3f283810942 0xe443b5804b0402)))) (q (q (q (w 0x204c01f80750442 0xda60ed83688703 0x8840f08381195d 0x11fc2fe43819506) (w 0xfc54d8b650fca 0xe4640d86b703b6 0x34406b8c250fa9 0x6121dec7950ff2)) (q (w 0x116c0d180330092 0x2bea019c0ff0576 0x1f9423f82bb077a 0xe041c881d502ee) (w 0xb74541803f00ea 0x12640d87510d6e 0xd4a07fc2210551 0x1014221863f026e))) (q (q (w 0x174c2ea83cd0796 0x1e4c23f84a1025a 0x1a4c35b87e50f5e 0x61628f85c8826f) (w 0x4dc08b8db10941 0x7843f2847f030a 0x13843d786b705ba 0x206c3a8804901fe)) (q (w 0x166a024ca830442 0x2ae457540ff8a3a 0xac2bf82350ac6 0x3bc0ec81d50c5a) (w 0x64c08480eb01e6 0x110c2e64137807e 0x206434987e50956 0x23ac3998a7b052e)))))) (q (q (q (q (q (w 0xb4c16d876b0096 0x16dc01f87f90576 0xae43b541858442 0x16dc0f081c28347) (w 0x11a20e1c7af0442 0x11c43ea838901be 0x2ac411084a108da 0x204c1ed89a5101a)) (q (w 0xfc0ed820116ca 0xc2c0e187e50442 0x30640c58b788387 0x12c01f81e10282) (w 0x70c11085b7030a 0x61407f8812830b 0x68c11085b7100a 0x7841b440ff8b6e))) (q (q (w 0x3fc40d4185807e 0xf1c0228ade81ff 0x70e0ad805a8347 0x8860eb8c2f0789) (w 0x31f2091c12313a5 0xf7c5418a9f0326 0x1fe40b5815d0246 0x34741c4803f0f2a)) (q (w 0x90401f41239a06 0x3474091816b9506 0x15441e480888247 0x144168816d134e) (w 0x27ec46d8c7d05d6 0x2a0c63483370326 0x347468187950ff2 0x48c3d7804b007e)))) (q (q (q (w 0xd7c68e816b06be 0xbcc4d389908247 0x11e20b5cd031a3a 0x744531814f0386) (w 0x340c3ca819318fa 0x2064541803f1a3a 0x1dac1af8417088e 0x18c6d841238246)) (q (w 0x18b43d780970112 0xb44011823702d6 0x1b0463e805103a2 0xce463483370326) (w 0x347468187950246 0xb12044c03f06be 0xec401f8db1079e 0x1e41898b648247))) (q (q (w 0x76c50c803f03c2 0x83a0b5c2d30112 0x5b60d8814305d6 0x5b45b381fb0581) (w 0x286401f81e10a5e 0x5ac0d882d303b6 0x614409416b8112 0x2241698a1902d6)) (q (w 0x2240c984c28113 0xd7c681803f1a3a 0x5ae1c488968113 0x2261af80891505) (w 0x5b64e286bf09f5 0xdd41c4824f0fa9 0x1daa0c2c03f02da 0x147c40982010c3a))))) (q (q (q (q (w 0x22401f81850f5e 0x61604482e703b6 0x1daa0e1cc170ed5 0x1adc0ed8ac7022a) (w 0x8de07f8177030a 0x204c1008ac70ed5 0x2b2a120c7af0a3e 0x3482127c2f101ba)) (q (w 0x7e45b3824f026e 0x4de01f820103fa 0x4dc409851d1009 0x4de04482e70112) (w 0x1adc08a85670ed5 0xfc0f08075077a 0x1d4411b81db1432 0x128a127c0ad026e))) (q (q (w 0x2fdc12787af0246 0x2f439986930f86 0x48e50c80bb0156 0xfc09188bd0481) (w 0x8dc06881db0112 0x2b1a091c1370ea2 0x204c100876b03b6 0x90601f80890a3e)) (q (w 0x4440ca81850d6d 0xd7408780ad1622 0x1d4411b80d10246 0x70a0c2c03f026e) (w 0xef439986b7022a 0x1a4c12087af063e 0x48c1ae810f030a 0x1d4411b80d1015a)))) (q (q (q (w 0x286401f81db026e 0xc7c06a8732815b 0x53c34981e1014a 0xfc056807503ae) (w 0x5dc06880fe81ab 0xfc46281930ea2 0x45406a876a8247 0x2b401f8123117a)) (q (w 0x1adc1de80fe81ab 0x5dc0c9875101aa 0x2b401f8075118a 0x3fe110855081ab) (w 0xdcc04480d505cd 0x22f41b940d58112 0x17601f808900ba 0x75c0158adf19f9))) (q (q (w 0x29941ae862d0326 0x2dcc02e80f301d6 0x2b4044803f0f2a 0x3540888048807f) (w 0x2bcc4a5403f807e 0x236c19b8b8f0046 0xc2c4458cb88093 0xfe01f87e480bb)) (q (w 0xfa044c5431515 0x11d447840ad8b1e 0x48e0a9862881ab 0x8046b78c271721) (w 0x11c44c741378096 0x5e60bc8428830b 0x1a320e1c589007d 0x17cc34b41e1919a)))))))) (q (q (q (q (q (q (q (w 0x8de49e803e8443 0x91a110c2210d11 0x30443d142418532 0x155c38387df0cc6) (w 0x1a440538730848f 0x46c3118a02849f 0xaa60258297937e 0xae64928d45093d)) (q (w 0x93e3f1824f0ac9 0x370215dc45d0fc1 0xaec0bf87450be6 0x19ac02b84968583) (w 0xbb42ff42c58762 0x17cc46542e7828e 0x17cc4044339994e 0xd760a983538fbe))) (q (q (w 0xd7e3cd85f30ef9 0xda63fe85f30fb5 0x1c9a175c2eb0671 0x86e445804b0436) (w 0x12c16185eb0641 0x25f419c42c39116 0x1b921b9c88b156e 0x5400684dd12f2)) (q (w 0x25f450b8373000e 0xb040dd81770586 0x12c4358bd90236 0xb0e5ec85891116) (w 0xbaa1b9c58917b1 0x1f62175c88b05da 0x259c01f82ed993a 0x5dc10d82c306e6)))) (q (q (q (w 0x17cc08c82210582 0x2cec01f42c39116 0xc7426187d90b12 0x86c11080a70582) (w 0x46420b8da702ee 0xb0c2f9888b17b2 0xc845a388a48587 0x12c2ef8b2f05d6)) (q (w 0x46411080a70582 0x21ac10d888b17b2 0x645d443818586 0x84410b82c902f6) (w 0xfc129825504ee 0xd7419c822f0b12 0xe0418e8209040a 0xda41af82c10bbe))) (q (q (w 0x2f6408c8221014e 0x5fc435821b1116 0x1aa416181770576 0x665ec888b0096) (w 0x222c05381190441 0x177c12a417b8436 0x85e260823a82ff 0x8ee3a285f30ea9)) (q (w 0x9de4458d2917b1 0x70c15dc5d919ed 0xb4c10d8bd90032 0xb0613b82eb0476) (w 0xc840ed82df06a5 0x222c1608bd90532 0x62200cc21b0032 0x2f6426e8339040a))))) (q (q (q (q (w 0x62600c82c11116 0x160c64d85eb0475 0x814190854b04da 0xd4c01f82770672) (w 0xb0400c81890b12 0x2f6410d888b0096 0x626254803e8033 0x70a13bc5550b29)) (q (w 0x6443542c18ab2 0x281c16084268033 0xb0e6eb888a8583 0xb0211bc58f046d) (w 0xd4c04387eb06a2 0x424277858b0786 0x85411d82cd13d2 0x6402585df04aa))) (q (q (w 0x9142be803f0436 0x17cc3e442559116 0x17cc3ce42c18fb2 0x81453e42c98efe) (w 0xc0c44542cd9116 0x175c17687e885bf 0x46449a8221123a 0x12c04385710bb2)) (q (w 0xbbc10d803f1116 0x9142098c5305be 0xce216fc88b05a6 0xa7e445829f0532) (w 0x307a12ac54504a9 0x9542a9809f1256 0x82419c82170b02 0xb240dd832102f6)))) (q (q (q (w 0x12c2c580870982 0xa7c1a981530c66 0x86c00c85a7059a 0x162416f42179116) (w 0x91419c89df09fa 0x642d382cd042e 0x8ea10bc58b1116 0x86c0a985df1166)) (q (w 0x9565218548848b 0x15fc19a85a70206 0x15f400c82170a1a 0x247c19042df8672) (w 0xb3428985ad073e 0xc0e1a1888b040a 0xc0c16f84dd13bd 0xb2400c82170a1a))) (q (q (w 0xe1c12a42179116 0x902081c50d0206 0x5ec208817f0422 0xdac175814b0692) (w 0x277c2a4809f0672 0x86c1a981530376 0x40c02580870b5e 0xa7c2c585890c66)) (q (w 0x6444582c9042e 0xd9459d82c0813f 0x8840538a4d0fd6 0x40c04f84bf0892) (w 0x16243198087007e 0x12c2d784330b16 0xa7c1a982c90032 0x27e445821b042e)))))) (q (q (q (q (q (w 0x76c2a18cb30c81 0x21c0bd82450586 0xce42c4858b007e 0xd4c0a9809f09ba) (w 0x12c2ef85db053e 0x27e445821b0032 0x6419081ad16bd 0x129c445809f040a)) (q (w 0x54c16684cf0bb6 0x86c00c809f06a6 0x5ee2ed84a68207 0x162411d8429007d) (w 0x40c136817b1a72 0xb34267835302a6 0x6600c821b013e 0x21aa04fc2c50f59))) (q (q (w 0x21aa00ccbd90032 0x177c00c81a90402 0x244c2d741039116 0xea4332858507ce) (w 0x50c59786c51222 0x30645da85510a96 0x42446280691516 0x8c16481150236)) (q (w 0x40c43581d103aa 0x177c00c81a90096 0xbaa011cbd91116 0x222c10080231a2e) (w 0x2f642ef80190352 0x40c15d823a8207 0x5dc1698373007e 0x40e435821b0046)))) (q (q (q (w 0x319c14c858314d1 0x40c47582010046 0x177c00c81a910d6 0x32bc00ccbd91116) (w 0x40e00c837e8047 0x13aa0bdc5891a05 0x66c291858f0312 0x5dc0c982c7101e)) (q (w 0x1cc1e38375100e 0x184c56f417f86ae 0x7fc48a843108c6 0x29941e380050402) (w 0x9c3fd80730f32 0x62600383571a46 0x118c218844506e1 0xec4066879915be))) (q (q (w 0xd5c1e38175000a 0x643b680730ff6 0x205428e853c840b 0x8142b184fd0a8a) (w 0x9c0ed84af0312 0x1e640bf8d2314ca 0xf141e48007100e 0x5fe00c835700e6)) (q (w 0x13942ae85cb1039 0xfc10a84a9127a 0x594291858f0e6a 0x344403880f1afa) (w 0xd5c03983c706ea 0x61440e41898ea6 0x62420e87d70fce 0xf1c1ba80d10ea6))))) (q (q (q (q (w 0x5fa0c2c35700e6 0x203a0bfc1850b26 0x259457b4185942a 0x147440a82010eda) (w 0x3340e881db195e 0x116a0c4c0190762 0x2e3c40e837518be 0x220c3f342058fae)) (q (w 0x8142bf859115e6 0x643eb86b90396 0x76c189876c8397 0x72c56a81d50096) (w 0x72e00c83b1019a 0xb4c0e581f11029 0x1c1d880cd15ee 0x3440c280190312))) (q (q (w 0x3d407083b1019a 0x16d440e40e18032 0x3840c4c7d7030b 0x1f9a070c80701ea) (w 0xf1c1ba845b1a0e 0x18e40398d230056 0x1f5c0688417016e 0x1bc45c7880e8397)) (q (w 0x53c1a5803f0afe 0xe640ec8ad30b22 0x816403806d0086 0x72a10bc0f315bd) (w 0x85c20e87d7030a 0xac039817f0f8a 0x5fe10286391a46 0x31220c2c0751181)))) (q (q (q (w 0xb4455b82251716 0x3860c280e115ee 0x22c466580730279 0x2adc1678c490362) (w 0x61607081850f32 0x3860c280e102fd 0x1fec0bfcab70c31 0x25444608c48830b)) (q (w 0xb3c0c2886900de 0x6163cc82d1156e 0x1c0c283dd1409 0x6e60dc81b1859e) (w 0x640708857195d 0x27520c2c1851046 0xbbc08c87e71b36 0x61417f802f0236))) (q (q (w 0x18e411287350372 0x5fc00c81b101c2 0x64c0bfc2d10ff6 0x6c6031810e830b) (w 0x6140dcc06f0dcd 0x1f146cd84d2830b 0x187c3eb8bbb07f6 0x45408c87e70d2a)) (q (w 0x3341d8880f00a2 0x645e281388397 0x258411e8c8d02e6 0x26e40bf81c9039a) (w 0xbfc39a84a50192 0x18e433781cb0eda 0x1bc03480630372 0x259a09cc1850ff6))))))) (q (q (q (q (q (q (w 0x34720dccbbb012e 0x34003819b10d2 0x203c37a89c28397 0x6143d881390032) (w 0x8163608a8e839b 0xfa10bc0191385 0x2854403421b8d86 0x1e640e5880f0032)) (q (w 0x1cc31c8139030a 0x201a0c2c1cd00da 0x141a0e6c80f0a46 0x644ca422184f2) (w 0x8ee53181a8844b 0x8f634785b30d2d 0x9063d985b30f55 0x166a122c01909ed))) (q (q (w 0x181c36842558032 0xa6600c885084f3 0xfa14fc3f9007d 0x15bc01f42bb8b22) (w 0xb0e2aa85848583 0xfa162c869007d 0x15a401f42c98ada 0xb7e00c8314859b)) (q (w 0x8aa175c019062d 0x64251422b8aaa 0xc0e00c849e85df 0xfa189c0190b49) (w 0x1554200431587ea 0xce62aa8402862f 0xfa1a9c3fd007d 0x642e8435d8ad6)))) (q (q (q (w 0xd9600c84a086bf 0xfa1b4c0191109 0x64607436b89ae 0xdfe00c8b5886e7) (w 0x2c6a1c0c5551651 0x155461e43918aaa 0xef600c882a873f 0xe6a1dfc5551aa1)) (q (w 0x6421b439b8032 0xf2e00c848e8787 0x37a21e6c0190c15 0x155454143df8aaa) (w 0xa4600c829087c7 0x29521c3c555070d 0x15544c943e78aaa 0x27600c809c87d3))) (q (q (w 0x26a1fac0191395 0x15545a1409b8032 0xcb62aa832c87f3 0xdc2083c019020d) (w 0x6441f43718032 0x100633a803e87fb 0xfa201c6ed007d 0x155454744058d02)) (q (w 0xb6600c82d88823 0x28aa180c0190601 0x6fc01f44138032 0x3a600c80e8837f) (w 0xaba0b1c55502c5 0x6424a42af8032 0x10a600c8776882b 0x285a217c0190e3d))))) (q (q (q (q (w 0x155468144378aaa 0x111e2aa8d1c888b 0x15e2227c5550991 0x6439444518032) (w 0x57e0af803e88ab 0xdf222bc0191699 0x155444e437d8aaa 0x117600c883a88b7)) (q (w 0x119600c85551679 0x36a234c0191aa5 0x241401f40db8032 0x16602c803e88f3) (w 0x7c20fbc01903ed 0x199401f41f18032 0x121e2aa89a6807f 0x5b210ec5550439))) (q (q (w 0x6429d416d8aaa 0x155400c88c8891f 0x6600c82b8892b 0x1962102c5550409) (w 0x18bc3a742b99a92 0xe743f68348892f 0x24344728859070a 0xe164178afe8693)) (q (w 0x1fa21cec91d0605 0x8c14887c90256 0x12864388022893f 0x1f9a17fc2ff005d) (w 0xd5c57044a396b6 0x2642504357800a 0xbfc037884706ae 0x2ef40798593009e)))) (q (q (q (w 0x129e17f80228943 0x2b42228593009e 0xe9a255cbbd01e6 0x158c56e88af00fe) (w 0x12aa1d3c33715d6 0x55c1d383570132 0x1425784a10056 0x55e0378bbd01e6)) (q (w 0xd5c04c858b093d 0x4645de80f310e2 0x103a1abc1570236 0xd5c19b8201095e) (w 0x8d20abc06f02ae 0x3bc53281350402 0xd5e47f819301d6 0x12ec30c86d3007d))) (q (q (w 0x64c1ab8ab711fe 0xc14488848a874f 0x4bc5798aeb0aa2 0x26645618619118a) (w 0x2d4c11a84bf0402 0xd5c55b83a70ac6 0x55c0c988ff022a 0xa441ef43578096)) (q (w 0x2a2c03a89b1015a 0x27ec6b78b2f17f6 0x804615804b05a6 0xd5c08c811b022a) (w 0x127e0a08952881f 0xd5c08c858b026d 0x12c1148a7a8943 0xaaa114c2011856)))))) (q (q (q (q (q (w 0x127c250822912e2 0x12c08c840f11d6 0x8a114c20106ae 0x32542e142ab91ca) (w 0x2ff21e6c3cd0fc2 0x2c7c03a88bd0732 0xe440dc440f82ae 0xd5c02589b10702)) (q (w 0x6e448e83cc8373 0x8a41ab804b081e 0x162c0568119022a 0x149409580228373) (w 0x190c18888d9111e 0x3bc0d386d106ae 0x6e60dc80eb02ae 0xc440dc84a715d1))) (q (q (w 0x2bac32186d10a4a 0x3ac09a80f3034e 0x8a62c980ef02ae 0x1b440dc82ff042d) (w 0x2eea10bc157034e 0x10dc01f429f853e 0x190c188c19311fe 0x9241148157042e)) (q (w 0xd5e0dc84a6842f 0x1b4c4728bc91615 0xd5c11c83050202 0xb4457b88bd0372) (w 0x8e610b80bd0452 0x2f411488bd0131 0x6e417f82390046 0xacc4854239842e)))) (q (q (q (w 0xd5a1c0c43106b2 0x85c05e88bd0132 0x2b411c81930452 0x8e62c988b4842f) (w 0x85e10b8593009d 0x540e589c1009d 0x85c11481570472 0x158c0da8d208473)) (q (w 0x111418281010da6 0x540e5803f1596 0x85c11481b902ae 0x21c4223829e836b) (w 0x9240da81a70622 0x8a40ab82170472 0x237c034837a82af 0x55e1148157167e))) (q (q (w 0x14034819515a9 0x85e1e48364836b 0x8a63e484390fad 0x8e62f485270351) (w 0x1c5c0d4812b0e09 0xc464868022853f 0xd5e0498c930199 0x8a1bdc9e50e89)) (q (w 0xf4417743cd922e 0x12860bb8436881f 0x116e38c845b04a9 0xd92253c47f187d) (w 0xec408344ab88da 0x13e02786f6895b 0xc4a264c0d11279 0x1c243e444cb899e))))) (q (q (q (q (w 0x1ae406b87d689a7 0x138e11c802289af 0xbba273c1030351 0x2fbc18144e98792) (w 0x1fa4616836489ef 0x13f6370872089f3 0x1ad227fc51f0e61 0x1e8a282c74f14ae)) (q (w 0x1244331450797e2 0x143e22284d48923 0x2f9c32183790da1 0x111c06880eb11b2) (w 0x144e08c8b4086f3 0x2794066452191be 0x149e47f8c688a4b 0x224a096c43b0259))) (q (q (w 0x1dba29dc0ed01e2 0x152229ec8491352 0x1f7425f84bd09d2 0x150c1a480228a87) (w 0xd0425d87dd0876 0x70c6e98785068e 0x1a2c0a481450296 0x130425e85af0542)) (q (w 0xd242958a248543 0x1e141a383410976 0x52c0a28149195a 0x158c42f8748897b) (w 0x1fc461581a903b6 0x12ec29183490a56 0x1e1425f83470682 0x52465688cb0fba)))) (q (q (q (w 0x8c1a4c14b028a 0x5140a481c31ba6 0x265c3e644c18296 0xdd441087a714c2) (w 0x1f741a284bb10b2 0x5240a2814b1196 0x10cc15045438fea 0x162c46187dd05de)) (q (w 0x1d8c0a2814b0292 0x9943d342a18982 0x12a44f18375079e 0xd043fa85430fe2) (w 0x230c65688cb0fba 0xf240a481450296 0x12f415083c9052a 0x70c2c584c10ec6))) (q (q (w 0xa9c119822084cb 0x126c21f89ab118e 0x1b7c6e9839f147e 0x5240a288cb0f06) (w 0x1fd41eb87fb0296 0x8863ee83c9052a 0x31fc3f885b3162d 0x2b44c686c90f9a)) (q (w 0x232c1a08cad0442 0x1fec0a58149028a 0x1fd41e787a704ca 0x8863ee83c9052a) (w 0x21ba119c5c71185 0x2b411942959ba6 0x51413287fb0fba 0x1f7414a81490296))))))))) (q (q (q (q (q (q (q (q (w 0x52c0a282650ff6 0x88439542338292 0x1fec4a288ca8443 0xa560a281490296) (w 0x8cc14a82bb0441 0xd245c3422184ca 0x5240a2814b097a 0xe4c5e742218442)) (q (w 0x1f342b181570a42 0x454095870b0916 0x12c39588cb060e 0x5240a284bb0296) (w 0x1d2425f8347068a 0x88406683b10126 0x1f344c68a308257 0x1fec461805b0926))) (q (q (w 0xaec2c68593195a 0x1d240958b7b06ee 0x1f741108093019a 0x4ae0a481450296) (w 0x51613a84390a69 0x52615d832d0671 0x14ac647838d0c55 0x8864c187de8297)) (q (w 0xaea119cbef0845 0x20a401142658672 0xa864688600852b 0x25d40ce81470455) (w 0x16cc01142a7886e 0xbf617e881c865b 0xd0629e88490e71 0x1f3a1a2cb6f0045)))) (q (q (q (w 0x70a1a3c7d30a3a 0x68c0ec43498672 0x4ac28180208347 0x1d2c0f8874e8727) (w 0xf5e17984ac873f 0x2441f281490099 0x31341ff41498186 0xe225dc12b0662)) (q (w 0x98a01cc34d0226 0xd2c21042638502 0x52421d83eb014a 0xef400b434d903e) (w 0x69c0d4834d13f2 0x28c13183b1019a 0x24405f881f0186 0x52440f843b09d2))) (q (q (w 0xf8424882ee802f 0xd2404d41498792 0x23cc05b83c70716 0x2fc05b84bb067e) (w 0x244061801700d6 0x98e1c58264802f 0x5c1d8889b0631 0x99604880c3017e)) (q (w 0xcfc34c891b0045 0xeec1c5838d07fe 0x30c17983b1019a 0x2fc04880171122) (w 0x98c1e3426584ca 0x5c44d889104ca 0x2441d880bf0186 0x2945f18422802f))))) (q (q (q (q (w 0x117c5d1426387d6 0x6a44e482de84cb 0xd361d880cd109a 0x1f7c3a284a10bf5) (w 0x1f8c1c98315114e 0x118c1c487e1069a 0xdd40488331014a 0x98c1a480170e4e)) (q (w 0x9cc0488417018a 0x1a2400b87270ec2 0x98c216808684c7 0x8cc0434263802e) (w 0x8ce00b83eb014a 0x52e0d4814b0045 0xe414582f10209 0x7645c087cb191a))) (q (q (w 0x118c1de81a9199e 0x5d42068149072a 0x1c401483930042 0x3145a08265004e) (w 0xec4066842d010e 0x98c00b80910662 0x36c20a40398256 0x111c68982a70352)) (q (w 0x16bc23183150a8e 0x5d4203840b072a 0x1c401483930042 0x21c0628b41004e) (w 0xcc405283b1019a 0x127421680170122 0x98c00b803904da 0x1dbc52389968073)))) (q (q (q (w 0x6ac1c5875f019a 0x36e01c83b104c6 0x1c6c06d8867010d 0x5c1f580390cfa) (w 0xf24214403984c6 0x24404380c50042 0xe41c48263002e 0x14ac4cb888e81b7)) (q (w 0x2c940d3862b0352 0xe241c680db0182 0x2441d880cd0072 0x111c217403984c6) (w 0xf1411983c90386 0x1c413183b1019a 0x24400b80c50052 0xe601c890d085a))) (q (q (w 0x36e1a1838307fd 0xce4082c1c30465 0x10b401c81498712 0x2440a440398122) (w 0x1c9c24684188293 0xa9c0d08c8f085e 0xf1414583c90352 0x2d041f583b1019a)) (q (w 0x3140388029004e 0x9e2238091002e 0x9c4918add0799 0xec40668315088e) (w 0x24400b80c50052 0x9c18b8104804f 0xe5423181150236 0x2445a080db0292)))))) (q (q (q (q (q (w 0x9e2168039002e 0x4fc0e1898d0845 0xe3419c813d0276 0xfac19880a50712) (w 0x2d404380b10122 0x52a01cc017004e 0x3341ae80d30336 0xce400b80b10762)) (q (w 0x36c1ca804500d6 0x9c01c8091016a 0x190c0cd84e2818b 0x3141c581a71626) (w 0x33401380b10072 0x9e04883310762 0xd2c2158427010d 0xe600b83eb014a))) (q (q (w 0xb4432181231125 0xf1c028810d09f6 0xcc409881351626 0x2443158017116a) (w 0x9c01c89c50352 0xf1a00bc3b1019a 0x316013803900d6 0x9c062899b002d)) (q (w 0xf8c01140178072 0xe60ee8d80804f 0x2112062c12b03bd 0x4ac00940d38256) (w 0x3e095800e8027 0x120a004c12b0011 0x4ac22440db8256 0x4360958b14820b)))) (q (q (q (w 0x140a091c12b0dc5 0x4ac5b8413b8256 0x5260958b34827b 0x32320a5c12b13f5) (w 0x4ac0be41758256 0x6ae095840082fb 0x5320efc12b040d 0x4ac53d414d8256)) (q (w 0x8ce0958618840f 0x11ea131c12b1599 0x4ac0b442658256 0xa9e095844a82d3) (w 0x3092111c12b0445 0x4ac2d142f18256 0xce60958612862f 0x952095c12b06b5))) (q (q (w 0x2dbc3a287e103de 0x12c597816083df 0x1d14049834482c3 0x3340f687e88687) (w 0x7b63f087e30762 0x3cc5c8899f15e5 0x48446287c9030e 0x7b40f782010516)) (q (w 0x45402580750fd2 0x192c08741ed8232 0x1f2407983459776 0x804145812116e6) (w 0x7b408c811503de 0x5dc1a282bc8693 0x1fa21a2c1d516e6 0x3cc15e41998332))))) (q (q (q (q (w 0x6640ea834502ee 0xd242ab87e30fc2 0x6660f6811b0fd2 0x3cc0d581810821) (w 0xc740bb8191057a 0x6640eb81d903f6 0x1fa41a481ed0372 0x37d43ef418183de)) (q (w 0x1f8c0f781b9010e 0x1e8c08d86630096 0x6660c0805103da 0x24ac13b8b2f0295) (w 0x1f245dd8353012e 0x7bc10081210372 0x1bc08488910332 0x12c3f4818100d2))) (q (q (w 0x127c17b406983da 0x27a415185ae8243 0xca419589b68303 0xca419586dc8333) (w 0x6662d881988357 0x1b720eac2db06c1 0x7b6194832b0b7a 0x6663cb81990f35)) (q (w 0x107a15ec5230659 0x1e5c3be8329064a 0xbde05687750386 0x1944423431d83da) (w 0xff2196c07515ba 0x154410087570646 0xbdc36985630112 0x92418e873b0326)))) (q (q (q (w 0x7b60f6873a868b 0x1243b885290765 0xc9c19285630a8a 0x7b41e486d30f0e) (w 0x12612482f7068a 0x1241a2c65f0df9 0x1263c3832b064a 0x1e1c19583250cbd)) (q (w 0xd360c988c48693 0xcb21adc5450c81 0x9d43cb835b0492 0xd3410081fd0eae) (w 0x1241a486fd0326 0x15c41f3855a865b 0x16bc0e180090026 0x19fc082858b0302))) (q (q (w 0x1d5c13a82730f2e 0x7e410081fd0a1a 0xc8c2a885490f36 0x12413683290656) (w 0xc944bf40098326 0x6063c385290656 0xc940c088610011 0x263c38529064e)) (q (w 0x240c0c82d0df9 0xc9419687710a52 0x70a004c7870656 0x22e439d81ab8356) (w 0x338c3bc43238012 0x1a8c3628a2709be 0x8042a8879b023e 0xc8c3cb82750eae))))))) (q (q (q (q (q (q (w 0x1cec024826d064e 0x1e6a191c7710012 0x1d5c08f86a312c6 0xf24024879704ea) (w 0x22e40d5411f8efa 0x2439d8323023e 0x75c328841c823f 0x1a8c51380750ef2)) (q (w 0x30640c5813d05ea 0x454362413d864e 0x1e6c475873b027a 0x19fc13987570402) (w 0x1241368249023e 0x2842004c7710012 0x1334125811f8b16 0xcac19282750f2e))) (q (q (w 0xfb41dc413d8f0e 0xcac1938325099a 0x4f43ab82010a52 0x1243c380090a52) (w 0x1e1c1958325068a 0x1df4230867e8013 0x1bf40dc81190eea 0x33418382ff0e76)) (q (w 0x263c380090126 0x131c1d981cf09c9 0x148c1958327064a 0x3cc1ae8bba8093) (w 0x7743bc82a716e6 0x161c0cd84470b7e 0x1e2c3c383b10092 0x16cc3cd40498012)))) (q (q (q (w 0x4a09ec0090f16 0x18940fc81fd045e 0x69469181d10306 0x1334272814f02a2) (w 0xe6409e84eb02ee 0xcac19383250562 0x148c12480010f02 0x6ec3c380090f16)) (q (w 0x41a000c0490ee2 0x1e2c29180010b0e 0x60402487870012 0x1e1c004878b0a46) (w 0x1e5a000c32b064a 0xd2437e4009943e 0xec4066845c8093 0x1e1c28e84ac820f))) (q (q (w 0x211a09ec0010f1e 0x4f42df878b0932 0xc943bc81070e76 0x1e3c3c3851d0656) (w 0x41e02480750002 0x1dd445e80a51375 0x2209ec049015a 0x1e3c19583251172)) (q (w 0x4f407980230002 0x1e3c3c3851d020e 0x261d880cd0002 0x111c2228389171d) (w 0x1e5c126811e820f 0x41c50f84cd0abe 0x124194832b064a 0x7b4000878f0a3a))))) (q (q (q (q (w 0x263c380090da6 0x211a083c31d0e75 0x1dc402483271786 0x13340a781070012) (w 0xcac000878f0a3a 0x278c3c58787064a 0x43c7832b064e 0x16340cc40018f36)) (q (w 0x6000871d05ee 0x23fc43e80f5025d 0x1d3a004c15b137a 0x65c21b4049824e) (w 0x251c227410781ee 0x162c59b8741015e 0x8d40d481530f3a 0x17941f184470da6))) (q (q (w 0x1cdc05285b11012 0x18ec3a040af8b62 0x10cc218834b0b16 0x47e35e85b11012) (w 0x10dc08781770389 0x47c1fd85e1025f 0x1b4c11a81a902a6 0x20242f283e3088e)) (q (w 0x2bc22285b10e6e 0xe2423e8cd2815f 0x3cc1f1411f94c2 0x2be057813d888a) (w 0x17842f28153025d 0x16c439b880907c6 0x64c21b412f827a 0x3040974151888e)))) (q (q (q (w 0x223c09e81510352 0x4be2d883e30bca 0x824338830d0edd 0xb4c6e9813d83be) (w 0x18f416882cf156e 0xacc1b186170aa2 0x10cc05e843106b2 0x1b4c2238d390b62)) (q (w 0xfec235821d000e 0x60622283e301ea 0x4bc0c081570351 0x2be1f185e5015e) (w 0x1114057800d020d 0x2be2c983e3088e 0xeac2a88bb10861 0x13d411a8089054e))) (q (q (w 0x1c18283fb0da6 0x298c0a88ab7011e 0x164c2d8879d07c6 0x41e22384450712) (w 0x232c09e83ab0701 0x1c18286d31a72 0x2adc21b808f090e 0x164c3ce83e305a2)) (q (w 0x111c22283890b62 0x41e2f281070352 0xb4c08384af0c6d 0x11141f180f3088e) (w 0x182422283e30986 0x7144a04107888e 0x1784404815301e6 0x6a40bb85930e6e)))))) (q (q (q (q (q (w 0x16c422285e50326 0x4be083844707c6 0x30402fc05f021d 0x30b403d854e827b) (w 0x27941da86bd0792 0x18f41ba80af0bc2 0x4bc1c487b3020e 0xf8c079810f088e)) (q (w 0x16c43f485b1088a 0x30405e888e815f 0x43c02880ae8183 0x41c0cb80f30182) (w 0x16c4223844507c6 0x2eb455b814c815f 0x1d3a083c19302ce 0x19ec3a9874b150a))) (q (q (w 0x4be04987450e32 0x205a0a0c1411065 0xbbc3648303104a 0x1da40ac873082a3) (w 0x44c3524181902a 0x2ec06c800d000e 0x62e4a684f88307 0x1cc440a81d50e9d)) (q (w 0x32a0cbc8170ed2 0xa52065c30b0376 0x12438841998376 0xb42024c0930096) (w 0xc5c0e98171058a 0x2dcc29388ff0326 0x1a7c1e8896282e3 0x1d1408d81150cae)))) (q (q (q (w 0x6ae06680930eaa 0x18cc06982c30b5d 0x5c447f81931222 0xec459784dd06da) (w 0x6ac08d8201019a 0x12c13b40d38286 0xf2c03441b982ae 0xec406981b902e2)) (q (w 0x45408d8201019a 0x12c0d58157010e 0xc6c293849e81a7 0x34e0d5820101a6) (w 0x48629382ad0241 0x484103818705cd 0x6ac069831711d6 0x34e02582010232))) (q (q (w 0x321433b83070cf1 0x21c21d82a88243 0x12c0698121137e 0x12c069829682e3) (w 0x2bbc18387148357 0x5c40d584430b16 0x12c0698121137e 0x1cdc4b1869c81a7)) (q (w 0x155c08a8895060e 0x46c06980cd0762 0x55c0258171937e 0x1d4c2b982e28357) (w 0x12c38c80d30e9e 0x162c049874b0cf6 0x6ac08c80930eaa 0x6e62b9830e8357))))) (q (q (q (q (w 0x1d142ab8ddf05dd 0x34c06683b10236 0x71608c80930356 0x3342928c6b1bc5) (w 0x19ac2858622839f 0x7440e786d683a3 0x46c06980cd00d2 0x73e0d581150232)) (q (w 0x73c0e8c6d30469 0x24920e2c1c501a6 0x48450189bf0876 0x21c06981c5054a) (w 0x4860d5804b0236 0xbbc6f189631b4d 0xec42ab81150232 0x55c08d80d3019a))) (q (q (w 0xce403783a68357 0x6ac03441c5846a 0x12c0b880d3038a 0x70c08c812e82e3) (w 0x12c0b8812101a6 0x4861f784b081a7 0x2b6c0d8815b0a75 0xbfc049871900c6)) (q (w 0x4be069802f10c6 0x29409786230cad 0x1d2c1a88745084a 0x24c3a180cd0126) (w 0x4bc1bd8048825f 0xbfc38c80cd06ae 0x1c62097c09301a6 0x34c17f80930b26)))) (q (q (q (w 0x16340498b4e82e3 0x1c640b883e5025e 0xaec04980d305fe 0x34c17f80930e32) (w 0x1c1a097c8cf0127 0x1c54002817180b6 0x6ae06983a50b1a 0x17c32986230e0d)) (q (w 0x273c0d5890314ba 0x6ae06983a505fe 0x273c0d580f3077d 0x1c0c04982ff0762) (w 0xe9415d80cd0b26 0x188c6a741ab81a6 0x6ac08b8653145e 0x34c1d2858d0b26))) (q (q (w 0x16340b887148357 0x34c1d281ab000e 0x6ae02d889082e3 0x129446f858d0272) (w 0x6c60b8806f0126 0x24c0ec82c704d5 0x33c0d8810f02e2 0x33e0b880930362)) (q (w 0x1345ef84111401 0xec453185370322 0x5c42528593019a 0x2cc05f80a50126) (w 0x33c133858d0576 0x18ac5ef8a308363 0x6c407788d9009a 0x2fc05982bb0b1a)))))))) (q (q (q (q (q (q (w 0x3340b884a5019e 0xec41bc40b38126 0x33e066809301de 0x32414d8dfb09d9) (w 0x3440908aa30166 0x3bc3698aeb06a2 0x3341d8809301e6 0x1bc0ed81d68243)) (q (w 0xb943ec417182b6 0x9b4017817105d6 0x48435580d30166 0xec43698aeb019e) (w 0x24c06e80f301de 0x30e2017c2bb019a 0x32469e83a5087a 0xaec51880d30166))) (q (q (w 0xe94066802f0e0a 0xbe069809301e6 0x1f3c3588bb90fbd 0x228c04980dd01e6) (w 0xbe01780b30192 0x12a406688bf03b1 0x87c15d87bf0f7a 0x1343da806f02b6)) (q (w 0x3ac017870310fe 0x24c1d280ef01e6 0xbe05980d30536 0x16c3db40cf87ba) (w 0xe9438180cf1b86 0x48606980b30536 0x12a45dd89e71119 0x4c4321862b0662)))) (q (q (q (w 0x5dc01780cd0762 0x6c64f380cc82e3 0x24a0e7c3d30199 0x9f433441d3978a) (w 0xd440e98049039e 0x18c0288121019a 0x4c0b9858d0272 0x2cc017809312e2)) (q (w 0x163409c805b0fbe 0x61c06781c902e2 0xaec04981930322 0x2cc4b880928027) (w 0x24c009817d005e 0x4bc1df40138166 0x48406683b10576 0xd445ce80d3074a))) (q (q (w 0x484066843d0e1a 0xe9405980c91a7a 0x3a024c01301a6 0x12438a82930512) (w 0x24c06983a5031a 0x43a007c0130166 0x34c1d2800f14ba 0x1c5a007c013005e)) (q (w 0xddc149871518f2 0x32469e826d031e 0xe9404982bb0166 0x1c12024c12101a6) (w 0x6b40d88961040a 0xec4387819d0952 0xaec0bb80b30536 0x34c1d2800f007a))))) (q (q (q (q (w 0x33401780930026 0x34c1d2870d0092 0x2cc04989710026 0x24c017825b005e) (w 0xb44049400f8166 0x95c06788ec8027 0x24c059800f04ba 0x6b40b4403d805e)) (q (w 0xf4009829f1256 0x2cc017800f04ae 0x238404980d3074a 0x3a4007c0d305fe) (w 0xbe00780228027 0x3c112403d9172 0x24e45187bc8093 0x10bc22a83d10921))) (q (q (w 0x3c23240b3801e 0x105c28583f48193 0x3c12840cd8fc6 0x34e295802e819f) (w 0x4860078a7f0045 0x484486851511c9 0x48607a82bb0da6 0x23941c482bf09f5)) (q (w 0x85453f80d1121a 0x48439880f50e9e 0x3d453f80230da6 0x35040114121801e) (w 0x2aa2097c00f01ea 0x1f8c18181c3015a 0x2434472884308da 0x25604a8121025e)))) (q (q (q (w 0x48640a87f70fc5 0x8c486899111c9 0xd4c04a800f1a82 0x4e65548302825f) (w 0x1c16289db02bd 0xd4c235812f002a 0x57a0b4c00d012a 0x1c16281690c8e)) (q (w 0x2541a9812f002a 0x3a4401412f801a 0x5a600782aa81d3 0x5ce097817194fe) (w 0xc420bec4890351 0x4bc007899114fe 0x5ce0b98095012e 0x202c40b82bd1005))) (q (q (w 0x3c04b80951322 0x2eec0c984e68363 0x3c04a8097001a 0x72436984f48393) (w 0xe840978a8d0a32 0x25404b800d1776 0x4bc0e8817c8393 0x5cc0d881c91776)) (q (w 0x3c04a800d012e 0x40e007810282e7 0x5ce09786bd02e5 0x8ea0bec6bd025d) (w 0x6c600784b70a5a 0x72604888bd1095 0x73e04880951179 0x25c49582d30542)))))) (q (q (q (q (w 0x46406641d1801e 0x7241c481d10ed2 0x3361fd87c1012a 0x3340488065119d) (w 0x7263698db2819b 0x33453f81cf0799 0x3340e4800f025e 0x336097800d039e)) (q (w 0x24320e4c21d005d 0x87400780231322 0x33604a80cd025e 0x8a0e7c90d005d) (w 0x25406687ad0362 0x2560b9817d001e 0x29fc06680e90f59 0x256007812f012a))) (q (q (w 0x10d2066c5570825 0xc0c1b2826f05c2 0x1ba41de82a10786 0x433581a90fe6) (w 0x1ad43f1884f001e 0x1da404a81170222 0x3a63e087310232 0x1f8c2ab884f06c9)) (q (w 0x4be45e81170222 0x3a6055809501d2 0x4be0558095025d 0x2e2413081790e9d) (w 0x227c028805300aa 0x2b4401882910ca 0x6a43f986e90106 0x2344000800f0e62)))) (q (w 0x3a409781170cd6 0x4e2029c1190ed2 0x15604a87e3109e 0x152041c3ef0a09) (w 0x15608885930b1a 0x5380a6 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,67),(1,14942159955973048975366),(4,71032730817071915745009831),(7,63),(9,8188125263),(11,14161666199),(12,8043483056851655598168),(13,98531217830747915955060808),(14,91818415824993),(15,986402130733948992),(16,114363102060679),(17,8188182590),(18,963884132261617799),(19,102262299803710),(22,891813343278465159),(23,999534),(25,166075409194569132504813759595213142310929),(27,170159960956085298622668619511475581870094),(28,15704957051),(30,16711630958),(31,581890458266250536891381235826),(36,8389509211),(37,1581239),(38,100615448510550),(39,12214255662),(41,1080948583233118320),(42,1080964526151721072),(44,8670956108524597166144),(45,100614307520609),(46,35738154885145),(47,84672462856327),(52,128655813894240),(65,594267439663496738741892636759),(67,14362787926),(68,8892398124745010569386),(70,1058466322848080019),(73,117657945555033),(74,131956093378672),(76,15705161839),(77,1116993323237687393),(78,1117024661265236065),(79,72543149884016043649269807),(80,117269494288329120636485649),(81,7896138809285666750528),(86,1761394),(87,14429413491),(89,35561027449908088595679966535969595471),(91,117661636976779),(92,37178933583177474428526617),(96,118207634555004),(98,1058466323385409690),(100,14630674542),(101,131949583147055),(102,8855364976075170570265),(103,30790016974870),(105,8188125231),(106,4612235507614672707613),(109,995415927595483293),(112,9150517408498885935224),(113,113262180917326),(114,581900130890490747562029564038),(115,74961296846812309174837335),(126,8633913992245169733770),(127,72845455409661261185933454),(129,131955220758575),(130,1121515617918664857),(131,1058448728514576526),(133,8670987630975357657242),(134,8080606260471344087182),(142,963883582840430656),(143,8855495625552529318023),(144,9150666008041175777336),(145,98968060395688),(147,1080966727188471920),(148,262473513392659557448776220682),(149,8670987648569691291822),(150,563003285573967897),(152,873792345753075846),(153,873796743799586950),(154,124804368777350),(155,74962293200720405942624408),(156,9150666042125767680092),(157,1085484072456282306),(158,118207835938951),(159,873797843311214726),(160,1058445979802788013),(162,302093943761077187263253168183),(164,842273747646120104),(165,7121294495597609738408),(166,810744151738220686),(168,8855419019270699049048),(170,9150449853955188408377),(171,14429937839),(172,66524816007216),(174,932356185352691847),(175,68312389427989571186147442),(176,75264524655602621618643078),(177,8670811987839701573747),(178,8634008573885799587975),(179,1058448728514699406),(180,16107815034),(181,8670956121173276352647),(182,8670902070828774801523),(184,1080977172749770864),(186,98967590625448),(189,16711893115),(191,9150427329908933083256),(192,9150666030035837517872),(193,927842140230492307),(194,1116995523670302840),(196,136354072584312),(197,8043708243432174485601),(203,74962256118055784667807806),(204,131949583122479),(205,15704932475),(206,1053937981860438154),(207,1053944578930204810),(208,1053944579064422538),(209,70730204160225930347069582),(211,932341339932147846),(212,11677450286),(213,824239005419749497),(217,1080993117078151307),(218,129204831510667),(219,130302598029450),(220,37783396492990288788643865),(223,8634062628074497925234),(225,2039922),(226,1080993116138725551),(227,864776896872423488),(228,945869731536986222),(229,1053948977983152251),(230,136355146301551),(231,16108044410),(240,113259899117592),(241,1116976274834137143),(244,1058448728514551943),(247,15704997984),(248,67077793439806),(251,136353803976784),(259,9187347845152077373612),(261,37783433386475137605541914),(265,563017031214751806),(267,14026547292),(268,113262180819002),(269,842266599142613106),(270,945869731537051763),(272,15704383584),(273,75264524660117768198791362),(275,1053962167826898983),(276,1117012560395837527),(277,819754100241612915),(278,56221839838157080735432850),(280,981902374631907408),(281,102816418226315),(283,968306909193363482),(284,11677851755),(286,128653062004760),(287,544983388365709337),(288,128656685883470),(289,467997858884264306003884032134),(290,53332488609809),(291,8855364992570999177303),(295,594277112029450982444673728599),(298,8188182587),(300,873798944500670602),(303,113258019872839),(305,8080516178031825715357),(306,72844680538322124993282214),(308,74962256181087480773615663),(315,136353804632179),(316,62265066808017147323080719),(321,1080944184179867759),(322,1058463574069207179),(323,9150287705671201398812),(325,8892118864732729049230),(326,4169432588351288385583),(327,510089329938044392780948045871),(328,9150566958538603757665),(332,113257885450287),(334,563016480385064989),(337,102816753819818),(343,66526963794007),(346,37178933357983199677308966),(347,549472143847866410),(348,9150449851753615007760),(349,1499250),(351,770182610449481754),(352,1099002567986659442),(354,7158178972145177116786),(356,124808731189362),(358,15235178610),(364,35738087784477),(367,35738289111088),(372,15704490095),(373,35738154893360),(374,65891032479494859290763289),(375,6510280784),(376,8670956116774357254286),(377,13893034107),(380,129206576603275),(382,136353804157017),(384,9150404794861318799407),(385,6510313560),(388,128655343607866),(391,4464634536726706446361),(393,66527433523256),(394,120410819158130),(396,963884133267914886),(399,1058459724167897239),(410,1085496717980950733),(411,1058448728581857422),(412,1058452027854938254),(413,9150512881256066572303),(416,105565599793213),(417,128655343599712),(419,131956025974874),(423,563016478237351961),(425,120410684416114),(426,119856968982552),(430,14161436786),(431,563017031416119356),(432,544971293200973879),(434,6510313552),(435,36876702128282065955201053),(436,35738154917936),(437,986399381619105906),(438,1121528812326477993),(439,128653330341916),(440,9150404799259365326896),(441,53332488708176),(446,8080637785666051260531),(447,53332488708184),(450,9150094020099690733585),(451,8670987648570161209459),(456,6899902034917157068915),(459,1080966725309087856),(460,932347939418136715),(461,170161456540441796331366764112777616883778),(462,119857237205080),(463,1080966173338091578),(465,4612231007314452684829),(471,1080969473349263407),(473,495439944778072134),(474,495439944778072078),(475,495439944778039310),(480,4243142982560129671193),(485,9150512887854747361367),(491,13893034094),(495,9150566931048329642044),(497,12483256435),(498,14362820694),(500,102262836715616),(504,113809789468807),(505,8634062628076712738963),(506,986399379404103768),(508,9150548933143031603289),(513,579414578187675272741955616882),(514,842273747041992818),(516,118211392782471),(519,53332220174353),(521,53332153073689),(522,8080367511959618904086),(525,837722863112486970),(526,1058466322848465038),(539,6899902032168378056819),(546,14630740083),(547,15704481907),(550,136354006221005),(551,83571139043352),(552,128656686399550),(553,129207784136843),(554,927827294809759832),(555,292768064666460177),(556,13825335392),(557,837769593967460406),(564,68725987041360),(571,1085468127255675049),(572,869297544567668850),(578,1080993118353596618),(579,950359589014364275),(582,128650578780256),(583,67077390450735),(585,986391135013691527),(586,128650578870334),(587,8855301948774091194429),(590,1116998272919207993),(591,1085496165473321129),(593,1117012562409136157),(595,4612231017210728374301),(597,14831853648),(601,936862533691826311),(602,2454431560583041301546289728946210),(604,8634040110627459268779),(609,120409141239978),(612,698121168188039223),(613,128101225529400),(617,981870487116668955),(618,105561304449071),(619,9150566931048664883227),(620,5387070839945555566680),(621,1121528814205788361),(623,136355079848104),(628,14026547288),(635,1117010365533397084),(638,1080977172481114166),(639,1080963973576777782),(640,1085496168627699915),(642,72542412068296291466829906),(643,963883580156223566),(644,277331515939561726010775109666),(645,1080981568514555993),(647,981890279601455151),(648,4243188036150737166358),(649,963876435344416907),(650,8855495625552529318035),(651,1080969472007086127),(664,1058463574136578253),(665,309521886228307428464094838833),(666,36876406899304394916347960),(667,842273747041992855),(668,13825441903),(669,986390583378493498),(671,864776898751496253),(672,132505044328583),(683,131955220938833),(688,72846451619424479909306545),(699,62264992930953464291868719),(701,62126769504303),(715,65893320042408580932706362),(716,36876702128283715625492562),(718,299615645720186729164557500464),(719,113262583472192),(720,12483256422),(724,475423986818706656885985697856),(725,13960241230),(732,544999333096513592),(733,119860592762970),(739,66526963753040),(743,8634058125026505646250),(750,113809789468817),(753,553996086655246361),(755,58639839069354975732777094),(758,15704973435),(759,16712024187),(760,128657491779707),(762,68723839295544),(763,544997684231733304),(764,563012080190742557),(766,62128917282833),(770,8892393606303452627088),(772,129207046324394),(774,128657222656086),(775,3187015),(776,1053922586415644795),(784,7158160955548516860042),(787,468430990793433135),(789,80273610948710),(791,8855301932278463569979),(792,1080944184179867760),(793,2040035),(794,85768752603197),(796,1116972981198831736),(798,130305953980587),(802,475412501027287136226008105008),(803,1917155),(804,1117025214578426056),(813,62264992881413867182833678),(834,9150449852302700060736),(855,128657491091546),(866,8892199940523017183388),(867,1080969475833340048),(868,68725987041368),(873,1859699),(874,128655075270710),(876,932341891634372743),(885,113262583562304),(890,136355146326136),(892,96217603448967),(893,7084369463005371957271),(895,698125016478736426),(896,15704481888),(913,12483256416),(914,648571127261962287),(926,13087752315),(927,102264246067216),(928,136347697217651),(940,105560498765883),(988,981884782579671079),(989,1116992773347573876),(997,1085463728806281351),(1023,7158178969948368552070),(1039,100615448510488),(1042,8043428996612623147089),(1043,113813011112078),(1044,16107552879),(1047,136347026006112),(1048,136349643227225),(1050,1117024659184681049),(1051,9150666008040907219024),(1052,14630740064),(1054,1080943082252017745),(1056,806210858115325990),(1057,1058466873409683663),(1059,1058448728514674830),(1063,8855419025868775497821),(1065,105565599416384),(1066,963872582959571002),(1067,136353267253359),(1070,16107036779),(1071,563003284097818672),(1079,549505682375450686),(1081,544999333096259609),(1082,105560700477504),(1083,131954281144384),(1084,544999333096521784),(1088,581891969423525055727873900622),(1091,9150665977251427180591),(1092,14631256187),(1094,981864992377716826),(1095,80273610948732),(1096,80273610948704),(1100,7651115062),(1103,463901001410535438),(1104,102266796204086),(1105,83569729544279),(1107,517946396499173398),(1109,14765744323),(1110,102264782938136),(1111,130303873360014),(1115,8855365002463449587776),(1116,16711630971),(1117,1116998272918749241),(1118,113811198787734),(1120,96218677321870),(1122,113811266068650),(1123,563016481593065532),(1127,120409073827982),(1128,1080959577744744497),(1129,8043618165941666365563),(1130,118210385412143),(1135,102816082477195),(1138,16107815023),(1139,120410483581067),(1141,1085473625686343855),(1143,4501523518525920698394),(1145,117661167575174),(1147,8043645190834743615543),(1148,136347495137296),(1149,563013182722416702),(1150,837755299443515453),(1151,129205704024239),(1156,9150449805020545810496),(1158,16108044399),(1160,117112015798416),(1164,1053962171786944566),(1165,128654538301536),(1166,14631010397),(1167,129206173802669),(1170,62128917250065),(1171,594282251329500161835642519694),(1172,4464503913093844484121),(1173,120409141239986),(1174,113811735658631),(1175,136345884762167),(1176,7157994304219489812526),(1177,986400482137440410),(1178,120960977617083),(1179,8053899350),(1182,517946946456313882),(1183,914299450007707730),(1188,16107036768),(1191,7084387479603508658232),(1194,1085496166949920910),(1195,36876480744837932821069866),(1197,8892294527661272064134),(1198,8855401009271242760281),(1201,68725986951197),(1203,120409074057386),(1204,770182610516664370),(1206,14698438810),(1208,102816753819802),(1210,8633918497494601515146),(1218,1085495067505336495),(1219,563003285641371677),(1224,1058466323049865370),(1228,132502896590993),(1239,114363102478511),(1250,113813011087535),(1251,120410617757883),(1257,1058466322915647686),(1266,62128917250127),(1270,36574249303446723945619494),(1271,4464621029226963206169),(1272,436896997308817433),(1276,114363102445713),(1286,1053922586415644783),(1294,563003285842886721),(1297,113809789468811),(1304,4243215057748501389391),(1305,562999985160208413),(1306,109407313256470),(1308,4464548950739855573017),(1309,579421832738865784024302960774),(1310,128652525133840),(1315,128655746261056),(1317,1058466323049701515),(1319,981886983818403975),(1323,436899197137412125),(1325,4612231017210325770269),(1328,8855495625552529318092),(1329,1058448728716075162),(1330,7158129430352400441490),(1331,644071377401937999),(1332,1121528814205608112),(1333,37783470306985980824371256),(1334,927843786075037774),(1335,981886983012835344),(1336,103366643605651),(1337,4381495706021261461097490666356870),(1339,563016480385097753),(1346,4464621029226963197977),(1348,8855328947281171587153),(1355,129205167079563),(1357,68723839295536),(1363,8670987639222433071242),(1365,1121523865061097589),(1369,563016478237376565),(1371,102816485294234),(1375,113261912383542),(1376,131953610055734),(1381,1058449279075868826),(1384,120406792102030),(1386,819751350858530950),(1387,896312544523829383),(1388,120960977551507),(1389,1085463728604979342),(1390,114363102445743),(1391,8634058125027579117706),(1392,8634058125027579388042),(1397,71032730812578761746538634),(1409,1080993118353195178),(1411,684599924280991799),(1413,864795044317855900),(1417,873796744135131270),(1423,13893132463),(1425,508942495712141337),(1430,1058470171944542378),(1431,1121528814071316649),(1445,981868841540862042),(1447,1117010367815032890),(1448,544971292731105297),(1450,14630740070),(1463,128655343706208),(1474,136355548954735),(1476,102814606057614),(1479,1058470170803527855),(1482,986399381686542483),(1484,67077793128495),(1491,6862977020473640075402),(1492,85221144526906),(1494,842269349196808334),(1497,3579064714900315496473),(1499,8670951612624504545455),(1501,8634062630277010899082),(1504,436896997308571670),(1507,96768768532615),(1509,1058442681200550027),(1510,436884902144081976),(1511,120960977551547),(1515,1058466322915647630),(1521,136349643120727),(1525,136351925100664),(1527,136353804386393),(1530,1053959970750283865),(1536,873804443132747949),(1537,3800466176732373311510),(1539,58639839069350577686372486),(1544,3800421136337515962385),(1546,6309281904905026920462),(1548,819751900950118568),(1559,128106460790951),(1563,515045623493308057539496787994),(1567,4612231017210392829981),(1573,1058463574068936843),(1598,66195846802871445708161179),(1607,15704383535),(1616,128655343706227),(1618,1116994972370567226),(1620,436884902144081968),(1624,549472143847866394),(1626,36573806464468972835561497),(1627,737849139562564882072722587692),(1638,1058466873409659027),(1640,932345739992227975),(1641,1058466322915647623),(1651,100067437764742),(1652,563016478237351991),(1663,15705260155),(1670,680106771759169623),(1671,7084391996402779259034),(1673,932341891634348167),(1685,13825335343),(1692,1085496717980688557),(1696,131953878589552),(1699,131955220668463),(1702,7600923328665922953231),(1712,131957099815024),(1714,131956026073200),(1722,864793391291850816),(1727,1117021365079072888),(1728,15704998011),(1733,4612194984015663063088),(1738,9150422813660022513722),(1740,1116976278793887833),(1741,1116978477548707933),(1747,963853891463290969),(1751,8043708236831480209423),(1754,1080992565912625264),(1765,1058470170803527819),(1769,810742502201974899),(1772,4612231017210325721117),(1775,7896044216647773003834),(1777,7895909108658951888924),(1790,7158178974346951868550)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577808 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2543e98475102d 0x3a602980d90d6a 0x34408c8497046d 0x36400383970e9e) (w 0x15439887c100a6 0x1f8c0e1813880ab 0x1f4c02a84170106 0x36404a8007072e)) (q (w 0x14e3f180e900a6 0x1f8c0e188350605 0x48202ac7e3109e 0x13c416081c30ae2) (w 0x23c05e82730632 0x45445e87690122 0x1cc456a805501b2 0x239448680750576))) (q (q (w 0x14c3488095000e 0x20e427830280ab 0x33202ac0551051 0x23e3e086910226) (w 0x2543e98d0d1179 0x183c00d409181b2 0x104c00083d90142 0x6a4295837f08de)) (q (w 0x1a443f9866b0122 0xec43e0895d07de 0x1f4c0298055011e 0x1f8c089800f012a) (w 0x3ac2ee88e48037 0x142c2888505014a 0x1f041f780530fc6 0x6c04a87d300aa)))) (q (q (q (w 0x93c0258124811f 0x14c04a87c10a16 0x6e02a801b011e 0x22f4468408f8b26) (w 0xb7c35a80d90226 0x239400d80bd05b2 0x1a44047873104e6 0x14e3b4800f00a6)) (q (w 0x178403a82bf15a9 0x20a43e986b501ae 0x1c10a8053022a 0x23c3988055012a) (w 0x55c414405391ca 0x14c3a7401b8036 0x3c65a401b8036 0x2546b2802280a7))) (q (q (w 0xd82011c00f0036 0xb6c02e4055801e 0x2460fa8140811f 0xb7a04ac00f0381) (w 0x3c12940a1801e 0x336007859c817b 0xa06bc00f11f5 0x3c51c40038002)) (q (w 0x48600781a881d3 0x12d2097c00f1565 0x3c5e641398002 0xde00780368283) (w 0x21ba0b9c00f1251 0x41cd4179801e 0x5f600785348003 0x253a0d4c00f06e1))))) (q (q (q (q (w 0x3c10941b1801e 0x74600784508383 0x115a0e9c00f1951 0x3c0f841d5801e) (w 0x7760078a6a83b3 0x12520efc00f091d 0x3c14c41ed801e 0x516007814483e3)) (q (w 0xe7a013c00f004d 0x3c0cb41f5801e 0x3e0078198832f 0x21d20ccc211019d) (w 0x146c4f641fd8096 0x8261d8865a840b 0xda108c881020d 0xa1448640379b16))) (q (q (w 0x323c01742139052 0x7f60fe802e843f 0x164c1c5800d06f9 0x164c05b42258576) (w 0x10456a4225844a 0x434112806d000a 0x1b6036838b0022 0x896008838b0219)) (q (w 0x892117c49f0d89 0x1824625422580d6 0x89401d80410716 0x106650802e8077) (w 0x3dc02080ad016d 0x48401d8c8f044a 0x3334072403b80da 0x2b6401d81350076)))) (q (q (q (w 0xf24265855080db 0x14e401740e585de 0x1f1c6d38c02844b 0x8d63e38697014e) (w 0x44403c83b10315 0x223c3ff804680f3 0x2f3c37c8933075a 0x11e568879d01e6)) (q (w 0xbbc294803d05f9 0xecc1ba8079008e 0x484088852906a2 0x1f1c1e882351822) (w 0x11e3e383d114ce 0x1f1c2e3858d1039 0x11e023873707a2 0xba03cc1db0141))) (q (q (w 0x18456d418b8432 0x8b40b7814c80c3 0x2a6c29c416f83ae 0x13bc324422d8432) (w 0xadc01a8cb0846b 0x334c1c4806c806b 0x8ee2d88012846f 0xba0d0caa70341)) (q (w 0x124447424b8b62 0x14ac19889c7111a 0x4d4098832f0342 0xba0d0c1210c56) (w 0x12ac455424d8e7a 0x16ac1e484690ef6 0x93e098888f1122 0x17c2009c62b0026)))))) (q (q (q (q (q (w 0x68400988d311fe 0x1cf400942518262 0xb1c4b642538262 0x94c47f80130336) (w 0x944009c1a10262 0x3654187867a8343 0x2bc01742518ea6 0x95e158802684a7)) (q (w 0xba12dc723005d 0x2bc0f8425d8132 0x3f607e812084c3 0x482133c9990241) (w 0xf8c05642038406 0xa1667f802e84fb 0xa263e886c91021 0xf2424d8a350789))) (q (q (w 0xa566c0802e8527 0x110c407858b17e9 0x19a214bc1190d1e 0x1eac14b811b081e) (w 0x6640cd42998076 0xf2426789848537 0x2a1417783131016 0x19a214fc27b1002)) (q (w 0x8040ff880b124a 0x52c103832083ff 0x29a4475414b9802 0x67e0cf81ad035e) (w 0x2434597814b1832 0x1e340e181ff03da 0x52e14c82970096 0x1cbc08c829f0d1d)))) (q (q (q (w 0xa5c0a5880f0096 0x87a0a5c2970512 0x52e0a581210bde 0xa6a0d6c1150d65) (w 0x11fc40841af84f6 0x203c2218303035a 0x52e08c868f0296 0x1d7c3ec89870f91)) (q (w 0x7e409041ad8d56 0x61e0c3812083f3 0x4820ffcbad0241 0x17142dc416782ce) (w 0x3a6017828101d2 0x48213dc4c502e5 0x7741814107820e 0x1d14288874283bb))) (q (q (w 0x24602580908513 0x48214bc36d0241 0x27945364299971e 0xb6c29981d28537) (w 0x116401741d388e2 0x1d0c5a7841a853f 0xcbc0d084fa8543 0x3dc0bf42a5802a)) (q (w 0xba0bfc6390322 0x7643f142a78442 0xa843a241d98fbe 0xaa667487e88543) (w 0x282155cb4f0d91 0xf6c06642ad83e6 0xfbc61b40cd83e6 0x8fe11f867c83e7))))) (q (q (q (q (w 0x10e423684e9046d 0xaf627f87208567 0xba15fc1770dfd 0x111c0bc42c187d2) (w 0xb0e023867082f3 0x14e416d88c710ad 0x41b242cf8432 0x21e4220843f0a5e)) (q (w 0xaac2c9815508e2 0xba000c5730e8e 0x164c1f24155970a 0x5960b281208557) (w 0x482159c2b3055d 0x171402a42df99a2 0x147447e42e190f2 0x14a435342e38c5e))) (q (q (w 0x1d0c024875485cb 0xbd6034812085cf 0x52a17bc2b3088d 0xbfe1a1802f0b82) (w 0x1f8a034c0691235 0x1ab2182c7a30a3e 0x1f82183c7e91bb2 0x2b5c56a414b8296)) (q (w 0x19c07f430b878e 0x9ec4f8406787c2 0x9ee069872c81ff 0xa92186cac1005d) (w 0xa96199800b0022 0x1ac20e7cd81039d 0xc3e3e7874b1466 0xb02188cd2b004d)))) (q (q (q (w 0xe3c1be4305860a 0x3652078c00d01e2 0xf6c1778ddf0b16 0x26ba18bc74f0cae) (w 0xc5a18dc075124e 0x95e08d811904ae 0x13cc53083a9135d 0xc6a18bc3890256)) (q (w 0x1b4c18b431b8712 0x14744188018863b 0x32408a811b0232 0x6441a80828033) (w 0x104a00cc1150232 0x1412041c68d107a 0xf941f780830a3a 0x32400c858b068e))) (q (q (w 0x6608a811b0232 0x10ec6d38a330d0d 0xc7400c40839bc6 0x644a482c08033) (w 0xb064d781208033 0x640a5885d03d9 0x1a6034802e8033 0x95a18ecbef05dd)) (q (w 0x64182801911ca 0x1d4c542874a8033 0x42420e42578cf6 0xe244f883f50696) (w 0xc76056831c8213 0x482190c1190032 0xc6c268834b0c4e 0xf6c537866f13a6))))))) (q (q (q (q (q (q (w 0x334c318431b8792 0x14c418d80231aca 0xc841e4883d05f2 0x64017811b015a) (w 0x7da17cc0190386 0x43a18dc51d107a 0xf242598bd701f2 0xc6c011863105de)) (q (w 0x84c4148bef00ea 0x46c08a80ad0386 0x84e00c82f90232 0x46c2ab81190639) (w 0x239401e80190426 0x2fbc2fb42138426 0x24bc3f38119015a 0x252401e87e30fbe))) (q (q (w 0x95a109c0190426 0x464109890d05fe 0x95c6da802e84af 0x640e18213121a) (w 0x84c5b780688033 0x25a460c40198032 0x222408488ac80d3 0xf945f78455005e)) (q (w 0x46c08c8027015a 0x25a44624027822a 0x14ac16e81210402 0x20c46cc8287042a) (w 0x45408c80191b2a 0x15cc12841098bc2 0x93a109c7550ea6 0x4ac596816b01da)))) (q (q (q (w 0x3161d8803b018a 0x42413b86d3073a 0x42608a80270096 0x129c0b5c2e50d61) (w 0x84c084853910ae 0x9e01381150232 0x9c056811909ed 0x210c18a813a8213)) (q (w 0x11b448e88ab046e 0x9c08a80190212 0x9c05683e50796 0xa2a013c1150236) (w 0x4ee090810980ea 0x84e08c858b1bbd 0x27144ad802b0211 0x20c095c3890256))) (q (q (w 0x84c10a858b07ca 0x9c08a81190032 0x162c01340838da6 0x8de17686968427) (w 0x20c109812b0739 0x1b4c08a81190032 0x115405985068107 0x1b1416980688167)) (q (w 0x804048820711d6 0x34ac10c8121042a 0x20c10983e50166 0x46c08c80190096) (w 0x70c01388b9022a 0x8044624027804e 0x20e05381ae80d3 0x4dc117895509bd))))) (q (q (q (q (w 0xa52048c20100ea 0x140cf4137804e 0x424034809102c2 0x45409b82390402) (w 0x9c0a580190232 0xf92013c02703a2 0x314095406982e6 0x1d143698dd90f92)) (q (w 0x1a2048c7e90d5a 0x4240a78091015a 0x1f9c12d852b0242 0x4aa034c7df0d12) (w 0x1b4c49e84d30b16 0x46403481c30e8a 0x1d143f482dd03de 0x1c8c14f81150d5a))) (q (q (w 0x48200cc019004e 0x64c0904027832a 0x2460ad812080d3 0x482039c0730241) (w 0x6ec03b406f80de 0x4260eb812080ef 0x672095c2010241 0x6ec10641378376)) (q (w 0x6460c8812082b7 0x4820c9c1bb1051 0x18c090419583f6 0x1d603a812080c7) (w 0x4820cec8af0241 0x2304090419f938a 0x74656a8120835f 0x4820ebcae10241)))) (q (q (q (w 0x2c7c09041ef8722 0x8065d3812083f7 0x482103ca650241 0xb4090420d95d6) (w 0x84e4238120805b 0x482117cc070241 0x18840904239917a 0x9465e38120849f)) (q (w 0x4820aec15d0241 0x12cc090425795ba 0xa1e4ad812084b7 0x482145cc7d0241) (w 0x6cc09042dd88ee 0x90e0dd82428367 0x482172cbcb0241 0x6ec4ba42ed91be))) (q (q (w 0xbfe0dd840285f3 0x12e218acbb70241 0x534090431b8376 0xc765658120829b) (w 0x482190ca630241 0x8cc090410b8216 0x49e09381208467 0x482191c1bb07e5)) (q (w 0x124c09043258f96 0xca619b8120864f 0x482132c2650241 0xc7c090432b8df2) (w 0xcb636c8120863f 0x48200fc01f0241 0x173c09042118422 0xcc656d8120865f)))))) (q (q (q (q (q (w 0x48201fc03f0241 0xce409043338732 0xce66898120866f 0x4820f4c1e90241) (w 0x6ec12340898112 0x5b60b68120848f 0x4820c2c1850241 0x1ffc09040e181c2)) (q (w 0x6d60da81208687 0x4820d3c1a70241 0x24090415782ae 0x60e0dd81828013) (w 0x4820ddc1c50241 0x184090416f82de 0x5fe0bf812080c3 0x482033c0670241))) (q (q (w 0xc2c09041a38346 0x7160358c4a8243 0xc1e3f383070f91 0xc2e450827b009d) (w 0x13a00cc0190096 0xd16025872d0a56 0xce2159c2b3010d 0x11140fa43498056)) (q (w 0x44c544883683eb 0x76c084802b0222 0xa0c02a82e30142 0x9d400c851d0036) (w 0xbc0c980751292 0x344171893c8037 0x20c405a82390222 0x200c0a2817d010e)))) (q (q (q (w 0x64c4a481b50036 0x92400c81f5005e 0xaca00dc275088a 0x21dc3ac417d815a) (w 0x6a0fac0190e72 0x6e0fa86d3062e 0x21c0fa8145032d 0x92400c801b015a)) (q (w 0x1fc39f401b83b2 0x2f5c156831902ba 0x350444480ad0712 0x9d403a801b07c6) (w 0x15ec6a0401b83ea 0x7d413a801b001e 0x51600c88528037 0x1cfa0cbc01b11ca))) (q (q (w 0x27bc15688ad022e 0x5a43918d410b42 0x6e00d819704ea 0x6e00d8beb02a9) (w 0x44433e849d10e5 0x9242b98dd90d42 0x2b4157808682ab 0x7c3af847102aa)) (q (w 0x1d9412481450a56 0x6439c876f0ec2 0x1ce43b785b70dd6 0xf5409c41458032) (w 0x19c42ba82ef0626 0x44408987bb1b32 0x24f41a082d705aa 0x64060823901a2))))) (q (q (q (q (w 0x1d5437982750492 0x9d416c86ba8183 0x104c14982ae8273 0x4e40888697014e) (w 0x1d412480c1010e 0xbc2060c8090eaa 0x55603a81fb01be 0x4e408880ff0d2d)) (q (w 0x202406080ad010e 0x9240da81450eaa 0x15841a440c1805e 0xbc45eb841d0a76) (w 0x6436980010e86 0x603a81fb09c2 0x1a7c08881550b2d 0x40568855130e))) (q (q (w 0x33a406081450036 0x2022000c1450182 0x34c3a540c181a6 0x51400080c119d2) (w 0x2b442a82e08003 0x3061f182750eaa 0x41f1817d1111 0x33a411280018492)) (q (w 0x3fe0a280010316 0x30607f80c10289 0x133c08981b70a99 0xcc400e83130102) (w 0x1cfc1e4820300c6 0x9f417e804705de 0x16dc2d080e3036a 0x54c15a8054803b)))) (q (q (q (w 0x3fc2d080c1003a 0x9d400d82490002 0xafc0904001828a 0x1d1200dc38905e2) (w 0x60a280010552 0xca00ec5f51039 0x19bc00d87d709ae 0x44435c8d9b022e)) (q (w 0xbc42b852900ea 0x1e643f384e10492 0x78c40e82db100e 0x1db43a98beb003a) (w 0x201c06980190002 0x8fa000c00117d6 0x35435c401b823a 0xf4000401d8fae))) (q (q (w 0x11e0e180008067 0x1d5202ac2730781 0x1d2c00088b90382 0x121403640818e9e) (w 0x2022036c389023e 0xcaa060c51d03a6 0x9cc348811101f2 0x205c01182830bea)) (q (w 0x239418b83470182 0x6d4019894910ee 0x22e412480190102 0x22e400786d30002) (w 0x2aaa007c0470002 0x69427a835f0112 0x20649f84fa808f 0x15140ae408992d2)))))))) (q (q (q (q (q (q (q (w 0x3145eb828709e6 0xdca060c0750712 0x293c47982570792 0xcac05581a6818b) (w 0x31608880c50472 0x19ec6ef80a70511 0x38e3a28249010e 0x136c41384ef0101)) (q (w 0xfbc23880e3018a 0x1d43a287550e86 0x3c36980c1036a 0x924000858b010e) (w 0x44452b86ba8103 0x1fa43ec83ef046e 0x293c4b481d0818b 0x23dc0888b4b0472))) (q (q (w 0x643af82db0bea 0x8540da80751172 0x162c0438081018a 0x3c36980c10492) (w 0x4442d440e38002 0xb6c04440f98d42 0xfbc519847101f2 0x17d40888b068113)) (q (w 0x28cc04487610d5a 0x20410a80c501c6 0x92400c858b010e 0x436980c11172) (w 0x6f442f4081801e 0x202410a82db056e 0x14ac3a587650fbe 0x445c80190102)))) (q (q (q (w 0xce00081c30066 0x1e2033c20300cd 0x11c094407984e6 0x138401a82b702ee) (w 0x9243d28683020a 0x85415286d3066a 0x9bc138826d05b6 0x22e40c54047914e)) (q (w 0x32da040c0010066 0xc30d822d03d6 0xd402380850152 0x162c04384e1127a) (w 0x85429c82db0492 0x642cf80011172 0x45c32e80c70d9e 0x22e40178033001e))) (q (q (w 0x15434180810002 0xcc45c802f0b3e 0x162c04380810032 0x1ac2001c2490002) (w 0x199c1e889630222 0xc294868d022e 0x11642cf853900aa 0x162c0438081005e)) (q (w 0x445c82490032 0x86417340038066 0x1a9a007c0330006 0x1a0a01aca330222) (w 0xd610a8035011e 0xc3c088808f0d19 0x16ec29c80350a52 0x3c10a802f0b3e))))) (q (q (q (q (w 0x445c80190006 0x7c400081c30066 0x600088b90066 0xe021802702d9) (w 0x8e2007c3e113f1 0x40e7402781da 0xd60ed81a88067 0x732021c0010529)) (q (w 0x6452382e919d2 0x17d417440478612 0x41848019148e 0x3f447386ae80ab) (w 0xdd42808c2f01aa 0xd941e482c104ae 0x1a3c088836f08fe 0x92402a807504e6))) (q (q (w 0x6452383090066 0x2646478d8105d2 0x132411c40818002 0x744022862a810b) (w 0x2d405880ab050e 0x204291868d010a 0xb6c02a827300ea 0x291c64783090132)) (q (w 0x6402182e90442 0xce00080330492 0x70c00080470085 0xce18680018066) (w 0xb7c10086c702dd 0x44c06c81a70122 0x10e11c80750032 0xd04527809d07bd)))) (q (q (q (w 0xcc18f82390086 0x641f1806d0366 0x5e439a40438da6 0x10c48680010e4e) (w 0x67c1c581a2808f 0x131c0a7834b01fa 0x12343f0882f040a 0x2743f187df0fce)) (q (w 0x243403a804702ca 0xaec02740438086 0x10e02180478002 0xca02ac001009d) (w 0x10c2c680431172 0x93c01389308067 0x9e0fd80750076 0xa9a021ca3b15bd))) (q (q (w 0xbcc02180b70136 0xca040c59302ca 0x7440e40858182 0x3641ba830700b6) (w 0xc03a81a70632 0x214150831f0472 0x7602a82f30da6 0xb43ec856103e5)) (q (w 0x76c08880311536 0x1841928a4f0146 0x1c04882df0a82 0xcc1f282a1003a) (w 0x214068807505e6 0xc7c11c80030da6 0xe02a859300aa 0xc0b280270101)))))) (q (q (q (q (q (w 0x1542c6807500aa 0x9ea001c0550576 0x228200ec0030002 0xf5c00ec01d0002) (w 0x201c02d87de805b 0x74001802d0a56 0x164c1e481f68063 0x74001802d0a56)) (q (w 0x1f3c50e88088067 0x1f7c21c803319a6 0xc016852b100e 0x142c980a307ca) (w 0x87c018801d000e 0xe00e82f30006 0xe001858d0039 0x1da438d8d7503f9))) (q (q (w 0x19e200ec0010032 0x3342218655022e 0x1cc415e873509fa 0x7600e80030002) (w 0xc01783f90535 0xc472801d0b26 0xf400ec00302e2 0xb60008003057a)) (q (w 0x76016858d0039 0x2f8c34482810625 0xe144178663022e 0x74182402d8fce) (w 0xc6056801d8006 0x2422019c01d008d 0x11e0018019116e 0x134408b85570519)))) (q (q (q (w 0x1563d882690f52 0x10e45f781170675 0xf3c1a883b705de 0x11c02a83cf03ee) (w 0xf9400180331a8e 0x40c01940318062 0xc601888b90006 0xc4398801d0575)) (q (w 0xaec39340318002 0x7600e80010062 0xc60018001157d 0x110c07240338b1a) (w 0x1c9c39a849d0cf2 0x11e00e80010032 0x167a02ac2551949 0x111448e8055059e))) (q (q (w 0x684089810f01da 0xc00c82e504b2 0x45c023809104ce 0x7410180630212) (w 0x11c04c8040808f 0xc422d40418006 0x14241af40318002 0x15cc097827f03d6)) (q (w 0x198c1b48c3f0902 0x1f9c35687e90362 0xf2c3a286db0ec2 0xf8c00e852f0006) (w 0x44415580190682 0xf4447c401d8062 0x43c037805b0f62 0x3ec1778415014a))))) (q (q (q (q (w 0xd3c344404781be 0x1d143b087e70fd2 0x782030c01900ab 0x86442b8539069e) (w 0x20600180190b3e 0x18404080470165 0xc2c983e517de 0x138400e83e30062)) (q (w 0x6414880548063 0x138400e80310006 0xc12e40198082 0xc4200cc0191942) (w 0xf400cc0190006 0xc2a00cc0190066 0x6415d40018002 0x71c15740018002))) (q (q (w 0x105200cc76d0ec2 0xb0c404401d97de 0x1e24294824c8063 0x600080030ee6) (w 0x1cc09a40038562 0xe24090836b0532 0xaec00080690666 0x41c482990da6)) (q (w 0xf60c780008067 0x2020c0690001 0x3dc0004047858a 0x18607a800080ab) (w 0x2034c0f30001 0xb1c000408181de 0x22606e8000810b 0x2047c0eb0001)))) (q (q (q (w 0xb4400040a38596 0x2ae0c380008153 0x205ac1910001 0xdac00040b7831a) (w 0x31646780008183 0x2063c21b0001 0x130c00040cd83de 0xe0018ba881ab)) (q (w 0x206ccb890001 0x84c00040dd841a 0x38e0ff800081bf 0x2072c9710001) (w 0x8bc00040eb8546 0x3be0a4800081db 0x2079ca4b0001 0x2e5400040f594e2))) (q (q (w 0x3e6145800081ef 0x207dc2430001 0x179c00040fd85da 0x40e687800081ff) (w 0x2082c2f90001 0xc54000410985fe 0x4866e58000823f 0x2094c4050001)) (q (w 0x2a5c000412f863a 0x51619080008273 0x20a4c9350001 0x8cc000410b8216) (w 0x55629b8000829f 0x20aec2630001 0x49c0004165979e 0x59e0b38000824f))))))) (q (q (q (q (q (q (w 0x20b4c3230001 0x271c000416382c6 0x5be193800082db 0x20b8c3290001) (w 0x10dc000417984ca 0x61e69c800082fb 0x20c5c92b0001 0x844000415f82be)) (q (w 0x63e23c8000831b 0x201fc03f0001 0xcdc00041918666 0x960128000832f) (w 0x20cfc1e90001 0x2adc00041a18396 0x6160c280008347 0x2070c0e10001))) (q (q (w 0xd0c00041a592ce 0x55e0ab80008353 0x2004c0090001 0x41c00041b19bfa) (w 0x6ce0dd8000820f 0x532000c17f0001 0x57a071c0e3035e 0xcb40d4804706a6)) (q (w 0x2ac0c78175032a 0x164c01240ab816a 0x1fa401887b2829b 0x5e436980088063) (w 0x2602081450252 0x4fc0cf809104d5 0x3bc05182fb01d6 0x15403080f903f2)))) (q (q (q (w 0x10416e815d0012 0x17b401740098096 0x18e2004c0090132 0xac56f40558356) (w 0x38a015c0730672 0x68c054813300e6 0x114c06e4061818e 0x1cc06680dc80e7)) (q (w 0x31e06481c28147 0x1832051c6d30145 0x3360e68439015a 0x38e0a6805b01c1) (w 0x37403980050135 0x10a06ec04101c6 0x16c05a81850b26 0x32202dc14d01c6))) (q (q (w 0x55c13b40b58132 0x1f9c0ac876081c7 0xfc037810681d7 0xcac01a403f836a) (w 0x7c0af804704a2 0x18411c80ab002e 0x1a401f86470076 0xcac000403581c6)) (q (w 0x1a40ab843917de 0xd740a78bba8003 0xe6034819b0072 0xd7403780130349) (w 0x29423380c501fa 0x4181841508da 0x55c0438069037e 0xd40718069007e))))) (q (q (q (q (w 0x38c01f82a68003 0xfc01a80010072 0x8c2000c0e300d2 0x104070800102ae) (w 0x1d40c682570792 0x1d82009c3b1036a 0x1fa40cb853f05d6 0x13c03a8013125e)) (q (w 0x23c10381db0112 0x4e02080e3007e 0x167c42b83a302d5 0x62201ac225005e) (w 0x28201ac035055e 0x65c01a87611176 0x1cc09a806f123a 0x23c10381db0026))) (q (q (w 0x1040da803f0112 0x40718157010e 0x4ac4c38a468027 0x24341b780cd05d2) (w 0x66c044802b005e 0x10c0148239010a 0xcbc0eb815700ea 0x38c00080130322)) (q (w 0xd417a80ea806b 0x10c01581db009e 0x40ab80750322 0x33fc009825d0026) (w 0x1eda000c0130002 0x12c3b08157005a 0x24093809d0f46 0x26000816f004e)))) (q (q (q (w 0xaec36980dd00b5 0xc07382388027 0xaec00987c90f6e 0x43a001c157029a) (w 0x4e04d80bf00de 0x24415d80df0169 0x204047805500de 0x131a009c0030026)) (q (w 0x12a41f78a310b32 0x1f242f687e10576 0x47c3db87df06a2 0x4c3f384590f46) (w 0x40ab80090006 0x2fd44ab80928003 0x582001c087082a 0x19c09d812519ce))) (q (q (w 0x2b440af8003121a 0x2c4c0bb81010342 0x55c0e880ed034e 0xcc323803b0002) (w 0x1d40868375014a 0x1a411c801708ce 0xc10b825a8007 0x8e400b846708da)) (q (w 0x244414b400380d2 0x48c080848b1606 0x18c243810b08ce 0x4bc0d186d3070e) (w 0x10401f8107028a 0x26034800102ae 0x42f7800304ba 0xba001c0030012)))))) (q (q (q (q (q (w 0x1a22009c8910342 0x4c195825100f2 0x8e411082f5003e 0x4e034803b0066) (w 0x17bc0018727053e 0x1c9c00980090002 0xa402140038006 0x64411c810703ae)) (q (w 0xfa004c15700ea 0x31a009c0090146 0x400480130132 0x6cc10740098006) (w 0x1b4c27a819d0a8a 0x70c0b881670082 0x6340b8825700fe 0xdba009c0750762))) (q (q (w 0xbc35782e90416 0x4c0e18157010e 0x22406880030002 0x40bd80090102) (w 0x28c0e140098006 0x97400480030002 0xc000817b0012 0x2612c810e8007)) (q (w 0x6000858d0005 0x1f4a001c01b0ed9 0x171c1818151104a 0x19143b740138872) (w 0x6e3b387690eb6 0xaba00fc2290359 0xed43d14027923a 0xb60ef814a8057)))) (q (q (q (w 0x412019cd2b0495 0x401d80358362 0x12c34287608073 0x10607d8102807f) (w 0x2f02021c13102f9 0x1d8408e867d0df6 0x69202dc417009f 0x1a40644061982a)) (q (w 0x8ac0a3813680c7 0x2eca033c10502fa 0x1be12f87371b4e 0x21c2d8844f0fd2) (w 0x21c02d8b9900e7 0x16e011811704a6 0x45c09e8073005d 0x40b1805b0086))) (q (q (w 0xcc018405b83da 0x402d82530067 0x1ce2c6806300b7 0x1d604b805100c1) (w 0x5f40b180b70635 0x1cc000858b0086 0x111428a844680f3 0x1b4c0398079005e)) (q (w 0xfc400b81c880f3 0x18c039807900ff 0x40c9807307ae 0x10c0b181ec80e7) (w 0x45c03b80d880f3 0x2354000400d801a 0x16c17b802e80ef 0x1cc3b68077010e))))) (q (q (q (q (w 0xbc203bc0c90ec2 0x4223821d00ea 0x10c01181e709aa 0x1dc28780010076) (w 0x16c03f805b0002 0x1cc01f402380c6 0x144004405b8046 0x3c40d88061034a)) (q (w 0x145c2238001015e 0x16c01780010b62 0x1e7a004c0c90046 0xed417787b10872) (w 0x164c1be83750056 0x1441f88007088a 0x155c01780bf021e 0x2405f83f100be))) (q (q (w 0x64c031802300e6 0x13c04340098002 0x113c02e87368047 0xae2d880f505a6) (w 0x24cc31e81a31ba5 0x1ec2a8854f09ba 0xac087811300fa 0x18cc1c38187001a)) (q (w 0x16c4018800102d2 0x34011802f0012 0x32400080790b16 0xae0b180428047) (w 0x1cdc05380b9019d 0x12742d88741089e 0x8c1298087005e 0x8e0008079001a)))) (q (q (q (w 0x21c2d8806f089d 0x40a021c58b005e 0x18140ad81430456 0x13bc02181170222) (w 0xf4000837d066a 0x162c011800702fa 0xf606480090c66 0x17c08b80a50039)) (q (w 0x92c2bb401d810e 0xdf41ba801d0087 0x8c0008253000e 0x403380c9007a) (w 0x160118007000a 0x1e8c3ef823b0fd1 0x762c98005800a 0x3fc05d81830081))) (q (q (w 0x163400080550362 0xdf41ba80428047 0x8c00380bf00be 0x14000801d01e2) (w 0x35c3f440058192 0x160f680050ec2 0x11340a180e514e5 0x122c17d833d0446)) (q (w 0x22c48f8101024a 0x3dc03283fb07ee 0x26440468389199a 0xac064800785e2) (w 0x32200ec009000a 0x1400e807105e2 0x71402a401d83da 0x8e2c680c30176))))))))) (q (q (q (q (q (q (w 0x25404d8725007d 0x14403280a902ee 0x8c511810f0362 0x1362011c0010b1a) (w 0x207c448888d0876 0x55201ec0bb009a 0xf40358319008a 0x1401180390186)) (q (w 0x288c01a4039803a 0x7400080230072 0x1400e892d000a 0xb4c180400580c6) (w 0x46958004803b 0x1ac408888308047 0x9d42b98a5b10f2 0x1d943ef88071012))) (q (q (w 0x162c00387cf0e5a 0x1429580090056 0x464780230002 0x18d40ea4035800a) (w 0x228c08b81110cce 0x1f7c404847106fe 0xac00387cf0eca 0x4002852b0012)) (q (w 0x323c01a80870046 0x1f7a003c001000a 0x14295858d0136 0x1a32003c0070002) (w 0x21c1e487df0826 0x102401280b10042 0x14295800707e2 0x24da003c0230002)))) (q (q (q (w 0x224358841706ce 0x2447787bc8013 0x1d943ef86b108e6 0x22403480d10f9e) (w 0x1784000852b000e 0x9840004005800a 0x14000811b0066 0x20c40dc868c800f)) (q (w 0xd143ef8809100e 0x42c582530a56 0xe1a004c0050232 0x861c489330da6) (w 0x1f3c3ef88a306fd 0x247408c80c90a56 0x2404380010042 0x1408a80070096))) (q (q (w 0x12c2898a22800f 0x111c01680008043 0x1f3a003c005000e 0x14ac3ef809306fe) (w 0x22408c891d0192 0x4004800700d2 0x1e0e18005800a 0x2b2004c0050575)) (q (w 0x353444f4023800a 0xc0434025875e 0x1c38d8005015a 0x592001c0050576) (w 0x14460a402b88da 0xce000810f0152 0x50416981990315 0xb8434a4035814e))))) (q (q (q (q (w 0x1f7a01ac0350d2e 0xe634487e700a6 0xc01a803d8002 0x8c5f78087093a) (w 0x3a439b4035800e 0xfe33c87270e6a 0x34ac0438003006a 0xd600080070046)) (q (w 0x1ee41aa80a70179 0x8c043849d0002 0xc01f8035000e 0x1c0118d2b010e) (w 0x4695802f0002 0x1bd4041823c8007 0xe0048002806b 0xbc2004c52b0091))) (q (q (w 0xfe002806900b2 0xbc406080710269 0x1a401d838900da 0x2c8c6b04041800a) (w 0x21a021c6d5047a 0x1db433e80ad02e6 0x1c6c3b28153000e 0x13600080050576)) (q (w 0x1c409a81311659 0x1a41c482f10182 0x14c0c4404f800a 0x13c028cb5506aa) (w 0x40118087038a 0x1400182bb000e 0x4069880680ab 0x202453b87ce80b3)))) (q (q (q (w 0x21c00080530fbe 0x16401181c5009e 0xc15d800700aa 0x34c3464059800a) (w 0x156000805500b2 0x14ac44c80e90e4d 0x19e439687350e6e 0xaec003800100aa)) (q (w 0x49202ac04d000a 0x524007854101b6 0xfc400b80290086 0x66c034803b008e) (w 0xc15d800119fe 0xe02a804d000a 0x40018055043d 0x46c12286668007))) (q (q (w 0x1ea4358880908fe 0x40298d9a801f 0x21c08a800f0bc6 0x1c01180030096) (w 0x1a5414e8672801f 0x21c08a800f0d2e 0x1c01180030096 0xc0258087007a)) (q (w 0x13a007c0070046 0x1a400780178042 0x21c02880230006 0xc02580010046) (w 0xd4043400f800e 0x1c00780ad0096 0x2ca007c003000a 0x4540008d2b0236)))))) (q (q (q (q (q (w 0x5c001804b010e 0xe41ce800300d2 0x1c011808717de 0xc08a804b0002) (w 0xb40014017801e 0x3e00b800f0002 0x8c043812d0e6d 0x3c34e86790e4e)) (q (w 0xe001804b022a 0x482007c43903b9 0xdd40154017871e 0xf6c02b820906ca) (w 0xa605883f08043 0x1c042f080211479 0xa4084402b99fe 0x1400080690076))) (q (q (w 0x943b240298006 0x11c03040258e36 0xc006800504f2 0x128c2fe400d8002) (w 0xb62e386b90cde 0xb41ed82b90af5 0xd64438726805b 0x35fc11388411231)) (q (w 0x8432740398336 0x17e400181110d4e 0x45c00140218002 0x36bc01b87a08077) (w 0x27c2da80210452 0x32c0438031048e 0x64c2ab80250046 0x4003803b075e)))) (q (q (q (w 0x1d84009876c8043 0x9608880028027 0x9401a802d0301 0x10405680870026) (w 0x1c01d83af0042 0xa12009c001000a 0x8600080130326 0x32c120802b1ac1)) (q (w 0xebc01080290036 0x4e00080130076 0x19bc15c800f005d 0xb2400b400f8cc6) (w 0x8d200bc13901e6 0x122c06a833f1222 0xcd40b681491616 0x70c166835d030e))) (q (q (w 0x79400680b10066 0x34ac0018019001e 0xc404381c30002 0x5c034803b0046) (w 0xc08880050026 0x34ac024801e801b 0x21c018800d0222 0xc00281c30046)) (q (w 0x1d92006c0010076 0x352007c761051e 0x2eec0b68045003a 0x3c002806906ba) (w 0xec0038023010e 0xe4006819b0002 0x8c043800f001a 0xbc000803b000e))))) (q (q (q (w 0x1d7a003c0011a56 0x1d9401f876f0012 0x9a004c0070002 0x70c0c48839004a) (w 0x7140278087000a 0x3601780070046 0x1cb44038b510ccd 0x70c004800d0a56)) (q (w 0x2601d80050002 0x2464780290509 0x1415d8001000e 0x408c80028003) (w 0x2001c00b0003 0x5400040058022 0x61528000800f 0x1400380030c22))) (w 0xc0028a0d005e 0x70002 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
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
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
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
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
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
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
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
  intro h79 h80 h95 h112 h115 h123 h125 h126 h128 h143
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u59 := (R u123 Z3018 123)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u205 := (R u143 Z3460 143)
  have u208 := (R u143 Z3462 143)
  have u210 := (R u143 Z3463 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3885 u214 214)
  have u2 := Z3893
  have u66 := Z3894
  have u142 := (R Z3451 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2577808 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z4153 u115 115),(R u1 Z14 1),(R u1 Z14 1)⟩,Z1217,Z2114,(R u63 Z3274 63)⟩,⟨Z402,Z1413,Z2349,Z3927⟩,⟨(R u80 Z713 80),(R u63 Z1562 63),Z2761,Z4022⟩,⟨Z1039,Z1877,Z3007,Z4087⟩⟩,⟨⟨(R u65 Z125 65),Z1267,(R Z2192 u171 171),Z3561⟩,⟨(R Z507 u66 66),Z1439,(R (R Z2459 u16 16) u176 176),Z3946⟩,⟨(R u80 Z817 80),(R (R Z1654 u95 95) u128 128),(R u63 Z2815 63),Z4038⟩,⟨Z1075,(R u98 Z1936 98),(R (R Z3093 u59 59) u188 188),Z4104⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1329 82),Z2240,Z3817⟩,⟨(R u79 Z556 79),Z1478,(R u98 (R u82 Z2587 82) 98),Z3983⟩,⟨(R u82 Z906 82),(R u98 Z1737 98),Z2897,Z4054⟩,⟨(R Z1153 u151 151),(R (R Z2005 u111 111) u119 119),(R u63 Z3139 63),Z4120⟩⟩,⟨⟨Z332,(R u123 Z1377 123),Z2311,Z3908⟩,⟨Z650,Z1514,Z2700,Z4004⟩,⟨(R Z967 u115 115),(R u34 Z1811 34),(R u123 Z2940 123),(R Z4070 u112 112)⟩,⟨Z1187,Z2047,(R u63 Z3238 63),(R Z4136 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4157 u115 115) u126 126),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1226,(R u98 Z2148 98),Z3325⟩,⟨(R u65 Z440 65),Z1424,(R (R Z2379 u112 112) u126 126),(R Z3931 u112 112)⟩,⟨(R u80 (R u79 Z752 79) 80),(R Z1574 u15 15),Z2776,Z4026⟩,⟨Z1052,Z1892,(R u127 (R u123 Z3045 123) 127),(R Z4092 u115 115)⟩⟩,⟨⟨(R u65 Z129 65),Z1280,(R u123 Z2210 123),Z3633⟩,⟨Z532,Z1443,Z2499,Z3950⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 (R u1 Z1668 1) 34),(R u63 Z2823 63),Z4042⟩,⟨(R u18 Z1094 18),(R u98 Z1943 98),(R u123 Z3105 123),(R Z4108 u115 115)⟩⟩,⟨⟨Z262,Z1341,Z2265,Z3866⟩,⟨(R u80 Z597 80),(R Z1494 u95 95),(R (R Z2616 u59 59) u179 179),Z3990⟩,⟨(R u82 Z912 82),(R u98 (R Z1745 u66 66) 98),(R (R Z2906 u119 119) u128 128),Z4058⟩,⟨Z1158,Z2011,Z3194,(R Z4124 u112 112)⟩⟩,⟨⟨(R u79 Z340 79),(R u123 Z1387 123),(R (R Z2326 u111 111) u125 125),Z3913⟩,⟨Z654,Z1520,(R Z2724 u181 181),Z4009⟩,⟨(R u82 Z998 82),(R u98 Z1829 98),(R u123 Z2953 123),Z4075⟩,⟨Z1192,(R Z2063 u112 112),(R u63 Z3245 63),(R (R Z4140 u112 112) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4161 u126 126),(R u65 Z30 65),(R u65 Z30 65)⟩,Z1235,(R u98 Z2158 98),Z3493⟩,⟨(R u65 Z447 65),Z1428,(R u63 Z2390 63),Z3936⟩,⟨(R u80 (R u79 Z804 79) 80),(R (R Z1629 u16 16) u160 160),Z2789,Z4030⟩,⟨Z1063,Z1900,(R u127 (R u123 Z3057 123) 127),Z4096⟩⟩,⟨⟨(R Z193 u66 66),(R u18 Z1297 18),(R Z2218 u111 111),Z3642⟩,⟨(R u79 Z543 79),Z1447,Z2539,(R Z3955 u115 115)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 (R u65 Z1694 65) 98),Z2862,Z4046⟩,⟨(R u82 Z1113 82),Z1958,(R u63 Z3125 63),Z4112⟩⟩,⟨⟨Z300,(R (R Z1364 u59 59) u155 155),(R Z2274 u112 112),Z3899⟩,⟨Z618,(R (R Z1499 u95 95) u125 125),Z2652,Z3994⟩,⟨Z926,Z1763,(R (R Z2910 u119 119) u128 128),Z4062⟩,⟨(R (R Z1177 u95 95) u119 119),Z2020,(R Z3199 u190 190),Z4128⟩⟩,⟨⟨(R u79 Z344 79),Z1399,Z2332,(R Z3917 u126 126)⟩,⟨(R u79 Z659 79),Z1532,Z2745,Z4014⟩,⟨(R u82 Z1009 82),(R u98 Z1839 98),Z2965,Z4079⟩,⟨Z1200,Z2083,(R u63 Z3266 63),Z4144⟩⟩⟩,⟨⟨⟨⟨Z88,Z4165,Z88,Z88⟩,Z1256,Z2177,Z3521⟩,⟨Z455,Z1433,Z2436,Z3942⟩,⟨(R u80 (R u79 Z809 79) 80),Z1643,(R Z2805 u126 126),Z4034⟩,⟨Z1070,(R u34 Z1916 34),Z3085,Z4100⟩⟩,⟨⟨(R u65 Z227 65),(R u82 Z1322 82),Z2229,Z3771⟩,⟨Z547,(R Z1470 u157 157),(R u34 (R u18 Z2561 18) 34),Z3959⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1731 98),(R Z2880 u184 184),Z4050⟩,⟨Z1126,(R Z1984 u167 167),(R u63 Z3135 63),Z4116⟩⟩,⟨⟨(R u79 Z328 79),Z1370,(R Z2299 u173 173),Z3903⟩,⟨(R u79 Z645 79),Z1503,Z2670,Z3998⟩,⟨Z951,(R Z1795 u115 115),Z2932,Z4066⟩,⟨(R (R Z1181 u95 95) u119 119),Z2029,(R u63 Z3232 63),(R Z4132 u126 126)⟩⟩,⟨⟨Z353,Z1403,Z2342,Z3923⟩,⟨Z669,(R Z1551 u126 126),(R (R Z2750 u119 119) u125 125),Z4018⟩,⟨Z1025,Z1866,Z2978,Z4083⟩,⟨Z1212,Z2102,(R u63 Z3270 63),Z4148⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4154 u115 115),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1218,Z2116,Z3317⟩,⟨Z406,Z1414,Z2362,Z3928⟩,⟨Z716,(R u63 Z1566 63),Z2762,Z4023⟩,⟨Z1044,Z1880,(R Z3013 u126 126),Z4088⟩⟩,⟨⟨(R u65 Z126 65),Z1268,(R (R Z2193 u59 59) u171 171),Z3606⟩,⟨(R Z510 u66 66),Z1440,(R (R Z2460 u16 16) u176 176),Z3947⟩,⟨(R u80 Z820 80),Z1659,(R u63 Z2817 63),Z4039⟩,⟨(R u18 Z1082 18),(R u98 Z1937 98),(R (R Z3094 u59 59) u188 188),(R Z4105 u112 112)⟩⟩,⟨⟨(R u65 Z238 65),(R u82 Z1331 82),Z2242,Z3823⟩,⟨(R u79 Z557 79),Z1479,Z2597,Z3984⟩,⟨(R u82 Z907 82),(R u98 Z1739 98),Z2898,Z4055⟩,⟨(R Z1154 u151 151),(R (R Z2008 u111 111) u119 119),(R u63 Z3140 63),Z4121⟩⟩,⟨⟨(R u79 Z334 79),Z1381,Z2320,(R Z3909 u112 112)⟩,⟨Z651,Z1515,Z2706,(R Z4006 u115 115)⟩,⟨Z970,(R u98 Z1826 98),(R u123 Z2941 123),Z4072⟩,⟨Z1188,Z2053,(R u63 Z3239 63),(R Z4137 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4158,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1227,(R u98 Z2151 98),Z3328⟩,⟨(R u65 Z441 65),Z1425,(R (R Z2381 u112 112) u126 126),Z3933⟩,⟨(R u80 (R u79 Z755 79) 80),Z1606,Z2779,Z4027⟩,⟨Z1053,Z1893,(R u127 (R u123 Z3050 123) 127),Z4093⟩⟩,⟨⟨(R u65 Z130 65),Z1285,Z2211,Z3635⟩,⟨(R u79 Z539 79),Z1444,Z2513,Z3951⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 (R u1 Z1669 1) 34),(R u63 Z2824 63),Z4043⟩,⟨(R u82 Z1103 82),(R u98 Z1948 98),(R u123 Z3106 123),Z4109⟩⟩,⟨⟨(R Z295 u66 66),Z1349,Z2269,Z3868⟩,⟨(R u80 Z608 80),(R (R Z1495 u95 95) u125 125),(R (R Z2619 u59 59) u179 179),Z3991⟩,⟨(R u82 Z914 82),Z1746,(R (R Z2907 u119 119) u128 128),(R Z4059 u115 115)⟩,⟨Z1161,Z2013,Z3195,Z4125⟩⟩,⟨⟨(R u79 Z341 79),(R Z1388 u95 95),(R (R Z2328 u111 111) u125 125),Z3914⟩,⟨(R u79 Z656 79),Z1527,(R Z2726 u181 181),Z4010⟩,⟨(R u82 Z999 82),(R u98 Z1836 98),(R u123 Z2954 123),Z4076⟩,⟨Z1196,Z2064,(R u63 Z3246 63),(R Z4141 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4162,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1239,(R u98 Z2160 98),Z3495⟩,⟨(R u65 Z449 65),Z1429,(R u63 Z2394 63),Z3937⟩,⟨(R u80 (R u79 Z805 79) 80),(R (R Z1630 u16 16) u160 160),Z2795,Z4031⟩,⟨Z1064,Z1901,(R u127 (R u123 Z3063 123) 127),Z4097⟩⟩,⟨⟨(R u1 Z200 1),(R u18 Z1299 18),Z2223,Z3661⟩,⟨(R u79 Z544 79),Z1452,(R u34 (R u18 Z2551 18) 34),Z3956⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 (R u65 Z1695 65) 98),Z2863,Z4047⟩,⟨(R u82 Z1115 82),(R Z1979 u167 167),(R u63 Z3126 63),(R Z4113 u126 126)⟩⟩,⟨⟨Z303,(R (R Z1366 u59 59) u155 155),(R Z2275 u112 112),Z3900⟩,⟨Z624,Z1500,Z2653,Z3995⟩,⟨Z935,Z1769,(R Z2911 u128 128),Z4063⟩,⟨(R Z1178 u119 119),Z2021,(R Z3200 u190 190),Z4129⟩⟩,⟨⟨Z345,Z1400,Z2333,Z3918⟩,⟨(R u79 Z660 79),Z1534,(R (R Z2747 u119 119) u125 125),(R Z4015 u126 126)⟩,⟨(R u82 Z1011 82),(R u98 Z1841 98),Z2966,Z4080⟩,⟨Z1202,Z2091,(R u63 Z3267 63),Z4145⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R Z4166 u126 126),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1260,Z2183,Z3524⟩,⟨Z459,Z1436,Z2446,Z3943⟩,⟨(R u80 (R u79 Z811 79) 80),(R u80 Z1644 80),(R u63 Z2808 63),Z4035⟩,⟨Z1071,(R u34 Z1917 34),Z3086,(R Z4101 u126 126)⟩⟩,⟨⟨(R u65 Z231 65),(R u82 Z1323 82),Z2230,Z3794⟩,⟨(R u79 Z550 79),(R Z1471 u157 157),(R u98 (R u82 Z2577 82) 98),(R Z3960 u126 126)⟩,⟨(R u82 Z901 82),(R u98 Z1732 98),(R Z2881 u184 184),Z4051⟩,⟨Z1129,Z1985,(R u63 Z3136 63),Z4117⟩⟩,⟨⟨Z329,(R u123 Z1371 123),(R Z2300 u173 173),Z3905⟩,⟨(R u79 Z646 79),Z1504,Z2690,(R Z3999 u112 112)⟩,⟨Z960,(R Z1796 u115 115),(R (R Z2933 u59 59) u185 185),Z4067⟩,⟨Z1182,Z2031,(R u63 Z3234 63),(R Z4133 u112 112)⟩⟩,⟨⟨(R u80 Z387 80),Z1404,Z2343,Z3924⟩,⟨Z671,(R Z1552 u126 126),(R (R Z2752 u119 119) u125 125),Z4019⟩,⟨Z1027,Z1867,Z2989,Z4084⟩,⟨Z1213,Z2103,(R u63 Z3271 63),Z4150⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4155 u115 115),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1223,(R u34 Z2131 34),Z3318⟩,⟨(R u1 Z417 1),Z1421,Z2364,Z3929⟩,⟨Z722,(R u63 Z1568 63),Z2767,Z4024⟩,⟨Z1046,Z1881,(R Z3016 u126 126),Z4090⟩⟩,⟨⟨(R u65 Z127 65),Z1273,(R (R Z2195 u59 59) u171 171),Z3613⟩,⟨Z512,Z1441,(R (R Z2461 u16 16) u176 176),Z3948⟩,⟨(R (R u80 Z829 80) u112 112),(R u34 (R u1 Z1663 1) 34),(R u63 Z2820 63),Z4040⟩,⟨(R u18 Z1083 18),(R u98 Z1938 98),(R (R Z3096 u59 59) u188 188),Z4106⟩⟩,⟨⟨(R u65 Z239 65),(R u82 Z1332 82),Z2253,Z3848⟩,⟨Z562,Z1481,Z2613,Z3986⟩,⟨(R u82 Z909 82),(R u98 Z1740 98),Z2901,(R Z4056 u112 112)⟩,⟨(R Z1155 u151 151),(R (R Z2009 u111 111) u119 119),Z3184,Z4122⟩⟩,⟨⟨(R u79 Z335 79),(R u123 Z1382 123),(R (R Z2323 u111 111) u125 125),Z3911⟩,⟨Z652,Z1516,(R Z2721 u181 181),Z4007⟩,⟨(R u18 Z985 18),(R u98 Z1827 98),(R u123 Z2942 123),(R Z4073 u115 115)⟩,⟨Z1190,Z2056,(R u63 Z3240 63),(R Z4138 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4159,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1229,(R u98 Z2152 98),Z3488⟩,⟨(R u65 Z443 65),Z1426,(R u63 Z2385 63),(R Z3934 u115 115)⟩,⟨(R u79 Z761 79),Z1607,Z2782,(R Z4028 u115 115)⟩,⟨Z1057,Z1894,(R u127 (R u123 Z3051 123) 127),Z4094⟩⟩,⟨⟨Z139,Z1286,(R u123 Z2212 123),Z3639⟩,⟨Z541,Z1445,(R Z2537 u115 115),(R Z3952 u112 112)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 (R u65 Z1689 65) 98),(R u63 Z2826 63),(R Z4044 u115 115)⟩,⟨(R u82 Z1107 82),(R u98 Z1949 98),Z3112,Z4110⟩⟩,⟨⟨(R Z296 u66 66),Z1355,(R Z2270 u112 112),Z3895⟩,⟨(R u80 Z610 80),(R (R Z1496 u95 95) u125 125),(R (R Z2620 u59 59) u179 179),Z3992⟩,⟨(R u82 (R Z916 u66 66) 82),Z1751,(R Z2908 u119 119),Z4060⟩,⟨Z1167,Z2016,Z3196,Z4126⟩⟩,⟨⟨Z342,Z1394,Z2329,Z3915⟩,⟨(R u79 Z657 79),Z1528,Z2732,Z4011⟩,⟨(R u82 Z1000 82),(R u98 Z1837 98),Z2958,Z4077⟩,⟨Z1197,Z2070,(R (R u63 (R Z3247 u59 59) 63) u191 191),(R Z4142 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4163,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1248,Z2166,Z3496⟩,⟨(R u65 Z450 65),Z1430,(R u63 Z2396 63),Z3938⟩,⟨(R u80 (R u79 Z806 79) 80),(R (R Z1631 u16 16) u160 160),(R Z2800 u126 126),Z4032⟩,⟨Z1065,Z1903,(R u123 (R Z3068 u115 115) 123),Z4098⟩⟩,⟨⟨(R u1 Z211 1),(R u82 Z1316 82),Z2224,Z3670⟩,⟨(R u79 Z545 79),Z1454,(R u34 (R u18 Z2557 18) 34),Z3957⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 (R Z1729 u2 2) 34),Z2869,Z4048⟩,⟨(R u82 Z1120 82),(R Z1982 u167 167),(R u63 Z3127 63),Z4114⟩⟩,⟨⟨Z306,(R (R Z1367 u59 59) u155 155),Z2276,Z3901⟩,⟨Z626,Z1501,Z2655,Z3996⟩,⟨Z948,Z1779,Z2912,(R Z4064 u126 126)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2026,(R Z3201 u190 190),Z4130⟩⟩,⟨⟨(R u79 Z346 79),Z1401,Z2339,Z3921⟩,⟨Z663,Z1538,(R (R Z2748 u119 119) u125 125),(R Z4016 u126 126)⟩,⟨Z1021,Z1852,Z2968,Z4081⟩,⟨Z1210,Z2096,(R u63 Z3268 63),Z4146⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),(R Z4167 u126 126),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1262,Z2188,Z3525⟩,⟨Z488,Z1437,(R Z2456 u176 176),Z3944⟩,⟨(R u80 Z814 80),(R u80 Z1646 80),(R u63 Z2811 63),Z4036⟩,⟨Z1072,(R u34 Z1922 34),Z3091,(R Z4102 u126 126)⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z1325 82),Z2233,Z3813⟩,⟨(R u79 Z551 79),(R Z1472 u157 157),(R u98 (R u82 Z2583 82) 98),Z3981⟩,⟨(R u82 Z902 82),(R u98 Z1735 98),(R Z2883 u184 184),Z4052⟩,⟨Z1133,Z1988,(R u63 Z3137 63),(R Z4118 u115 115)⟩⟩,⟨⟨Z330,Z1375,(R Z2302 u173 173),Z3906⟩,⟨(R u79 Z647 79),Z1510,Z2691,(R Z4000 u112 112)⟩,⟨(R Z965 u115 115),Z1799,(R (R Z2934 u59 59) u185 185),Z4068⟩,⟨Z1184,Z2040,(R u63 Z3235 63),(R Z4134 u112 112)⟩⟩,⟨⟨(R u80 Z388 80),Z1407,Z2344,Z3925⟩,⟨(R (R Z694 u16 16) u142 142),(R u63 Z1557 63),Z2753,Z4020⟩,⟨Z1032,Z1874,Z2995,(R Z4085 u112 112)⟩,⟨Z1215,Z2109,(R u63 Z3272 63),(R Z4151 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z4156 u115 115),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1224,(R u98 Z2145 98),Z3324⟩,⟨(R u1 Z420 1),Z1423,(R (R Z2378 u112 112) u126 126),Z3930⟩,⟨(R u80 (R u79 Z751 79) 80),(R u63 Z1571 63),Z2768,(R Z4025 u112 112)⟩,⟨Z1051,Z1886,(R Z3017 u126 126),(R Z4091 u115 115)⟩⟩,⟨⟨(R u65 Z128 65),Z1274,(R (R Z2196 u59 59) u171 171),Z3632⟩,⟨Z522,Z1442,Z2488,Z3949⟩,⟨Z830,(R u34 (R u1 Z1666 1) 34),(R u63 Z2821 63),(R Z4041 u112 112)⟩,⟨(R u18 Z1089 18),(R u98 Z1942 98),(R u123 Z3099 123),Z4107⟩⟩,⟨⟨Z244,Z1337,Z2258,Z3854⟩,⟨Z565,Z1490,(R (R Z2615 u59 59) u179 179),Z3988⟩,⟨(R u82 Z910 82),(R u98 Z1742 98),Z2904,Z4057⟩,⟨Z1156,(R (R Z2010 u111 111) u119 119),Z3187,(R Z4123 u126 126)⟩⟩,⟨⟨Z336,(R u123 Z1383 123),(R (R Z2325 u111 111) u125 125),(R Z3912 u115 115)⟩,⟨Z653,Z1519,(R Z2722 u181 181),Z4008⟩,⟨(R u82 Z997 82),(R u98 Z1828 98),(R u123 Z2952 123),Z4074⟩,⟨Z1191,(R Z2059 u112 112),(R u63 Z3244 63),(R Z4139 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4160,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1234,(R u98 Z2154 98),Z3491⟩,⟨(R u65 Z446 65),Z1427,(R u63 Z2388 63),Z3935⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z1617,Z2783,Z4029⟩,⟨Z1058,Z1898,(R u127 (R u123 Z3056 123) 127),Z4095⟩⟩,⟨⟨(R Z190 u66 66),Z1288,(R u123 Z2216 123),Z3641⟩,⟨Z542,Z1446,(R Z2538 u115 115),Z3954⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 (R u65 Z1692 65) 98),Z2859,Z4045⟩,⟨(R u82 Z1109 82),(R u98 Z1950 98),(R Z3123 u128 128),Z4111⟩⟩,⟨⟨(R Z298 u66 66),(R (R Z1363 u59 59) u155 155),(R Z2272 u112 112),Z3896⟩,⟨Z615,(R (R Z1497 u95 95) u125 125),Z2647,Z3993⟩,⟨Z917,Z1752,(R (R Z2909 u119 119) u128 128),Z4061⟩,⟨(R Z1176 u95 95),Z2019,(R Z3198 u190 190),(R Z4127 u115 115)⟩⟩,⟨⟨(R u79 Z343 79),Z1395,Z2330,Z3916⟩,⟨(R u79 Z658 79),Z1529,Z2736,Z4012⟩,⟨(R u82 Z1007 82),(R u98 Z1838 98),(R Z2963 u125 125),(R Z4078 u126 126)⟩,⟨Z1199,Z2076,(R u63 Z3265 63),Z4143⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),(R Z4164 u126 126),(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1251,Z2170,Z3517⟩,⟨(R u65 Z452 65),Z1432,(R u63 Z2399 63),(R Z3939 u126 126)⟩,⟨(R u80 (R u79 Z808 79) 80),(R (R Z1632 u16 16) u160 160),(R Z2804 u126 126),(R Z4033 u126 126)⟩,⟨Z1069,(R u34 Z1910 34),Z3071,Z4099⟩⟩,⟨⟨(R u1 Z213 1),(R u82 Z1319 82),Z2228,Z3756⟩,⟨Z546,(R Z1469 u157 157),(R u34 (R u18 Z2560 18) 34),Z3958⟩,⟨(R u18 Z894 18),(R u98 Z1730 98),Z2871,(R Z4049 u126 126)⟩,⟨(R u82 Z1121 82),(R Z1983 u167 167),(R u63 Z3128 63),(R Z4115 u112 112)⟩⟩,⟨⟨Z310,Z1369,(R Z2297 u173 173),Z3902⟩,⟨Z628,Z1502,Z2656,Z3997⟩,⟨Z949,Z1790,Z2919,Z4065⟩,⟨(R (R Z1180 u95 95) u119 119),Z2028,(R Z3202 u190 190),Z4131⟩⟩,⟨⟨Z349,Z1402,Z2341,Z3922⟩,⟨Z664,Z1540,(R Z2749 u119 119),Z4017⟩,⟨Z1023,Z1854,Z2969,Z4082⟩,⟨Z1211,Z2097,(R u63 Z3269 63),Z4147⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1264,(R (R Z2191 u59 59) u171 171),Z3559⟩,⟨Z491,Z1438,(R (R Z2458 u16 16) u176 176),Z3945⟩,⟨(R u80 Z815 80),(R u80 Z1649 80),(R u63 Z2814 63),Z4037⟩,⟨Z1074,(R u98 Z1932 98),(R (R Z3092 u59 59) u188 188),Z4103⟩⟩,⟨⟨(R u65 Z233 65),(R u82 Z1328 82),Z2235,Z3816⟩,⟨(R u79 Z555 79),(R Z1473 u157 157),(R u98 (R u82 Z2586 82) 98),Z3982⟩,⟨(R u82 Z903 82),(R u98 Z1736 98),(R Z2884 u184 184),Z4053⟩,⟨(R Z1151 u151 151),Z1997,(R u63 Z3138 63),Z4119⟩⟩,⟨⟨(R u79 Z331 79),(R u123 Z1376 123),Z2307,Z3907⟩,⟨(R u79 Z648 79),Z1513,(R Z2697 u115 115),Z4002⟩,⟨(R Z966 u115 115),(R u34 Z1800 34),(R (R Z2938 u59 59) u185 185),Z4069⟩,⟨Z1185,Z2043,(R u63 Z3236 63),(R (R Z4135 u112 112) u115 115)⟩⟩,⟨⟨(R u80 Z399 80),Z1412,Z2345,Z3926⟩,⟨(R (R Z695 u16 16) u142 142),(R u63 Z1560 63),Z2755,Z4021⟩,⟨Z1038,Z1875,Z3001,(R Z4086 u112 112)⟩,⟨Z1216,Z2112,(R u63 Z3273 63),(R Z4152 u126 126)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
