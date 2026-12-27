import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2400952 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 1085498367919587504) (lf 141838208024582) (lf 141838208024582)) (node (lf 1433647) (lf 1056879) (lf 1433647) (lf 1433647)) (node (lf 136902151184537) (lf 1687630) (lf 136902151184537) (lf 136902151184537)) (lf 2064608)) (node (node (lf 12282175639) (lf 138555110105268) (lf 12282175639) (lf 12282175639)) (node (lf 62125695688721) (lf 8658067521) (lf 62125695688721) (lf 62125695688721)) (node (lf 532543) (lf 123159664394326) (lf 532543) (lf 532543)) (lf 135255904026855)) (node (node (lf 53330676293657) (lf 16577880295) (lf 53330676293657) (lf 53330676293657)) (node (lf 12215287987) (lf 128652524994576) (lf 12215287987) (lf 12215287987)) (node (lf 4058707078566841466894) (lf 136354877866086) (lf 4058707078566841466894) (lf 4058707078566841466894)) (lf 1941613)) (node (node (lf 15637749927) (lf 1121531562716496056) (lf 15637749927) (lf 15637749927)) (node (lf 1107986675685277846) (lf 131953073193006) (lf 1107986675685277846) (lf 1107986675685277846)) (lf 4353854988144777674774) (lf 7449927727))) (node (node (node (lf 43433863536651) (lf 1990771) (lf 43433863536651) (lf 43433863536651)) (node (lf 4058562945234340462606) (lf 1007711) (lf 4058562945234340462606) (lf 4058562945234340462606)) (node (lf 549473243426603050) (lf 1917034) (lf 549473243426603050) (lf 549473243426603050)) (lf 1843297)) (node (node (lf 31338296188951) (lf 8121147479) (lf 31338296188951) (lf 31338296188951)) (node (lf 106114751783057) (lf 8657969249) (lf 106114751783057) (lf 106114751783057)) (node (lf 4228309039) (lf 133055269191766) (lf 4228309039) (lf 4228309039)) (lf 1908841)) (node (node (lf 12081004712) (lf 16577781943) (lf 12081004712) (lf 12081004712)) (node (lf 16443154611) (lf 105563317338136) (lf 16443154611) (lf 16443154611)) (node (lf 130855844044942) (lf 136355146301546) (lf 130855844044942) (lf 130855844044942)) (lf 139104396091565)) (node (node (lf 15637881001) (lf 1024123) (lf 15637881001) (lf 15637881001)) (node (lf 66524816023607) (lf 126456051843126) (lf 66524816023607) (lf 66524816023607)) (lf 135254427492502) (lf 16175194319))) (node (node (node (lf 13892968591) (lf 135256306770098) (lf 13892968591) (lf 13892968591)) (node (lf 792729753094504590) (lf 909375) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 1548349) (lf 2064508) (lf 1548349) (lf 1548349)) (lf 15101272273)) (node (node (lf 1228942) (lf 7986896951) (lf 1228942) (lf 1228942)) (node (lf 106114751733905) (lf 3350935) (lf 106114751733905) (lf 106114751733905)) (node (lf 4722659250934043246624) (lf 128657893703776) (lf 4722659250934043246624) (lf 4722659250934043246624)) (lf 136905372803241)) (node (node (lf 127005875314855) (lf 4722911483302723125304) (lf 127005875314855) (lf 127005875314855)) (node (lf 16443220149) (lf 136349643374616) (lf 16443220149) (lf 16443220149)) (node (lf 53331750412305) (lf 136355683172466) (lf 53331750412305) (lf 53331750412305)) (lf 7584211051)) (node (node (lf 15704883371) (lf 4722929499901061333052) (lf 15704883371) (lf 15704883371)) (node (lf 106115288719529) (lf 138550679928886) (lf 106115288719529) (lf 106115288719529)) (lf 53332287348761) (lf 16040943791))) (node (node (node (lf 1474709) (lf 139104933028083) (lf 1474709) (lf 1474709)) (node (lf 1071952929991475342) (lf 2015470) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 8389140541) (lf 128656685744206) (lf 8389140541) (lf 8389140541)) (lf 1892455)) (node (node (lf 4362346513) (lf 16712130803) (lf 4362346513) (lf 4362346513)) (node (lf 1466419) (lf 1179664) (lf 1466419) (lf 1466419)) (node (lf 12953551024) (lf 138553498501216) (lf 12953551024) (lf 12953551024)) (lf 1925227)) (node (node (lf 126456052383911) (lf 136904835801273) (lf 126456052383911) (lf 126456052383911)) (node (lf 101717107859607) (lf 113261375242286) (lf 101717107859607) (lf 101717107859607)) (lf 123709085573265) (lf 7449960551)) (node (node (lf 15906218155) (lf 16980549821) (lf 15906218155) (lf 15906218155)) (node (lf 106115288703129) (lf 123158187999296) (lf 106115288703129) (lf 106115288703129)) (lf 123709622509721) (lf 1974385)))) (node (node (node (node (lf 11275468937) (lf 1085498367919390896) (lf 11275468937) (lf 11275468937)) (node (lf 4058562945784431853606) (lf 1056863) (lf 4058562945784431853606) (lf 4058562945784431853606)) (node (lf 9150418326558640242840) (lf 1753174) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 6510338135)) (node (node (lf 14429659287) (lf 2023543) (lf 14429659287) (lf 14429659287)) (node (lf 106114751783085) (lf 8658034801) (lf 106114751783085) (lf 106114751783085)) (node (lf 4362592303) (lf 126458199326806) (lf 4362592303) (lf 4362592303)) (lf 1108016365787996326)) (node (node (lf 1417385) (lf 16577880279) (lf 1417385) (lf 1417385)) (node (lf 16241819827) (lf 131951059927056) (lf 16241819827) (lf 16241819827)) (node (lf 15973613775) (lf 138553901154406) (lf 15973613775) (lf 15973613775)) (lf 68727060930667)) (node (node (lf 12416589993) (lf 1121530463204868280) (lf 12416589993) (lf 12416589993)) (node (lf 1107986675685179542) (lf 105565330604086) (lf 1107986675685179542) (lf 1107986675685179542)) (lf 135804250415255) (lf 7449731119))) (node (node (node (lf 43433863536647) (lf 4501537042520553046066) (lf 43433863536647) (lf 43433863536647)) (node (lf 97318524510351) (lf 974943) (lf 97318524510351) (lf 97318524510351)) (node (lf 67074370535474) (lf 1966192) (lf 67074370535474) (lf 67074370535474)) (lf 576514084926324816)) (node (node (lf 972878684850667656) (lf 8121147447) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 132504104607919) (lf 8657969217) (lf 132504104607919) (lf 132504104607919)) (node (lf 1581121) (lf 136353804124246) (lf 1581121) (lf 1581121)) (lf 66528037642343)) (node (node (lf 1368103) (lf 16577650871) (lf 1368103) (lf 1368103)) (node (lf 12685090997) (lf 1245208) (lf 12685090997) (lf 12685090997)) (node (lf 15973605518) (lf 138554169589866) (lf 15973605518) (lf 15973605518)) (lf 138554371817644)) (node (node (lf 1400875) (lf 1007731) (lf 1400875) (lf 1400875)) (node (lf 66524279136281) (lf 128655075131446) (lf 66524279136281) (lf 66524279136281)) (lf 16510541974) (lf 16175194287))) (node (node (node (lf 113261375783055) (lf 16510771378) (lf 113261375783055) (lf 113261375783055)) (node (lf 1071953480082866342) (lf 778303) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 532541) (lf 117661569302606) (lf 532541) (lf 532541)) (lf 15101264080)) (node (node (lf 2214797329) (lf 7986798679) (lf 2214797329) (lf 2214797329)) (node (lf 132504104607913) (lf 3342691) (lf 132504104607913) (lf 132504104607913)) (node (lf 106115557171377) (lf 131956428636256) (lf 106115557171377) (lf 106115557171377)) (lf 131957033582760)) (node (node (lf 127005875364007) (lf 136905775456473) (lf 127005875364007) (lf 127005875364007)) (node (lf 1499191) (lf 138548666662936) (lf 1499191) (lf 1499191)) (node (lf 62127843434513) (lf 138554706460786) (lf 62127843434513) (lf 62127843434513)) (lf 7584211047)) (node (node (lf 15704899755) (lf 576529479968391228) (lf 15704899755) (lf 15704899755)) (node (lf 106115288719513) (lf 1572928) (lf 106115288719513) (lf 106115288719513)) (lf 66526426882073) (lf 16040911055))) (node (node (node (lf 1237015) (lf 136905641320629) (lf 1237015) (lf 1237015)) (node (lf 1450033) (lf 8658067577) (lf 1450033) (lf 1450033)) (node (lf 139101174472885) (lf 131955220676686) (lf 139101174472885) (lf 139101174472885)) (lf 4353927054535982596166)) (node (node (lf 6509830161) (lf 16712130791) (lf 6509830161) (lf 6509830161)) (node (lf 3691405331) (lf 113259361976336) (lf 3691405331) (lf 3691405331)) (node (lf 12953518256) (lf 128658296356966) (lf 12953518256) (lf 12953518256)) (lf 15973843179)) (node (node (lf 11879653543) (lf 1121531563521933528) (lf 11879653543) (lf 11879653543)) (node (lf 135801968320663) (lf 117659421818926) (lf 135801968320663) (lf 135801968320663)) (lf 132505178595473) (lf 7449960527)) (node (node (lf 12685025453) (lf 139104597409980) (lf 12685025453) (lf 12685025453)) (node (lf 136902151184565) (lf 126456722931776) (lf 136902151184565) (lf 136902151184565)) (lf 136904298930329) (lf 132507192074417)))) (node (node (node (node (lf 1171471) (lf 1085498367650955440) (lf 1171471) (lf 1171471)) (node (lf 4058562945784431853582) (lf 1056831) (lf 4058562945784431853582) (lf 4058562945784431853582)) (node (lf 9150449853405299277976) (lf 1835104) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 6510338127)) (node (node (lf 118209782161559) (lf 8121147507) (lf 118209782161559) (lf 118209782161559)) (node (lf 132503030849709) (lf 8658034785) (lf 132503030849709) (lf 132503030849709)) (node (lf 516151) (lf 128657222615126) (lf 516151) (lf 516151)) (lf 135255501365414)) (node (node (lf 1482921) (lf 16577880247) (lf 1482921) (lf 1482921)) (node (lf 12416622771) (lf 136349106503696) (lf 12416622771) (lf 12416622771)) (node (lf 13960339598) (lf 131957099724906) (lf 13960339598) (lf 13960339598)) (lf 139104396091627)) (node (node (lf 11879653513) (lf 8389615731) (lf 11879653513) (lf 11879653513)) (node (lf 1107986125593821334) (lf 1490998) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 16510550231) (lf 16175194347))) (node (node (node (lf 11745239183) (lf 16510779635) (lf 11745239183) (lf 11745239183)) (node (lf 97318524477583) (lf 974911) (lf 97318524477583) (lf 97318524477583)) (node (lf 67074370535466) (lf 1982578) (lf 67074370535466) (lf 67074370535466)) (lf 576514084926259232)) (node (node (lf 972878684850651272) (lf 7986896999) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 106114751766673) (lf 8657838145) (lf 106114751766673) (lf 106114751766673)) (node (lf 4722659250934311747616) (lf 138552827412566) (lf 4722659250934311747616) (lf 4722659250934311747616)) (lf 136905372803303)) (node (node (lf 56628540203047) (lf 2039929) (lf 56628540203047) (lf 56628540203047)) (node (lf 16443187381) (lf 117657945423896) (lf 16443187381) (lf 16443187381)) (node (lf 1712209) (lf 136355548954736) (lf 1712209) (lf 1712209)) (lf 138554573168812)) (node (node (lf 7181033515) (lf 1007723) (lf 7181033515) (lf 7181033515)) (node (lf 106115288719541) (lf 131953610063926) (lf 106115288719541) (lf 106115288719541)) (lf 1777753) (lf 16040943847))) (node (node (node (lf 97316511015049) (lf 2007157) (lf 97316511015049) (lf 97316511015049)) (node (lf 1071953480082866318) (lf 4722915986902753198142) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 8389140541) (lf 123159127523406) (lf 8389140541) (lf 8389140541)) (lf 63229100089443)) (node (node (lf 4362346521) (lf 7986798647) (lf 4362346521) (lf 4362346521)) (node (lf 132504104607889) (lf 83572547584016) (lf 132504104607889) (lf 132504104607889)) (node (lf 106115490054320) (lf 133055940280416) (lf 106115490054320) (lf 106115490054320)) (lf 136355080093864)) (node (node (lf 100067236446375) (lf 136905775456441) (lf 100067236446375) (lf 100067236446375)) (node (lf 4353710855362368127014) (lf 105564793733166) (lf 4353710855362368127014) (lf 4353710855362368127014)) (node (lf 62128917192721) (lf 138555109113976) (lf 62128917192721) (lf 62128917192721)) (lf 7584211023)) (node (node (lf 11879686315) (lf 576529479968325692) (lf 11879686315) (lf 11879686315)) (node (lf 136902151184567) (lf 113262583201856) (lf 136902151184567) (lf 136902151184567)) (lf 66526963769369) (lf 16040911023))) (node (node (node (lf 47832447000599) (lf 139104933028021) (lf 47832447000599) (lf 47832447000599)) (node (lf 35737416622097) (lf 8658067569) (lf 35737416622097) (lf 35737416622097)) (node (lf 139101174472877) (lf 136353267253326) (lf 139101174472877) (lf 139101174472877)) (lf 4353927054535982366758)) (node (node (lf 6510092321) (lf 16712130775) (lf 6510092321) (lf 6510092321)) (node (lf 7717969971) (lf 117657408552976) (lf 7717969971) (lf 7717969971)) (node (lf 56630687948871) (lf 131956831289446) (lf 56630687948871) (lf 56630687948871)) (lf 15839617194)) (node (node (lf 12416524455) (lf 1121531563521933496) (lf 12416524455) (lf 12416524455)) (node (lf 828762948696850582) (lf 126455514972206) (lf 828762948696850582) (lf 828762948696850582)) (lf 131955422773392) (lf 7449960495)) (node (node (lf 15906250925) (lf 1056891) (lf 15906250925) (lf 15906250925)) (node (lf 106115288604825) (lf 131954281152576) (lf 106115288604825) (lf 106115288604825)) (lf 136354006220952) (lf 132506789224625)))) (node (node (node (node (lf 43433863553039) (lf 1085497268139327664) (lf 43433863553039) (lf 43433863553039)) (node (lf 4058562945784431820814) (lf 1007735) (lf 4058562945784431820814) (lf 4058562945784431820814)) (node (lf 8254890027) (lf 1884262) (lf 8254890027) (lf 8254890027)) (lf 6376054863)) (node (node (lf 14429905047) (lf 8121147495) (lf 14429905047) (lf 14429905047)) (node (lf 106114751783081) (lf 8658034753) (lf 106114751783081) (lf 106114751783081)) (node (lf 516143) (lf 131955757547606) (lf 516143) (lf 516143)) (lf 135255904018598)) (node (node (lf 1482925) (lf 16577781975) (lf 1482925) (lf 1482925)) (node (lf 12685058227) (lf 138548129792016) (lf 12685058227) (lf 12685058227)) (node (lf 130855844044942) (lf 133056611369066) (lf 130855844044942) (lf 130855844044942)) (lf 139104127639725)) (node (node (lf 15637815465) (lf 8389615723) (lf 15637815465) (lf 15637815465)) (node (lf 1515577) (lf 123157516910646) (lf 1515577) (lf 1515577)) (lf 14497276054) (lf 16175194343))) (node (node (node (lf 13892722831) (lf 135256306770098) (lf 13892722831) (lf 13892722831)) (node (lf 131403519221927) (lf 909407) (lf 131403519221927) (lf 131403519221927)) (node (lf 67074370453546) (lf 2031736) (lf 67074370453546) (lf 67074370453546)) (lf 4722803383716452892704)) (node (node (lf 1237135) (lf 7986896983) (lf 1237135) (lf 1237135)) (node (lf 132504104607917) (lf 3326211) (lf 132504104607917) (lf 132504104607917)) (node (lf 4722659250934311682080) (lf 126458870415456) (lf 4722659250934311682080) (lf 4722659250934311682080)) (lf 136904835915945)) (node (node (lf 100617059377319) (lf 4722911483303528431672) (lf 100617059377319) (lf 100617059377319)) (node (lf 12685058197) (lf 123155503644696) (lf 12685058197) (lf 12685058197)) (node (lf 62128917192783) (lf 138554572243056) (lf 62128917192783) (lf 62128917192783)) (lf 1957999)) (node (node (lf 11678351531) (lf 576529479968391276) (lf 11678351531) (lf 11678351531)) (node (lf 136901614297269) (lf 136351656640566) (lf 136901614297269) (lf 136901614297269)) (lf 66526963769431) (lf 16040943823))) (node (node (node (lf 114910844559497) (lf 68727597867123) (lf 114910844559497) (lf 114910844559497)) (node (lf 1071953480082833550) (lf 2023663) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1024061) (lf 126457662455886) (lf 1024061) (lf 1024061)) (lf 194621209395299)) (node (node (lf 6509830169) (lf 7986667575) (lf 6509830169) (lf 6509830169)) (node (lf 8855234388183685070992) (lf 105562780467216) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 12953551032) (lf 136354475212896) (lf 12953551032) (lf 12953551032)) (lf 136355549880488)) (node (node (lf 126455515512999) (lf 136905641107641) (lf 126455515512999) (lf 126455515512999)) (node (lf 4353710854812276670486) (lf 1425454) (lf 4353710854812276670486) (lf 4353710854812276670486)) (lf 132506252353743) (lf 7584210991)) (node (node (lf 12684992683) (lf 16980549869) (lf 12684992683) (lf 12684992683)) (node (lf 136901614297241) (lf 117660629778496) (lf 136901614297241) (lf 136901614297241)) (lf 136904298930391) (lf 16040714415))) (node (node (node (lf 47832446984211) (lf 138554908754100) (lf 47832446984211) (lf 47832446984211)) (node (lf 62126769446959) (lf 8658067553) (lf 62126769446959) (lf 62126769446959)) (node (lf 138551150149804) (lf 138552290541646) (lf 138551150149804) (lf 138551150149804)) (lf 4353927053985891008550)) (node (node (lf 35736342700049) (lf 16712130743) (lf 35736342700049) (lf 35736342700049)) (node (lf 133602945179827) (lf 123154966773776) (lf 133602945179827) (lf 133602945179827)) (node (lf 1695823) (lf 133056342933606) (lf 1695823) (lf 1695823)) (lf 15973834922)) (node (node (lf 11342766217) (lf 1121531563521802424) (lf 11342766217) (lf 11342766217)) (node (lf 1107986675685277862) (lf 128654538260526) (lf 1107986675685277862) (lf 1107986675685277862)) (lf 131956429430928) (lf 7449927759)) (node (node (lf 15906349229) (lf 1056887) (lf 15906349229) (lf 15906349229)) (node (lf 136902151184553) (lf 136352327729216) (lf 136902151184553) (lf 136902151184553)) (lf 2072801) (lf 1085498367919587536)))))
set_option maxRecDepth 65536 in
private def p2400952 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd5e0e981d5062d 0xd6619e81d705b9 0xd640e981e105c1 0x27604e813086b3) (w 0xcda0cfc04d033d 0xa521adc32f0356 0x1840db435d83a6 0xd86026808286bf)) (q (w 0xb52098c09f0261 0x8a419142d5824e 0x76419e4363844e 0x8cc195436583a2) (w 0xba21b1c3630682 0xd02115c2270456 0x8ae11582ef046a 0x8821b3c06d0109))) (q (q (w 0x6ac1284369819a 0xdb6113829b06d7 0x8421b7c0c50181 0x7140dd43718432) (w 0xdd6011803086e7 0x4ea1bbc121025d 0x1ec08f43798166 0x4e21bdc1370276)) (q (w 0x60c181437d80fa 0x61c181437f860a 0x47405181388703 0xe1605180488707) (w 0xe121c3c2450531 0x7dc14c4385814e 0xe2e05581348713 0xcda1c6c1cf0531)))) (q (q (q (w 0xcda1c7c29f0536 0xb821c8c2a30552 0x4e21c9c2dd035a 0xe5e08e8395815e) (w 0x37a00cc0cf0031 0x33e1c2808f018e 0xc1c1ccc1d30615 0x6600c802c8737)) (q (w 0x802016c24b02d5 0x74c1a2439d836a 0x8b4194439f83b2 0xa941a643a18466) (w 0xb821c8c3910666 0xb7a170c34503ba 0xb7e17081d703a2 0xc12127c217049d))) (q (q (w 0x1b408641838306 0xa4c14482e1822e 0x10c02381028747 0x42e05e810a874b) (w 0x82a137c1c304dd 0x47a105c289017a 0x1b404443a78196 0xc321d4c293051e)) (q (w 0x70c13a43ab8486 0x25c03a80708387 0x9d614b80998132 0xa4c14480bd021d) (w 0x2260268088875b 0x3521d7c04d010d 0x28404240d5817a 0xc140c283008763))))) (q (q (q (q (w 0xed614b814b0767 0x6fc0dd81c700dd 0x6041d98011052e 0x1341d441c7876a) (w 0xa4c14783b08753 0xede03683088763 0x91c00283a9060d 0xed4184824b05ca)) (q (w 0xb5a0e3c303038e 0x61418083a98022 0x60c1da81c7060a 0x71e0b982508307) (w 0x7fc10180670369 0x984066821e876b 0x1c042425b84b6 0xeee03382608773))) (q (q (w 0xb5c1d1c3a30611 0x52c18881f703de 0xe8a017c02f02fe 0xa3c1b343a383de) (w 0x1e40e6428f8526 0xc241dec1bb037e 0x55c18580a1051e 0x5fc18883a30286)) (q (w 0x4400782d70572 0xbe0178031000a 0x5160ac800f0289 0x52a147c07f06f9) (w 0x50a1bec1f70022 0x4e21d1c1e902ae 0x4da1dfc13b0196 0xf061b780c1018e)))) (q (q (q (w 0xf0e13c80d10441 0xe9406680630091 0x3361e18139026e 0xa5c1e1c17702c9) (w 0x844127830c878b 0xb2c06683c101d6 0x9c011816d05ca 0x5ac187831102ca)) (q (w 0xa5c145828302fe 0xe0418040cd878a 0x93e07881368423 0xa2e09d807b026d) (w 0xbe01780cd0421 0xa52066c155031d 0xa9c0964381844a 0xf161558294854f))) (q (q (w 0x8140ff807d0395 0x6ac0ba825083ff 0xf261138294878f 0x15a1e5c00f0061) (w 0x4f40b043cd80b6 0xf461348294879f 0x4ea1e9c1ef0531 0xa5c059820500d2)) (q (w 0xf5e02b80de87ab 0x4221ecc14f0315 0x79414c43db822a 0xf7e0f6829887bb) (w 0xf8610d80bf041d 0xd7e0d0835f034d 0x8821f1c0610365 0x88610682130192)))))) (q (q (q (q (q (w 0x57a0cdc13d0335 0x90414c415f801e 0x97a1f3c1ed07cb 0xaa406643e981ea) (w 0x33e14b80ce819b 0x35a170c26905c1 0x8c410543eb824a 0x62e154818a8417)) (q (w 0x21e3c2a5078d 0x33a000c2b1055e 0x49c17040cf8266 0xac611383c6855f) (w 0x10c102c1b50409 0xb861da81cb00fa 0xa621dac11506ed 0x16c06f43c783e6))) (q (q (w 0x26c088813887db 0xfc60f4829887df 0xa620cdc1950335 0xa521f9c1e70492) (w 0x1ec05b43f584d6 0xa521fbc13b026e 0x7941b943f9845e 0x9be10b826e87f7)) (q (w 0x4da1fec24707bd 0x53c0c640198032 0xffe07a8134831b 0x39407180c50185) (w 0x100e080813a8803 0x3be10e80ef04b9 0xe4a10ec0d1043d 0x6ca1c9c1df03aa)))) (q (q (q (w 0x1e4037440580ce 0x7bc037c1bb037e 0x102607a8136880f 0xf1a205c0c70181) (w 0x88c14c440d8482 0x103e1b182948447 0x972130c0ff04c1 0x8fc14c4411843e)) (q (w 0x105606180de8827 0x94220bc0210061 0xfda20cc28d050a 0xac0188065002a) (w 0x70e13381c2802b 0xfd2133c09f025d 0x3f409d43f5845a 0x3e607c81368837))) (q (q (w 0xe7220ec1830531 0x302052c043014a 0x107e109820d0192 0x108620e81f70765) (w 0x6840d3806100a9 0xc2c03683b080ab 0x7bc0f482b90612 0x141d983a9001e)) (q (w 0xc32030c031083a 0xc2420f806d075a 0xb5c172829903de 0x1841bf83b3004e) (w 0x382030c4210306 0x15c022805d0186 0x1340ce40e18802 0xdfe0f2806e8307))))) (q (q (q (q (w 0x42210ec2790439 0xa0c1bb427980da 0xeb6025808286ef 0x8e41d8c2190419) (w 0x107614e83d08767 0x35a210c13d0281 0x9a41ed401d803a 0x24c03b807087b7)) (q (w 0x108e09282e480e3 0x25404881f500b1 0x10960798422812b 0x83a052c1eb0149) (w 0x7ac049442786d2 0x72e0e582008853 0x15a212c42505e5 0xbda02bc0310022))) (q (q (w 0x29217bc2fb027a 0x17404840a58392 0x55418d405d80c6 0x484212409182a2) (w 0xb6013802c82a3 0xa620aac12105a9 0xb421141c983ea 0x1096121829885ab)) (q (w 0x9ea02ec05d0129 0x3fc09d40958432 0x109e14b842684f7 0x87c215c3e304b9) (w 0x6b40f38200843f 0xce41528354885b 0x3d406f438f871e 0x108c1258302885f)))) (q (q (q (w 0x10ce0b9830e8863 0xb92218c2cb0862 0x4960928431047e 0x4ea218c02d0605) (w 0xc3c14c80f5019e 0xb2a21ac2cb02e6 0x10d409b80f50866 0x49621181250862)) (q (w 0xb3a218c07b0091 0xcda0b9c16f02e6 0x5ce0b982d102e2 0xb3619081750599) (w 0xbca168c0f10275 0xa62092c121024a 0xb34195443383e2 0x23c14c417382e6))) (q (q (w 0xa640478134859b 0x28c08e8134811f 0x10de03f8048886b 0x496093812505ad) (w 0x6405380a90005 0xb5c0a882f30276 0x494093812102da 0x10e611c8212824b)) (q (w 0xd1221dc2430425 0xc02066c2c1019a 0x7d41f242c186fa 0xd9e0ee836687cb) (w 0xe4a017c02f00c1 0x8fc077439383c6 0x10f6013830281df 0xed21b8c23906e1))))))) (q (q (q (q (q (q (w 0xa740e143b58542 0xfa611f83e88387 0x63221fc243083d 0x7cc02a418d8552) (w 0xe0614d83808883 0xef2221c2a104e5 0x4841ed444583de 0x4c6091813087b7)) (q (w 0x11020c2c1850319 0x9941c0418d848e 0x4c615581308703 0x802220c1190885) (w 0x10dc101444384b2 0x111e0f582d6886f 0x4e41df80f1086e 0x53421181270276))) (q (q (w 0x3b408d8134829b 0x3c40768048886f 0x4840a682f28893 0x112e09082f2829b) (w 0x25c09d80d90061 0xb5c225842303d6 0xefc2254097824e 0x113e07a813a889b)) (q (w 0x24c1008053036a 0x124211807700fe 0x112c09c844b089a 0x6d6225842305a2) (w 0x6d4226c12705ad 0x114609d844a836b 0xb6416a842105b5 0x79c0f581e905ba)))) (q (q (q (w 0xa4404b8005036a 0x25e0a681270526 0x7ac029804f0739 0x8fc029842a824f) (w 0xbcc2278422829b 0x6dc0d141b58242 0x69e0fa81a68347 0xc020dbc4230492)) (q (w 0x6c21e8161027a 0x4e403b84488523 0x112c211809308a2 0xa4c14683ce85b3) (w 0x6c21e8301060e 0x83216dc423024a 0x1004024811d06d2 0x4e41df80f105b6))) (q (q (w 0x112c0da84230276 0xb640fb8297036e 0xb660928418836f 0xb6e1a181ab06a9) (w 0xc1c18782b10595 0x5f40c942b18616 0xc4006830502ba 0x54416a80570562)) (q (w 0x6d4027805301ce 0x6dc22880d9012e 0x9ca02bc44d0846 0x34412e4097842e) (w 0x576006803081b3 0x36e01880db04e9 0x3720bec2970375 0xa34008808d0522))))) (q (q (q (q (w 0x15c21181250526 0x7340be4011889a 0x44183408d81b6 0x4dc08d80c7011a) (w 0x108c12481f9089a 0xe1409082f3008e 0x4841798057089a 0xc1c1b5830e8023)) (q (w 0x924092828d050a 0x108c00880e7047e 0x112c07a830e8023 0x4414c408d8846) (w 0x36c067813681b7 0x112c0468423019f 0x5aa046c057089a 0x38a06dc303087a))) (q (q (w 0x4421180dd859a 0x11320bec44d00ae 0x3720dac057070a 0x4421181b501da) (w 0xbea06ec44d00ae 0x3140d580e500a6 0x544031810505b2 0x48406e817d01ce)) (q (w 0x4422680570846 0xb02062c08d049a 0xa340b0844d027a 0x49414980c50036) (w 0x108c2268053060e 0x3960d5830681bb 0x31401380dd0605 0x39c06740c58846)))) (q (q (q (w 0x234226805705b2 0xc1a067c44b0846 0x33c0d5844d03ea 0x39406740dd811a) (w 0x31406e81a3011a 0x234126844b014e 0x113402b81f90022 0x44055830a8023)) (q (w 0x462258057089a 0x4d202bc1e5070d 0x832046c0ff014e 0x4640e140c58486) (w 0x4ec0328018819f 0x3760c9806080cb 0xcea072c0110219 0xd9a082c1e103ba))) (q (q (w 0x6b40d0410d8022 0x49600882788243 0x4dc08d811d0091 0x8e410c825c82a3) (w 0x42e135810a82fb 0x5440d0c0b304f5 0x3ec07f804882a3 0x5461cb8151036b)) (q (w 0x67602682350339 0x6de01d80370569 0x356008823101a9 0xd020e1c11b026d) (w 0x10720fcc2ef009a 0x2ec06b42758022 0x35e00882948177 0x4e213cc02f0531)))))) (q (q (q (q (q (w 0x77c0a0428d815a 0x77414a4141827a 0xac604d83b48523 0x45415080110259) (w 0x3ec12f412d81d2 0x6c1f542b58436 0x9ac06b42cd8096 0x42e008810a85ab)) (q (w 0xed216cc0fb026d 0x4408442dd813e 0x42a1b3c0bd0213 0x9141c64369822e) (w 0xe3611f83e086d7 0xfd21dac0bf07ad 0x49c21443cf8022 0xca61128328824f))) (q (q (w 0x35a1f0c011081d 0x10140be43f584da 0x3be0d980ee8803 0x37e06380cb01bd) (w 0xf5a202c04f0829 0x8fc07a81ad0156 0xd941cf833a8833 0x8a4117835086cb)) (q (w 0x67e09e819e873f 0x107603f807b0859 0x10860ed81d10635 0x24415d814f0585) (w 0xaee14e83328123 0x63a161c1e1075d 0x75c18d40918122 0x4f40c143af83c6)))) (q (q (q (w 0x108e02884148307 0xcaa02fc05f01c5 0x67a194c39f0652 0x8bc19f419f846e) (w 0xf62191c3a10646 0x17c015432b82de 0xe7e10d825c80bf 0x1221d0c07f0401)) (q (w 0x9b4184407580ea 0x9ac136834687b3 0xaa414f834e868f 0x10b613682ea8853) (w 0x38a07cc11b01f1 0x9a41a9443d8042 0x8a418e435384d6 0x112e0eb830a8893))) (q (q (w 0xde2146c11d0519 0x1124189437981e2 0x112606f84148627 0xd2a1e3c249078d) (w 0xcfa226c26d04d2 0xd42112c225044e 0x924211433f845a 0xcfc1a04351808a)) (q (w 0x41414a4225844a 0xcfe124835e820b 0x92402881af0349 0x69603683ac80a3) (w 0x105203ec07d016d 0x47a05bc23f043e 0x4ec14580b1076a 0x30c1eb411f826e))))) (q (q (q (q (w 0xeb612283b08187 0x9141d8c02702d5 0x2461e38090876b 0xae015805f0005) (w 0xa5202fc1890301 0x89c1a44423889a 0x2bc1d0813888a3 0x91407a82208743)) (q (w 0xc44008838088a7 0xe06225830d061e 0x112e16280070639 0xb2a217c23f085d) (w 0x4408744558042 0x5060c38140821f 0x1062032c0fd00c9 0x48c04e41878362))) (q (q (w 0x67e0ef819e813b 0x492090c23b0241 0x4a4161412584da 0x60e0ef81828587) (w 0x942042c1e30109 0x3d42084251844e 0x115e12481c88833 0x60a090c1e70241)) (q (w 0xaa419541838466 0xc44137830c8657 0x9be18783090616 0x5222cc0790091) (w 0x4ec0b681730042 0xc340eb82d4802b 0xa4216ac3290616 0xfec1a383090022)))) (q (q (q (w 0xa4602f832905aa 0x47420a805b0091 0x102409d811b08b7 0x17c14880f5047e) (w 0xa460e783e08237 0xaf2066c26d0199 0xc4c22580070452 0xaf411482c48627)) (q (w 0x286050810c857b 0xd22193c325064e 0xc9c114834d0142 0xe1a050c313057a) (w 0x244066811b0522 0x5cc07980148123 0x33605882d0802b 0x70a0b9c3d901ad))) (q (q (w 0x16c21e41c381da 0xa4609d83f7036e 0x24414880f3036d 0x46c1228189002a) (w 0xd8c0b940158102 0xe1c0e7801507e6 0x33402440158236 0x17c0e18015051a)) (q (w 0xc2c1958300802b 0xf4c1ee8303061e 0xeb408d8245002a 0x56016805f0236) (w 0x35a02fc2db038d 0xc22048c3530652 0x20404881dd06fe 0x75c06b411b8702)))))))) (q (q (q (q (q (q (q (w 0xce4199822f04ca 0x5ce00a8321066a 0x8fc02280670831 0x441fc83028313) (w 0x5141d741b786a6 0x5cc1fb830d036e 0x3d409d81890102 0x61c12e41738236)) (q (w 0x3d411f80c701a2 0x10640d680c2830f 0x4ec0c48173030e 0x46c11f80f50812) (w 0xde4024411b8102 0x46c0e182d5072e 0x102422d813a82e7 0x70c0b9823f01ea))) (q (q (w 0x54c0a0411b8236 0xd5402f82d282a7 0x17e14a8269065a 0x17c0b9c3d1069d) (w 0x3cc008842307ce 0x17e08d813701ce 0x432073c40d06c5 0xc9407380f38626)) (q (w 0x3ca073c36307ce 0x39c1148349081a 0x124056836307ce 0x26c076824f00be) (w 0xdac08d81370272 0x2bc024405f8236 0x17c09b813901da 0x914107405f849e)))) (q (q (q (w 0x3ce22680d681cf 0xd8c06683c70141 0x2fc06880e68143 0x1ec07980a10092) (w 0x54a050c11b00be 0xd8c13a4007800e 0xc7a073c11b07ce 0xcb41638343000e)) (q (w 0x9141e980cd01ce 0x5cc08d80a107ce 0x2841f383630022 0x47c1fb40078236) (w 0x4cc05083e7000e 0x17c08d82450102 0x1c229813a800f 0x1e08d836b0236))) (q (q (w 0xf7407983f306c5 0x17e08d8007048a 0x17c050c1dd0611 0x46c122800707ba) (w 0x17e0bf8304800f 0x68a003c007002a 0x39e124805303ea 0xd5c19e81df0635)) (q (w 0x46e0ef831e81e7 0x24618383990121 0x242073c0a701cd 0x24600382d708ae) (w 0xb5c05583bf0091 0x1dc093411f86f2 0x2bc09c82d700fe 0x2460038091023e))))) (q (q (q (q (w 0xe1a093c4330899 0x49c207413383e2 0x244122800705ae 0x1c409c41278022) (w 0x1c6073805303ea 0x4cc038836b024d 0x1c6048800705ae 0xb5c073c1eb070d)) (q (w 0xb40488071000e 0x24611380d680e3 0xd42093c0450809 0x41416b417381e2) (w 0x6260ed8316820b 0x49a08dc11b0685 0xfb41eb412781e2 0xb5c01680068347))) (q (q (w 0xf64099830c800f 0x441ae813384d6 0xd8c003830b060e 0x6de135830c835b) (w 0xc3a0e3c0a70275 0xd941ec83070122 0x1c0d6824b0866 0x204052811e8123)) (q (w 0x1c60388091000e 0x1c412481c9000d 0x960128302800f 0x5bc181824b02d1) (w 0xf24183407182da 0xc22048c01106b2 0xa1c18083f5080e 0xb2a052c18f029e)))) (q (q (q (w 0x5bc0ba8071004a 0xf41ac8091014a 0x96185800705e6 0x44183839b0791) (w 0x9618780250266 0x1c618381d90611 0x412048c1e90295 0xbdc17a40a582aa)) (q (w 0x47e0c4833a820b 0xc441798115012d 0x25e0038353061a 0x47c0ec81df0631) (w 0xd1c11280d6823f 0x9404b83fb00e2 0x1c1b180a480e3 0x1c4073802d07b2))) (q (q (w 0x15c0124097804a 0xada02bc071012e 0x72201dc03d0076 0x44c1bb4071847e) (w 0x27c0a282b90072 0xbcc03082d70616 0x8441be824504f2 0x5fc0304097876a)) (q (w 0xa24141826e814b 0x25c052844501cf 0xbca04bc02d0422 0xf4c1848279019e) (w 0x294067c3110616 0xec41088097047e 0x18204bc097047e 0xb410880970746)))))) (q (q (q (q (q (w 0x4ce0bb830e812f 0x46608c8035054d 0xc1a0aac09705c9 0x5a6185831106da) (w 0x5fc14981190621 0x9e4179411980c2 0x5e416580eb0232 0x5a20bac0610266)) (q (w 0x1840bf816d05c2 0xf54045820482d3 0x5a41de837f037e 0x58c08c803105e6) (w 0x3ac0ba8297048e 0x5e4165817f0266 0x84406e815500c2 0x376002810c8117))) (q (q (w 0x882075c1430115 0x7bc07380eb052e 0x5fc04580eb03d2 0x5dc108408b80c2) (w 0x22e030808b0326 0x1840bf83a3019d 0xa5c0a140cf8116 0x1102045c08b019e)) (q (w 0x6440b240cf8512 0x82a073c08b00c2 0xc1c1728217032a 0x25c1878309061a) (w 0xc4407382470486 0x4e41d283a681cf 0x5fc07340eb8276 0xf0c03040e780c2)))) (q (q (q (w 0x844073810d847a 0xc2415782d681cf 0x5fc073837d0622 0x10fc10840e780c2) (w 0x85c0674119812e 0x4641878311061a 0x1bc05583bc819f 0x33c179802f01d6)) (q (w 0x842017c0e7012e 0x39a017c02f021a 0x1840178157088a 0x8c0b3402f8116) (w 0x844017806102f2 0xbc0ab8444805f 0x294073808b00c2 0xd3a030c295005f))) (q (q (w 0xd12045c2a30536 0x21204bc42103aa 0xa741a6408580da 0xac410140a58536) (w 0xbfc11382fa819f 0x108404b831881cf 0x35e01780d6812f 0x3ae07f83bb04f5)) (q (w 0x71a045c08b06a9 0x114419d40fd81fa 0xc14152830e821b 0x4ce09182668233) (w 0xce2045c0a50115 0xcca052c4290576 0x18c2004155807a 0x586017816082c7))))) (q (q (q (q (w 0xf3a0b3c02f0315 0xbc1fa4169805e 0x5e601783c482eb 0x1a00ac02f0029) (w 0xbc02b4007805e 0x96017802480af 0x1042017c1b104c1 0x54402281b101fe)) (q (w 0x62e10e825c8313 0xbca0c7c0bf0091 0xad20cac3110542 0x113c20f41ad8472) (w 0x8e40178049015e 0xc340bf8195035a 0x95c14580488363 0x68411c820d0436))) (q (q (w 0xc340bf81950362 0x96403f82068363 0x71e057828b0272 0xefc09b81fb0315) (w 0x6440e3804901f6 0x6c410482970312 0xc240cd83068313 0x6a40b283030602)) (q (w 0xa0413f818904b6 0x5440f381e503d2 0x6260d88209052e 0x7f4131418b8532) (w 0x4dc09d8193043a 0x7fa0cdc1b10412 0x4ec055819106fe 0x6240cd825302a2)))) (q (q (q (w 0xe8402441918316 0x64407f80fb04aa 0x58207fc18b0312 0x115c16b413d827a) (w 0x6260eb806082c3 0x5e60eb812302f1 0xc120c5c05705fd 0x6540bf82f3055a)) (q (w 0x656089810a8323 0xc0a0cdc0bd021d 0x7940dd416582ca 0x8f418141a98612) (w 0x9ac030416582ca 0xa7418f41c78022 0x36606580d88393 0x24a0ebc0fb073d))) (q (q (w 0x7841b0405980b2 0x4dc03180748127 0xa2c0c840638272 0x7fe11f800683f7) (w 0x24a101c23101ad 0x35a083c12f020e 0x6ac0ce412f83ba 0x6a60e281a8833b)) (q (w 0xc320e2c35900c1 0x35a102c061045e 0x58c20a42078322 0x2a409d416380b6) (w 0xc040ff83888417 0x7cc1e6813a841f 0x4ea108c00701ea 0xa6210dc0cd0862))))))) (q (q (q (q (q (q (w 0x1122108c1ff0422 0x2c40568409031e 0x7fc21780f50276 0x4941a540b1800e) (w 0x5f410a844d04e6 0x112403383d304ba 0x102409d83f70222 0x84421780b90162)) (q (w 0xb5c00380f503fe 0x4ec02d83f68163 0x5660ac8142824b 0x4ec06680c70861) (w 0xc02063c0f50812 0x1022058c20f0162 0xc7c066c1c30436 0x63e07a831b053a))) (q (q (w 0x4ec0d181f302b1 0x56611f80f50416 0x294066c0f50199 0x566058818f02b2) (w 0x63e18582a3061d 0x2b608e80ad07fd 0x2c40c780c702b1 0x31c0278124818f)) (q (w 0x19c09d404f81e2 0x114027841502fa 0xc6a027c23f01e2 0x13c1bd40678392) (w 0x2c40c780f1008a 0x3c60c780b0809f 0x49620981f707ed 0x3d402780c707ed)))) (q (q (q (w 0x70c20a415981e2 0xe1c07a823f00a6 0x3bc02441a383ee 0x56421a83010346) (w 0x56607880f5009e 0x2fc0eb83e3085d 0x49403340bf847e 0x13c07880f502b2)) (q (w 0x4da027c0b1018e 0x13a033c0ed01be 0xe8c1c740b187e2 0x13c058823f03fe) (w 0x31e1c780068163 0x1c06fc1510231 0x5fc02780b102a2 0xc72027c3010162))) (q (q (w 0x3fc0c840b18536 0x3c6155813281db 0x24a07fc1b50321 0x37c0c840938252) (w 0x15e152805681bf 0x212044c1e10111 0x6440c540858022 0x4ce119813c824b)) (q (w 0x35a083c123020d 0x3fc04541238736 0x4f611c81d68117 0x22202bc24d00ad) (w 0x9f408340898252 0x1c06f8390820f 0xa6c18840c7818e 0xc3c063800702fe))))) (q (q (q (q (w 0xb1c14d82c4800f 0x3d411f8162818f 0x5ca094c045000e 0x1c07a81af02fa) (w 0x124094c12902b3 0x1c07a813b0386 0x3d40fd831102c7 0x5ce185829d000e)) (q (w 0x105409a807d0129 0x10c08e8435015a 0x1c07a823f008e 0x69c077404382c6) (w 0x116003823f008a 0xe4c0b982050605 0xe340a68177009e 0xfa411f80d900ce))) (q (q (w 0x4ec03d804901a2 0xd4c003840901ea 0x102403d8049071a 0x4400380f50276) (w 0x5b40998306808f 0x6c0288303009e 0x3d409d805b01c6 0x8fc02380eb02ee)) (q (w 0x113c0034047800e 0x12421a80c280a3 0x100411f812901de 0x14402dc00701ea) (w 0x3341fb4067808e 0x11c094800701ea 0x14c022804880f7 0x4a403d8045886a)))) (q (q (q (w 0x19c023800701ea 0x4740ac804880a7 0x19c02983ff086e 0x112023c007008e) (w 0x16c094800701ea 0x694198404580a2 0x78c00883df0086 0x16c02282d7002a)) (q (w 0x5cc003823f009e 0x10e028809b008e 0x5cc16b80150609 0x1c40034015808e) (w 0x3240d9825c808b 0x3d411f80b7024e 0x10bc00a80450086 0xe1409d4047800e))) (q (q (w 0x1c07a8047017e 0xdea023c015008a 0x10c00380f5017e 0x23a027c015008a) (w 0x13c10f842b01a2 0x10c0238015008a 0x56003823f01ea 0x2cc02481870811)) (q (w 0x540038051015e 0x561d981b6800f 0xec17c8039057d 0xee13483108073) (w 0x7f40d94015802a 0x7e00f80ba8087 0x116167803d0591 0x6ea023c297037d)))))) (q (q (q (q (q (w 0x9b413b830903de 0x6dc1228221041a 0x7bc0df404f802a 0xc32028c26d0612) (w 0x8dc1818231084a 0x16e21f830c80a7 0x34c11b83030462 0x14e0f3805280cf)) (q (w 0x14c038c235060d 0xc2c16e82f280a7 0xb64031407b8622 0x6ac151825080c7) (w 0x23e21d830c80fb 0x256188829b061d 0x64a056c0b1063d 0x4ec10e82630086))) (q (q (w 0xc2a021c191026e 0xd0a057c311053a 0xbc2058c32f053e 0x64400382e7053e) (w 0xbc414d82ee8167 0x4dc003836e816f 0x4e40c840bb8322 0x644003840a817f)) (q (w 0x1c05b40bb8176 0x6841c740b78322 0x9f41b340c38322 0x44413e80e48193) (w 0x24c05840cd876e 0x3ec09a809b0242 0xedc0c880cd071e 0xe5402440b18166)))) (q (q (q (w 0x2c406681910186 0xe74213830c8163 0x2dc024807f0192 0x106c09d8403077e) (w 0x44405d83b70322 0x109c0e5407f8332 0xe940648069061a 0x64400380b70206)) (q (w 0xb92034c0bb076e 0x1c03481b10192 0x64408880b1076e 0x64409d807f0196) (w 0xd0c14d834080d3 0x4841b382e880ff 0x644003827d0362 0x2c40348111076e))) (q (q (w 0xc1a034c0bf012a 0x13417240c38242 0x20c0c880070186 0x1a404d82850502) (w 0xa6c1a44083876e 0x24c03f40c38696 0x24e109830c80ff 0x2dc1db809b00fd)) (q (w 0xee203fc08300d2 0xedc04d82850502 0x64403480b5018e 0x3740a340b58106) (w 0x79c05a80ad02ae 0x26c04180c300fe 0xc02034c0b100d2 0x5fc034407f8746))))) (q (q (q (q (w 0xd9a034c06901be 0xaa418240838222 0x1a40c740ad8616 0xdc40cd830c8163) (w 0x1c13e80af05ca 0x1a405d83b70322 0x5dc0b240698162 0x8ec02140b18606)) (q (w 0xa1413f801c8087 0xc1c05e804d0162 0x1bc21c81ed061a 0xb9403480810782) (w 0xf0a00ec191000e 0x7416540b1847a 0xa8c0d4830a803b 0x2d60dc830f012a))) (q (q (w 0x1a200ec069003a 0x5c0014069816a 0x100c03281930032 0x74034810102f6) (w 0xa7c18840038322 0x6440a88017860a 0x46400180ad0006 0x5fc08c40038006)) (q (w 0x640a880ac8033 0x25400cc17f0322 0x6b4021825e803b 0x64409b80d1003a) (w 0x19605580ae8087 0x640c8800305ae 0x25600c80ae80d3 0x6840da841d00b1)))) (q (q (q (w 0x644003813b0272 0x2540f58069003a 0xc3202cc00305ae 0x10c03a406987ca) (w 0x1dc045813b014e 0x1640c8800305ae 0x6440318019014a 0x122021c059003a)) (q (w 0x64411c81ad005e 0xc32017c01d0086 0x44403b802f0192 0x64059805900d6) (w 0xbe00e804301da 0x116410082550531 0xbc1c5808d01f6 0x64402180ab03d6))) (q (q (w 0x16400e800305ae 0x1e4221838a805f 0xc16b819100ee 0xbe0178059003a) (w 0x82400c81b1002d 0x1dc0454017803a 0x64400b80bf0276 0x6ca00bc0590032)) (q (w 0x28c024813d07ca 0xc16b80ab014e 0x642021c01d0322 0x10c00b40638276) (w 0x2cc0418134802f 0x7ac01780ed01fe 0x64400182d704fa 0x164035801d0032))))))))) (q (q (q (q (q (q (q (w 0x2fa00bc017061a 0x5c031808b00ee 0xb5c03280590032 0xe00c81910006) (w 0xc101401780c2 0x7600181c68033 0xc32017c2450619 0xc13840438432)) (q (w 0x186120830c80b3 0x35a031c3870619 0xc0b440658006 0x1de10480e080eb) (w 0xc3203cc00302e9 0x8841864083818a 0x23620f830c8117 0xc8a04ac0030139))) (q (q (w 0x824112409d8412 0x29600181228147 0xc32012c0030049 0x83418640a78766) (w 0x2b6001812e8157 0x622057c209036d 0xc0e240b38006 0x2d611680168007)) (q (w 0xb9200bc0f3002d 0x70402c40b7805a 0x10e02180aa80b3 0x2ae17980350595) (w 0x11401a803705f1 0xcbc01e82fa806b 0x2ee04f82f2806f 0x5aa05fc1d100c9)))) (q (q (q (w 0x8ac10340c38756 0x31604083590256 0x192001c0810005 0x78403240c7823e) (w 0x32e1b280648193 0x21a00bc011002d 0x4400f40878022 0x2ce00880b2803f)) (q (w 0xa05ac0110169 0x1c1e040038022 0x7e11b801e8023 0x2b2066c1d90169) (w 0x1c17940d18462 0x3660e9819c81af 0x19206ec1db00c9 0x46c03240df802a))) (q (q (w 0xc040ea830a81c3 0x3b6030808c81d7 0x2bc05e806b021d 0x3b606982e501da) (w 0x115c03981ed00dd 0xc2a076c0ed05ca 0x3be0e881db00fe 0x73c0768075060d)) (q (w 0x2e4089810881eb 0x23406b82970126 0x1ac0f883d901ea 0x9402f40d7852e) (w 0xbcc1ed8311014e 0x23404980070172 0x35c039837f00ea 0xc1c0358297039e))))) (q (q (q (q (w 0x1bc039405f81da 0x13c032406f80be 0x1be160806e80e7 0xc0c03ac0b1061d) (w 0x2361838233044e 0x53c181816f02cd 0xc3c13b830b0106 0xf6400a81bb06e6)) (q (w 0x20e0c08065015e 0xc4401d811701c9 0xc12035c06b02fe 0x17c111806b0106) (w 0x3b4183806f03be 0x12e025808680bf 0x8c406a802907d5 0xff4183804d017a))) (q (q (w 0x16c13580d10612 0xa6165800705ca 0xae2026c06700c9 0x3402e40338066) (w 0x17c003820b0152 0xa416b82cb0066 0x3401180c2801b 0xb0c1f7810a8053)) (q (w 0xb5c003818d060e 0xdd40098375000a 0xa4006800705ca 0xe0c07e80488067) (w 0xce00680f90066 0xff404d82c3060d 0x2b408883090272 0x23c118826b0216)))) (q (q (q (w 0xcc0ae82d70182 0x8c00382e501f2 0x360068375000a 0x3401483690621) (w 0x192006c00705ca 0x26416b402380e2 0xb940ca805a8053 0x36006802d05e6)) (q (w 0xaca019c05f037d 0x33a000c1970002 0x12610b811500b2 0xb5a02cc1f505ad) (w 0x334174405b80d2 0x5e038801680bb 0x101a034c37d05ad 0x52a035c0690102))) (q (q (w 0x1be0f7814302be 0x24a00cc0af0031 0x1bc0758019008e 0x2fa008c05f0022) (w 0xc241ec830b00ce 0x18402a40118022 0x1b4044830701a2 0xb5c002806b0612)) (q (w 0xdf4028809103d2 0x11e008805f000e 0x17c028c1e5037d 0xc241ec80dc80ab) (w 0x44023830100a2 0x732008c05f00ce 0x11e02f81bd051e 0xb5a011c1e10045)))))) (q (q (q (q (q (w 0x204009406183e2 0x1b604083588027 0x1da037c08105bd 0x2040c640778102) (w 0x20e16082d68103 0xc0a043c15d05ad 0x1840194089801a 0x1e60ee807880c3)) (q (w 0x46003801105c9 0x144023408f82fe 0x132023c05f011e 0xc22023c04707b2) (w 0x11c0e780ef0066 0x1e00382e50022 0x1ac07980710039 0x76079801c8023))) (q (q (w 0xda008c3fb0021 0x554074800700fa 0x1c179403782de 0xc2c0988060808f) (w 0x362028c04701d2 0x1c17d82fd020a 0x1440068089006e 0x60a006c06b00c2)) (q (w 0xcbc199831506b6 0x1ac0288089001a 0x41c062400d80c2 0xd3404f834101a6) (w 0x67a01bc00705fe 0x2c004801f0002 0x53c01b80890282 0xc741a6834103f2)))) (q (q (q (w 0x1ac030800d066e 0x15400881b901a6 0x5a004c4450003 0x2600080090076) (w 0xb1c0ad800f0291 0x1a409680e9012a 0x11c00481e50002 0x2403880e08013)) (q (w 0xec023812d0002 0xf402340018002 0x5fc18783050002 0x2603880a48003) (w 0xec183802300c1 0xc03040018002 0x60388001002a 0x2005c0c905f5))) (q (q (w 0x7b4019400180aa 0x8c406540018002 0xa2006c00104d6 0x2f41d48031059a) (w 0x8c402c8019012e 0x192006c00d0002 0x9ac006800f80de 0x22006c2310002)) (q (w 0x16a004c00107b2 0x19c000800f001a 0x41ec40098012 0x20a004c009001b) (w 0x400c830903b6 0x16c03480c6801f 0x41ec800f00a6 0x3402640098012))))) (q (q (q (q (w 0x600480010142 0x5405a400985ca 0x92c0138076801b 0x8ac2168206801f) (w 0x1a403680070002 0x434001401180d6 0x1a4027806b015a 0x2dc1b140038022)) (q (w 0x1a2001c0010006 0x13c00380e70016 0x1cc004400b8012 0x7a405180628023) (w 0x5fc0248342802f 0x15c197815700c6 0x5c00881e10682 0x13c00181e900d2))) (q (q (w 0x492005c00b0012 0x1fc1824011807a 0xc09f80070022 0xe000800b05ca) (w 0xbaa005c0b300d1 0x1a4000806b00f2 0x441e380028023 0xc0c01680808023)) (q (w 0x4400180690452 0x441e382ee8023 0xf2a001c0030002 0x4601c80350042) (w 0x2e00180150015 0xbaa00bc23f0085 0xc00a800100ba 0xcf406683448033)))) (q (q (q (w 0xc03580150016 0x2c007809c8017 0x2e035801900d2 0xbb416e80a705e1) (w 0x1a4000800705c6 0xa007c00b0006 0x1c03d4017802e 0x2c007801700d2)) (q (w 0x8fc1f88009078e 0xaa005c0030012 0xb2c22a817b01ee 0x11c0a282b9007e) (w 0x41728011047e 0xe0058003000e 0xc02005c021010d 0xc1418581850006))) (q (q (w 0x28c001801c801f 0xc079800c8023 0xb404e400d8022 0x400682e901be) (w 0x36008800301e6 0x24017817f0115 0x37a004c00f001a 0x3cc0078009011a)) (q (w 0x8a40bc40098006 0xd7c0f680db07b2 0xc2c00382f3061e 0x4172824902c2) (w 0x454188400d8012 0x5e411780f1014e 0x93400a80750606 0xbcc1858161001a))))))) (q (q (q (w 0x1c007800905ca 0x21418440098002 0x105c05d81ed000a 0x940228161067e) (w 0xc2c17983050082 0x5fc01d8064801b 0xc3c11480eb001f 0xc180800d0112)) (q (w 0x1c004800105ca 0x54c0b08306801b 0xb2c20b80050026 0xc0404482b9007e) (w 0x38c002804a8023 0x8400584170176 0x34055823f01ee 0xbcc18580eb0022))) (q (q (w 0x4003800905ca 0x5c409940058006 0x1e18082cb060e 0x88c0ef80df061d) (w 0x111c0b0830700ae 0xc0400082e5000a 0x1a004c3050006 0xc0c001801b0042)) (q (w 0x1e00082e5005a 0x1c03b80a70301 0xc1402b830f047e 0xfcc00082e50012) (w 0x1e00082e5000a 0x77c003808d001d 0xfcc0018301060e 0x800505ca))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2400952 : (runProg 5 (evenMask 217) (s2400952,get4 s2400952 0) p2400952).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h79 h80 h95 h97 h109 h111 h125 h128 h184
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := posOk (f:=f) (i:=97) ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mpr h97)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u97 (R u65 Z27 65) 97)
  have u69 := (R u97 (R u65 Z30 65) 97)
  have u73 := (R u97 (R u65 Z32 65) 97)
  have u82 := Z884
  have u33 := (R u97 Z1659 97)
  have u98 := Z1713
  have u100 := (R u98 (R u97 Z1730 97) 98)
  have u102 := (R u98 (R u97 Z1731 97) 98)
  have u106 := (R u98 (R u97 Z1732 97) 98)
  have u63 := Z3230
  have u127 := Z3231
  have u206 := (R u184 Z3826 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R u97 Z3990 97)
  have u81 := (R u97 Z3992 97)
  have u50 := (R u97 Z4089 97)
  have u114 := (R u97 Z4090 97)
  have u99 := (R u98 (R u97 (R u65 Z1689 65) 97) 98)
  have u101 := (R u98 (R u97 (R u65 Z1692 65) 97) 98)
  have u105 := (R u98 (R u97 (R u65 Z1694 65) 97) 98)
  have u113 := (R u98 (R u97 (R u65 Z1695 65) 97) 98)
  have u110 := (R (R (R u109 (R (R Z2323 u101 101) u105 105) 109) u111 111) u125 125)
  have u77 := (R (R (R u109 (R (R Z2328 u101 101) u105 105) 109) u111 111) u125 125)
  have u46 := (R u110 Z2329 110)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have u13 := (R u77 Z618 77)
  have u78 := (R u109 (R u79 (R u77 Z648 77) 79) 109)
  have u93 := (R u109 (R u79 (R u77 Z660 77) 79) 109)
  have u14 := (R u97 (R Z3948 u78 78) 97)
  have u29 := (R u97 (R Z4052 u93 93) 97)
  have good : Claims4 f s2400952 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R Z2907 u128 128),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z1129,(R u63 Z3234 63),Z1129,Z1129⟩,⟨Z1439,(R u97 Z4080 97),Z1439,Z1439⟩,(R u110 (R (R (R Z2381 u78 78) u102 102) u106 106) 110)⟩,⟨⟨(R u79 Z544 79),(R (R Z3017 u106 106) u114 114),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1192,(R u63 Z3268 63),Z1192,Z1192⟩,⟨(R u63 (R u29 Z1557 29) 63),Z4115,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,(R (R Z2641 u99 99) u113 113)⟩,⟨⟨Z796,(R u127 Z3055 127),Z796,Z796⟩,⟨(R (R (R Z1282 u73 73) u81 81) u93 93),Z3913,(R (R (R Z1282 u73 73) u81 81) u93 93),(R (R (R Z1282 u73 73) u81 81) u93 93)⟩,⟨(R Z1983 u167 167),Z4156,(R Z1983 u167 167),(R Z1983 u167 167)⟩,Z2753⟩,⟨⟨(R u82 Z1000 82),(R Z3122 u128 128),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R Z1390 u95 95),Z4030,(R Z1390 u95 95),(R Z1390 u95 95)⟩,(R Z2195 u171 171),(R u63 Z2824 63)⟩⟩,⟨⟨⟨Z316,Z2912,Z316,Z316⟩,⟨(R Z1155 u151 151),(R u63 Z3239 63),(R Z1155 u151 151),(R Z1155 u151 151)⟩,⟨(R (R u29 Z1469 29) u157 157),(R u97 Z4094 97),(R (R u29 Z1469 29) u157 157),(R (R u29 Z1469 29) u157 157)⟩,Z2435⟩,⟨⟨Z571,(R u63 Z3024 63),Z571,Z571⟩,⟨Z1216,(R u63 Z3272 63),Z1216,Z1216⟩,⟨(R u63 Z1571 63),Z4121,(R u63 Z1571 63),(R u63 Z1571 63)⟩,Z2647⟩,⟨⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u127 Z3062 127),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u82 Z1323 82),Z3925,(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨(R (R Z2009 u99 99) u111 111),Z4160,(R (R Z2009 u99 99) u111 111),(R (R Z2009 u99 99) u111 111)⟩,Z2794⟩,⟨⟨(R u82 Z1011 82),(R u63 (R u29 Z3128 29) 63),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨Z1401,Z4044,Z1401,Z1401⟩,(R (R Z2219 u105 105) u111 111),(R u127 Z2840 127)⟩⟩,⟨⟨⟨(R u79 Z346 79),(R (R Z2961 u105 105) u125 125),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1176 u95 95),(R u63 Z3245 63),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨Z1500,(R u97 Z4102 97),Z1500,Z1500⟩,(R u110 Z2472 110)⟩,⟨⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),(R u63 Z3031 63),(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111)⟩,⟨Z1225,Z3613,Z1225,Z1225⟩,⟨(R Z1631 u160 160),Z4136,(R Z1631 u160 160),(R Z1631 u160 160)⟩,Z2691⟩,⟨⟨Z952,(R Z3096 u188 188),Z952,Z952⟩,⟨(R u82 Z1332 82),Z3938,(R u82 Z1332 82),(R u82 Z1332 82)⟩,⟨Z2020,Z4165,Z2020,Z2020⟩,(R u63 Z2808 63)⟩,⟨⟨(R (R (R Z1074 u69 69) u81 81) u93 93),(R Z3199 u190 190),(R (R (R Z1074 u69 69) u81 81) u93 93),(R (R (R Z1074 u69 69) u81 81) u93 93)⟩,⟨Z1425,Z4049,Z1425,Z1425⟩,Z2230,(R u127 Z2847 127)⟩⟩,⟨⟨⟨(R (R (R (R Z510 u66 66) u73 73) u78 78) u106 106),Z2992,(R (R (R (R Z510 u66 66) u73 73) u78 78) u106 106),(R (R (R (R Z510 u66 66) u73 73) u78 78) u106 106)⟩,⟨(R Z1181 u95 95),(R (R u127 (R (R (R Z3263 u95 95) u111 111) u125 125) 127) u128 128),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R u14 Z1516 14),Z4109,(R u14 Z1516 14),(R u14 Z1516 14)⟩,Z2594⟩,⟨⟨(R u14 Z791 14),(R u127 Z3045 127),(R u14 Z791 14),(R u14 Z791 14)⟩,⟨Z1235,(R u97 Z3905 97),Z1235,Z1235⟩,⟨(R (R (R Z1656 u80 80) u95 95) u128 128),Z4140,(R (R (R Z1656 u80 80) u95 95) u128 128),(R (R (R Z1656 u80 80) u95 95) u128 128)⟩,Z2700⟩,⟨⟨(R (R Z967 u67 67) u81 81),Z3117,(R (R Z967 u67 67) u81 81),(R (R Z967 u67 67) u81 81)⟩,⟨Z1375,Z4022,Z1375,Z1375⟩,Z2046,(R u63 Z2817 63)⟩,⟨⟨(R u82 Z1109 82),(R u110 Z3222 110),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z1432,Z4070,Z1432,Z1432⟩,Z2256,Z2859⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u100 100),(R Z2909 u128 128),(R (R (R Z190 u66 66) u67 67) u100 100),(R (R (R Z190 u66 66) u67 67) u100 100)⟩,⟨(R Z1151 u151 151),(R u63 Z3235 63),(R Z1151 u151 151),(R Z1151 u151 151)⟩,⟨Z1444,(R u97 Z4082 97),Z1444,Z1444⟩,(R u63 Z2388 63)⟩,⟨⟨(R u79 Z545 79),Z3018,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1210,(R u63 Z3269 63),Z1210,Z1210⟩,⟨(R u63 Z1562 63),Z4118,(R u63 Z1562 63),(R u63 Z1562 63)⟩,(R Z2642 u113 113)⟩,⟨⟨(R u82 Z906 82),(R u127 Z3056 127),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨(R (R (R Z1286 u73 73) u81 81) u93 93),Z3914,(R (R (R Z1286 u73 73) u81 81) u93 93),(R (R (R Z1286 u73 73) u81 81) u93 93)⟩,⟨(R (R (R Z2005 u99 99) u101 101) u111 111),Z4157,(R (R (R Z2005 u99 99) u101 101) u111 111),(R (R (R Z2005 u99 99) u101 101) u111 111)⟩,Z2755⟩,⟨⟨(R u82 Z1007 82),(R Z3123 u128 128),(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨(R Z1392 u95 95),Z4035,(R Z1392 u95 95),(R Z1392 u95 95)⟩,Z2206,(R u63 Z2826 63)⟩⟩,⟨⟨⟨Z319,(R Z2934 u185 185),Z319,Z319⟩,⟨Z1158,(R u63 Z3242 63),Z1158,Z1158⟩,⟨(R (R u29 (R Z1470 u13 13) 29) u157 157),(R u97 Z4096 97),(R (R u29 (R Z1470 u13 13) 29) u157 157),(R (R u29 (R Z1470 u13 13) 29) u157 157)⟩,(R (R Z2456 u46 46) u176 176)⟩,⟨⟨(R Z616 u80 80),(R u63 Z3025 63),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1217,(R u63 Z3273 63),Z1217,Z1217⟩,⟨Z1606,Z4122,Z1606,Z1606⟩,Z2652⟩,⟨⟨Z917,(R u127 Z3063 127),Z917,Z917⟩,⟨(R u82 Z1325 82),(R u97 Z3927 97),(R u82 Z1325 82),(R u82 Z1325 82)⟩,⟨(R (R (R Z2010 u99 99) u101 101) u111 111),Z4161,(R (R (R Z2010 u99 99) u101 101) u111 111),(R (R (R Z2010 u99 99) u101 101) u111 111)⟩,(R (R Z2804 u102 102) u114 114)⟩,⟨⟨Z1023,(R u63 (R u29 Z3137 29) 63),Z1023,Z1023⟩,⟨Z1404,Z4045,Z1404,Z1404⟩,(R (R (R Z2222 u99 99) u105 105) u111 111),(R u127 Z2841 127)⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),(R (R (R Z2964 u105 105) u113 113) u125 125),(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R Z1177 u95 95),(R u63 Z3246 63),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z4103,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,(R (R (R Z2486 u80 80) u111 111) u128 128)⟩,⟨⟨(R u14 Z788 14),(R u63 Z3035 63),(R u14 Z788 14),(R u14 Z788 14)⟩,⟨Z1226,Z3774,Z1226,Z1226⟩,⟨Z1643,Z4137,Z1643,Z1643⟩,(R (R Z2696 u100 100) u114 114)⟩,⟨⟨Z961,Z3105,Z961,Z961⟩,⟨Z1341,Z3939,Z1341,Z1341⟩,⟨Z2021,Z4166,Z2021,Z2021⟩,(R u63 Z2811 63)⟩,⟨⟨(R (R (R Z1075 u69 69) u81 81) u93 93),(R (R Z3200 u46 46) u190 190),(R (R (R Z1075 u69 69) u81 81) u93 93),(R (R (R Z1075 u69 69) u81 81) u93 93)⟩,⟨Z1426,(R u97 Z4066 97),Z1426,Z1426⟩,Z2233,(R u127 Z2849 127)⟩⟩,⟨⟨⟨Z512,Z2995,Z512,Z512⟩,⟨Z1182,(R u63 Z3265 63),Z1182,Z1182⟩,⟨Z1539,Z4110,Z1539,Z1539⟩,(R Z2615 u179 179)⟩,⟨⟨(R u14 Z792 14),(R u127 Z3049 127),(R u14 Z792 14),(R u14 Z792 14)⟩,⟨(R u29 Z1247 29),Z3906,(R u29 Z1247 29),(R u29 Z1247 29)⟩,⟨(R (R (R Z1657 u80 80) u95 95) u128 128),Z4153,(R (R (R Z1657 u80 80) u95 95) u128 128),(R (R (R Z1657 u80 80) u95 95) u128 128)⟩,(R (R (R Z2747 u101 101) u113 113) u125 125)⟩,⟨⟨(R u82 Z997 82),(R Z3118 u128 128),(R u82 Z997 82),(R u82 Z997 82)⟩,⟨Z1387,Z4023,Z1387,Z1387⟩,Z2047,(R u63 Z2820 63)⟩,⟨⟨(R u82 Z1113 82),(R (R Z3225 u125 125) u128 128),(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨Z1433,Z4073,Z1433,Z1433⟩,Z2268,Z2892⟩⟩⟩,⟨⟨⟨⟨Z300,(R Z2910 u128 128),Z300,Z300⟩,⟨(R Z1153 u151 151),(R u63 Z3236 63),(R Z1153 u151 151),(R Z1153 u151 151)⟩,⟨Z1446,(R u97 Z4086 97),Z1446,Z1446⟩,(R u63 Z2390 63)⟩,⟨⟨Z548,(R u63 Z3019 63),Z548,Z548⟩,⟨Z1212,(R u63 Z3270 63),Z1212,Z1212⟩,⟨(R u63 (R u29 Z1566 29) 63),Z4119,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,(R (R Z2644 u99 99) u113 113)⟩,⟨⟨(R u82 Z907 82),(R u127 Z3057 127),(R u82 Z907 82),(R u82 Z907 82)⟩,⟨(R u82 Z1316 82),Z3916,(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨(R (R (R Z2006 u99 99) u101 101) u111 111),Z4158,(R (R (R Z2006 u99 99) u101 101) u111 111),(R (R (R Z2006 u99 99) u101 101) u111 111)⟩,Z2781⟩,⟨⟨(R u82 Z1008 82),(R u63 Z3125 63),(R u82 Z1008 82),(R u82 Z1008 82)⟩,⟨(R Z1393 u95 95),(R u97 Z4037 97),(R Z1393 u95 95),(R Z1393 u95 95)⟩,(R (R (R Z2217 u99 99) u105 105) u111 111),(R u127 Z2834 127)⟩⟩,⟨⟨⟨(R u79 Z334 79),(R (R (R Z2959 u105 105) u113 113) u125 125),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1161,(R u63 Z3243 63),Z1161,Z1161⟩,⟨(R (R u29 (R Z1471 u13 13) 29) u157 157),(R u97 Z4098 97),(R (R u29 (R Z1471 u13 13) 29) u157 157),(R (R u29 (R Z1471 u13 13) 29) u157 157)⟩,(R (R Z2459 u46 46) u176 176)⟩,⟨⟨(R Z617 u80 80),(R u63 Z3029 63),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1222,(R u63 Z3274 63),Z1222,Z1222⟩,⟨(R Z1629 u160 160),Z4123,(R Z1629 u160 160),(R Z1629 u160 160)⟩,Z2678⟩,⟨⟨Z935,Z3071,Z935,Z935⟩,⟨(R u82 Z1329 82),Z3929,(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨Z2011,Z4163,Z2011,Z2011⟩,(R (R Z2805 u102 102) u114 114)⟩,⟨⟨(R u29 Z1038 29),(R u63 (R u29 Z3139 29) 63),(R u29 Z1038 29),(R u29 Z1038 29)⟩,⟨Z1421,Z4046,Z1421,Z1421⟩,Z2223,(R u127 Z2843 127)⟩⟩,⟨⟨⟨Z385,Z2965,Z385,Z385⟩,⟨(R Z1179 u95 95),(R (R u63 Z3247 63) u191 191),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨(R u29 Z1504 29),Z4105,(R u29 Z1504 29),(R u29 Z1504 29)⟩,Z2499⟩,⟨⟨(R u14 Z789 14),(R u63 Z3036 63),(R u14 Z789 14),(R u14 Z789 14)⟩,⟨Z1228,Z3895,Z1228,Z1228⟩,⟨(R (R Z1654 u95 95) u128 128),Z4138,(R (R Z1654 u95 95) u128 128),(R (R Z1654 u95 95) u128 128)⟩,(R (R Z2697 u100 100) u114 114)⟩,⟨⟨(R (R Z964 u67 67) u81 81),Z3106,(R (R Z964 u67 67) u81 81),(R (R Z964 u67 67) u81 81)⟩,⟨(R Z1363 u155 155),Z4019,(R Z1363 u155 155),(R Z1363 u155 155)⟩,⟨Z2031,Z4167,Z2031,Z2031⟩,(R u63 Z2814 63)⟩,⟨⟨(R u82 Z1103 82),(R (R Z3201 u46 46) u190 190),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z1427,Z4067,Z1427,Z1427⟩,Z2242,(R u127 Z2850 127)⟩⟩,⟨⟨⟨Z522,Z3004,Z522,Z522⟩,⟨Z1190,(R u63 Z3266 63),Z1190,Z1190⟩,⟨Z1541,Z4112,Z1541,Z1541⟩,(R Z2619 u179 179)⟩,⟨⟨(R u14 Z793 14),(R u127 Z3050 127),(R u14 Z793 14),(R u14 Z793 14)⟩,⟨(R u29 Z1248 29),Z3907,(R u29 Z1248 29),(R u29 Z1248 29)⟩,⟨Z1763,Z4154,Z1763,Z1763⟩,(R (R (R Z2751 u101 101) u113 113) u125 125)⟩,⟨⟨(R u82 Z998 82),(R Z3119 u128 128),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R Z1388 u95 95),Z4028,(R Z1388 u95 95),(R Z1388 u95 95)⟩,(R (R Z2060 u100 100) u102 102),(R u63 Z2821 63)⟩,⟨⟨(R u82 Z1115 82),(R u63 Z3232 63),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨Z1437,Z4075,Z1437,Z1437⟩,(R (R Z2273 u100 100) u106 106),Z2904⟩⟩⟩,⟨⟨⟨⟨Z310,(R Z2911 u128 128),Z310,Z310⟩,⟨(R Z1154 u151 151),(R u63 Z3237 63),(R Z1154 u151 151),(R Z1154 u151 151)⟩,⟨(R u29 Z1456 29),(R u97 Z4092 97),(R u29 Z1456 29),(R u29 Z1456 29)⟩,(R u63 Z2399 63)⟩,⟨⟨(R u79 Z557 79),(R u63 Z3023 63),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1213,(R u63 Z3271 63),Z1213,Z1213⟩,⟨(R u63 (R u29 Z1568 29) 63),Z4120,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,(R (R Z2646 u99 99) u113 113)⟩,⟨⟨(R u82 Z910 82),(R u127 Z3061 127),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R u82 Z1319 82),Z3917,(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨(R (R Z2008 u101 101) u111 111),Z4159,(R (R Z2008 u101 101) u111 111),(R (R Z2008 u101 101) u111 111)⟩,Z2788⟩,⟨⟨(R u82 Z1009 82),(R u63 Z3126 63),(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨Z1394,Z4041,Z1394,Z1394⟩,(R (R (R Z2218 u99 99) u105 105) u111 111),(R u127 Z2837 127)⟩⟩,⟨⟨⟨(R u79 Z335 79),(R (R Z2960 u113 113) u125 125),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1162,(R u63 Z3244 63),Z1162,Z1162⟩,⟨(R (R u29 (R Z1473 u13 13) 29) u157 157),(R u97 Z4100 97),(R (R u29 (R Z1473 u13 13) 29) u157 157),(R (R u29 (R Z1473 u13 13) 29) u157 157)⟩,(R Z2460 u176 176)⟩,⟨⟨(R u79 (R u77 Z761 77) 79),(R u63 Z3030 63),(R u79 (R u77 Z761 77) 79),(R u79 (R u77 Z761 77) 79)⟩,⟨Z1223,Z3327,Z1223,Z1223⟩,⟨(R Z1630 u160 160),Z4135,(R Z1630 u160 160),(R Z1630 u160 160)⟩,Z2682⟩,⟨⟨Z948,(R Z3094 u188 188),Z948,Z948⟩,⟨(R u82 Z1331 82),Z3931,(R u82 Z1331 82),(R u82 Z1331 82)⟩,⟨Z2019,Z4164,Z2019,Z2019⟩,Z2806⟩,⟨⟨(R (R (R Z1070 u69 69) u81 81) u93 93),(R (R Z3198 u46 46) u190 190),(R (R (R Z1070 u69 69) u81 81) u93 93),(R (R (R Z1070 u69 69) u81 81) u93 93)⟩,⟨Z1424,Z4048,Z1424,Z1424⟩,Z2229,(R u127 Z2846 127)⟩⟩,⟨⟨⟨Z398,Z2966,Z398,Z398⟩,⟨(R Z1180 u95 95),(R u127 Z3257 127),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z4108,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,(R (R (R Z2513 u17 17) u33 33) u50 50)⟩,⟨⟨(R u14 Z790 14),(R u63 Z3037 63),(R u14 Z790 14),(R u14 Z790 14)⟩,⟨Z1231,Z3903,Z1231,Z1231⟩,⟨(R (R (R Z1655 u80 80) u95 95) u128 128),Z4139,(R (R (R Z1655 u80 80) u95 95) u128 128),(R (R (R Z1655 u80 80) u95 95) u128 128)⟩,(R (R Z2699 u100 100) u114 114)⟩,⟨⟨(R (R Z966 u67 67) u81 81),Z3113,(R (R Z966 u67 67) u81 81),(R (R Z966 u67 67) u81 81)⟩,⟨(R Z1367 u155 155),(R u97 Z4021 97),(R Z1367 u155 155),(R Z1367 u155 155)⟩,Z2045,(R u63 Z2815 63)⟩,⟨⟨(R u82 Z1107 82),(R u110 Z3220 110),(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨Z1430,Z4068,Z1430,Z1430⟩,Z2255,(R u127 Z2852 127)⟩⟩,⟨⟨⟨Z528,(R (R Z3016 u106 106) u114 114),Z528,Z528⟩,⟨Z1191,(R u63 Z3267 63),Z1191,Z1191⟩,⟨(R (R Z1551 u78 78) u93 93),Z4113,(R (R Z1551 u78 78) u93 93),(R (R Z1551 u78 78) u93 93)⟩,(R Z2620 u179 179)⟩,⟨⟨Z794,(R u127 Z3051 127),Z794,Z794⟩,⟨Z1265,Z3909,Z1265,Z1265⟩,⟨Z1958,Z4155,Z1958,Z1958⟩,(R (R (R Z2752 u101 101) u113 113) u125 125)⟩,⟨⟨(R u82 Z999 82),(R Z3120 u128 128),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨(R Z1389 u95 95),Z4029,(R Z1389 u95 95),(R Z1389 u95 95)⟩,(R (R Z2063 u100 100) u102 102),(R u63 Z2823 63)⟩,⟨⟨(R u82 Z1120 82),(R u63 Z3233 63),(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨Z1438,Z4077,Z1438,Z1438⟩,(R u110 (R u109 Z2358 109) 110),(R Z2906 u128 128)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2400952 ok2400952)
