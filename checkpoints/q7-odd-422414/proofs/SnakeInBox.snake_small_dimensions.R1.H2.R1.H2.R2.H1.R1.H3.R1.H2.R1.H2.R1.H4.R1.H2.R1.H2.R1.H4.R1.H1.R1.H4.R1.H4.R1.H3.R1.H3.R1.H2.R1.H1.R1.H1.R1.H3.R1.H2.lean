import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s2574519 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 15704342629) (lf 548875) (lf 548875)) (lf 1417379) (lf 58829979639883) (lf 4722911483302723125304)) (node (lf 43432789811215) (lf 61026049810471) (lf 1080978823225868432) (lf 3195205)) (node (lf 954862087250813074) (lf 12416622771) (lf 14832738461) (lf 10469720092)) (node (lf 1286173) (lf 12953559213) (lf 132507057873069) (lf 14362001462))) (node (node (lf 11208302727) (lf 3825541159) (lf 15906480331) (lf 16443482301)) (node (lf 113811198697611) (lf 62125695688721) (lf 133055269986450) (lf 3342709)) (node (lf 87421443301523) (lf 531455546046595094) (lf 4722803383716721393696) (lf 10603986974)) (node (lf 423355959239458838) (lf 576496490458316832) (lf 132507057856721) (lf 131953878499386))) (node (node (lf 900812294652502150) (lf 90068884532266470469812234) (lf 4058707078566841499662) (lf 576527830432464990)) (node (lf 97317584773263) (lf 132504104607917) (lf 4353854987594686316566) (lf 9664462864)) (node (lf 101715094462613) (lf 106115288604825) (lf 127558517047462) (lf 13825761358)) (node (lf 53328528793625) (lf 1745097) (lf 134706483716275) (lf 786499))) (node (node (lf 13624500363) (lf 4094009387) (lf 53331750412305) (lf 3293463)) (node (lf 10134659219) (lf 92487031319405306755432466) (lf 53332287234073) (lf 10201284632)) (node (lf 50029859659787) (lf 846779546229620890) (lf 4501501009324950700106) (lf 102266258800686)) (node (lf 88521223381137) (lf 13893165191) (lf 16712114389) (lf 14362124374)))) (node (node (node (node (lf 1335431) (lf 133056611369066) (lf 1335431) (lf 1335431)) (lf 1482925) (lf 113813212455051) (lf 16712106168)) (node (lf 25840603750407) (lf 495422350444249102) (lf 63228026216531) (lf 3162439)) (node (lf 17044108140551) (lf 12685090997) (lf 6510338127) (lf 131951865233436)) (node (lf 103914386186381) (lf 7084401006900703232156) (lf 16175177901) (lf 15704342582))) (node (node (lf 13355835527) (lf 15637749927) (lf 14027432077) (lf 16376365244)) (node (lf 6420178585566483398790) (lf 62126769446929) (lf 14832804051) (lf 83572547584016)) (node (lf 118207768879239) (lf 66524279136309) (lf 13060772240729089523746) (lf 133051511095326)) (node (lf 10805829783) (lf 12953559217) (lf 132506990739664) (lf 113262583201856))) (node (node (lf 5033287691) (lf 129205167038635) (lf 114912858300559) (lf 8657969249)) (node (lf 114910844559497) (lf 132503030800529) (lf 14430126230) (lf 136349106503696)) (node (lf 720660063086346376) (lf 864792845361676440) (lf 16712081641) (lf 1335386)) (node (lf 35736342732825) (lf 47834058006599) (lf 134156727894194) (lf 16241279043))) (node (node (lf 95117487743115) (lf 15906218155) (lf 62128917192721) (lf 3227941)) (node (lf 10403111059) (lf 133603213598867) (lf 51133398212635) (lf 131951596797976)) (node (lf 85232590831888008332066826) (lf 35738222026781) (lf 130307900334283) (lf 117659421818926)) (node (lf 864779649745649816) (lf 5436416071) (lf 1117027414004367540) (lf 136353804124246)))) (node (node (node (node (lf 89070240874630) (lf 136355683172466) (lf 89070240874630) (lf 89070240874630)) (lf 30239724199943) (lf 113263389532298) (lf 8255332459)) (node (lf 96216999387275) (lf 97318524477583) (lf 102158438002440724053245970) (lf 3162451)) (node (lf 30238650327059) (lf 16443220149) (lf 6376087583) (lf 95668115193886)) (node (lf 6936696433977169445004) (lf 1532079) (lf 7584211051) (lf 105565599039546))) (node (node (lf 7305658333200028598407) (lf 12416524425) (lf 8707854109071898132620) (lf 1056887)) (node (lf 7600842271574514024582) (lf 132503030849709) (lf 14832803989) (lf 95667175669776)) (node (lf 963853893275631750) (lf 66524279136297) (lf 827491) (lf 442403)) (node (lf 720663361889681550) (lf 869298094524989600) (lf 1085497268139327664) (lf 12885729344))) (node (node (lf 10403029131) (lf 129205167022219) (lf 936862535504150670) (lf 3187075)) (node (lf 7674638247921714299016) (lf 8855234388183685070992) (lf 66526426882133) (lf 10939990040)) (node (lf 828750302635262088) (lf 32439015923739) (lf 16712016041) (lf 15704809578)) (node (lf 53330676293661) (lf 118211393167559) (lf 66528306159669) (lf 13825212494))) (node (node (lf 95118293082253) (lf 12684992653) (lf 114912858284177) (lf 3162411)) (node (lf 14161240211) (lf 8929061900174174208146) (lf 4501428942933745877018) (lf 10469269532)) (node (lf 102814874558603) (lf 103916399665309) (lf 129758144512202) (lf 128654538260526)) (node (lf 417827) (lf 15638012103) (lf 7986896983) (lf 16107044954)))) (node (node (node (lf 2617434119) (lf 11745419399) (lf 6241755211) (lf 8255266875)) (node (lf 113809185431687) (lf 35737416622125) (lf 133605092909203) (lf 3162467)) (node (lf 47832447049751) (lf 65424767508503) (lf 53332555800657) (lf 10603749406)) (node (lf 8117414155484147122316) (lf 1581121) (lf 7449960495) (lf 12482986042))) (node (node (lf 92919001391241) (lf 32438747504683) (lf 44535523139599) (lf 1007711)) (node (lf 97316511015053) (lf 106114751783057) (lf 48934106587159) (lf 9664225296)) (node (lf 48932092846103) (lf 66524816023577) (lf 15637995687) (lf 12885426211)) (node (lf 35736342749213) (lf 811075) (lf 4501537042520553046066) (lf 136352327729216))) (node (node (lf 11476787339) (lf 8633913990596238000266) (lf 1712209) (lf 3293443)) (node (lf 1204243) (lf 32439284441139) (lf 66526426882073) (lf 105563317338136)) (node (lf 50031738724379) (lf 549471593488007194) (lf 132506789159081) (lf 16241680498)) (node (lf 53330676293649) (lf 118210990497927) (lf 136905641320661) (lf 133054732320846))) (node (node (lf 918828892453707914) (lf 1433647) (lf 1080978823360118984) (lf 3277107)) (node (lf 117108257235091) (lf 7852171315) (lf 53332555817045) (lf 102265050841116)) (node (lf 837756402579759250) (lf 12685107357) (lf 129207784521898) (lf 12482723894)) (node (lf 1466531) (lf 15638012041) (lf 66528440164409) (lf 15704342624))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 16107044965) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1482915) (lf 50033081278475) (lf 136905641238713)) (node (lf 43433863553039) (lf 61026049777679) (lf 1728595) (lf 3260741)) (node (lf 954862087519248530) (lf 12685058227) (lf 121510263619740) (lf 10469769244)) (node (lf 86322065875085) (lf 12953559197) (lf 15906726093) (lf 737334))) (node (node (lf 13355786375) (lf 11879653543) (lf 13758980237) (lf 15906611389)) (node (lf 113810124955783) (lf 62126769446957) (lf 1744981) (lf 3252619)) (node (lf 118207768879251) (lf 531454995955236886) (lf 4722803383716721328160) (lf 10604027934)) (node (lf 423355959239458830) (lf 576496490458251296) (lf 132507057856689) (lf 133053390143546))) (node (node (lf 1138699) (lf 96218878664843) (lf 4058707078566841466894) (lf 8658034801)) (node (lf 114910844559503) (lf 132503030833297) (lf 118211661586583) (lf 128652524994576)) (node (lf 101715094462601) (lf 136902151184553) (lf 15570878630) (lf 14362001443)) (node (lf 35736342749201) (lf 1745101) (lf 134706483585203) (lf 827459))) (node (node (lf 7453250302387237781643) (lf 11879686315) (lf 62127843434513) (lf 3244315)) (node (lf 10403094675) (lf 102816485367955) (lf 66526963769369) (lf 10201333784)) (node (lf 50031738740763) (lf 1548349) (lf 4501501009324950700074) (lf 105564793733166)) (node (lf 106113677893785) (lf 14430036103) (lf 16712114357) (lf 128657222615126)))) (node (node (node (node (lf 1204363) (lf 136355146301546) (lf 1204363) (lf 1204363)) (lf 98967590600866) (lf 129206375243915) (lf 136905574121656)) (node (lf 43432789794823) (lf 495421800352890894) (lf 50033618214931) (lf 3211591)) (node (lf 30238650343447) (lf 12416622741) (lf 6510338079) (lf 133051376877596)) (node (lf 103914386137229) (lf 1581243) (lf 132507057627309) (lf 16107044918))) (node (node (lf 11208417415) (lf 12416589993) (lf 15906611405) (lf 15839494332)) (node (lf 7600842263877932630150) (lf 91882494582086001678942224) (lf 16443416787) (lf 85771570872336)) (node (lf 118208171532435) (lf 35737953558569) (lf 13060808269526108487714) (lf 136350046027806)) (node (lf 10671579287) (lf 12953526449) (lf 132506990739632) (lf 117660629778496))) (node (node (lf 2885902347) (lf 129204227498123) (lf 114912858267791) (lf 8657969217)) (node (lf 114910844690577) (lf 132504104607889) (lf 14430027926) (lf 85772107743256)) (node (lf 828750302635278484) (lf 1116998273120764072) (lf 16175145161) (lf 786467)) (node (lf 53328528777241) (lf 47834057990151) (lf 134156727763122) (lf 16643981379))) (node (node (lf 112709673787531) (lf 12685025453) (lf 132505178595533) (lf 3309861)) (node (lf 12013723795) (lf 837768498751226002) (lf 67626206978075) (lf 133051108442136)) (node (lf 87421711769747) (lf 35738221977629) (lf 130307900334251) (lf 11677679662)) (node (lf 864779649745649808) (lf 5973286983) (lf 8121147507) (lf 786522)))) (node (node (node (lf 1543626759) (lf 10846892702916925472774) (lf 128656552321162) (lf 8255332443)) (node (lf 113809185431691) (lf 11879702671) (lf 133605092925651) (lf 3277139)) (node (lf 47830836371475) (lf 16443154581) (lf 6376054863) (lf 10603642910)) (node (lf 8117288054694580748428) (lf 1532063) (lf 7584211023) (lf 12482797626))) (node (node (lf 84122371432583) (lf 15637881001) (lf 1695823) (lf 1056879)) (node (lf 44532435656719) (lf 106114751783081) (lf 16443416725) (lf 9664118800)) (node (lf 963857191810515078) (lf 66524279136281) (lf 958565) (lf 1335350)) (node (lf 1318945) (lf 581699) (lf 1990771) (lf 128655746220096))) (node (node (lf 11476770955) (lf 6862972516324592599178) (lf 114363102478478) (lf 3195139)) (node (lf 7674638256168252850316) (lf 8855301943827497320592) (lf 53332287348809) (lf 95667712540696)) (node (lf 1269787) (lf 549472143847866410) (lf 15638012073) (lf 16107044899)) (node (lf 35736342700049) (lf 13893181639) (lf 13724904574675183108148) (lf 13825253454))) (node (node (lf 112710479126669) (lf 15906349229) (lf 132505178595473) (lf 3211569)) (node (lf 14161436819) (lf 1089973376418857106) (lf 4501428942933745811482) (lf 10940022812)) (node (lf 102815008776339) (lf 12685107381) (lf 129758144512170) (lf 131953073193006)) (node (lf 811043) (lf 13490512009) (lf 7986896951) (lf 16241279066)))) (node (node (node (lf 4764917767) (lf 783718705347707014) (lf 6241787981) (lf 8255135803)) (node (lf 113810124972175) (lf 35737416622121) (lf 133055269994707) (lf 3309923)) (node (lf 47832446984199) (lf 65424633159703) (lf 53332555800609) (lf 113260301500446)) (node (lf 8117414157133615890572) (lf 35738221944865) (lf 7449731119) (lf 12483035194))) (node (node (lf 110511187435657) (lf 58827831877675) (lf 44535523106831) (lf 974959)) (node (lf 114908697059469) (lf 132504104607919) (lf 4353854988144777773126) (lf 113259361976336)) (node (lf 48932092911641) (lf 106115288703129) (lf 15235342503) (lf 12886237248)) (node (lf 53328528793629) (lf 630857) (lf 4501537042520552914994) (lf 13825065027))) (node (node (lf 13624270987) (lf 8633913991695749628042) (lf 53331750412365) (lf 3326211)) (node (lf 1812127763) (lf 32439284424723) (lf 66526963769429) (lf 10201096216)) (node (lf 32437673615379) (lf 12685107379) (lf 136904835670185) (lf 16643981347)) (node (lf 88521357631641) (lf 13490512007) (lf 136905641320629) (lf 136353267253326))) (node (node (lf 1171471) (lf 26941189349415) (lf 941365585509941392) (lf 3309875)) (node (lf 99516339658901) (lf 4094107701) (lf 53332555817037) (lf 105563585773596)) (node (lf 837756402579759242) (lf 106115557138589) (lf 1941613) (lf 12885426230)) (node (lf 1859747) (lf 1044949476249747592) (lf 4722911483303528562776) (lf 16107044960))))) (node (node (node (node (node (lf 1138823) (lf 16241279077) (lf 1138823) (lf 1138823)) (lf 1417385) (lf 99740291179273090748661770) (lf 16712106216)) (node (lf 25840603750411) (lf 495422350444281894) (lf 50033618231379) (lf 3293509)) (node (lf 1237015) (lf 12148170901) (lf 6510338139) (lf 10469810204)) (node (lf 103914386186389) (lf 12685058205) (lf 15906726061) (lf 786486))) (node (node (lf 10134610055) (lf 12416524455) (lf 14832771277) (lf 16376496348)) (node (lf 113811198697607) (lf 35737416572945) (lf 5973385299) (lf 3187075)) (node (lf 87421443301511) (lf 1515577) (lf 4722803383716452892704) (lf 128653464518686)) (node (lf 423355959239426062) (lf 576496490189815840) (lf 132507057660081) (lf 136351925076026))) (node (node (lf 1812062219) (lf 129204361732267) (lf 4058707078016750108686) (lf 8658034785)) (node (lf 97316510998665) (lf 106114751733905) (lf 14430126278) (lf 131951059927056)) (node (lf 101715094446217) (lf 136902151184537) (lf 15168225446) (lf 14362632278)) (node (lf 53328528793617) (lf 14228750536) (lf 133605898215603) (lf 15704342595))) (node (node (lf 1155085) (lf 12684992683) (lf 62128917192781) (lf 3178789)) (node (lf 12013707411) (lf 133603213615283) (lf 51133398278219) (lf 10201374744)) (node (lf 50031738707987) (lf 35738222026805) (lf 4501501009324950503466) (lf 11677491246)) (node (lf 106113677893777) (lf 963883583378350214) (lf 136905641074869) (lf 131955757547606)))) (node (node (node (node (lf 1335435) (lf 133057014022256) (lf 1335435) (lf 1335435)) (lf 1368103) (lf 129206509461643) (lf 16712007864)) (node (lf 43433863667727) (lf 11879702699) (lf 63227757748243) (lf 3342663)) (node (lf 47830836387863) (lf 16443187381) (lf 6376087639) (lf 136349911810076)) (node (lf 121506572181645) (lf 1581231) (lf 15906480301) (lf 16241279030))) (node (node (lf 13355901063) (lf 11879653513) (lf 14832738445) (lf 134156258083004)) (node (lf 7600842271574581174410) (lf 106114751783085) (lf 14295916693) (lf 86871082516496)) (node (lf 118208171532423) (lf 35737953558553) (lf 16309379299) (lf 11677319203)) (node (lf 10671579279) (lf 12953526433) (lf 132506990543024) (lf 12885639232))) (node (node (lf 5033385995) (lf 129205167055019) (lf 113813078204559) (lf 8657838145)) (node (lf 6493974569610265067656) (lf 7084346957107568115856) (lf 118211594469526) (lf 86871619387416)) (node (lf 828746454143238280) (lf 1116994424494424216) (lf 16175145129) (lf 1335392)) (node (lf 35736342732817) (lf 12027628456416746422278) (lf 133605831098546) (lf 117661569302606))) (node (node (lf 95118293049483) (lf 11879686285) (lf 114912858316945) (lf 3326245)) (node (lf 14161207443) (lf 1089973376486105250) (lf 67626072629275) (lf 136349643374616)) (node (lf 87421711769739) (lf 35738221912093) (lf 130307900137643) (lf 11677728814)) (node (lf 319523) (lf 5973352521) (lf 8121147479) (lf 827482)))) (node (node (node (lf 2617368583) (lf 11745435815) (lf 1679437) (lf 8255332411)) (node (lf 87420906365063) (lf 792729753094504590) (lf 118211795902611) (lf 3342675)) (node (lf 30238650327047) (lf 9002857885867424759956) (lf 6376054815) (lf 102265185058846)) (node (lf 8117414157133615939732) (lf 1433759) (lf 7584210991) (lf 113262180548666))) (node (node (lf 92919001325703) (lf 15637749897) (lf 44535523139655) (lf 1007735)) (node (lf 2951695242168969052172) (lf 97318524493969) (lf 1098999269653364884) (lf 102264245534736)) (node (lf 1253401) (lf 66524816023605) (lf 15638225095) (lf 12482723875)) (node (lf 18144022470681) (lf 614467) (lf 64329148424243) (lf 131954281152576))) (node (node (lf 13624254603) (lf 8633913991695816810658) (lf 114363102445710) (lf 3227907)) (node (lf 7674638256168252850312) (lf 8855301943827497287824) (lf 66526963769431) (lf 10200989720)) (node (lf 32437673631771) (lf 549472143847866394) (lf 136905372803273) (lf 16107462768)) (node (lf 53328528744465) (lf 113812943986823) (lf 13724918087123332661300) (lf 128656685744206))) (node (node (lf 112711552966797) (lf 15906218125) (lf 132505178579089) (lf 3244337)) (node (lf 7748434236364146507923) (lf 1482805) (lf 4501428942383386017818) (lf 95667980976156)) (node (lf 102815008776331) (lf 103916399599773) (lf 1062978719843958954) (lf 133052584837166)) (node (lf 1368227) (lf 15638077641) (lf 7986667575) (lf 16643981402)))) (node (node (node (lf 9597689991) (lf 1384489) (lf 14027432139) (lf 16443613405)) (node (lf 113811198713999) (lf 35737416622097) (lf 117661972979858) (lf 3285391)) (node (lf 84023517438318590189256710) (lf 531455546046693414) (lf 53332287299617) (lf 117658348077086)) (node (lf 1302559) (lf 35737953509409) (lf 1974385) (lf 12483076154))) (node (node (lf 110512261177481) (lf 32438747488267) (lf 61028197556239) (lf 974943)) (node (lf 88520417992841) (lf 132503030849681) (lf 4353854988144777773078) (lf 117657408552976)) (node (lf 88520954929301) (lf 136902151184565) (lf 15571108038) (lf 548899)) (node (lf 18144022437905) (lf 11953940565911115726914) (lf 4501537041969656250418) (lf 14362001475))) (node (node (lf 11476885643) (lf 1417261) (lf 53331750412361) (lf 3350935)) (node (lf 5570224147) (lf 63225878470707) (lf 53332287332377) (lf 113259898847256)) (node (lf 50029859659795) (lf 12685107371) (lf 1117024664621220008) (lf 16644333688)) (node (lf 88521357631633) (lf 14430101703) (lf 16443662549) (lf 14362034262))) (node (node (lf 17043571204107) (lf 61026184060967) (lf 1080978823360118928) (lf 3350935)) (node (lf 117108525703317) (lf 7852204085) (lf 53332555816989) (lf 113260167282716)) (node (lf 837755303000948874) (lf 12953559221) (lf 16175177963) (lf 548918)) (node (lf 10773348927599370633250) (lf 1663051) (lf 4722911483303528562744) (lf 16241279072))))) (node (node (node (node (node (lf 1204359) (lf 131957099724906) (lf 1204359) (lf 1204359)) (lf 1482921) (lf 129206509478091) (lf 136905574121656)) (node (lf 43432789794827) (lf 495422350444281870) (lf 63228026200147) (lf 3342661)) (node (lf 17044108140563) (lf 16443154611) (lf 6510338135) (lf 128653330300956)) (node (lf 121506572230805) (lf 12684992669) (lf 16175177933) (lf 827446))) (node (node (lf 11208351879) (lf 11342766217) (lf 15906513101) (lf 16376496316)) (node (lf 113811198828687) (lf 62126769446953) (lf 7852433491) (lf 3219847)) (node (lf 118208171548823) (lf 35737953558581) (lf 1859683) (lf 131951999451166)) (node (lf 423355409148067854) (lf 12953559225) (lf 132506789224625) (lf 12885450816))) (node (node (lf 2885804043) (lf 102815948431499) (lf 114912858300615) (lf 8658034753)) (node (lf 114910844559501) (lf 132504104607913) (lf 118211594469526) (lf 133050571571216)) (node (lf 6789122479188201341064) (lf 136901614182553) (lf 1908841) (lf 737315)) (node (lf 53330676293663) (lf 1630279) (lf 134156727894226) (lf 16107044931))) (node (node (lf 86321394720907) (lf 11611234445) (lf 62128917192777) (lf 3195173)) (node (lf 14161191059) (lf 133602810945683) (lf 51133398278171) (lf 128653061865496)) (node (lf 50031738707979) (lf 35738222026797) (lf 4501501008774590709802) (lf 113261375242286)) (node (lf 106113677861009) (lf 1646665) (lf 16443416757) (lf 133055269191766)))) (node (node (node (node (lf 1335443) (lf 136355548954736) (lf 1335443) (lf 1335443)) (lf 30239724216359) (lf 128656686547147) (lf 136905574121656)) (node (lf 87420906365067) (lf 11879702695) (lf 63228026183699) (lf 3342667)) (node (lf 47832447000599) (lf 12685058197) (lf 6376087631) (lf 10940039198)) (node (lf 121508719730837) (lf 1581215) (lf 1080994218401956012) (lf 16643981366))) (node (node (lf 13356032135) (lf 15637815465) (lf 15906480269) (lf 1056891)) (node (lf 7600842271574581174406) (lf 97318524526737) (lf 16443482325) (lf 10939924496)) (node (lf 711652314142883974) (lf 66524816023607) (lf 133056612294818) (lf 11678277678)) (node (lf 10671546511) (lf 12953460897) (lf 132506722107568) (lf 12885688384))) (node (node (lf 9597722763) (lf 129204361715851) (lf 114363102478534) (lf 3162371)) (node (lf 7674566190327676371080) (lf 8855301943827497320616) (lf 53332287348821) (lf 10200834072)) (node (lf 828750302635278472) (lf 1531963) (lf 16712016073) (lf 15704342563)) (node (lf 53328528777233) (lf 12027664485213765386246) (lf 2007157) (lf 13825163342))) (node (node (lf 112710479093899) (lf 15906250925) (lf 132505178595529) (lf 3162407)) (node (lf 12013756563) (lf 1089970077883973778) (lf 4501428942933745877066) (lf 86871887822876)) (node (lf 102814874558611) (lf 12953559227) (lf 129207851638955) (lf 11677769774)) (node (lf 352291) (lf 14027399367) (lf 8121147447) (lf 15704342618)))) (node (node (node (lf 4764852231) (lf 11342766215) (lf 5436448843) (lf 8255266907)) (node (lf 96216999387271) (lf 1450033) (lf 133604958691475) (lf 3318163)) (node (lf 47830836371463) (lf 65424767508519) (lf 6375989279) (lf 105563719991326)) (node (lf 8117414157133615939724) (lf 105565599940766) (lf 7449960527) (lf 117660227125306))) (node (node (lf 110511187370119) (lf 1400875) (lf 61028331806795) (lf 1007727)) (node (lf 79724190736521) (lf 132503030849705) (lf 1761367) (lf 105562780467216)) (node (lf 48930482233367) (lf 66524816023593) (lf 15638225063) (lf 12483584058)) (node (lf 18144022470673) (lf 680003) (lf 4501537042520553046098) (lf 133053792796736))) (node (node (lf 10403045515) (lf 8633859947400709554314) (lf 113813011087502) (lf 3260675)) (node (lf 7674638256168252833928) (lf 1466419) (lf 53332287348761) (lf 102264782405656)) (node (lf 50029859676187) (lf 549472143847800858) (lf 136905372803241) (lf 16241279011)) (node (lf 53330676293657) (lf 14430052551) (lf 16712114419) (lf 131955220676686))) (node (node (lf 918828891648401546) (lf 8707709976289488486540) (lf 132505178546321) (lf 3162419)) (node (lf 86321931657363) (lf 3825639475) (lf 1810525) (lf 10469425180)) (node (lf 711654513434574986) (lf 12685107373) (lf 129758144315562) (lf 136351119769646)) (node (lf 1400995) (lf 14027399305) (lf 2039929) (lf 827488)))) (node (node (node (lf 10134560903) (lf 3288670247) (lf 14832738507) (lf 16443613373)) (node (lf 113810124955787) (lf 62126769446959) (lf 133055135768722) (lf 3277173)) (node (lf 84023517546404981246148614) (lf 531455546046693398) (lf 4722803383716721393744) (lf 10603937822)) (node (lf 18144022421519) (lf 576496490458316848) (lf 62129856716849) (lf 128655343566906))) (node (node (lf 900812294115631238) (lf 58827831894059) (lf 4058707078566841499718) (lf 909407)) (node (lf 114908697059465) (lf 106114751766673) (lf 4353854988144777674774) (lf 9664413712)) (node (lf 84122774184073) (lf 136901614280857) (lf 15571108006) (lf 13825064995)) (node (lf 35736342749209) (lf 1679561) (lf 134706483716307) (lf 737347))) (node (node (lf 13624369291) (lf 3288703019) (lf 62128917192783) (lf 3211543)) (node (lf 3422773267) (lf 92487031301390908245950482) (lf 66526963769417) (lf 117657945423896)) (node (lf 32437673615371) (lf 103916399648939) (lf 1925227) (lf 11677384750)) (node (lf 88521357598865) (lf 118211393151111) (lf 16443662517) (lf 14362083414))) (node (node (lf 25840603766799) (lf 61026184060943) (lf 1080978823360086160) (lf 3178821)) (node (lf 117110136348821) (lf 7852236853) (lf 14832803997) (lf 117658213859356)) (node (lf 837756402512576650) (lf 106115557073053) (lf 132507057873101) (lf 13825065014)) (node (lf 1384611) (lf 50033081294923) (lf 4722911483303528431672) (lf 16643981408))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x204e36082a10ed9 0x205615082a90ec5 0x2054358829f0d6d 0x164c284843e902b) (w 0xfbc229481788be 0x1fc143481988ae 0x207614e83a49037 0x1ba240fc1630341)) (q (w 0x208640787fb09c6 0x274411c46d08a5 0x209e0b1879a904b 0x1492414c52d0a79) (w 0x1902415c1c70a16 0xcbc18e482d8c36 0x20c6114855c905f 0xf12419c02508a9))) (q (q (w 0xf1241ac46d08e2 0xf1c25d48378812 0x20ee22c85249073 0x1c2241ec29f0749) (w 0x207a41fc7f109fa 0x210628381c70232 0x1152421c3690e11 0x11c422a4845878e)) (q (w 0x212609484ca908f 0x212e30b86190f31 0x213628285070fb9 0x21343ef850d0fd5) (w 0x213e0b181a2909b 0x21463bb85ed0ed1 0x214e2f685f50f1d 0x214c3f485ef0f01)))) (q (q (q (w 0x1414285871e90ab 0x1fac288872090af 0x8fc143485790ae 0x216e388871510b3) (w 0x21760e381c30d81 0x217e0fc82e90021 0x19da430c3dd0fb9 0xfbc26546778d4a)) (q (w 0x219608581a490c7 0xc0417548678382 0x994134862690d3 0x21b62be85a890d7) (w 0x15c2437c5d70b95 0xde43c848718afa 0xe3438848738706 0xd040a84875871e))) (q (q (w 0x21e61c1871690ef 0x21ee390864d0e2d 0x21f636c864d0dc5 0x1e6a43fc50d0e3d) (w 0x1eb2440c7910c9a 0x42441c7eb0c9a 0x5bc0b887498e92 0x1cec00848858f32)) (q (w 0x1d363a680108e77 0x113a39bc7370021 0x27c3e7488787ba 0x27c3e848898e92) (w 0x2c0bc488b8e9a 0x14543e6417982f6 0x144c38e417b8e36 0xd520bdc17b0a2e))))) (q (q (q (q (w 0x17bc3bf488d85ae 0x17d43bd488f8fb6 0x17d438e48918f56 0x1ccc00848938e26) (w 0x1e0419787e88e67 0x13543c748958f56 0x1ffa44bc7850f02 0x22663c287af065e)) (q (w 0xef23a2c7450415 0x17b4395489b8cfe 0x17bc395489d8e3a 0x164c38d489f8e26) (w 0x197433648a18e4e 0x175c304465d83fa 0x1ea404f873a8cdb 0x1ee42f587b69147))) (q (q (w 0x1dec2f787b8914b 0x1e142f787fe914f 0x22ae2eb85c89153 0x13c2456c52d0ae5) (w 0x175c30248af8912 0x22ce2a487e49163 0x22d639086450e55 0x22de32186490ffd)) (q (w 0x1ee245cc5870b59 0x1ffa45dc7af0c8a 0x22ee45d864d0c8e 0x22f610a854d0a85) (w 0x22fe3c286450f1d 0x40a460c5490ee5 0x63e18784b1031e 0x2a2461c1a50e21)))) (q (q (q (w 0x231622a844f00b6 0x212c3cf861b0fdd 0x1d9c28b87109097 0x21fe43f871c918f) (w 0x21fc28a85110fb9 0x1c9c2c8872490ff 0x1c6c2cb87249193 0x1c2c1b487a29197)) (q (w 0x233e2cd87a8919b 0x1cbc00848d18ec6 0x1d063a0801091a7 0x235638181570fd5) (w 0x16ba46bc4950991 0x203a46cc2230452 0x22de45b87fb0c8a 0x236e40385990ee5))) (q (q (w 0x236c2ca85910ee1 0x17c2bb852e91b7 0x1da426a877691bb 0x23862cc87f891bf) (w 0x152c1fd48e38eda 0x9cc2bb48e588de 0xf0c24048e784ca 0xf8422a48e98782)) (q (w 0x23b611f835691d7 0xd3610282090699 0x332477c2dd06a9 0xd2a478c05300b2) (w 0xb32479c2050412 0x138c2ff48f58456 0x23e611983fa91ef 0xc8a47dc45908a9)))))) (q (q (q (q (q (w 0x143c3f548fd85ba 0x1a9432748ff8fa2 0x7f400186651203 0x202c19787b29207) (w 0x19443278002920b 0x194619988f68c9f 0xd4a47bc02d08a9 0x8dc1ab490785ba)) (q (w 0x242e44a83a09213 0xc82486c2d7063d 0xa5c1d2490f841a 0xcb419786ec9223) (w 0x1e9411f87769227 0x1d7c1978762922b 0x141428487ce922f 0xccc2ff48ff91fe))) (q (q (w 0x246e23783c49233 0x247602e805f0af1 0x247e02c805b0af1 0x15ca490c32f0749) (w 0x173c2dc49238afa 0x249e1b483a0924b 0x1892494c2dd0639 0xa84142492b8afa)) (q (w 0x24be1978716925b 0x16f2498c07b050d 0x24d63fe893385ba 0xccc49bc10b063d) (w 0x131e09184c69273 0xc8249dc2dd063d 0xc44312493d820a 0x15ec2b0493f8c56)))) (q (q (q (w 0x250e16280cc9283 0x163a4a2c46f08a9 0x152c2d445a58b4a 0x222c2828888928f) (w 0x222647f84330146 0x1a424a4c4af0c55 0x234a348c67f0d4a 0x18a24a5c0a3014e)) (q (w 0xa74362494d8bc2 0x9e414f894f8ee6 0x253e40a894e92a3 0x11524a9c3330f71) (w 0xf7422b495587a6 0x256602b845292af 0x113a4adc3d10789 0x28c451495d87a2))) (q (q (w 0x17c20948a38f52 0x258625483c492bf 0x13224b1c3030711 0x814169496581e2) (w 0x20c14342d385aa 0x259e16e85ba85ab 0x424b4c5270ac1 0x240433f46d18da2)) (q (w 0x240a33fc3bd0006 0x642480c2d905b6 0x424b5c06d06fe 0xcb436941ff83fe) (w 0xf41e2496d8ebe 0x25be2348524807b 0x27c0d8805f08ad 0x25ce25785c692e3))))) (q (q (q (q (w 0x18224bac55b0c09 0x1aca4bbc6050466 0x1fc24bcc75f00fe 0x17bc328497b8c36) (w 0x145408681a08ca3 0x25fe2f5864092fb 0x19fa457c61b115d 0x150a1ffc3ff0806)) (q (w 0x171a201c3f507de 0x9cc31249818a5a 0xc24139820a9307 0x261630489770c4a) (w 0x16aa4c3c6470741 0xfcc0204989858e 0x2636118898b8046 0x13ca4c7c5490b5d))) (q (q (w 0x121433f499182c6 0x151c2d749938916 0xce41d28601052e 0x10040ab84f2932b) (w 0x10042b349978c2e 0x266e04081a29333 0x1024cec1550341 0x7606b80d3003a)) (q (w 0x23124cfc3dd0999 0x25624d0c455004e 0x8c401f495980be 0x196c33e868e9347) (w 0x15c2202c003080a 0x1152347c4070b06 0x43c25f49a58136 0x2042308440934f)))) (q (q (q (w 0x26ae04081a49353 0x1d8a4d6c0fd028d 0x15f43b949af8596 0x26ce08c84be9363) (w 0x6824bec1c112f9 0x138c29049b58232 0x26e61bc86f4936f 0x1a1c1de49bb89fa)) (q (w 0x26f601981468d0f 0x14b44dfc5dd0b8d 0x270e43a87629383 0x217a4e2c4590a45) (w 0xe4c38849c784a2 0x272e4ca87629393 0x2736262802d0991 0x273e2298029089d))) (q (q (w 0x24624e8c4590a3d 0x271c175491989b2 0x1ac404d871093a7 0x275e22f851e93ab) (w 0x27044ecc5830789 0x27760b184f093b7 0x1c424efc1c70e21 0x148a4f0c6b1038a)) (q (w 0x136425d49e38376 0x279e1fe84ee93cb 0x18324f4c8df0a41 0x27ae2a8853f044a) (w 0xf1425489850c51 0x1d7a4c2c5830bae 0x26144ed49ed8bea 0xf8410d49858e5e))))))) (q (q (q (q (q (q (w 0x27be2ae853d0a7e 0x14b429e83e113a5 0x20e42a249d3840e 0x274e4e989f18452) (w 0x14f429f802f07c9 0x27d61f0854493e7 0x27de2068011042e 0x27dc29689d30af1)) (q (w 0x15724e9c52d13de 0x17244e989f313e2 0x12ac3b4885111be 0x1cbc4ec84970926) (w 0x261429689db0906 0x20c42a249858a0a 0x26143b548318a7a 0x152430249858eda))) (q (q (w 0x26162be898493a7 0x18924edc15309e1 0x7644e149ef8bae 0x58c1ac49f1838a) (w 0x27e608581a093ef 0x1ac24fdc1d90d61 0xcc06749fd93e2 0x1a1634283bc93ff)) (q (w 0x28060e081d71385 0x27560e381d913a9 0x1d82501c0810881 0x26e60b181571372) (w 0xef2502c6450a3d 0xe8c3b146918d22 0x1d8c16586b0940f 0xc7a504c1c7038a)))) (q (q (q (w 0x27243b04a0b8232 0x264630d8990941b 0x283e30d815909e5 0x28360ab81591419) (w 0x1042508c0fd0969 0x284e2b9857100c2 0x1d7a50ac4f70c49 0x13dc2914a178232)) (q (w 0x286e0dd81a09433 0x94a50ec5470b55 0x131250fc35f04ca 0xf1c40b4a2187ba) (w 0xf1420f862a9447 0x15c40308a1f1382 0x2614456852d0b9a 0x15242d4472f8e5e))) (q (q (w 0x289619683a49383 0x86a178c1f905e1 0x7ec297421b83ea 0xbbe0fc82ee8a5f) (w 0x952129c1f704a5 0x7dc12c425583ee 0x95e0fb825684b3 0xbb2179c1f905e5)) (q (w 0x7e417542ed83f2 0x96e0fb825a85d7 0x253a434c1f910d1 0x222442b494f8732) (w 0x252e04f894a9113 0x174a50fc1f9143d 0x193441545d38a66 0xf3e1d983ce9057))))) (q (q (q (q (w 0x1752120c1ef0481 0x7c417045d58a66 0xb7e0f882de85c3 0x84a248c3b70921) (w 0xecc1e6421383da 0x14ae0f9852a879b 0x219a294c1f30a51 0x48c46b48678a16)) (q (w 0x23961e988e4944f 0x207a328c6450ca1 0x19244b74a298a22 0x10161da840492df) (w 0xffa46ec1fb11b9 0x193429043ff876a 0x266e28b899a9457 0x6824c9c3b71325))) (q (q (w 0x14142784a2d8a16 0x26ce2fa89b2945f 0x19024d3c4d7134d 0x13545024a318bea) (w 0x196632c8002940b 0xa32dc65b0005 0x195400146538ca6 0xe32b80028cab)) (q (w 0x7f232bc66503f9 0x19a40fe46658cce 0x7f633581fc8ccf 0xef2334c6810779) (w 0x1a9434c43bd8d06 0x1a0635286888cd7 0x19c2337c6a50cdd 0x1a9c32946718d4a)))) (q (q (q (w 0x199635386648ca7 0x1952334c6a70cd1 0x1a8c33346558d46 0xe34e80028ccf) (w 0x19821dec69d0779 0x1a5c32c46618d2e 0x1a0e34b86848cb3 0x4232dc67d0cb5)) (q (w 0x80c00841f583ea 0x7ee0fd80108407 0x420fbc1f70021 0x80400841f983f2) (w 0x19f638780108403 0x42342c7590021 0x1bcc00846898eaa 0x1a663ae80108d2f))) (q (q (w 0x4234ec7510021 0x2410540118d5e 0x36006820a8013 0x14aa007c00f0415) (w 0xee4294420b8772 0x82e298820a8a53 0x1692294c5310a51 0x17bc417452b884e)) (q (w 0x1a8e28a89b48b4b 0x2372352c5111321 0x7144cd46a780ba 0x1bce28a89b28d5f) (w 0x269a387c50d115d 0x144c50247518bea 0x1d561e3844e8a27 0x1d66006800903f1)))))) (q (q (q (q (q (w 0x13ba3aec6170c81 0x3cc2e4482f8802 0x10ac2d648af893a 0x26460b1835491bb) (w 0x12f233dc6590cf5 0x55c35149a7821e 0x25ce25489729367 0x26d62e484ab0b99)) (q (w 0x1902502c5970eb9 0x165c3204a3391b6 0x28de0d18710946b 0x113c51cc05b0825) (w 0x17bc3af4a3b88aa 0x28fe19c83a0947b 0x1dc2520c30305d5 0x163a521c8db0eba))) (q (q (w 0x291e3148a4584e6 0x19fa524c5d913a5 0x2882525c3cb0792 0x26842a14a4d8926) (w 0x280e2318a02949f 0x16b2528c05904ad 0x244694a539222 0x172a52ac00d001e)) (q (w 0x25a252bc2d70906 0x17bc3204a598af6 0x2976003817c94b7 0x21d252fc1190349) (w 0x9ac1664a17942e 0x16a42d6862b0a9a 0x245c1d24a618b0e 0x29961f188d294c7)))) (q (q (q (w 0x299e3158363130d 0x17ac534c6130c81 0x13cc24783fe94d7 0x123e287861309e2) (w 0x2952536c5930c81 0x13c2537c33d0686 0xe843b14a7182b2 0x29d61bc862894e7)) (q (w 0x1dda53bc1050995 0xf241ff497f92fe 0x16da53cc3cb07ff 0x29f62938a7b8b9e) (w 0x234a53fc57d1425 0x120c25d4a8180b6 0x2a1630886409507 0x29b2543c3250749))) (q (q (w 0x2a2e3bb8a898bd6 0x2a3608681b50341 0x2a3e2cb8401087d 0x16da548ca6d0ee5) (w 0x17cc3af4a938912 0x16141848a54952b 0x25dc30486250c52 0x184c5484a978bc2)) (q (w 0x196c34683cc9533 0x2a1e54386089537 0x1784523ca470c49 0x2a7e0a986a2953b) (w 0x1dc2550c4830991 0xc443154aa3946a 0x2a9e18885e8954b 0x402554c61309dd))))) (q (q (q (q (w 0x2aae0cd819701c6 0x18aa556c0290999 0x2912553c625154e 0x13dc50a8629130a) (w 0x15c2522c3c50bba 0x28f45484aaf883e 0x27ec1d14ab18eee 0x16ac2d4829708ea)) (q (w 0x2ace551876693f7 0x26ec1c382530ae5 0x285431586f50b7e 0x279c55ac4f709fa) (w 0x14b450985710816 0x2acc4c2872f0906 0x2ace42887750ed6 0x1d8c52a854d13f5))) (q (q (w 0x177c1b18383070e 0x13dc2c38a150c56 0x28aa4fdc4fd0dea 0xdf43b18ab783a2) (w 0x1bd42a6826b14aa 0x109428085a90b5a 0x2ae62c386250c4e 0x124255dc26b14a9)) (q (w 0x28f451a46918d22 0x16fc2058570957b 0x15c250aca15156a 0x28542968ab593ce) (w 0x1cbc2418493078a 0x1ddc55e8771130a 0x1dac3b38ab30eea 0x13dc4dd862a9567)))) (q (q (q (w 0x94453288309377 0x12644c288ad0a5a 0x275c3b94a658e5e 0x15342ef8a54957f) (w 0x107c12485a91256 0x284c2b88573083a 0x14b4561c9851583 0x26144dd8abf158b)) (q (w 0x186c30b87610ee2 0x1dd43b587671566 0x12c06d865a9567 0x2b1e200856509ea) (w 0x16ac2d482c908f5 0x10d428f4ac98a9a 0xf3a21ac4bb09de 0x110440b83cf802e))) (q (q (w 0x2a22565c45f0b26 0x2b363bb8a898c26 0x25fa567c20d0a7d 0x2b2452a497f8c26) (w 0x2b262f383c3070e 0x15f44958aa70c56 0x1dcc4bf85970ee2 0x13dc27e86f5159a)) (q (w 0x25fe2d987670eda 0x17ac566c6131469 0x151c48b860095a3 0x15f42d685a90596) (w 0x11843588ad10ee2 0x29b43b9851f08b2 0x25fc3bb85eb0c26 0x1db455987670eda)))))))) (q (q (q (q (q (q (q (w 0x245c539497f8ed6 0x29ce31583630706 0x13f437a84f70eee 0x11041e7843e9567) (w 0x15f43b8840115a3 0x1ddc5598a890ee6 0x1dc42be8ab29513 0x2a242c985970ee6)) (q (w 0x146c28c86690d16 0x137c3b2876f09f6 0x2a263bb84db09aa 0xf12559c1270991) (w 0x18ac569c4ff0a02 0x1bd43b1838315ab 0x6c256bc1bb038e 0x13c4221815300f6))) (q (q (w 0x2acc2658483078e 0x2b6656b8711024e 0xa5c1658a630ec5 0x116423085ad0d62) (w 0x147456c4a638a46 0x16a406185aa95b3 0x54c2b881b10a6a 0x1ac427784f107fa)) (q (w 0x120c43a876303b2 0x1c440938ab30996 0x15f43b5861315ae 0x26e456a86f48187) (w 0x149c2de4adb82ae 0x15f40618a6295bb 0x164c2cb87730ee2 0x1dac3b38a8914d6)))) (q (q (q (w 0x1ddc27186d311be 0x261455e87708187 0x2af656c852294d7 0x1cbc29684831569) (w 0x117c5358abc956b 0x29ae27186d30ed6 0x177424989690b8d 0x161c3b883c50802)) (q (w 0x298a56cc57b130a 0x1b4c56c8abd0a3a 0x29ac3b9876709c6 0x1dc228ec76b0ece) (w 0x1d843b88ac514ca 0x1dac28e861b0c2e 0x30c3ba877711be 0x16b4135862a8a3b))) (q (q (w 0x102c20e841f04a6 0x284c56185730ae2 0x1dcc3b8852d130a 0x29ae3b385930b2e) (w 0x2af63b884011595 0x2b0e26a84df130a 0x1dd45228a150e5d 0x13543b98ac3157a)) (q (w 0x13ec334868b0eea 0x137c26d87650ede 0x17742498a10942b 0x291611a814e9423) (w 0x1bd427b858714e5 0x285450883c509fa 0x13dc28d84fd0dea 0x30c3ba8a6b0a3a))))) (q (q (q (q (w 0x25fc46f84e30da6 0x1dac3b387770eda 0x1bd41c286268187 0x1d8c2fd81d10b9e) (w 0xb0c165854714aa 0x1ac42d685a90592 0x148428f845908c2 0xb0c52a451d8bd6)) (q (w 0x10fc34583ce92ff 0x137c28c86690882 0x19a60eb86d2879f 0x132c26280ed093d) (w 0x29ce1e083d7142b 0x10cc2d988df0186 0x68c009848e957b 0x1bd438881570342))) (q (q (w 0x118435881e103be 0x1cb43b781b30a46 0xf5c2a5853c891f 0x1b4c2478abc9587) (w 0x1ddc26f84db09c6 0x2a8c2be851c891f 0x1dcc3bb85eb091e 0x149c2dc448f9516)) (q (w 0x2af624184f08a3b 0x1b4a544ca89091d 0x1ac40f081e51396 0x6cc292845908c2) (w 0x15f42978ac30186 0x1ddc2f585b30866 0x2b2e1e08aa69397 0x2b7e0d98ad98186)))) (q (q (q (w 0x118435881e115b1 0x2b662198adf0a4a 0x26562d68995135d 0x149422c84610d62) (w 0x272c56c86d31402 0x26be3bb85eb0b66 0x15ec2be8ac70ee1 0x1b4a4e5c72d0eca)) (q (w 0x118435881e1132a 0x30c0d9852508b2 0xf2434389cb1596 0x122425e84bb0796) (w 0x1d943b789af0ed2 0x1ddc2f585b30866 0x1bd427c84fb09ee 0x2a2c3b9848f09fa))) (q (q (w 0xf0456449959512 0x15f455386250c56 0x1bd44ca85970ee2 0x1dcc24784f709fa) (w 0x123e21985b31516 0x1c424cac3d70a79 0x49c27886271372 0x131426584830b7e)) (q (w 0x26e61eb84ca935f 0x2b0a4e5c3bf1425 0x15f43b84a898a5a 0xfbc2d44a8b946a) (w 0x284c4d78ac787e2 0x298c0d980c3077e 0x28d43b887750866 0x2ac454584e30da6)))))) (q (q (q (q (q (w 0x30e3bb848f11be 0x26be2d683f50b55 0x1c4451ac1270995 0x2ad456389af1412) (w 0x298e24984c89413 0x30e3bb8a3d0185 0x275a558c3e31091 0xb2c2d749d78186)) (q (w 0x1dd45458ab49593 0x2ad64eb8773091e 0x1d8c3008a0912d9 0x26bc2d482cb0a8e) (w 0x116423086b10eee 0x1dd455a85210a3e 0x30c4eb87731516 0x26c24b6caa3091e))) (q (q (w 0x4c22249b193ae 0x264c4ebc3cb097e 0x147c025845d08b6 0x165c20084f30aca) (w 0x1dbc2bd89b10ee2 0x25b43b484350e5a 0x14b450949b18186 0x1dd4219872f077e)) (q (w 0x159a504c4350906 0x193c025820b8416 0x1a0c44d869b13ae 0x13cc28f845d08b6) (w 0x28243b885970802 0x10d424584851362 0x1d943b7896d0ed2 0x28f4061848f0e5a)))) (q (q (q (w 0x20a43b840c38eee 0x165c20083ce886b 0x29b43b9857d0ee2 0x13ec3b2876f09aa) (w 0x14b42b843cf89f2 0xd4c0b282de88b7 0xcbc0fe825f06ae 0x8741d083a3066a)) (q (w 0xe143b0876314aa 0x26ec1b183870706 0x13dc39683cf0c56 0x123c28d84fd0dea) (w 0x137c1de86790d06 0x13ec3b2876f0eee 0x1ddc51e80c309f2 0x180417e85d282cb))) (q (q (w 0xb7e24985c684bf 0x165c5358a890ee1 0x123c3ba84330c82 0x177416f42fd9522) (w 0x97e12f85fa85bf 0xf3e25d84e5102d 0x151c3ba8a050869 0xf241de869f04be)) (q (w 0x1d943b783cf078e 0x29fa12fc4f909f6 0x19042cb87710a5a 0x1dcc3ba843313f6) (w 0x59417e876904be 0x30e0618777091e 0x17220b2c3d70a85 0x28f4061425f8bbe))))) (q (q (q (q (w 0x7444e140c38eee 0xdec00642fd8376 0xf3e2a6897e8793 0x1daa21ac2cb0761) (w 0xac10d40c38186 0x12161eb84c488bb 0x1cba245c1c70741 0x88c10d448f890a)) (q (w 0x174e132825289cb 0xe2c3b1882b1391 0xc1c17545fb8ec2 0x15141f8853e8cf3) (w 0x26c622f852492db 0x26bc2ef85591575 0x15f4495886d0c56 0x270e22c845f0ee6))) (q (q (w 0x2726134806104ad 0x15f44dd89c30a25 0x1ddc2198ac50ed6 0x1dd430d87610ed2) (w 0x1dac30b87710c26 0x186c2fd49c38186 0x1dac4e1877308be 0x2b022fdc0c311be)) (q (w 0x270e2be892b0b7e 0x1c4422c81c714a5 0xe4c3b189170a26 0x1ddc55f857d0716) (w 0x186c3b088df0ed2 0x30c3b586170ee2 0x284a289c5fb09ee 0x17ee296845b083e)))) (q (q (q (w 0xbba48bc3e30995 0x2b1c26249d78606 0x55450d4a098afa 0x1dd424787709437) (w 0x29ac4e18a6494d7 0x1dd430b87710a26 0x1dac30d87610c26 0x17224e1c4330186)) (q (w 0x2954535c5df05ca 0x20a450985530b0a 0x2a2e1df852d07ae 0x1d8428984331386) (w 0x1dc430987750c36 0x270e061876b0c2e 0x284c1bc85bf0c4d 0xefc1e08a090a06))) (q (q (w 0x1d82504c57d158a 0x185c3b8861b14ca 0x282454586130eea 0x1dc430d87610866) (w 0x1dac30987750c2e 0x30e4e185130186 0x144e094812311a5 0x270e208800b0939)) (q (w 0x28261e083ef1429 0x2a9a51eca3d0c81 0x3840814a658b0e 0x1db2545c14f02a2) (w 0x4b448b40c38186 0x2a8e22f85229523 0x295455ac22b0c19 0x18ac2d585e304d6))))))) (q (q (q (q (q (q (w 0x2aee2be892b0a92 0x1892017c02f0435 0xbc29e4abf8b0e 0x2b064f5802f8a7e) (w 0x16a4115897f08f5 0x15fc2b8497f8b56 0x2b2e2aa83c4958b 0x265256cc54f0a79)) (q (w 0x276431549958a9e 0x2b861a2860c95bf 0x2b02571c2250435 0xddc3154ae58a92) (w 0xdcc3144ae78b0a 0x29a43ba4ae98bc6 0x2bae1c3862a94d3 0xff45544aed8b0a))) (q (q (w 0x1d8c0ec852295df 0x295423b82c10d62 0x8ac22c842512fe 0x16a427b860d0bc6) (w 0x2aec2a489d30b56 0x30c3b684330afa 0x2a543ba876b1532 0x2ad42d5497f8eea)) (q (w 0x53a54cc57d0aae 0x178c52a4ab58072 0x19a633487629577 0x1daa578c5931181) (w 0x25fc3b88775159a 0x29524bfc775152a 0x1dd2566c385070e 0x2b6c3884a95952a)))) (q (q (q (w 0x2bd62c6862a95e7 0x13f437a8acd0c51 0x2bb437a4af789ee 0x16b257cc4f709fa) (w 0x17ec4f74afb88b2 0x181457ec54f130a 0x30c4bf85d70866 0x28ae0eb8a2a95ff)) (q (w 0x1da22d8c2c30b61 0x7443b14b0193da 0x2b3452a86f50702 0x25a44b94b038612) (w 0x189c2bd842b078a 0x153c2918b030c52 0x100431a863b08be 0x175c30289770c12))) (q (q (w 0x1dc446080c312fe 0x30c4bf85d70c0a 0x25fc2eb897715ee 0x230657f876d0186) (w 0xf124b4c1051459 0x23043b54aff884a 0x176c17285ca9183 0x29bc19f8668960b)) (q (w 0x1c4066466994aa 0x185c57e8770960f 0x19042eb86050ed6 0x181457888c10866) (w 0x30e061897f0bae 0x171a460c5890c4d 0x14b44ca48af915e 0x1d561fe875492ff))))) (q (q (q (q (w 0x13ba578c407110d 0x236a3aac4bb0eaa 0xf7429e4afd8a92 0x2c2e24484ba9613) (w 0x28de03d894b146d 0xf32586c4070789 0x196c202868d0776 0x9a412943bb81b6)) (q (w 0x2c3e2f28608880b 0x199615586650ce5 0x940d78513025d 0xf142658455092a) (w 0x19ce5108a7307ba 0x20ce1ef88330995 0x19ca588c4ff152d 0x19ce5788887081a))) (q (q (w 0x19cc2978afd1611 0x19ce061876714d2 0xf12578c09308ad 0x12a454b4b138956) (w 0x26404988d2952f 0x2c544f38456962b 0x12ac24a89d311d2 0x28841ee8483142a)) (q (w 0x2a5433987750c26 0x1752339c0c30ece 0xbe62db85bd05f2 0x189a4f3c5e10789) (w 0x19a45818b178b0a 0x1a6c29482f88cd3 0xbe61de86830d3e 0xeea1dec9d50ec5)))) (q (q (q (w 0x13425d84bd0036 0x181453e8ac0809b 0x105458883c50a9e 0x134c26786f505f2) (w 0x13bc278804d141a 0x17dc39687650ede 0x1dd42af84890c26 0x30c54a86730ed2)) (q (w 0x2bf4560404d8eda 0x2a54534804d0a5e 0xbe626b89a6809b 0xf121ddc02715c5) (w 0x1343b54415953a 0x20cc5408454809b 0xf32339c3dd110e 0x6e25e84bb0036))) (q (q (w 0x132a341c4890ea9 0x28841ee867301da 0x1da446f86828ce7 0x1ddc2f5876d0ce6) (w 0x184c0618767009a 0x6bc46146838eea 0x1cb603d81050d3f 0x125458a8aef08ad)) (q (w 0xf742418a1511d2 0x230e3b587751442 0x116446188df0a3d 0x1db406187670d06) (w 0x24aa341c76b009a 0x285425488c38956 0x30c3b383dd1442 0xf041e88a14934f)))))) (q (q (q (q (q (w 0x29a602c8452941b 0x1d52540c40d0af2 0x1da446f848913a2 0x1dac3098683134e) (w 0x1343bb85eb0eda 0x1a0e06187670eea 0x285424a8b1511d1 0x1b4a4d3c3dd1442)) (q (w 0x144e27184cb0a26 0x234a54ec4071589 0x1d9a562ca811066 0x1db2577c0c30ce6) (w 0x2bbe57784590a3e 0x2bbc28980050435 0xf7458485450452 0x14bc02687770eda))) (q (q (w 0x2bf606187670d06 0x1d9c3b886110ea9 0x17ac3b584890186 0x9c10d475593a2) (w 0x14f422a822913a3 0x3e407a4b038a8a 0x1dd43aa87689633 0x1ddc3b68afd11be)) (q (w 0x2952026c683009a 0x140a341c38106fa 0xa9c32e47558782 0x125c1e242a38546) (w 0xf841e988d30e5e 0x277e4ef876295fb 0x26141e2840708b5 0x2c6e296897f05be)))) (q (q (q (w 0x148430489770cd1 0x109c56d46698bae 0x11c452683c495b7 0x27c433986b108da) (w 0xe2c1c989de963b 0x17d43348a4293bf 0x1daa334c76b0ebe 0x19a43b44b1f8eba)) (q (w 0x1343b6877715de 0x12641fa8ac48cd3 0x14b424788291062 0x185c51e448f87ba) (w 0x123c3b888db0ed6 0x13433485f7147b 0x15c2562c0c30ece 0xf4c57e8985080e))) (q (q (w 0x147c22c8a811606 0x290c06187670a5a 0x2b143b585f710a2 0x19a602686690eda) (w 0x19cc22c8b1d0a45 0x2a8655084f0958b 0x171a577c40d08a5 0x27ba581c4930bb2)) (q (w 0x26044c288af0952 0x175c2a7852d1636 0x175c30280c30ece 0x1d9a590c777009a) (w 0x1343b680c3158a 0x1dc24f6c9ed0ed2 0x27b459088db163e 0x17dc51e88de8ee3))))) (q (q (q (q (w 0x208a4f6c0c30ece 0x27b43b84823880e 0x19a6026876d0cd2 0x246a3b8c407089d) (w 0x11bc4ae491b88d6 0x27b624c84c892bb 0x274a51ec0eb10d1 0x9ac3134ac58bae)) (q (w 0x2b143bb4b1f8b5a 0x1512590c669009a 0x1152591c8d3004e 0x28e61ee88871472) (w 0x246a592c1191451 0x2c9e51086730926 0x2bf424b8b2308a9 0x14b454e8a81078a))) (q (q (w 0x15344c44a818e5e 0x16c289852095fb 0x1d9c591c455089e 0x30c3b383dd0186) (w 0x13fc3144b29938a 0x17dc59489e89657 0x2c5424c84c69653 0x11cc1ee8b2d88aa)) (q (w 0x1c442c38ad6965f 0x11cc22a809b1476 0x16b42ef83ce95af 0x11cc2c38ab90b52) (w 0xc0c59543cf91be 0xb2417e8a550dea 0x14d42d485af0b12 0x2a0c2ee85cb0b8e)))) (q (q (q (w 0x2b5c1e383cf078a 0x2a04597876911be 0x1ac43af84730bde 0x2ca450089f10da6) (w 0xbf606187670bee 0xbf423783d11645 0x17dc4f480c30ece 0x27a62be89ae879f)) (q (w 0x1ac4472c03b11c9 0xf3c50089f10da6 0x1d9c3348b2105fa 0x136026876d0186) (w 0x181217ec41f12c1 0x2a5c45743cf8a9e 0x21442eb852d0b8e 0x214641d86728cd3))) (q (q (w 0x2882540c5491611 0x2a0e1ee84cb01da 0x30c3b388510ed1 0x88c2a148518eda) (w 0x2b342a685ab152f 0x94a55cc57d0c56 0x26ec2b88573081a 0x144a4ddc57d15f2)) (q (w 0x2c4422b8777081a 0x19cc50a8ab9134e 0x13f437a876d07ba 0x13427b876d0ed6) (w 0x1172289c0c30ece 0x117629e84cb0452 0x14bc4d3c3dd0a8a 0x1d9c3b488510a26))))))))) (q (q (q (q (q (q (q (q (w 0x1a0400d45138186 0x1d943b788519136 0x2ae624485f10186 0x13ec55c84670a49) (w 0x1dac289877309f2 0x2ae63b6804d0eea 0x281e1b18383140d 0x2146292846710a1)) (q (w 0x26ec56bca7d1255 0x13430984f71572 0x144c24485f10eda 0x30c3b3876b0eea) (w 0x152441c853c9573 0x29961e18a649623 0x13dc53288391475 0x1343098a331622))) (q (q (w 0x1dac2448ab90a5e 0x1d9c28987750be2 0x162452a4ab98186 0x2bdc1e2862b0bce) (w 0x13dc2a6854b159a 0x2ae2588c4fd0dea 0x183255cc76d1076 0x2bda590c551068e)) (q (w 0x28ca591caf91576 0x14bc56085490c26 0x1343ba8b211646 0x237c26b86d30eda) (w 0x144c25b85f11572 0x144e3ba876d0ed6 0x123a519c3d315b1 0x8a452a448f9636)))) (q (q (q (w 0xf4c4b683070a7a 0x14b439785cd0b8e 0x27bc51989849573 0x120c4284ad98a5a) (w 0x123c3b486691572 0x1dbc29689bb0ee6 0x13ec06187670eca 0x1dac0268af909f2)) (q (w 0x21b2334c5130eda 0x2b34397855908de 0x15f4495862b0b7e 0x13f437a84f71376) (w 0x28dc4a58af28e5f 0x221c22a83bf0842 0x1dbe1ee876b1472 0x86c3bb85bf12e9))) (q (q (w 0xfd420185ef1612 0x104c1e2875f000a 0xf12428c493083a 0x252c431871115b6) (w 0x214422b872d146e 0x288424984990ede 0x30c3b383dd0ed6 0x1cb658085130cd2)) (q (w 0xf142ee8a070c51 0x28ec2d783d3052e 0x1bd427b80c30ece 0x290c4fd8b1109fa) (w 0x1dac28986690e5a 0x1db441d876d009a 0x175c4bb8af68cd3 0x2b6424788de8e5b))))) (q (q (q (q (w 0x1894102858e891f 0x100c58485bf0436 0x104c1e2800507ea 0x1a7a3b7c493083a) (w 0x4143b7845700f6 0xf743398a210996 0x13dc2898669091e 0x30c3b3876d009a)) (q (w 0x1dac39688df164e 0x1db4334804d0a26 0x1da2247c0c30ece 0x2782289c5f10ce6) (w 0x12f2334cb151296 0x122441c469f8912 0x19cc334876908aa 0x144c3b5804d0a36))) (q (q (w 0x1d9c3b6848f0eea 0x2c2c3b446698186 0x144c22a83c707ba 0x19ce05b81488a27) (w 0x3dc0ca819b01d2 0x1c441c181c10da6 0x144c4ea809b0ec6 0x13dc06187670cd2)) (q (w 0x1bd4247851b0366 0x1db4026876b09fa 0x1db424789fd0eea 0x66c033817e8a27) (w 0x1d8c07e8383032a 0x6740e081c70da6 0xf7451a46698366 0x16ec2e784b48e5b)))) (q (q (q (w 0x1cb43b484a10912 0x19a416e80fd0e22 0x277c3af86d30ec2 0x2a543ba86131402) (w 0x11b423883c509ee 0x1dac27e86f50a26 0x1d9c3b6848f009a 0x5ac0d844b58186)) (q (w 0x41450b83970cd3 0x12f450b83bd0e5b 0x1b4c51387690912 0x6cc25a8a0113be) (w 0xf1454a87750a36 0x1bd4289846d08e2 0x123c026876b09fa 0xef606187670eda))) (q (q (w 0x12d63b6848f13fa 0x34c067822d1599 0x144e4ac8067032e 0xf123b0cb1d1601) (w 0x2cb423684711422 0x1cb425f476f87ba 0x144c1e383e111a6 0x277c28d81b308aa)) (q (w 0x2804369876f0ed2 0x13427b876d091e 0x163a28dc0c30ece 0x18943148985070e) (w 0x11b423883c50bba 0x9d455c858e8e5b 0x6540cd80f1085e 0x1d8c07b83830c56)))))) (q (q (q (q (q (w 0x1b4c28d89d5162a 0x123c3b081b31402 0x1db427e86f50e5a 0x30c3b3804d09ee) (w 0x1dac24784b513fa 0x27ec3b544b58eda 0x114c28984128a37 0x1d8c5888ac88a27)) (q (w 0x1cbc28d851313aa 0x27c43588473077a 0x1dac27e86f5096a 0x6cc27b80c30ece) (w 0x1363b6804d091e 0x30e1e884990989 0xef62f8810d0d3d 0xb82247c37b0321))) (q (q (w 0x178c30444b58cee 0x18a42c389e68a27 0x15542ab86830c56 0x29542f1860e8a37) (w 0x16bc2c482c714de 0xb0455d46778b52 0x1ac634185ad0c4e 0x18742c48a6f0c11)) (q (w 0x19dc2ab851b0d62 0x19143bb864d0ec6 0xf1233bc6490ee6 0x1a0c2128627095e) (w 0xfd42d085570a36 0x29542f186268a37 0x16ac4c482c10d06 0x1624537860c8d07)))) (q (q (q (w 0x1d8c33b851b0d06 0x1dcc32287770c9a 0x1c3a28dc76d0c92 0x177c314467782b2) (w 0x1ac62ef86268d07 0x13237ac5a10c49 0xd0c306404d8a36 0x1c3e13786268a37)) (q (w 0x148a396c42300ed 0x14b4418472f83aa 0xac07681f48ec3 0x1dbe1ef84ca8ec7) (w 0x1dce27e83790ded 0x1dfa3bbc6170f11 0x1cca41cc7890b2e 0x15dc3c4483b82d6))) (q (q (w 0x234e19c878e90a3 0x148a46fc1270da9 0x138c46f494b89fa 0x15e246fc78f112e) (w 0x11b420949758a5a 0x5b441d498588ae 0x262604682869077 0x26ee3bf808d0345)) (q (w 0x2ada4eac29f0745 0x13fc4a649df89fa 0x22e623a88b8929b 0x2786007800d0e65) (w 0xa46013829109c9 0x28ba272c2930b59 0x244f049f189fa 0x27ee1ca871293c3))))) (q (q (q (q (w 0x1de24fec1630d5d 0x28422b4a019452 0x285e1b18356940f 0x18a251bc3030c51) (w 0x85429f4a43870a 0x2a562bd8afa94df 0x104a55bc0a708a9 0x5bc0ca4ab9883a)) (q (w 0x8b44c54abb86f2 0x66a564c0cf01a6 0x72071c19701c6 0x7606b823507f2) (w 0x2b36135826f0c55 0x2b6604c80930e65 0x2b6e17285db0b91 0x1a7a579c26b0b59))) (q (q (w 0x9c403b469f8be2 0x13ca57bc193032a 0x25643994af98802 0xd044f04afb81d2) (w 0x14440d14b018676 0x73c3774b1182ae 0x2c7605484529637 0x1152591c23f0ac5)) (q (w 0xa221efc3df0132 0x149c2b34b27841a 0x2cae237844e9653 0x2cb61d183630c4d) (w 0xd84597c30705dd 0x13143b184ca9663 0x243e48785449667 0x11ea59ac23f0acd)))) (q (q (q (w 0x4b43a64b37883a 0x2cee07581f89673 0x2cf62e686790b8d 0x240a55ccab908a9) (w 0xe5442b4b3f84c2 0x4b409587489683 0x1514114821a9687 0xf742654b458a7a)) (q (w 0x2d2642688ff168f 0xff42068b350fdd 0x6bc5a284570a4e 0x1e645a4812d1686) (w 0x18e431f83dd0726 0x1dac42688ff10ae 0x5b40d8476b9682 0x2d2e0eb86e09693))) (q (q (w 0xd5c5a6c23f0ff1 0x2d4607b814a969f 0x149c24184991269 0x18f41ee8b45133e) (w 0x1e145a088ff0c72 0x1dac28283930f36 0x213442b812b000e 0x2acc256814a8c7b)) (q (w 0x1d341ee8970926b 0x213447f88570ede 0x2d4e31e876b0a0a 0x2d5642683dd11fd) (w 0x1fe411f8b291689 0x2d5422b83fd081a 0x22245a9812d0e9a 0x1db41c9879b0c7a))))))) (q (q (q (q (q (q (w 0x23fc426876b0a0a 0x2d0442b86390c7e 0x18f65a6879a8c73 0x183231fc0a311d5) (w 0xa4265476b87ea 0x22261eb8b448edb 0x10162bc84050ae1 0x1b42594c9b90789)) (q (w 0x15125a0c6df0256 0x22541d24b4d87ba 0x2d561eb83c496a7 0x140a5abc3dd1689) (w 0x2d6631486270856 0x18e631c81a910ad 0x132a42bc29f1449 0x150a31cc3dd0c72))) (q (q (w 0xf742a1486190c2 0x2d6e1f884ca944b 0xd4a31cc63911fd 0xa42a248ff847e) (w 0x11342024b5d804e 0x2d86199831c96bf 0x2d8e002800b0261 0x251231cc6391099)) (q (w 0x152429f484d87aa 0x2d9614e83a2928b 0x16a25b3c5e10c11 0xddc3134b698aaa) (w 0x21a418087590b0a 0x171c079860912ee 0x15e25b5c5d70b92 0x1ab25b6c5730842)))) (q (q (q (w 0x1aea5b7c083011a 0x2dc65b7871b00fe 0x26c2463c8c70099 0x2340d249b18c92) (w 0x1c5c0e286b696e7 0x17d417c4b758f5e 0x1c6c0aa86fc85f3 0x16042b94b778f2a)) (q (w 0x1e0c2fa87dc96f3 0x35c42e8b7496f7 0xfd43054b7d8366 0x1ea4046871696ff) (w 0x3400486849703 0x3400487369707 0x12a424f4b85801e 0x24006867c970f))) (q (q (w 0x12bc2f44b89801e 0x3c39d4b8b8c4e 0xd2a5c6c009001a 0x148a5c7c2250602) (w 0x25b41f24b9188c2 0x2e5629685449727 0x2b9a5cbc52d0a7d 0x2e2e1bb85851716)) (q (w 0x17a25ccc4a90939 0xdc0a449499292 0x2e762c285729737 0x120c5174b9f848a) (w 0x118423487d69743 0x1c3427186ca9747 0x1fd427186e0974b 0x1e6c27e86f8974f))))) (q (q (q (q (w 0x2eae2be85aa9753 0x1e25d6c5d70c4d 0x2ebe06680d50852 0x158a5d8c42b0b1d) (w 0x2ec43144bb38a4e 0x27340974bb18c4e 0x24433e4bb58992 0x168423c4bb7812e)) (q (w 0x2bfa5dcc42707ea 0x16042bb4aff895e 0x2de61228b789777 0x11fa5dec3870c4d) (w 0x11ea23ec47d077e 0x26433e447f8786 0xfbc46c4bbf8126 0x2f062ac853f0a7a))) (q (q (w 0x2f0e16182c91711 0x1c7a5e2c03b0291 0xec25e3c7290c26 0xe925e4c2250446) (w 0x2a944954bcb8c9a 0x2bfc3154aa58afa 0x15242d54aff8c4e 0x7643268522979b)) (q (w 0x18e422c82c10e2e 0x26bc23b86ad0e42 0x2f3e2c4862b09ee 0x16245e7826b135d) (w 0x19340e8894a979f 0x1c5c31c87210e3e 0x2bfc1c383810dde 0x252e2c48459179e)))) (q (q (q (w 0x189a538c61b14e1 0x19025e7c5e306e6 0x178c4e94bd18c9a 0x2f5631c8a2a97a7) (w 0xe825ebc5e30c09 0x14bc29f4bd98c9a 0x18342eb822517b7 0x2f762ab8a9912ee)) (q (w 0x1c4a5e9cbd31712 0x15f43134bdf8be6 0x2f8e24485bc97c3 0x181a5f2cb71050d) (w 0x178c3124be78686 0x2fae200871e97d3 0x287a5f6c4770789 0x287e456845b00c2))) (q (q (w 0x14fa5f7c52d16d5 0x160c22d4bf18aa2 0x16543204bf3880e 0x186c2be87270c86) (w 0x271c12787150e22 0x19f4206845b0af2 0x26d424b871f10fe 0x2fcc1e289bf0a5a)) (q (w 0xf4c5f7872b113a 0x125e29683dd07c2 0xf92416c50f1059 0x8544b689bf8992) (w 0x125c2968b8904a6 0xfc44df49c780c2 0x271c1028245005e 0x1c07982e701d6)))))) (q (q (q (q (q (w 0xbaa1f8c4970a5a 0x10441e188af0bbe 0x1841f8867d07c6 0x18aa1f8c52d092e) (w 0x125c1f8835f0bf6 0x1c24e435f8ada 0x126433e43f187ca 0x272c1f849bf87c6)) (q (w 0xd7c2e689b5137e 0x125c296856d00c2 0x3445b7844486bf 0x10441fe891f00aa) (w 0x2e2411182150e22 0xc1c2be85851142 0x5ec4e185c70b9a 0xfbc1eb83f312da))) (q (q (w 0x125c38d83c70782 0x14b41af8b6d0ae6 0x1416f83e482f7 0x2db40bd83c50822) (w 0x5ee24b852d06be 0x116c4ec852d05bd 0x2794366435f82f6 0x8cc24184ad029a)) (q (w 0x15f42ee855d0b8e 0xf94011802d13b2 0xd7c38e889d13e6 0xf1c296871f0a1e) (w 0x116c39584970e36 0xa5c068435f82f6 0x166c145828516e2 0x247c12780530e22)))) (q (q (q (w 0x5ec2bc82370e36 0x83424b83f307de 0xfc6296835f12da 0x39c0a689190d99) (w 0x101417485cd0ec6 0x190c11282150e26 0x15f42ef87271712 0x14b42bc845b04d2)) (q (w 0xfc433e88af0b9e 0xfcc4b6871d113a 0xd7c1e083d707b6 0x5ee296872b02f6) (w 0x5ea1afc0f305d5 0x93c5a2417b97de 0xf6e0bd852d000a 0xb9433e821904a5))) (q (q (w 0x177c2e385c901e6 0x8a41348b8907e3 0x5ec414852d0a8a 0x8241f8449787b6) (w 0xf6c0bd852d0a8a 0xbac0038b4487e3 0x246627b862a913b 0x125c22d83fd09de)) (q (w 0x126443f848304ca 0x22742e6871f0c36 0x2e241248715048a 0x14b42a2822907e2) (w 0x16b24dfc17b1052 0x24b4356494b9296 0xfe433e8b5d01a2 0x15744df859507ea))))) (q (q (q (q (w 0x17242eb894b0e4e 0x9141248711113a 0xfc45c4826304ce 0x83411b83db092e) (w 0x20a429685450452 0x2d84366426782f6 0x9e45a2802b029a 0xf6e3898545041a)) (q (w 0x1c7c38d88a11059 0x1c4410c867d081a 0xc1444f871507b6 0x172416b82e50602) (w 0x2e2432183f90bbe 0x161439587270aba 0x15141148bef0afa 0x15cc2bc817b1052))) (q (q (w 0xf121edc52d04ce 0x16145c443f18a9e 0x151411482e7092f 0x99c2b9817b1052) (w 0x125a1edc3db0a5a 0x15cc1ed85c90bbe 0x20a42a2822904ce 0x5fa0bdc52d02f6)) (q (w 0x274229426780be 0x2b4c1c3862c87b7 0x190e1fa855c892f 0x1c4626a84d90dc5) (w 0x1c4437684d70ffd 0x1f7c27186de8e23 0x170c07982f0905b 0x20b43f442f1860e)))) (q (q (q (w 0x13f4538482d8e22 0xdfc1bd8b88913b 0x10be2178076925b 0x6540cd862b00a2) (w 0xb1c1608b889297 0x171c0758678937f 0x19e64da84930992 0x270e1a1833d1711)) (q (w 0x20624e3c17b0e51 0x27e24e5c3bf0826 0xfcc01f49d9836a 0x1ab40ec872093cb) (w 0x3140a8485d90ba 0x2d862ef8a4293f3 0x54400f80c915f5 0xec44fc81910296))) (q (q (w 0xb1c16089e095f7 0x1dfc211845296df 0x1ec0468979019e 0x160c3154bf38ebe) (w 0x2fde0aa81a297eb 0x1dfc162898b08a9 0x1ec046897917e6 0x1c4c1c6875f075e)) (q (w 0x117c3bf4bf3871e 0x11b43bf4bf98f16 0x2fee3af808d12f2 0xa1c11b823f10a1) (w 0x2fec2ca841d084e 0xafc24048518ebe 0x21441e285e513c2 0xa5c1fa85a70f16)))))))) (q (q (q (q (q (q (q (w 0x1de41c78713071a 0x183411786090716 0x2fdc37b44818756 0x25e4359819b038a) (w 0x12cc4f082bf04da 0x1bda428c4af0bca 0x54c0aa8bf7832e 0x71413681a317f7)) (q (w 0x2ff64bc86b305a2 0x2ff40e284691431 0xfc250cc2bf0d66 0x1c4c1c683a910a2) (w 0x18241c58779071e 0x18e41d5860d045e 0x2dba428c3af0f0a 0x213c3c14b6f8bc6))) (q (q (w 0x4144ce86f697fb 0x2fcc3bf814b15f6 0x1d7c1d48bfd011a 0x824168831310a2) (w 0x120431c8b6f045e 0xeac304860d075e 0xe3c389838b0ef2 0x2340d34481871a)) (q (w 0x644082877f02a6 0x1b54039814b15f6 0x12040dd81c10dee 0xea4104831305a2) (w 0x1e145b7822f10a2 0x182430683af0c72 0x1d7c1c787130756 0x28644f04481871a)))) (q (q (q (w 0x2dbc3c586490902 0x183411786390f0a 0xea41d583af0c12 0x1de41c78713071a) (w 0x13dc5fb44818716 0x148c032815302aa 0x2782032c0b50346 0x1de205ac2bf058a)) (q (w 0x1c4c4bc838b17fa 0x214605a838d071e 0x150a50cc4270aed 0x7143c24b6f964e) (w 0xe3c389885117ef 0x1e0a428c0b50d66 0x2a3436a4bff8a22 0x7c01f4a8d8f02))) (q (q (w 0x300e0aa83549803 0x1e02602c0fb02a1 0x301e082810d10c6 0x1e0a604c08d0efd) (w 0x53c36a4c0b82c6 0x301e1fb8105180e 0x6ec36a8c050ded 0xfdc60381a10382)) (q (w 0x278c37b4c0d97fe 0x11646058c0d15a6 0x21441c587790756 0xebc1c7871317fe) (w 0x120445f878509ee 0x3036229877e93c7 0x13243bf82fd08a5 0x68c082807b011a))))) (q (q (q (q (w 0x2346064c0f8342 0x1c4c1c6875f00f6 0xb2c3594c0d871e 0x148c55184610f16) (w 0x148460788969823 0x1c4c5ff838d0ebe 0x22fc3c284f7071e 0x2b62607c9e30902)) (q (w 0x131426588c501da 0x1dfc1e8883308aa 0xe342908c11112e 0x13dc1c7871317fe) (w 0x278c24088bf0f0a 0xe2c3bc8c0b181e 0x69a4f1c38f0e26 0x2340a9814b020a))) (q (q (w 0x2bec4fc877f0322 0x1acc36a86f701f6 0x278c0e281c10376 0x1d7c1d483ab0f0a) (w 0x1c4c5ff8851071a 0x30024f1c3af071e 0x30140cd814b13f2 0x2c7257dc20701f6)) (q (w 0x273e1c7838d139e 0x1cb4133c0e304cd 0x1abc3bf8959139e 0xe3c389838b0d66) (w 0x2c760a987850412 0x3fc1e28bf30345 0x1e1436a81530382 0xe3c3898bff10a2)))) (q (q (q (w 0x1a1c042865a97e7 0x119c08381090346 0x148429281a10836 0x179c5214c0f8382) (w 0xf142518c0e9823 0x1e2c5f9819b00e6 0x1df40a98b1d0596 0xe343af87870e62)) (q (w 0x2bec36a84e3117e 0xe3c3898bff10a2 0x278c3c283ab0752 0x128e240878f075e) (w 0x1acc3c189fd0efd 0x108c039806f139e 0x6540cb80ff078a 0xe2c3bc83a90946))) (q (q (w 0xe3c3898bff10a2 0x3fe1d789e30f0a 0x2ffc0a584c91519 0xea418986288947) (w 0xe3c3898bff10a2 0x30345fe49fd93c6 0x18a42f383c50842 0x3fc37b81bb0c56)) (q (w 0x21441c587790752 0x1e141c7871317fe 0x126c25140ff93c6 0x2343bf845507a2) (w 0x6840d1810500f6 0x3fc1e0838d0ebe 0x18a42ef81bb02aa 0x1c4c5ff88510f0a)))))) (q (q (q (q (q (w 0x278c1d783ab071e 0x126e1c587790752 0x11541e8897d0f01 0x27e436a81c11376) (w 0x54c02880770172 0x126c37b81950336 0xe343af83a90756 0x1c4c5ff88510412)) (q (w 0xebc4f18785071e 0x3fe4fe80ff077e 0x18a424dc5e70789 0x301c251c62b084e) (w 0xeac0638bfb034e 0x21441c587790752 0x3fc4f183af17fe 0x1c4c1c6875f011a))) (q (q (w 0x2fdc389497d871e 0x302c4cd49bb871e 0x25f435989bb0d66 0xe3c389838b0ef2) (w 0x21662cc885892fb 0x26ec3c288bf00c9 0x1de41d482970d66 0x1c4c5ff84810716)) (q (w 0x3fc22c83af071e 0x120623884a280cb 0x2ffc42883a900ca 0x3fc4f1838f0e26) (w 0x25e2032c97d0efe 0x25f43bf80650902 0x2ffc42889e301fe 0xe341c783a90e26)))) (q (q (q (w 0xda40e883a280cb 0xea619f8c0481ff 0x120609081250e65 0x2e1a251c26f0a55) (w 0x154396452b81e2 0x214604e8b148e5b 0x2efa42ec85d16e9 0x3c3ac49798136)) (q (w 0x25f62378b688eb3 0x265a4ddc50d0d3d 0x144442749978a1e 0x278e2f88b0a909f) (w 0x26c228ac51514bd 0x192455149b18a12 0x27f61048b8a93f3 0x1d4252fc6191645))) (q (q (w 0xedc34847518a0e 0x2a360ce8b7c8d23 0x280a536c64914d9 0x191451f4a038a2e) (w 0x2a8e28684f4947f 0x14921dec5110779 0x191c52945118c8a 0x243e2f7890e95f7)) (q (w 0x2ba585c5050a41 0x2842056c0ad000a 0x141c17c40af89fe 0x141e28689e285f3) (w 0x297a286c50913f1 0x14144ef49e38b32 0x215e325885693bf 0x29b24ccc5971331))))) (q (q (q (q (w 0x143c50245098a12 0x280e2c98a0293f3 0x20f2502c1d7147d 0x17c45424a118c96) (w 0x297e134858e947f 0x2972536c0251559 0x10742084a5d800a 0x114c1fe8aa2950b)) (q (w 0x2c560e586fa955b 0x2c7629f896d0ab9 0x15cc2b8806104a5 0x184131825296d3) (w 0x21325bac8ad08b6 0x118c3e8484d8146 0x122455144638d82 0x294050867c9547))) (q (q (w 0x340078698814b 0x2e4c2a24b7d8012 0x2e2e25584c8970f 0x23025c9c3f90081) (w 0x7ea5dfc5891292 0x2fce004800d001e 0x196a5fbc00f03e9 0x252431341098212)) (q (w 0x2af655e85ca97f7 0x1c925fec2a10d59 0x18325ffc72902f6 0x2fca603c3430aa2) (w 0x2f9e3038be7067a 0x2d02605c3490c11 0x1b42606c4b7025a 0x303e004800d001e)))) (q (q (q (w 0x1a724c1c9830c51 0x304e007800d0012 0x3056007800903ed 0x3c00680090e81) (w 0x181c30f85aa982f 0x306e2ab860c9833 0x30762c38aff0b59 0xf1260fc5e1078a)) (q (w 0x189c2c38b6796ce 0x307e3068555183e 0x308631385a30c0d 0x213c611c1550e01) (w 0x308460f4c258346 0x309e2a4802e9843 0x30842f182c117e6 0x307e60f8c1b071a))) (q (q (w 0x308616e861511fd 0x308452ac38d14a9 0x2e141b189231826 0x22ac5c181f706de) (w 0x340048bf30eb2 0x307c1be8381001e 0x307c1be838113c2 0x30a603f82889843)) (q (w 0x1faa615c5d70c0d 0xd5a616c7d10802 0x18544774c2f8c32 0x308e0b18c229863) (w 0x308416385571831 0x180c3134c19983e 0x30861d38c18983f 0x308460c86030c51))))))) (q (q (q (q (q (q (w 0x30ce20086a49843 0xe3c4e789c3182e 0xcf41a18345003a 0x1d242098079075a) (w 0x2e1461084f715a6 0x168c2aa85a10716 0x242be8c130b0e 0xd0c2c4800d001e)) (q (w 0x29524e7cc19067a 0x30641a1833d0b12 0x30d613c802e9843 0x16245f989cf1842) (w 0x273e60c8343067a 0x309a610c36f0c4d 0xcf41a18bf304f2 0xd0c19e8a551832))) (q (q (w 0x135c4dd4a559832 0x30e64b089cc986f 0x30642d586031181 0x273c52a83810582) (w 0x1854308879e939f 0x46408586de94ab 0xb742f9831e9833 0x1de411f87889877)) (q (w 0x30fe3228522987b 0x3400780090e99 0x73c0e586a89883 0x65402880769887) (w 0x17cc4944c458336 0x5640b186ee988f 0x312e0ab86f89893 0x306436a810d0f01)))) (q (q (q (w 0x6f40e086c0989b 0x313e0068010837b 0x21625c1c00f1705 0x26dc3734c5180fe) (w 0x314e23985ae936f 0xc8262ac5170889 0x5544ec4c578232 0x2e761248b9c93b3)) (q (w 0x316619681bf0741 0x316e06d82db0645 0x3176091812903ed 0x1fea62fc5e31175) (w 0xa22630c7f90b22 0x692631c59b011a 0x12244b34c6580fe 0x319e2a4860c92cf))) (q (q (w 0x1dc2634c91b10d9 0x251c1e28a9d0a6a 0x1dc648d8c690afa 0x1f9a519ca330789) (w 0x1ed254ec5f30bea 0x1f5240ac951102a 0xb3a4a8c59b0b32 0x8b41674c6b8456)) (q (w 0x305a636c0d3019e 0x1322637c33f068e 0x186c2794c7181d6 0x1f8c2c887e498e7) (w 0x34a63acaed0b12 0x213a63bc27504de 0x1fc38e4c7980f6 0x27d610c89f498f7))))) (q (q (q (q (w 0xe7a63ec96d0789 0x1ec22a4c7f864a 0x320e04c88ea9903 0x84e32b866f0425) (w 0x2e1a337c2451159 0x57c3274c8596ba 0x321e2a4860682bf 0x261a644c2971241)) (q (w 0x2fc2645c7e9112a 0x316436f4bf1842a 0x101c2bb4c8d8f02 0x1f72648c57f191f) (w 0x71c3ef4c939322 0x325e649871c992b 0x32662e689b50939 0x326e2ed833d0c11))) (q (q (w 0xe8264ec1150c9d 0x215432043198632 0x328651487dc993f 0x1d1240fc50b103d) (w 0x13c2651c385070e 0x15345d54ca58d22 0x18ac4d78ad2994f 0x16143374ca98b12)) (q (w 0x32a43f285910fc6 0x32ae33688948cdf 0xa5c1d28cad864a 0x642657c7ab0c9a) (w 0xb40994cb184da 0x32be65787de9967 0x25b24e2c9c50b5d 0xf1465ac2150a5a)))) (q (q (q (w 0x2eb464f4cb78b06 0x248264fc7ab0c96 0x117c61f4cb98c8e 0x175c32887e89977) (w 0x1f7c36f87810b9e 0x18cc1d087aa8ca3 0x100c2d74cbd995a 0x32fe2c383c50ab2)) (q (w 0x16443f18cb515bd 0x1d1410a8cbf0fca 0x18a431585dd0bbe 0x32fe01d80d495bf) (w 0x1f942c88cb50fc5 0x177c30e8745135e 0x32d45d085ca996b 0x13dc56987dd02c6))) (q (q (w 0x32f41b1866f15be 0x1f7a337c7df0c6e 0x32b43d5836317b2 0x2e86323864095bf) (w 0x1f8c5768cb70e89 0x215431c8ba10c32 0x175c2ee85df0fd2 0x2e863d586290c56)) (q (w 0x18744d78c9f0fc9 0x21fc30d8163157a 0x2e8427b8ad30fba 0x1e5c657866f15be) (w 0x175c4bb466f8e3a 0x2b7e6268ca0957b 0x242a5d0c5d71915 0x1eac3cb86ff06d2)))))) (q (q (q (q (q (w 0x18243f486470cde 0x189413983890612 0x2e8433787ab0c52 0x19bc37f87ab06d2) (w 0x193407f43898f2e 0x1f7443f8a7081ff 0x2e8427b85cb0906 0x19bc37f83690712)) (q (w 0x17521c4c7ab0f2e 0x2a7432044a7894e 0x19be3f386150bab 0x324a5d0c64d0fbd) (w 0x1e043f382dd0c2a 0x87c1094bd98f2e 0xb742d2893b0032 0x22541d2836506ce))) (q (q (w 0x2a743a187e10fd2 0x1eac31987810fce 0x178c59087448427 0x18a43158c750426) (w 0x9e43cb8bd906c6 0xb7430a8c968427 0x2f663cb87810fce 0x19ba60dc3471835)) (q (w 0x1e5c31c82131742 0xe2438e87ab0f02 0x1854601871c8427 0xda43c087e705ba) (w 0xda4601466f8f56 0x1c743d582130dfe 0xe243f382dd0c2a 0x1eaa109c7970f02)))) (q (q (q (w 0x25dc651490b9216 0x2f6448585d70c52 0x18a4139896297b3 0x19bc48585d713de) (w 0x1e5c1098bd90dfe 0x10ba337c7ab1742 0x6540cc862d03c2 0x3bc0728209060e)) (q (w 0x242e17982ed0016 0x6640f08275085d 0x2c07780e5032a 0x18ac2e082f1167a) (w 0xda437f890b0c52 0x1e5c109866f06c6 0xe243f342138f56 0x1e043cb82d705ba))) (q (q (w 0x3234318831e85e3 0x1e0438e8c4d065a 0x2a7449d43898dbe 0x1944314442f8fce) (w 0x84c3d5838906c6 0x3134196842f05e2 0x1e043cb82130dbe 0x2642109c71d0f56)) (q (w 0xe2638e87dd0c36 0x454327804706b1 0x186c0d081a30222 0xcac32b835982c6) (w 0x1e043a187e10f7a 0x11dc65f442f8f56 0xa9c35e87e503c2 0xd6403d8657054a))))) (q (q (q (q (w 0x1d0c3f087bd0346 0x10bc1d2829702c6 0x2b4c3ee87df0c9a 0xd9c1b483650dfe) (w 0x1c743d587810712 0xbc41098adf10fe 0x1c7464a871d0f2e 0x24aa109c3950f56)) (q (w 0x175c31442a58b9e 0xbc61c08744854f 0xd52109c38d0425 0x278a16dc2db18b6) (w 0x24a43f343598af6 0x10be107831c8713 0x9f613e863b1251 0x10ba328c2cb18a5))) (q (q (w 0x22cc629442f8662 0x56c0af466f8fca 0x44464e415b8cae 0x1f8c16b88fe82bf) (w 0x242e5b588ab10ff 0x1f72494c3250cd9 0x287c4da49638c36 0x16b44d7891b15fe)) (q (w 0x1f342be852d16ea 0x16642cd87e50fc6 0x264610987690b2a 0x8fc3f1857d1159) (w 0x474009828b046e 0xb643f281fd0cc2 0xc8414f829b0532 0xb6c502839f0b4a)))) (q (q (w 0x1d0c3f089910916 0x84c3b487810f2e 0x1e5c1c487df0c9a 0x59c3ee411d8f02) (w 0x9ec1a983571202 0x1f843de839f0532 0x1f7c32687970e86 0x1da43c0820f0422)) (w 0x9ec1cf41678426 0x517 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(13,807172572394130821253746507848),(14,70427603630808318149271692),(23,127558516850856),(30,954875282531164297),(38,11677712430),(50,12953460790),(82,7637740263321761865758),(86,927837191354318991),(87,1094492921246490777),(90,869293696008462390),(97,1094492920844198035),(113,8117414157133615882380),(127,436884901942657053),(132,1012654900665982928595003260938),(142,35560621717526722756370769360722526246),(173,16616688732437931716369072554770653190),(175,117570471175457090184601610),(178,127557778874534),(179,529894556366147737204688355367),(188,102265185861787),(189,133606434652190),(199,121508719665298),(222,79167052046361),(250,91819019944070),(251,94018043199622),(252,98416089710726),(253,124804368777350),(254,14905419600110310195234),(255,92918531571846),(256,95117554827398),(257,99515601338502),(261,106994436554919504933109802),(265,117660227854422),(269,95668787273862),(288,10994736881380184383498),(297,837765199746654346),(298,1053944579064430763),(299,1053937981860438154),(300,1053944578930204810),(301,1053944579064422538),(303,133605830860978),(307,4462632773285693789005807826985100),(318,34760712756848120325087279),(325,38688024574644482954584103),(328,11879637135),(337,123616834470152191827386402),(338,132506923532405),(339,136905506914492),(361,1080969475564880016),(362,4058639506978097152017),(367,133605831139541),(368,11289920815357093109778),(373,102266662445202),(374,133053390684339),(375,133052988022930),(376,7896075762191700394070),(377,133053390676114),(380,436896998114123801),(382,121510196502728),(396,38690016845524641283047447),(422,136351858401432),(428,1067411942136045615),(431,116010960453811),(468,9187293788211378331784),(477,101716503879823),(478,4243161012903637934105),(484,7121294487350735511691),(486,1468216364308684806),(487,16712106185),(493,936862535503962257),(495,968388282986668167),(504,136904835760332),(511,16617195862012337906097615151594356742),(513,14027399334),(514,8670987639222433071242),(522,9187559541275551695048),(535,4464643520833666801705),(538,8892199941622528737425),(557,133606502392010),(558,1017931726574698663),(561,927820695659610193),(574,131955422773392),(575,959381633421082768),(576,716156463526002742),(578,14430126281),(583,58337349238422802915295372),(584,12470512451469814947858),(587,1099008064873668765),(589,134703866249397),(593,130307833077937),(595,1675405039931908148),(602,14352080331592878678034),(611,968389381894381715),(626,1085497266528444559),(643,517963990832963654),(644,549504033309335631),(646,508960090381475872),(648,4464548966684519170080),(649,16711614645),(650,391843406298734606),(653,136904768495785),(654,8375371313497647243314),(660,23757406307),(661,133055739748507),(663,16242262243),(722,544971292731129894),(728,8892393620597372199057),(745,851282595832750218),(746,73147907869676442653278263),(765,1094504467595501774),(796,95),(798,1053944573828915243),(799,114363102126215),(801,1117024664621293736),(807,14351864145614343323654),(808,1085495067438227601),(809,14499438098204019736582),(810,14647012050793696149510),(811,14315123789751604543522),(812,14942159955973048975366),(813,15089733908562725388294),(814,15089887040847405711394),(818,2271877479334687806636249575604240),(819,14647165183078376472610),(820,5903674262249538740366),(821,3187043),(822,16712097976),(823,75263528409816103434190934),(824,3186987),(825,48362678163893039809028237),(827,4243165518152532975645),(828,1094498968695120058),(829,11326598117525976858630),(830,711649014735487006),(831,2028448957264014187361744988487686),(832,3187015),(833,133605428265141),(834,1089951383434608754),(835,15052993570294320398402),(836,1080944184179867760),(839,129207784562893),(840,282280555275775397087943393298),(843,702641815480746012),(844,1116972981198831736),(846,1053922586415644778),(847,4243174525351855054870),(849,391843406298734618),(850,414381198463688735),(851,1090000867430719627),(855,436892596644823057),(856,133606502006965),(872,684627416971264024),(889,396364600662482975),(890,1099010815867715793),(903,134153036505261),(904,136349643120727),(918,111611974123661),(919,38689205319407381120229393),(921,80273610948662),(923,837749804301860922),(925,864771402066083904),(928,927821796849270862),(930,963869287847886934),(932,80273610948698),(934,80273610948704),(936,436896997308817433),(938,121509726724252),(940,98968060395688),(942,4722897968105995878491),(944,9150679567226556186822),(945,116009685147786),(949,136903225057464),(950,118207567487111),(951,118211392749703),(952,132506923466959),(953,6973711486325084610614),(955,128651115585590),(1033,783705507583754289),(1034,8855301942176215605295),(1035,508960089509019718),(1036,113813011112078),(1037,4058499894839557218321),(1038,4722659247634904252433),(1039,3579078210303484485654),(1040,1117024659184681049),(1041,1058459725644046478),(1042,932357836364963985),(1043,837722313356206107),(1044,133606435258566),(1045,436897547735801887),(1046,136353804386393),(1047,36876185524866912287866959),(1048,1117024664151457990),(1049,118211460325511),(1050,116562259992721),(1051,954876934080757899),(1052,128656685785142),(1053,716158662817660982),(1054,4722875425365424463904),(1055,1080949679992873053),(1056,29319808824925078294028319),(1057,8855139778499468304443),(1058,114363101986887),(1059,932355637073027214),(1060,118210788794503),(1061,15704998011),(1062,1085481323139948679),(1063,409860003831472142),(1064,932325396946477102),(1065,16643973207),(1066,16644751479),(1067,4169256924873861890073),(1068,481917598943272974),(1069,460566288716981280709896552462),(1070,105563720646689),(1071,1094477525801844870),(1072,1044948924144238678),(1073,118211527385238),(1074,3468235601431167705102),(1075,436879402505281550),(1076,102266997989522),(1077,16375980203),(1078,132506923630800),(1079,136905506832562),(1080,132506923581642),(1081,103914385440826),(1082,12952387614),(1083,7121204408760111628424),(1084,851267201528234014),(1085,105563720523806),(1086,105563317870616),(1087,579420622521391216139222605871),(1088,105565599572026),(1089,12885958746),(1090,707150362641645626),(1091,118211460325578),(1092,1017931726776025222),(1093,5866722219609308266574),(1094,806211407535628314),(1095,136353267245134),(1096,117660630048832),(1097,117658348347422),(1098,1117010368217661497),(1099,136353803870262),(1100,136352327532601),(1101,14315123807345938333762),(1102,3579091738697908314141),(1103,136350046019614),(1104,1080977170870689822),(1105,7084265876919165763648),(1106,1117025761380720704),(1107,136352327721024),(1108,16643973216),(1109,136905506963634),(1110,133606502391978),(1111,1099011914909532372),(1112,16712098024),(1113,1121524414682103894),(1114,136350046101534),(1115,16644964481),(1116,132504909906065),(1117,16644571265),(1118,132504440135849),(1119,16644055094),(1120,134156593365165),(1121,1085496717578248403),(1122,62871780463815627174445190),(1123,113261375897646),(1124,1080992564033478686),(1125,1053955573106466846),(1126,8929061886975671803965),(1127,927847083804196911),(1128,927847088032440384),(1129,1116928445541433369),(1130,85768349671451),(1131,118211795402899),(1132,132505111175335),(1133,131957100232815),(1134,1085489020191482032),(1135,9150301215920327696438),(1136,128650310320175),(1137,128654538301536),(1138,1085481323139899537),(1139,129206173802669),(1140,131955691233424),(1141,114363101986951),(1142,4501487472134567878682),(1143,4501523500931586908186),(1144,6494024117452704669832),(1145,136352328261805),(1146,7084382987553988771984),(1147,936862532081139847),(1148,7674750867052342616200),(1149,113812742193233),(1150,4353949547791886106646),(1151,4501487472134567903279),(1153,2028404384168011861222355525255174),(1154,9150639008432972570679),(1155,4501523500931586908202),(1156,770182610516664346),(1157,5050921698480563194553000169791535),(1158,806209208243904534),(1159,8338820100567148716054),(1160,797207507151290400),(1161,1116976274834137143),(1162,9150422825756194070571),(1163,14429634695),(1164,15839232093),(1165,132505379938511),(1166,129207784136843),(1167,129207784038539),(1168,4722911454162376327200),(1169,132506923581610),(1170,9039454100151123853362),(1171,4722659249284775673885),(1172,16712097849),(1173,134156593750236),(1174,7121294485151041167390),(1175,7084261359569871495198),(1176,644075223075119146),(1177,36876591447815424003498039),(1178,64987621946012021447401622),(1179,4353683833214512390169),(1180,4464643520833666670617),(1181,4353949547791953354774),(1182,680108418677530662),(1183,15839494325),(1184,8744306190573187645514),(1185,58336906516558436010918024),(1186,136905372745894),(1187,132506990543049),(1188,9150688575525389566132),(1189,66497856829283426775498896),(1190,136903493386397),(1191,1080959577744744497),(1192,128656685785135),(1193,9150449786876590481433),(1194,114363102470286),(1195,118211393175694),(1196,114363102093451),(1197,968390482010407111),(1198,1085485721589465289),(1199,128656552321179),(1200,121510196510920),(1201,117655999266875),(1202,118207903088787),(1203,302093037177474007727421743159),(1204,680096872194629658),(1205,58337054090517623562469515),(1206,15168250022),(1207,4169401061505165950993),(1208,7637843847213575487627),(1209,133605831188693),(1210,133606435012778),(1211,16712106153),(1212,932325396946477086),(1213,131949650640955),(1214,1121528814205788361),(1215,1121529913650372809),(1216,134156727967954),(1217,16376365229),(1218,70729872118832601561677962),(1219,544971293066723360),(1220,4058639506978097152031),(1221,109412682498185),(1222,109413823348873),(1223,136905372598448),(1224,1094492369678360662),(1225,2028466291749516060052333485178886),(1226,136904366022857),(1227,3948017612972643049501),(1228,4501487493027436552234),(1229,355801964828901393),(1230,3468253615829677219862),(1231,118211594543254),(1232,62871780463815627778539664),(1233,900821639964467334),(1234,936862535235395729),(1235,124259244040366),(1236,33249039131134402605867025),(1237,3468343687822224572433),(1238,64382089016960390979043464),(1239,132506990485680),(1240,508960090113040416),(1241,3357699264821437128733),(1242,133605831123122),(1243,4746460219716524451976090560987168),(1244,14430052502),(1245,517963990832963606),(1246,55616491349509745386070151),(1247,8892199937224012447774),(1248,136905372827856),(1249,9187347845151808798750),(1250,596757223126921369024199360544),(1251,129203220398110),(1252,1067481768171782315),(1253,1053956125748215946),(1254,14430126215),(1255,16712081601),(1256,95668787273871),(1257,16712106225),(1258,4722875425365692899360),(1259,133053592002706),(1260,3468253628474060939289),(1261,5719040153687721467986),(1262,36875705900513246224801823),(1263,436899197540114461),(1264,98967590600758),(1265,486447590205251631),(1266,896308694488260742),(1267,136905641001160),(1268,132506923376816),(1269,16711958697),(1270,133605092409491),(1271,136905507045596),(1272,4501442453182267760666),(1273,1044959372726878408),(1274,124258706907271),(1275,4501415413990170116127),(1276,576525630670856271),(1277,11744493598),(1278,1117025764266959021),(1279,62870046267194771252543623),(1280,6862598652675005603862),(1281,508950193568473105),(1283,932356186829086859),(1284,133055337078985),(1285,4353823445353052389407),(1286,133055337062601),(1287,3468402267055859392541),(1288,508942495779250208),(1289,1062978719843991756),(1290,133055337103558),(1291,851247403742085146),(1292,1058460825156141226),(1293,3579091721102299471894),(1294,132506990280809),(1296,14430126287),(1297,896278454763905098),(1298,127557778923686),(1299,118211795427475),(1300,409860003831472150),(1301,3579091739248066830361),(1302,436866758121570326),(1303,4501442453732627988506),(1304,4722915982503632887863),(1305,1121520566257967308),(1306,118210788843673),(1307,134155184021683),(1308,1053960524265021644),(1309,1053956675907190982),(1310,102266997989527),(1311,4722884457307113766999),(1312,103916332540050),(1313,134155184021661),(1314,8597011493599558443158),(1315,1099010266179010764),(1316,136905507086549),(1317,16617114724944771795730637837180223498),(1318,133605092925647),(1319,70125372315537141501509776),(1320,1053937981860438159),(1321,72846488431803294284185632),(1322,128655343706227),(1323,134156726722611),(1324,8744779075131332714570),(1325,4722915988552020639799),(1326,102265051635847),(1327,1080994218401956011),(1328,72845898136035275299995792),(1329,133605092925590),(1330,1117025764669882573),(1331,8707854061233745887264),(1332,936862535503929483),(1333,133605830910133),(1334,118211594018951),(1335,127558516859049),(1336,3468402267056396263453),(1337,16242106569),(1338,134155184070813),(1339,14430027799),(1340,2028466291749552967052931537059858),(1341,9039454100151123853394),(1342,9039926980311222476882),(1343,1085496717980844236),(1344,1121528813534765263),(1345,14430101651),(1346,114912791191690),(1347,9187577497389541752864),(1348,1094507216374522057),(1349,64079857652130375701569672),(1350,62871226962395530910769183),(1351,3948026620171965292614),(1352,14429708423),(1353,36876591452328370553708631),(1354,132502963200081),(1355,127556637827241),(1356,136905372819625),(1357,193140409413007300944476585990),(1358,133055269232695),(1359,698105774689484831),(1360,64985297376999268766408730),(1361,4501523517975896342554),(1362,132506923532469),(1363,1117025764334338260),(1364,4243174525901812154442),(1365,544757697290793403921059741836),(1366,515045623493308057539496787994),(1367,1062978719844114637),(1368,14429659271),(1369,118211594150041),(1370,6789163015433339715729),(1371,936862535235526815),(1372,8634008583232654786698),(1373,8117409653533988520083),(1374,16712097961),(1375,134156593627341),(1376,136904768766126),(1377,132506319511753),(1378,16712098033),(1379,132506990485703),(1380,62871485144761566481203340),(1381,1121528814004502732),(1382,14765400237),(1383,15571107879),(1384,807170154542482580947650297928),(1385,14832697501),(1386,129755795390621),(1387,596758131703268320425678889042),(1388,932325396946477110),(1389,1121529913046163637),(1390,8375371313497579864114),(1392,136904768495769),(1393,101716503879814),(1394,136905372745902),(1395,129207381745837),(1396,136903963140277),(1397,129757137445021),(1398,129207381631133),(1399,1058460275534053515),(1400,932356186828841099),(1401,1085497266528559277),(1402,120960037912749),(1403,544755278406032920444406988938),(1404,36876185524866912287842330),(1405,72846488431799445993488416),(1406,132506990420137),(1407,129756399468732),(1408,869296444452053046),(1409,1121529913046393045),(1410,1121529911972421813),(1411,53199119357155448965939336),(1412,127558517186767),(1413,4722803382617142657056),(1414,1058462474557808840),(1415,136903493353653),(1416,409845160357371918),(1417,134704336044232),(1418,7084252339176946802713),(1419,134156190711981),(1420,64383048328715367900954771),(1421,5829873742162616893457),(1422,1117024664151195814),(1423,1099010816068944045),(1424,16711491737),(1425,36876296268389996135145519),(1426,3357699267022003896351),(1427,752161614132011022),(1428,118211728736406),(1429,1085481323207401670),(1430,9003074027855427272736),(1431,134706416214162),(1432,74055635522307258066354322),(1433,118210788909194),(1434,36876296263881447094837295),(1435,941365585442832528),(1436,7932816107058786025568),(1437,98416425255046),(1438,1094498968359354514),(1439,16616688737389691836617105506075492358),(1440,48060409819999336426815512),(1441,968361341193633882),(1442,124258102919302),(1443,14430101654),(1444,5903674262249538699403),(1445,684600475714592801),(1446,124259244040358),(1447,70726661885388345387114522),(1448,6789122481387425939603),(1449,614082944101024231350946103328),(1450,118211728736455),(1451,1017931727178678406),(1452,134154647208092),(1453,128107534688406),(1454,15167774855),(1455,581900130410785320858819879050),(1456,133605428207773),(1457,117657945956491),(1458,4722659249833927507985),(1459,136902889504952),(1460,8707921672960638042284),(1461,136905507037410),(1462,129207784546474),(1463,8560181023403812446222),(1464,927828394320977935),(1465,3468343696068628963350),(1467,7600896314770914394139),(1468,1085496717980590253),(1469,14362271834),(1470,1116991675178483832),(1471,1121530461661241528),(1472,7600923336362504347663),(1473,1089970077414260850),(1474,837768498281513018),(1475,1017931177355690118),(1476,810742502202261534),(1477,134704604553366),(1478,864790096045736000),(1479,1116998273120755879),(1480,38689205319407381053177873),(1481,1049431082355728518),(1482,133606434980006),(1483,133606435258534),(1484,121510397894802),(1485,7416311777694326096007),(1486,129207784399021),(1487,129207784300717),(1489,1080977166776803345),(1490,9150287705671201398812),(1491,1116976276981891161),(1492,837755298839748666),(1493,132506923630768),(1494,136905507045564),(1495,435806883542358030672054009992),(1496,1099010266178748588),(1497,8375371309099063795754),(1498,968389379210018962),(1499,6457072074813548388382),(1500,130307765969102),(1501,1085496716369961130),(1502,134156257697949),(1503,9150675064173530349741),(1504,132506319397033),(1505,8892141388778314014750),(1506,7416311777694326096017),(1507,133051511169054),(1508,869298093518282912),(1509,436884901741330464),(1510,136905372827824),(1511,136905036882101),(1512,4501537039220810170433),(1513,1121528809910419486),(1514,436899747295928345),(1515,16712007861),(1517,133056612335782),(1518,16712081577),(1519,86869405491230),(1520,134156593750204),(1521,36876591447815424607707186),(1522,62265509529859517418168362),(1523,9187577554575019221164),(1524,136905037152437),(1525,711627570298839070),(1526,1085484072456257681),(1527,16712098027),(1528,136904365695145),(1529,124806650757288),(1530,129207381893308),(1531,6641602578041531351174),(1532,1080977166776803382),(1533,1117025764334076084),(1534,5829819707764255350814),(1535,86869069873182),(1536,900812294585450633),(1538,6789217058629136621704),(1539,16711688361),(1540,927771213206642703),(1541,9187577532581632344216),(1542,7932816107608877383704),(1543,810742502202212376),(1544,120960574726301),(1545,1053941280395296874),(1546,810742502403670154),(1547,927840490828922958),(1548,963853886832238615),(1549,136905372278937),(1550,1085480223561449648),(1551,1121526065225236665),(1552,134156257861819),(1553,85765866643483),(1554,5755807521800093687822),(1555,1121528813534429352),(1556,4058499894839288782865),(1557,136905507012792),(1558,113256879095883),(1559,481918149437243418),(1560,517946946456313882),(1561,3948017612972643278879),(1562,127558516801583),(1563,4243188036150669549590),(1564,995413728840712327),(1565,517946396499173398),(1566,1053944571010342955),(1567,4464548966684787605536),(1568,98967590600800),(1569,684626314707345437),(1570,544755279439118145865691332752),(1571,517946396499173414),(1572,711654509138894875),(1573,6862891406993494630427),(1574,117657944973335),(1575,54408008319304680359378960),(1576,3947868970543292342289),(1577,1085495067438088337),(1578,4058639521273291726862),(1579,4353823445353052291103),(1580,4722659249834464370713),(1582,968367938397724810),(1583,134703060787329),(1584,131957099716704),(1585,355810761995763743),(1586,3468199572634148716561),(1587,16712081592),(1588,1085496718383546575),(1589,8855301948225745174700),(1590,4868293345967603203088656224075916),(1591,9187406391946964574286),(1592,118211594313875),(1593,3468402267055859392538),(1595,8744693534779314937998),(1596,644064778452729887),(1597,7895918079570966880271),(1598,124259042689190),(1599,833236304170287152),(1600,114363102445583),(1601,114363102011527),(1602,1017931177355690127),(1603,136905574195384),(1604,6530723929370300702752),(1607,1062978718568915114),(1608,1085496716705767594),(1610,963817603619627039),(1612,1094498968627724434),(1613,136905506693301),(1618,1360500642486940681195683245894506461473751058),(1619,132506923172009),(1620,1085470876101877917),(1621,8966081495708564373561),(1624,56826044448500371395133588),(1625,963879732268687506),(1628,544971292731113504),(1629,36574175444404037969633312)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574519,get4 s2574519 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574519 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21544b181670239 0x1e5c3d588950fd2 0xa7c5e687e4823b 0x158c142857b052e) (w 0x149c29687e3047e 0x161c1e242999216 0xa6449481668537 0x1e5c10987691322)) (q (w 0xa662f0891a82cf 0x1f342be89c10c0a 0x16542cd87e51166 0x16e425385bc85b3) (w 0x197433586a10a52 0xb6e19583270cae 0x8e416d828b0639 0x2a7416e88ff06a6))) (q (q (w 0x1d0c3f081670fce 0x84c3b487810f2e 0x59e2fb87df0c9a 0x18543f18bef0fcd) (w 0x4740b3828b8c32 0x31a208ec7ab0f2e 0x18ac27f8ad30a96 0x1f943f187cd0afa)) (q (w 0x19042ca85990b36 0x193431c82130ed2 0xda437f83630fbe 0x21543d58797023a) (w 0x1f8a0b3c79712c6 0x22bc293852d13c6 0x2eb4153857b09fe 0xb643f142db8bae)))) (q (q (q (w 0x2a7432082d98b32 0x1f7c326863905b6 0x258c1b486ff06c6 0x1e5c3d5811d02ce) (w 0x47610987690f02 0x1dc20b3c37d05e1 0x59c3158627095e 0x1f8c3e6857d15fa)) (q (w 0x16542cc859b0fca 0xb6e08e82130ed2 0x2b4c178c403128d 0x14a42e885b88713) (w 0x1902245c69b03fa 0x191442a863905b6 0x258c16dc7df0fd2 0x15445f344a78f2e))) (q (q (w 0x59e1c081670a53 0x149c0b383591759 0x1f8c2eb88ab02cf 0x59e2eb816686b3) (w 0x1da43cb8bef10fd 0x4745f783590426 0x129c3cb82130ed2 0x165431c87810baa)) (q (w 0x1f9432482130ed2 0x1f7c08e84a7139e 0xa2e3cb84a70516 0x22ac2e3820906bd) (w 0x192432043598b1e 0x158e2ee8628894f 0x1f8c215816706b1 0x2fbc2eb8bad054e))))) (q (q (q (q (w 0xd8c10987690f2e 0xb6c08e89cf0516 0xb6431c84a682cf 0x273c3f282130ed2) (w 0x4763ef811d05b6 0x1e0408e81671539 0x16b208ec79712c6 0x177463e41678afa)) (q (w 0x313438e42138a5a 0xb6e29389248517 0x2e1a1acc3631861 0x9bc2bb44a78a5a) (w 0x162c565458f84c6 0x2fb22c5c5ad0b5e 0x162e2c585d188ea 0x175616482c30e89))) (q (q (w 0x34a330c1051451 0xc24313469b80e2 0x11dc4a346a1861a 0x84e2c182128e87) (w 0x1dc62a584770b5d 0x2b5243fc5e31761 0x13dc28648b38e86 0x242e046884e9203)) (q (w 0x19be14f866f0d79 0xe82492c0710335 0x165c3ec4929865e 0x19ec17049639012) (w 0x19ee14e892085c3 0x314a4c8c3251221 0x166451f49e38a9a 0xecc1db84c0940b)))) (q (q (q (w 0x7c406f82e0943f 0x2b2e0bd88c885c3 0x232a56ac50d100d 0x17d45054adf82f6) (w 0x2f325c3c2d716eb 0x6925d0c27304d6 0x2e0638b804d1702 0x1fc25ecc59b0fa1)) (q (w 0x16443eb4bed8b22 0xfe401f4c038b2e 0x1aec22f86c498b7 0x15442a14ba39746) (w 0x155c16485ae98eb 0x30243894c7d88e6 0x244c46986d49813 0x244c4a986d891a7))) (q (q (w 0x313408786cc9227 0x3460a4953896e 0x178c19f8608982b 0x32362c18c8e9917) (w 0x202225cc4b909e1 0x15c2278c6130c2e 0xdcc6204b0d961a 0xcbc5054c8f86ee)) (q (w 0xf3634583cc9417 0x682345c32f1079 0x12f225cc5210972 0x139e29081a109ce) (w 0x1f52649c6170ff1 0xb5264bc7cf0c2e 0x27e43fc42d5853a 0x166c2ca87d6993b)))))) (q (q (q (q (q (w 0x1b2419786b2993f 0x328e2ac85ae9943 0x27e43924cad878a 0x32d60468b10995f) (w 0x32de38481570fe1 0x1caa65ec9f90e0d 0x1eaa65fc7131252 0x1832660c7df0c9a)) (q (w 0x186c25c4cc3864a 0x56437e44b982c6 0x88c2d54cc58f9e 0x1bdc2f7870c998f) (w 0x332e0e386a29993 0x33363ee81190f05 0x2f2a34dc2c30d35 0x9fc1d24bcb838e))) (q (q (w 0x13ca667c1c70c9a 0x334627d8523082e 0x13c43f786110fe5 0x334e038819689e3) (w 0x313a66ac0390199 0x1d62627c009001e 0x1c0bf4cd7860e 0x14b446d4cd9800a)) (q (w 0x3376239869a99b7 0x1de266fc36304ed 0x161420a4ce182c6 0x3396039819299c7) (w 0x10c2669c38719a5 0x3ec0a3426784ce 0x3ec1c2819499cf 0x245648a880a99d3)))) (q (q (q (w 0x16ba18bc31718c5 0xcbc5e54c638a9a 0x47e32f811e99d7 0x197e2c283871759) (w 0x1a2a676c0fb0295 0x17b4505468b8c8e 0x278e16489e29417 0x33be0b8816f0e99)) (q (w 0x33a678c02b029d 0x192c4ea4cf380ce 0x99e133819699eb 0x1aaa67bc039028d) (w 0x271a67cc1d103b2 0x176c3044cfb8be6 0x13543004cfd867e 0x52267fc64d065e))) (q (q (w 0x185c3f84d018962 0xcbc3ed4d03900e 0x3f40a84d058efe 0x342627e850c9a0f) (w 0x34004800f0d2d 0xd1c2a886069a17 0xe1c1c28b849a1b 0x2400786889a1f)) (q (w 0x74437e4d11801a 0x345616e8be29a27 0x1faa68bc16d0d39 0x160c5864c9d993a) (w 0x6ec4d94b0d878a 0x346e45386409a33 0x1eb2303c5db0c0d 0x6ec37d4d1d9376))))) (q (q (q (q (w 0x27de11f89f69a3f 0x2702690c4fd0df5 0x13f44cb4d238b0e 0x349e1318c149a4b) (w 0x17cc3424d29845e 0x2784004800d001e 0x2f7e5ef87289a57 0x2022696c1bb0df1)) (q (w 0x34be52a87a30c32 0x18463f386110fc5 0x202a698c381177d 0x280a699c807139e) (w 0x6ec6124a038802 0x1f3c38f8701011a 0xe041be8bf29a6b 0x2c042f78b7c9a6f))) (q (q (w 0x1e0a69cc33b0682 0x34da69dc7f50bde 0x186438a4d3d8aa2 0x7143554d3f8e4a) (w 0xdf45be4d418376 0xdf45d84d438702 0x185c3fa4d458412 0xac0a44d479016)) (q (w 0x2ff65fe87269a93 0x1e226a5c7591931 0x201a6a6c7790c32 0x1ab26a7c7a1047e) (w 0x1c5258dcd411636 0x1ca26a0c795011a 0x6ec65a4d518c2a 0x33ee67d8712996b)))) (q (q (q (w 0x1c7a6a9c5ef0d91 0x1e926aac7150c36 0x1c0a6abc7790bde 0x314436441b7836e) (w 0x356e35187209ab3 0x3576309861b0f45 0x357e0e381c10db1 0x35743cc86150fe5)) (q (w 0x71c0eb86cc9abb 0x1b8430d86d69ac3 0x1e2c2f7880e9ac7 0x1b8430986ea9acb) (w 0x1e0c30d87789acf 0x135c08684e69ad3 0x3c5f98d4a89cf 0x3400487489a97))) (q (q (w 0x6ec3654d6b801e 0x72c3774d6d8382 0x2bf20e5cd6d0d9a 0x2ddc0d04d6d8afa) (w 0x1b7427187da96ef 0x2be630b8af89adf 0x35c63fa81630f49 0x310c36581d50d55)) (q (w 0x25d4134845a8d57 0xafc1658d109887 0x35d628687f09ae7 0x148c6b7845f1041) (w 0x7543664d778a42 0x7043544d79838a 0x4026bccd790d5a 0x35ee0c881970962))))))) (q (q (q (q (q (q (w 0x35f60f282bf0761 0x35aa6bfc37b1705 0x1f3a6c0c37f06f6 0x22aa6c1c7951452) (w 0x2dcc6c14d858eb2 0x2dde5b98b769b07 0x34c26c3ca290f3d 0x15f45b44d318412)) (q (w 0x362e20f80629b13 0x16b26bec37f1af9 0xb2c51c88870842 0x26342654d8d88e6) (w 0x1afc0b186b4931b 0x363e0d281a100fe 0x2bc21e4c37f0791 0x29cc4184af1881a))) (q (q (w 0x12ac50a4d9187ba 0x15e26c9c3dd1442 0x245fb4d9584a2 0x1c3c5d84bf7801a) (w 0x2c5e1c08b168e1f 0x365e3ca861b0f9d 0x1e8a4bdc97b0f41 0xf5c53b4d9982c6)) (q (w 0x16144a48b169b37 0x2ea43cc4d9d8702 0x2e2e5c585e89b3f 0xec26d0c26f05a1) (w 0x1c026d1c1e30792 0x1f926d2c99d1452 0x1e5a6d3c6e909ae 0x1026d4c6d709ae)))) (q (q (q (w 0x36ae06680d307ee 0x2e4a4afc41f12bd 0x29c0524b93846a 0x29e13c8814814b) (w 0x34e240ac1271819 0xb146b94c0d868a 0x343e1bc8d0e9a73 0x2272547c50f151d)) (q (w 0x142c50d489d8a0a 0x286e4e78d308a17 0x2662698c2091b39 0x17d462b49998c2e) (w 0x10be2f7842e98af 0x2efa67fc5ef19fd 0x184c4b34bbf8412 0x23fe30c88fe92cf))) (q (q (w 0x319216ac59b05a9 0x184c68a4c658386 0x27de30b89f69a2b 0xa1a6b9c6450bfd) (w 0x145c5b94d9d8b36 0x1416282869e8a2f 0x122a34fc50f0889 0x143c57c448b8bd6)) (q (w 0x259e2fa89668a1f 0x345233dc6470cf5 0xb0c2c54af98bea 0x2dce0dd8b108b17) (w 0x11fa654c3871951 0x9a460a447f8782 0x27c60ac89f09a2b 0x36b635a861b0d7d))))) (q (q (q (q (w 0x36be3f58a290f35 0xec26d8c37b1881 0x287c3de4db386f6 0x1e5c26a879a9b6b) (w 0x36de26a89ba8f2f 0x2c6c36081b70e41 0x36e60da8702836f 0x1e5253bc3c714ed)) (q (w 0x2e943814dbb9362 0xd5452b8a70974b 0x206e150881a94af 0x6d637581b50e15) (w 0xf12628cc510ff1 0x41428b4dbd890a 0x216e42d87249b7f 0x1ff26a8cd510e29))) (q (q (w 0x1fea6e0c79b0c2a 0x370e40787e509aa 0x1fd23cbc7970f49 0x36ec3cd4dc589fa) (w 0x1e6c30c87f89b77 0x37260ac850e9b8f 0xec26e5cc250e49 0x4146d24dcd858a)) (q (w 0x3146628879a9b9f 0x1c5a19cc3391421 0x1ada6e8cd5f1ac2 0x75c36b4dd383aa) (w 0x185c3d64dd58f22 0x1f6430987ce9baf 0x376e0498aee9bb3 0x17e632085f91421)))) (q (q (q (w 0x1d226eecdd30db1 0x51a6efc7370c36 0x3a6f0c0f703c2 0x2b4c6698195070a) (w 0x378e07b80390076 0x3268fcd1f0e2d 0x124c2e54de58072 0x37a60f081909bcf)) (q (w 0x167e292859f0749 0x37ae3c8861b0f59 0x1902690cd210f59 0x71c377459f8b3e) (w 0x1c6a68fcd1f03a2 0x19f26f6c7a9038e 0x37aa6f7c73b038e 0xec0674df1838e))) (q (q (w 0x66618281989be7 0x19724b4c9691541 0x7cc2de465d86ce 0x1845344aa183e2) (w 0x248c1328bbe94d3 0x7dc4914df59b12 0x9946c44df783f6 0xc1c51b4df99246)) (q (w 0xd5e1b48356946f 0x17326fdc91b089d 0x10426fec0ef01e2 0x75c35444498892) (w 0x71c5c646a983b2 0x37c66f88d549bff 0x1a5a700c4731bb5 0x73c35b4e0383a2)))))) (q (q (q (q (q (w 0x379a0e7ccf90df6 0x16c22a4cf98bba 0x381625681489bcf 0xb32703c23f185d) (w 0x27c5774e09849a 0x2ccc0fd8b4c95df 0x16c541c3dd1506 0x42c61d4e0b88aa)) (q (w 0x10344198a829c1b 0x254c1454e0f910e 0xa3c010821a8517 0x16bc2a183fb11b2) (w 0x28f42e549538a96 0x6c251ec4c90c12 0x4ac4f64e11813e 0x385631f81fa9c27))) (q (q (w 0x7d60fa81ff1639 0x382270bc569089d 0x15cc2d4822f04c6 0x5d43444e098b5a) (w 0xe545ab417382e6 0x38661c987a082eb 0x190270dc5ef0f11 0x244c3bd4e1d8c72)) (q (w 0x300c2c988069c3f 0x388e65c87a49c43 0x132a712c23f1b39 0x3692713c029004a) (w 0x373c2644da58c72 0x1c7c657871a9b9f 0x277631c89dc995f 0x2772714c5ef13f1)))) (q (q (q (w 0x4142648e2b8906 0x346e31c8d1a9c5b 0x1b746b781d50a41 0x75631c87d10d76) (w 0x1b0c37384610e5d 0x1ffa397c6390ff2 0x1c8252dc78514b6 0x30b63fc8c2d0d4a)) (q (w 0x35e437181bd0e41 0x35e66f687d0837b 0x37b63fc81c70f65 0x1aea717c1c70f59) (w 0x38c63e887a903b2 0x38ce35f81d90f59 0x1faa71ac1d90d85 0x38bc38f4e37985a))) (q (q (w 0x38e66f687249c5f 0x38ee38f81b90e01 0x1eb2507c639141d 0x75c3734b4b9696) (w 0x18e42904e3d8f66 0x386e70d880a9c7f 0xb52720ca710e0d 0x1eb435f82d5847e)) (q (w 0x38d671a87f89c87 0x1b025c8c6391721 0x1aa635486e303a6 0x39163d485970f65) (w 0x391e3f785970f9d 0xaf4463823f1311 0x38bc3f548c7852e 0xb241618d6a9313))))) (q (q (q (q (w 0x237621288dc9c93 0x2372725c38d0099 0x392a726c41f0b1e 0x1f52727c63912a2) (w 0x32ba601cc031c42 0x14244034e5193ba 0x395624c82ea9ca7 0x1a7272bc99b0d91)) (q (w 0x14d42e34e59811e 0xcf472a4e5b8c0a 0x395630485c70b92 0x27fa72dce5b0989) (w 0x18e429149ff9c4e 0x397e4fc86e69cbb 0x42730c82f0e49 0x117c3f84e638106))) (q (q (w 0xda47034e658f9e 0x1ea466286fd0faa 0x18e44fc8e40998b 0x39061eb89529c0f) (w 0x399e3e78a290e35 0x1c92734cc33113d 0x381c28784831b9e 0x21226e7c6391892)) (q (w 0x372470d4e6b87b2 0x212c3208d3b1992 0x3322736c639069e 0x39be45488a703a2) (w 0x22ec27b8e6d1989 0x18e41ca804d12a2 0x28d423b81d4998b 0x13dc56983d71c82)))) (q (q (q (w 0x1fe44db880a83ab 0x386a4dbc63913f2 0x18e44db882f905e 0x1fac5d38520936f) (w 0x212c4db8ba78c72 0x1eb24dbc8bb069e 0x1cbc354823f1332 0x28d42938477136e)) (q (w 0x2b4c1eb8ac31c82 0x13dc6de848303aa 0x14041ca804d1176 0x75631c8cc509fe) (w 0x1cbe6b78a2b0db9 0x19024dbce3d0ff1 0xd3c4258641911e 0x28ae31c8c031176))) (q (q (w 0x1fe4662cdc90e05 0x22a26bbc6391aee 0x38f66b28cc91a12 0x381a6bbc8bb1aed) (w 0x35dc55984831c7a 0x1fc26bbca2b1176 0x35dc3fa87eb1976 0x1c0a65dc6391456)) (q (w 0x5641e38709102e 0x381c241850f098a 0x2acc4db4d778802 0x381e7038d770906) (w 0x1eb438081d10fd5 0x28ac65d8e6f1c0e 0x227437e4a2b9176 0x28aa65dc7d10f9e)))))))) (q (q (q (q (q (q (q (w 0x1cba515c1d509ee 0x1ea456983d7146a 0x1cbe31c84f70fa2 0x14341eb8a35136d) (w 0x27e43fc880715a6 0x14344544e0789ee 0x20bc7034e6f9aca 0x36f424188bb09ee)) (q (w 0x18e4397850109fe 0x28d45a58ba68e5f 0x1cbc3f58ad307ae 0x22ec1a7884b09ee) (w 0x25a20eaca2b03aa 0x212c3e8871b1af2 0x1cbe31c8c49069e 0x1fe438189970e41))) (q (q (w 0x25a66e78d1f105f 0x1cba515c4250b51 0x2e9e27b88bb1cda 0x37b41b489290f11) (w 0x2b7c2cb87071016 0x13dc3978ba71c8a 0x223467c472f9176 0x1afc46388b90a06)) (q (w 0xda42cb8c231336 0x1fac3f7871f03a2 0x1cbc3e787ad0e02 0x1cbe0ea834f1096) (w 0x190631c88bb0c81 0x223645d8e3d12d1 0x1ebc38181b90e41 0x223432048c79a3e)))) (q (q (q (w 0x231c601834f1096 0x25a66ba87ea911b 0x1cbc463888d0f9e 0x2b4a397c1d509ee) (w 0x148c22c888d9c82 0x75445d84f7185a 0x22325d3c6390e5e 0x1cbc6e7cad308ee)) (q (w 0x2e9e5d381d510ba 0x1fbc2cb8d3b1c39 0xd3c4258ba70f9e 0x212c7284ba79176) (w 0x366c5694e07869e 0x27747304d9b9cce 0x120c6cd8e3d8c72 0x13fc1a7884b1b7a))) (q (q (w 0x38f26cdc4f70a02 0x140427b8dbd0906 0x212c6cd8d7909fe 0x1cbe39781d5069e) (w 0x1fac3f88e2f0a19 0x7545d3872f0f9e 0x3744ce41d589ee 0x1f4c37e871b0d22)) (q (w 0x10e46e546918c72 0xfb425286910a1e 0x13cc291852119a2 0xd3c4258c2d1c0e) (w 0x1fe2287c6391892 0x682348c7d10b2e 0xaf43b8472f8c72 0x3dc0918148974f))))) (q (q (q (q (w 0x2f4631c8bd0985b 0xe54444c8890789 0x14b4548842b05be 0x19842654dcb8bf6) (w 0xb7c1e2817b07ae 0x5ee2fd852d0856 0x682330cdcb03a9 0x198439081631c5a)) (q (w 0x381e31c861b09ee 0x14b421582df0a05 0x38ac4c04e2d8bf6 0x186c27b85fb0c3a) (w 0x381e70387ea9c57 0x7523aac3bf0ea9 0x35d43e74e519c5a 0x13dc2fd817b0afa))) (q (q (w 0x1c6c22f872682f7 0x754330817a9aeb 0x1434407417b9c0e 0x277630d89dc8cc3) (w 0x7546e58e2b0e41 0x7443804e078fd6 0xec6024e2b8f5a 0x20a41148b8f0eb2)) (q (w 0x18742e4885d1ba2 0x372c1eb85450b0a 0x8a60d985fb0a5a 0x5ec7038e5115a6) (w 0x2446f7417b83aa 0x1fac66287d083ab 0x49c1a445fb8ff2 0x14d45ac84cb0612)))) (q (q (q (w 0x19b443488ab19f2 0x384c2eb89770c0a 0x1bbc6848726971f 0x308c5164cc59452) (w 0x4147338cc50e3e 0x21a445585350996 0x17ec2a48e5b0932 0x13dc2eb86050cda)) (q (w 0x231c1a7817b171e 0x17ee0bd834f171e 0x18142fd854f15a5 0x1ed22fdc17b0bae) (w 0x1eba5c7c6490c9a 0x17ea662c6a91bba 0x34d20bdc17b17de 0x39a444745fb8c72))) (q (q (w 0x17ec2d9850f1c36 0x30cc699450f9c6e 0x30ce32288b50fb6 0xbac684c37d0761) (w 0x140c67c8a2710d2 0x6dc0e582cb11ba 0x17ec619850f0366 0x167427b84b71c6e)) (q (w 0xe3c1a7838d009a 0x35da619c17b0c72 0x22dc3fc87d11152 0x172c09182ea9a6b) (w 0xe443b4dcb8992 0x40c5ac85c91a6e 0x372c24c84a905d6 0x143c0d981b70396)))))) (q (q (q (q (q (w 0xd3c27b84b71c6e 0x351445b838f1c96 0x143e31c817b1866 0x2f2243bc23f1331) (w 0xac097821b03c6 0xe0c44688630806 0x121424c838f071a 0x2236287817b15a6)) (q (w 0xd340a089db0321 0x212c6cd81b30762 0x132c5d882750906 0x189c569848507ae) (w 0x143c1c1870f071e 0x13dc1a7817b111a 0x2c8c3f742758c72 0x1342e4852704ea))) (q (q (w 0x22346a2838d05d6 0x15ec56984850932 0x212c28783830c4e 0x18e41a7817b1c9e) (w 0x1f4432287da84eb 0x31043228b7c890b 0x22361c7817a8a1f 0x2dda4edca291ad5)) (q (w 0x18e437e871b0376 0x1c9428587069647 0x6ec44f4b779aee 0x2c8c5bb8e6f1992) (w 0x2c8e45b834f1a6a 0x13459185fb0fd5 0x18e42648105071a 0x120c7368cba8bf7)))) (q (q (q (w 0x393c27b88b70bf6 0x17ee4468c3302f6 0x8fc48a86450ff1 0x8fe31c834f009a) (w 0x22363fa86450fd5 0x2c8e3e789dd0e35 0x1fac3f88d3b0a11 0xe3c5618b231c7a)) (q (w 0x13dc6de84830b7e 0x17741a7817b1096 0x9d42fd8ad30a02 0xf5c22e896c84eb) (w 0x38b413a445d8a5a 0x13fc22e83c48bf7 0x9d41c685fb0a02 0x349444f427582f6))) (q (q (w 0xf1425484c48bf7 0x2eb4215854f0a6a 0x18144bb8e551a6e 0xd3c0bd82750bae) (w 0x9d61978afa82f7 0x1ed2591cd130f51 0x56452b48439086 0x1eca52bc6390c36)) (q (w 0x265c38b4b7793f2 0x30ce3d487b30df6 0x26a2638cc711769 0x22a44fc49a98c72) (w 0x18e452d4cbb8ff2 0x68e31c81a294b7 0x1e543cf8e290ef1 0x20743604d138f4a))))) (q (q (q (q (w 0x13be31c84ee9a6b 0x201a6a2c2371b39 0x85463a4d7788be 0xf8c10c854498eb) (w 0x1b740eb88569b37 0x1f443d487d70efe 0x110c2008d769b3b 0x39726bbc639088a)) (q (w 0x149c2024dbd9746 0x37760eb850c9b97 0x12bc58289771815 0x14343d04c0b8952) (w 0x38a64408d129c0f 0x38de3ca8d250e29 0x1be40e889d31c0d 0x175c3c8879b09ee))) (q (q (w 0x392e1e78ad29c7b 0x1e6471485d71c7a 0x1e62714c17b0f2a 0x1e6c3d286451a26) (w 0xe3c71b4d1382f6 0x5ec37c87990f3e 0x38a468985d71c96 0x38b4689c17b0f36)) (q (w 0x2a241148e069c53 0x5ec569879509ee 0x5ec3cd8d131c52 0x1c546a08b728453) (w 0x1e641c6804d071e 0x18e40bd86f90f36 0x5040c8417b8452 0x344c1c6845c9513)))) (q (q (q (w 0x2fbc114817b15a6 0x2340d1417b9a26 0x202c4cb872a8453 0x18e44d54d138e1a) (w 0x219631c88649357 0xfb426d81111949 0x30fc29081a119a2 0x10ac57d41a18c72)) (q (w 0x55c0d044db884a 0x1f3c3ed86fd0e36 0x6863e88c970fa6 0x13dc45d85b3096e) (w 0x14860bd8393118e 0xaaa652c32f09b5 0x8743338675196a 0xdb41b588c11826))) (q (q (w 0x266c1d283a106c6 0x200439287f902ae 0x33e417289f90e9e 0x16746528503095e) (w 0x344c65e832f0726 0x332210ec39309ee 0x8744548e1b0bf6 0x231c27b88bb1866)) (q (w 0x876290817b0726 0x23046b5854d1389 0xe941d0829706c6 0x140c2578cf905ca) (w 0x1eb43f5832f09b6 0xe4c463821d0fea 0x18e445d817b09ee 0xaae1c9817a843b))))))) (q (q (q (q (q (q (w 0x117c6ba89970e11 0x20bc56a86390a46 0x25a21b6c8bb118e 0x231c0d0836d118e) (w 0x13dc25b821d0556 0x1c4a0d0c8bb0b66 0x1e1437b83931a4a 0x6843bf87890f06)) (q (w 0x7443d941a182f6 0x42c28b421d8e0e 0x136e50887d686db 0x1fea290cb230fa1) (w 0x6822fdc70903a2 0x39043eb41a19c5a 0x1f6c61f868b08b2 0x1faa333c6390fa2))) (q (q (w 0x132a33ac8bb1976 0xa743b886ad1b7e 0x1ab61eb8921052e 0x86c4338e6b0dd9) (w 0x2e4436487710592 0x19d4356872b011a 0x22ec1c9854b0a86 0xe44026866707ae)) (q (w 0x1fea33ac63909ee 0x201a356c7ff0d16 0x17bc28687f113f2 0x199c33a86ad0cc2) (w 0x68456988bb09ee 0x18e40bd8391009a 0x2e446e786b28cc3 0x26c2333c4f70f0a)))) (q (q (q (w 0x185c333878b0bf2 0x1dfc3c787850f12 0x1344a886610f06 0x6840bd88bb0722) (w 0xe4422e46618c72 0x5ec56986610ccf 0x71c65746618342 0x19d66bc85ef193a)) (q (w 0x1ab63ff81c70e55 0x20be3c281c70e25 0x20bc35688bb0ce9 0x199c330817b0726) (w 0x19860d0817b15a6 0x1d7222ec45d16ed 0xe4422e46678c72 0x1eb43d488a715a6))) (q (q (w 0x68445d817b0cc2 0x1b9c30b86e08343 0x19863bb878288bb 0x6860bd838b0341) (w 0x1c8233acbeb0e49 0x1fe43fd86c11406 0xe440bd475d8fd6 0x2e3c3558dbc8eef)) (q (w 0x8c46ce80d70eba 0x1342a88c2b18d6 0x303a355c63903d2 0x323c6888c171bba) (w 0x1aac1bb8373171a 0x109421682ab1382 0x2d64281862306ee 0x175c0bd84f71816))))) (q (q (q (q (w 0x3612155c7770342 0x2d641bb842d97e6 0x25dc19f8e5b0952 0x175c0bd82ab0cda) (w 0x5ec1c58e2d0342 0x2b4c2eb83ce82f7 0x20420bdc1a102f6 0x1e3a0d0c5ef0be6)) (q (w 0xaae0d0878d0bd6 0xf3e3ed85971015 0x13cc31c84370a45 0x83414a44378c72) (w 0x694190829700f6 0x692291c639074a 0x18e425d41a58c72 0x149631c85248977))) (q (q (w 0x13ca0d3c639034d 0x18e428f44f38c72 0x12fe31c84be8a3f 0x12f2260c6390981) (w 0x18e427a44bd8c72 0x110631c844089eb 0x10fa221c6390885 0x18e4222443f8c72)) (q (w 0x17ae31c896e888b 0x28c2355c6391339 0x18e4554475d8c72 0x25a631c8ad08eef) (w 0x6a026c6390099 0x18e4538401b8c72 0x144631c851092df 0x30924cbc639147d)))) (q (q (q (w 0x18e4639499d8c72 0x271631c89d89363 0x12e24ecc6391409 0x18e45c044b98c72) (w 0x281631c8cd09407 0x319250fc639143d 0x18e42734a318c72 0x28fe31c8d8e89cf)) (q (w 0x36d2538c6391b05 0x18e42cf4aa98c72 0x17e631c85f88b3f 0x18e632489cf1019) (w 0x146a568c38f0e51 0xcf4587451b8aae 0x2c3e0aa81a295ab 0x102c21880530aed))) (q (q (w 0x3134145871280a7 0x102e08784be8517 0x6925acc3c7097d 0x163c2d64b778516) (w 0x28a46254b818b02 0xe340264b918e5e 0x302e03f81a497d7 0xa1a612cc7b0d79)) (q (w 0x24c5414c338c66 0xe2c3d14c3f92ae 0xa2418d81a702c6 0x150c2a4880d0542) (w 0x1fcc31d87750436 0x255c03d8bdf07ba 0x68454e8c3f0d8e 0x1ff40da8a2c987f)))))) (q (q (q (q (q (w 0x1e8c66c819502c6 0x18241c583ad074e 0x28846c98c39095a 0x2f7c22a841d078a) (w 0x4140968129004a 0xf743f98a0d0ede 0x1320dac1a1153a 0xe9414b829f052a)) (q (w 0x14bc2b78549101a 0x15142a181bf065a 0xac3db8bdf0dd6 0x6d40968129004a) (w 0xf740d086310ede 0xbf420a41b5953a 0x364c4e98a0d1442 0x6d4541840d0342))) (q (q (w 0x2a741ee8a150786 0xeb61ca8728836b 0x27c0d08c07187d 0x6d41ee8a0712ae) (w 0x28c261cca9d000a 0x30e43db84cb020a 0x24c3ba8bdf0d8e 0x255c1ee8a07013e)) (q (w 0x2a0a61cca9d036a 0x255c61c8c3f9c4e 0x110a0daca9d036a 0xc5c5084c39878e) (w 0xc6c28b4c4b853e 0x1b1c1508c4d8512 0x6d43ec808d0c76 0x23431d8c4c98cb)))) (q (q (q (w 0xc441c08d2a989b 0x79c62682970762 0x301c0da87d918ca 0xd14633880d0c12) (w 0x8e40ad4c4d8342 0x84417a8287034e 0xa24695831b041e 0x1f244028297057e)) (q (w 0x1f64046863b0eae 0x6ec385415b836a 0xc446958d7d0ffa 0xe2c3d1815b0762) (w 0x2f7c62681b30c12 0x6841a28c07071e 0x1b1c0e287fc82b7 0xe3c5ef8c4d02b6))) (q (q (w 0xc64355415b97d6 0x1e8c318870b119a 0xc6661c84ca85eb 0xbd218dc3910f45) (w 0xeb40ad87b70722 0x1aae53b8442875b 0x1b1a466c3950099 0x19c0c94a779356)) (q (w 0x31361c8804c9873 0xeb2632ca731539 0x1e8a1d6cc6515a6 0x2acc241839313e2) (w 0x1fcc54e87fd0c6a 0x27c66328ad30e16 0x1dd44f88cb517bd 0x2b4c3f9870b075a))))) (q (q (q (q (w 0x1ff40da87d918ca 0x16345d0862a875b 0x178c2f08d2b078a 0xbd24f8c1a113a6) (w 0xc44695838706ee 0x1edc17ac62b0c4a 0x68459083ad02b6 0x16362c68ce28623)) (q (w 0x34ac1d689f10622 0xc460d08b211916 0x2654297858505e9 0xeb40ad87b70622) (w 0x2a745908c8b1a56 0xd8c4ea42f58342 0x16341ca862b0eea 0x132c1eb89f1101a))) (q (q (w 0x34ac17a8729024e 0x18c459083ad1916 0x56c3db81a1153a 0xe1c57a841485eb) (w 0x2b4c69589f115da 0x2c8426583d71916 0x49c3fe81d10e16 0x1edc17a81a1153a)) (q (w 0x71c3fe431182b6 0x1edc17a831117be 0x145c3ec415b82b6 0x1bac0df810b036a) (w 0x17844e942f582b6 0x109c1d6c3c50623 0x2e9c15e8bcd0b5e 0xbd402681a10a92)))) (q (q (q (w 0x1384343458d97be 0xd9418d49d589ba 0xe924f8c2a30637 0x2e9e0df8af58c62) (w 0x1d5c4ea89f118b1 0x2e9c17a804d0c62 0x56c375832d0ffa 0x25a24eac8050f92)) (q (w 0x18ec346850d0832 0xc6c62c441988be 0xa8c17a804d0c62 0x1d5c2fa81bf0832) (w 0xcb43fe880d174e 0x6d43ec815b0dd6 0x1ff427089d5100a 0x1494406815b0dd6))) (q (q (w 0x18c42c6880d08be 0x1bac0df81b50fb2 0xa8e5ef87fd02b6 0x29da17ac30d0691) (w 0x6d43ec81bf0546 0x56c3758bdf0216 0xc6e0468bea8547 0xe343db44198f6e)) (q (w 0x106443387fc8b1b 0x56c37581b50fb2 0x1dd2151cbdf0546 0xe3c1ca87b710ae) (w 0x1066151815b0dd6 0x1eda346c1d70ff9 0x10643468867871e 0x1066151815b0dd6))))))))) (q (q (q (q (q (q (q (q (w 0x18c4346c9111755 0x25a429789ea92d3 0x1bac0eb832d0a92 0x20341c787b702b6) (w 0x25a60d082a30832 0x25a4613868d0a5d 0xe543db832d03ae 0x56c3758631071e)) (q (w 0x106440685490546 0x6920adc7fd0342 0x74c40e41a180f6 0xa8e049845483a7) (w 0x2d4220cc1c50349 0x1554589468d83c2 0x11e24b4c60d0c12 0x88459f49d5883a))) (q (q (w 0xa1c06d804b0032 0xbec0d281a30512 0x36e13981968033 0x661d280190745) (w 0x263a110c58915e5 0x2f3217dc9c104de 0x2d1c3f349f18b02 0x17e62fc852494ef)) (q (w 0x2c4e31a863b0c62 0x1e3259fc08d0031 0xd941cf415b82b6 0x8f432c81fd064e) (w 0xa1c10782110472 0xe4c6ae41fd8512 0x1f642cd8e1d047b 0x56c0b581b10136)))) (q (q (q (w 0x1b1c1ca87750c9a 0x6cc0e8870b03b2 0x1a12193c1c70e52 0x33a5d3c095011e) (w 0x3f40c18bdf8ba2 0x165470e4c598292 0x3164639c80d18cb 0x5b434280331aba)) (q (w 0x1dd41938ba70362 0x19340ad8393072a 0x74438581d90d8e 0x71c39481d70dd6) (w 0x56c70e43278366 0x1dd440685950c9a 0x4fc07e8bde98b3 0x2b4c2e88df297bf))) (q (q (w 0x166c70e4c7b89fe 0x2f7c63d8192991f 0xe4c1ca8d5d18b2 0x2e9c342806702da) (w 0x1b1c1938121024a 0x76439486eb0e16 0x6cc0e381d703a2 0x191426a851e864f)) (q (w 0x6244a18b82974f 0x31924a1c37f06f6 0x219a62cc15b0c92 0xb145c14867864e) (w 0x50407d80cd1afa 0x31644064c9d827e 0x368a62cc7b70596 0x316406680390286))))) (q (q (q (q (w 0x5c46ae858d0eea 0x1bac3db806700ae 0xcec5c1458d8d8e 0x3296162815118b3) (w 0x32d664e80cd057e 0x1c2c0c180711949 0x31661a08c58994b 0x32d40388ca50762)) (q (w 0x1a14012801f1286 0x1bac3db80e90b1a 0x5422c6c70b0d8e 0x62c5c189438072) (w 0x1c462c83b106f6 0x3146028b82994b 0x1c462c8ca5058a 0xb1466a4ca58e16))) (q (q (w 0x6441bf837b1706 0x32763858ca5193a 0x3164652c3830761 0x2e0c07d848e996b) (w 0x123e65a80b9058a 0x1c41bf8a891af9 0x1c2c2c68c9d091e 0x7140dd86eb0d8e)) (q (w 0x6cc43387290382 0x1f9a247c3270f6e 0x10941e28863174e 0x51440880d708b2) (w 0x6441a284f70962 0x1c41bf8d7d032e 0x2ad45c1458d857e 0x219e2c68c5901f6)))) (q (q (q (w 0x51c0c880391afd 0x219e2c68c5910ce 0x3ec0c58dcd1705 0x36cc5c14ab598b2) (w 0x2ad40a38039018a 0x1c2c2c68c5910ce 0x1ca40e281bb0d8e 0xc9c3db81b3071e)) (q (w 0x9c2a1458d891e 0x15c32186850052 0x51407b80cd01ae 0xa622c8ba6804f) (w 0x34c433c07b034d 0x1f9c08c802902a6 0x66c27b852b0992 0x9c2e880d68a57))) (q (q (w 0x2044295814501fa 0x1c41bf8d7d068a 0x9e3c68205057e 0xdec0c28cf71705) (w 0x33b45c1452b98b2 0x316429583b1058a 0x6ec363870b004e 0xc9c3db81b3038a)) (q (w 0x1edc568858d091e 0x7045684027864e 0xc9c3db80270dd6 0x31e063819a804f) (w 0x3872193c09319e5 0x14ae3ec848f8b26 0x64a2c6c64b18c9 0x1ff255ac06702da)))))) (q (q (q (q (q (w 0xe4c3944027804e 0xd84597862895a3 0x35740b8837904a2 0x23462a4c598016) (w 0x1f9c08c878c98ab 0x112620e8448993b 0xdcc1bb8ca71705 0x15f40b389e915fe)) (q (w 0x13c414b829f101a 0xe4c4d04cb59aba 0xf4c2a780710a86 0x2b9c2f083c50a06) (w 0x26862c283770c4e 0x32ee26a8e0f0fcd 0x108c20889a113f9 0x3574124857700aa))) (q (q (w 0x9dc1c884f10b0a 0x357412483770b0a 0x165440d49a189e2 0xa14106896c9037) (w 0x16541c587b7053e 0x1e340a68c18997b 0x1ec0d28105141a 0x1154350831307f2)) (q (w 0x2b1c3138bfb10da 0x9c2be897d1236 0x306465e880c9833 0x13fc11b877506f2) (w 0x397260cc24d15a6 0x113c40684590c92 0x30642b783d31656 0x1ff456984f7004e)))) (q (q (q (w 0x191431c88109657 0x201465a80188c73 0x18dc31787570f92 0x32f603d84449833) (w 0x1302668c4890981 0x149c4cc4cd5878e 0x33b622c851099c7 0x33ce096812b0e75)) (q (w 0x13ba67bc6131c39 0xc243144d1389ee 0x1caa6a0c5e30c12 0x100427a4d7597a6) (w 0x360e20f84109aff 0x31026c2c0e70991 0x317c6c7cb8d0c9a 0x25f42aa85890c0a))) (q (q (w 0x161c3508d8e92fb 0x319c115897d078a 0x16a43018b1f1176 0x8ac4be83c50b0e) (w 0x25f645d8c671236 0x16bc2d685550535 0x25f645d891b12fa 0x2e3c3fd864b0f5d)) (q (w 0x22ea4bec97d0c97 0x25f64be864b0622 0x2c7e3fc864d0f65 0x1dea5c7c2dd16e9) (w 0x1e826c9c7850c9a 0xcfc3074d9d85ba 0x1eda62fcc5f0c1f 0x1f426d9c7fd0c9a))))) (q (q (q (q (w 0x36d64be87a90c9a 0x363a6dec64d0df5 0xa345e64dbf8586 0x1dea6e6c52f0aee) (w 0x387a6e7c6d9021e 0xda46184ddd91a6 0x383e04084409c0f 0x150c1ca8ae30ed5)) (q (w 0x2aa571c3f507de 0x30ea70fc1b1072a 0x2b146d94e29865a 0x16a45638afe9c5b) (w 0x14bc1ca8ae49c6f 0x14bc0174e3d8afa 0x18341158d8f0562 0x2f344e985e30a92))) (q (q (w 0x22ec71685b31c7a 0x145714e418c96 0x15dc3158aff1b06 0x363c131826b1c82) (w 0x38f44e08bcd0456 0x274c2a485e30c1a 0x22ec71685b312fa 0x55c386497d8c96)) (q (w 0x1b0432686b69c5b 0x392e18885d09c83 0xaf44c7864b1176 0x234040804d1c82) (w 0x22ec4be864b10f6 0x2bae2c48aea9c83 0x21f46e881bf0f5d 0x21946c94e5190f6)))) (q (q (q (w 0x3904306834710fa 0x155c4be820517a6 0x394243ec8bb0c96 0x22ec4be864b1836) (w 0x36fc2d7487d90fa 0x2b4c2aa847718be 0x217443e88bb0c96 0x2f4e4be8e51118e)) (q (w 0x2f4c5758c8b1b1d 0x25f432588c71ca2 0x22025e9c87d1176 0x2bac6c78ae9109e) (w 0x21f472088bb0c96 0x220c4be887b17a6 0x55c6de88d49103 0x220446ac1a31106))) (q (q (w 0x25f443d8bd31c82 0x317e30288ba9103 0x155446acad311a9 0x390445d864b18be) (w 0x22044be887b17a6 0x2f4c72088d498bf 0x21ee440897d10f6 0x1ddc50a84891981)) (q (w 0x2eac563858f07fa 0x18742f084f71106 0x21f42f18d8f1102 0x155462f85d71b66) (w 0x21f632588bb10f6 0x12246608e371429 0x188430e85e10eee 0x192c43d85551b66))))))) (q (q (q (q (q (q (w 0x100445d8c5f0bae 0x220427b887d163e 0x1d9a325cdb51106 0x1aec71882b1103a) (w 0x305c2c4858b179a 0x2f74188864b0f52 0x319c19289d30bc6 0x2fcc2c38a328b17)) (q (w 0x162c48d82fb1382 0x274c1888bdd0bc6 0x162e3258e1c8623 0x1323b3c07f0345) (w 0x39743d74777947e 0x249c381487b8c96 0x21f632587af0f36 0x22066d28b910f31))) (q (q (w 0x284a441c57d15fd 0x387245dc571083a 0xfbc29e48d58c2a 0x34143d4497d93e6) (w 0x284e1c9871c93e7 0x3872519c4730b59 0x74472e4a3f90aa 0x25c01980d4963f)) (q (w 0x3254509811c9723 0x2f4e1c5811c9427 0x542509ca130f56 0x323c3e64c5f98d6) (w 0x33060128148992b 0xcc06b80d50306 0x10042cb89a89a0b 0x1cc23a80d69b1f)))) (q (q (q (w 0x36ce07b81929b27 0x4726dac02d07f5 0x284c72e4dbd8722 0x1f8c2fa87889b7f) (w 0x95e53482569c83 0x19ba728c5350c09 0x2a1a337c297053a 0x18c433785d71426)) (q (w 0x1eac3c08a9d10aa 0x4741c8804d0716 0x1af452485d08cdf 0x292614b829d131e) (w 0x292418bc31715e9 0x19bc3e68c4b0fca 0xe4438e87ab009a 0x284c08e83930716))) (q (q (w 0x19be3c08a9d10aa 0x1f361038209059d 0x181a524c4691cb9 0xbd43064607867a) (w 0x192452442f58c0a 0x2a1e3378e1c9493 0x1f7254eca110ed1 0x284c5a946678cce)) (q (w 0x2d4e27e8dbe95eb 0x1eaa6dfca131421 0x32ac5098bd3153a 0x19bc67b4a9d97a6) (w 0x1da45e9864b0b2a 0x2a7654e87e70fba 0x2dde38e8a1316ed 0x2a741928dbf0ed1))))) (q (q (q (q (w 0x2a741c587aa953b 0x2a7608e8391023a 0x11fa43fc20910fd 0x100c2a183c5088e) (w 0x329c111886d0baa 0xdcc1bb87450a9a 0x15f44958627083e 0xf94016814c88ff)) (q (w 0xf142238b770966 0x100c2a1841d184a 0x8b4115886d0baa 0x81c2a68ca70446) (w 0x47454e87e508fe 0x1f7c4d486bc87cb 0x2bfc16c83110e86 0x14bc2be837713fa))) (q (q (w 0x174416689e885b3 0xdcc2f3844795fe 0x15f43b482d90e8a 0x244216cc3fd0a5e) (w 0xb644e085ad112a 0x192c3d5847f07ca 0x15dc1c9838b0e3a 0x4746de87691426)) (q (w 0x2a743f2852f0afa 0x22542238a5285b3 0x192c50987450bc6 0x189c31584af0f56) (w 0xf9654e87e50afa 0x329c1118e370a85 0xe2c1ae83e50a9a 0x92454e87e50afa)))) (q (q (q (w 0x2f745fd43e5823a 0x111e29782070afa 0x14bc6de83e505b1 0xf96197898685b3) (w 0x325223fc67b0d79 0x17566de87690cde 0x1f942ea846f1105 0x2a1c2cc87e3153a)) (q (w 0x1bfa2eacdbd0ed2 0x4743ee8b5306f2 0x17562ea87df08b2 0x1f9c2ea86130fb9) (w 0x1c7614884548bab 0x2bd43d545418a82 0x16bc14b8bd315ca 0xb646de8a9d0fca))) (q (q (w 0x284c52942d98baa 0x1f762cc8e1c8e87 0x1da42be87e30c22 0x19bc3d588950e86) (w 0xb642a485d51b7a 0xb665e98a9d0fca 0x47416c838b0c95 0x294c2e8847e85b3)) (q (w 0x17442d7447f9426 0x19ec1d286bd052e 0x15661e285591426 0xc9444a85571855) (w 0x2f4c16c8a9d0fca 0x1fa444a847e8bab 0x16244608bad0bba 0x2a743f2878106ee)))))) (q (q (q (q (q (w 0x2f4c3d5864b05b2 0x184608e83910ed2 0x225423f85870ab1 0x175c2ee87450fd2) (w 0x2a743f287810bbe 0x2f4c3d5864b05b2 0x184408e83910ed2 0x12a4078849c85b3)) (q (w 0x192c337866688ff 0x15f43f1859917a6 0x2a743f282d90c4e 0xb6608e83910ed2) (w 0xe822abc5571161 0xd8c1b987450baa 0x192c3d5861105b2 0xb6608e8a1317a6))) (q (q (w 0x37425280490cfd 0x4c502896f0d4a 0xfb40aa872f0346 0x1eb206ece5d1c7e) (w 0x240a1f6c7b70c26 0x30bc02380130476 0x1a1a009c72f0346 0x283a023c4cf09a6)) (q (w 0x5641ab423b89fa 0x12961cc858a86af 0x192a267c9930975 0x21644034559871e) (w 0x6e60dc89268bab 0x18460b781710d11 0x141c25f8ccd0e3d 0x1e9419787908ccf)))) (q (q (q (w 0x192c4648e1c8cdf 0x1fc40b187a08cf7 0x1edc34588108cff 0x357c3d746bd8f1a) (w 0x1d162f98e1c8e87 0x1f12205c4d90815 0x13661da83b90ac2 0x9622b0cd5d1c39)) (q (w 0xa5453482690ada 0x9a60ad858a84b3 0x1ff22c5c3dd08a9 0x1da64e7881109aa) (w 0x13401386bd1019 0x1e062fb838f072a 0x1e34197802714cd 0x1e042be838f0f6e))) (q (q (w 0x13fc493870a8fd3 0x192c1c987a3004e 0xe3c3db878d065e 0x14d451583c4912b) (w 0x1fa444a8a15158e 0xe4c2fb83951bea 0x38fa2fbc7810afa 0x13dc2fb87e709aa)) (q (w 0xe3c32580270fd2 0x202469787dc8bef 0xe54026815b0bee 0x17de1c7864b0726) (w 0x397471f84591975 0x17dc3fe4781804e 0x38f44c885aa8bef 0x192c013854918ce))))) (q (q (q (q (w 0x17dc408838f0f6e 0x1fa610d85428bef 0x20342ca864b0ac1 0xe5402683930bee) (w 0x15ca2b0c38f02b6 0x29da2fbc62b04ca 0x9c5148b25020a 0x14aa44ac5610e52)) (q (w 0x14ae1cc864b02b6 0x1e32481c39904d1 0x22563f987a3112a 0x58c3f9452b8a56) (w 0x962488c5610e52 0x28cc22984550a72 0x11cc15e809d18a6 0xcbc633881084b3))) (q (q (w 0x46453b496f864a 0x93c2bc4987820a 0x261c3974991881a 0xd8c4b783a0930f) (w 0x264e4f481671106 0xe6432580270526 0x25bc1d242938f1a 0x192c0138bab052e)) (q (w 0x3224408496f8732 0x25bc29b8549052a 0xe6432580271246 0xa344c9496f8f1a) (w 0xe64325802712de 0x1302146c2930f1a 0xa3440642938232 0x1342cd8902851b)))) (q (q (q (w 0x3872146c7d9051a 0x14ac44a828d12c6 0xa360ad83990c96 0x1ca4013890b0fe5) (w 0x14ae1c6804d0ac2 0x18e41c68c730099 0x56c14687b70ffa 0xf1c3b486f28c73)) (q (w 0x11cc2c584550fce 0x1ca403d807f0d8e 0xe34026878d0ac2 0x1edc3d1852b0fb2) (w 0x68a146c639051a 0x1ca4013828d1222 0xa366ae87a30ac2 0x1e2295c637050d))) (q (q (w 0x9c114458b809e 0x1da61c5828c8c73 0x23123d1c5610e51 0x2064049840307a6) (w 0x203428687d9081a 0x81c313821b0afa 0xd843fe82ef165e 0x316412884f715a6)) (q (w 0x5c41c8856109e2 0x2c002802706f2 0x7845e245619aba 0x59c117886c912b) (w 0x24462a38cfe9207 0x258e5c186131ad5 0x376404686131831 0x264e1c583ec92df)))))))) (q (q (q (q (q (q (q (w 0x2fd24b7cd5d12de 0xe443ba4a0f86c6 0x299e1c88d5c9457 0x1e3253bc38b1ab9) (w 0x2a1e6b3802710ae 0x13254ec07f0031 0x8f43944af58a2e 0x116427e8b1e8e53)) (q (w 0x2e0c1bc89030e16 0x18bc2be8ae70c56 0x1ff43f984f11aba 0x25bc0ab8986963f) (w 0x1e343fe87f3038e 0x261e533804d0e52 0x20cc1b08a9f0fcd 0x25bc1bc8685165e))) (q (q (w 0x15843fe87f3038e 0x2a7e6ae878d0e16 0x1f9c0f084e71acd 0x3cc07284c91576) (w 0x1c0b783611676 0x203423486c7153e 0x116431586290afa 0x35741bc84f10c6a)) (q (w 0x18bc533804d0ac2 0x1ff439481c70fe6 0x18bc72e89870e16 0x1f9e3fe8729038e) (w 0x52c01c80fb12c5 0x4e437581e1029e 0x1b1c3978525020a 0x2b9c1d28767064a)))) (q (q (q (w 0x13465a84f10c5e 0x1ff439481c714ce 0x4e66ae89870e16 0x156c01d83d507f5) (w 0x17a41e28b830d0a 0xf5607e80fb01ee 0x1a1468280c518bd 0xf5455d81950336)) (q (w 0x1b1c543837903c2 0x18e423485611bb2 0x18a42c1857d101a 0xe642788ae70c56) (w 0x1ff43948a67009a 0x4e422c8d5d06f2 0x261c38587f309d6 0x2a9458f41398fce))) (q (q (w 0x178435e43d589e2 0x18a42b68453106a 0xd8c3638dd90c56 0xe8c40d807b011a) (w 0x8dc1ea880d0032 0x32d439481c70272 0x18bc1cc8a67009a 0x1f243ab84f10c6e)) (q (w 0x35744c987fd100a 0xfb465a8a2a8273 0x39721eacd5d14ee 0x4e427b87fd0c5e) (w 0x156e498845289d7 0x14346ec84eb08b2 0x18dc2be856d101a 0x4e427b87fd09e2))))) (q (q (q (q (w 0x13ae11b804d07aa 0x140c57f841f0ab5 0x18dc4b78b2b0eaa 0xf543f984f11aba) (w 0x189c2578237009a 0xe4427587290272 0x29dc1f644eb9aba 0xdbc1d183ec8a1b)) (q (w 0xf5431784eb06c6 0x154c1fd44eb9aba 0x12bc1e2803d07a6 0x13c4646813912ee) (w 0x117c3638dd90d7a 0x26844068b8308d2 0x1343fe845902ce 0x13ac6ae84f10722))) (q (q (w 0x1ff43178e5d0732 0x1af201ec13909ee 0x18743044469979e 0xe9423486bd064a) (w 0xe4402683d50c5e 0xe6401e8d5d0272 0x11a64f4888287ab 0xf5440684eb82ce)) (q (w 0x13c46ae803d06e6 0x204201ecd5d1326 0x25bc21983110f02 0x13dc3fe87f30c5e) (w 0x4e4026850d0732 0xf566ae8ad109e2 0x153c1e98c830fd1 0xe4c5e3896f106a)))) (q (q (q (w 0x15dc257841f078a 0x9244fe85850c4e 0x13c46ae820506ee 0xb4c02681390fe6) (w 0xf4286839907aa 0x8bc635860c8273 0xe641ea8139059e 0x203435e850d007a)) (q (w 0x14341cc804d07aa 0xf60138d5d0722 0x35741b9837712c5 0x360c22685428273) (w 0x18ac31385770c06 0x258c1a582490b0a 0x29dc2788d5d0272 0x2c45ba886087ab))) (q (q (w 0xb5c6ae8393178e 0x8cc0038783064a 0xeec177800b07aa 0xf4309830114ce) (w 0xf5650887f08777 0x62286c32d126d 0x18dc317814b0366 0xeec3a387bf0fda)) (q (w 0x1e0c5e3850d1ace 0xc1403d82d70c6a 0x184c5f087f1053e 0x13453b83ed007a) (w 0x275c59782ef14ce 0xcbc18f455b89e2 0x156c08286090fea 0xf430987830776)))))) (q (q (q (q (q (w 0x29dc1f682d70c6a 0x2f40a5455b965e 0x39405480bd829a 0x156c003800b01d6) (w 0x18d45e3850d1ace 0xb5c53b83ed14ce 0xf430987830776 0x132072cd5d0726)) (q (w 0x53603d8a670a56 0x29dc01e86131311 0x1db466681a48777 0x5dc03d8885004a) (w 0x53411b836100ae 0xa7c1dd8018829b 0x1efc3f686370c5e 0x13401e86130e8e))) (q (q (w 0x29dc1f6807b14ce 0x16c224452b978e 0x156e14b8ca68893 0x11242bb8237050e) (w 0x13431b81391206 0x13c42be807b14ce 0x174448d80ac8ac3 0x59c14b814c8adb)) (q (w 0x18ac5f084af0ada 0x299c6ae834f0ac2 0x1fc42be8bc701ca 0x13c401e86130a56) (w 0x5bc0c840e58776 0x294c1978782829b 0x1fd4189814d1c76 0x30409c8bcf17c2)))) (q (q (q (w 0x11cc16480b91c92 0x3574317857d1466 0x29dc1f6803d0c26 0x1c00580b10152) (w 0xf542788a6701ca 0x299c026803d0c26 0x2f2060ca7707da 0x4146668d85020a)) (q (w 0x21941928d67034a 0x2f1c03d87830182 0x394003800b0152 0x2624533803d0c26) (w 0xe4c53b803d0c26 0x18bc41e40a99aba 0x1fd41978a52817b 0x32c06340c1979e))) (q (q (w 0x183434587f4818f 0x8f44c483ed009a 0xf430987f118d6 0x29dc53382cf045e) (w 0x39641a89548197 0x360c00586a71661 0x12bc20f83c501ca 0x2b342c786270ae6)) (q (w 0xb4c06582490b0a 0x2a453384f11aba 0xf4309878314ee 0x39242e880c08197) (w 0x2cfc6ec40c18c5e 0x1efc3f686370c5e 0x13401e86130e8e 0xfb411e8bc714ce))))) (q (q (q (q (w 0x1152169c29714ee 0x246c4368e090a6a 0x2f8425780c105a6 0x2624065857d0c56) (w 0x8f405484f11aba 0x184c3c18a7707da 0x38ec1d140c1807a 0xa5c060836306f2)) (q (w 0xfb411e8d5d0c5e 0x30601e861314ee 0x258a065c62f1039 0x359c3fa8b2115d2) (w 0x2b9c508832d065e 0x1342788d5d09ee 0x8f471783ed14ce 0x397401e861314ee))) (q (q (w 0x29dc11e8e2f0c5e 0x3762169c03d0c26 0x2a422c845f08aa 0xf4309878305a6) (w 0x2a601e86130fd6 0x27a4653813915fd 0x1fc409cc57d02ce 0xf430984f10152)) (q (w 0x4e427840a98182 0x2e746b540c18182 0x30405e87f08273 0x29dc1f6803d0c26) (w 0x262205eca67009a 0xf43098a77047a 0x183429a81388183 0x359c3fa8c8b1642)))) (q (q (q (w 0x2f4192832d065e 0x35743c180a90182 0xfb401e861309e2 0x79c06b403d94ee) (w 0x2f615887588153 0x30639386490e41 0x1b8c39081bf0e85 0x17c40ad41399ba2)) (q (w 0xb4e68e87aa847b 0x1fea189c41d1431 0x127a1ddc9bb1b4e 0x8d454543d58956) (w 0x14ae1ea860887db 0x118e5d184630ff5 0x1fea2b0c3f513a9 0x1034297456d8b2a))) (q (q (w 0x36aa301cb4d12ae 0x33da309c00500d2 0x1fac3ef859b047a 0x1faa11ec7d10ffa) (w 0x19143cd46398c36 0x121211fc915047e 0x2346264485939e 0x115c20e84548d0b)) (q (w 0x1bae2eb870e8d7b 0x1ca636086450d91 0x2d923a3c9cf0621 0x2484405476d8c5e) (w 0x1eae31789288f03 0x7a23efc4330621 0x34606980d10066 0x7a61b083911391))))))) (q (q (q (q (q (w 0x1eca3f3c4d51ae5 0xec23f4c7910c32 0x87240dc2c50682 0x1faa10ece2b0c2e) (w 0x185c71c481d9926 0x20f642583931c5e 0x2186425838b103a 0x6d2432c4331c41)) (q (w 0x175c2e341b58be6 0x1216242864a910b 0x2ad240dc1e71035 0x166c62a492183ba) (w 0x32e0e180ca9253 0x35da309c2050c25 0x17c467b486590ca 0x24de0f08d049263))) (q (q (w 0x1db2072c3c101c9 0x704273476d8386 0x25562c3862a89cf 0x11e2333c4b70ccd) (w 0x19342cf49638782 0x10de31984368b3f 0x2f7a4b7c64b1a35 0x78463d498783c2)) (q (w 0x191e3238e1c9327 0xe8e1cc864b0745 0x258a333c5f10ccd 0x1a8c16c49638786) (w 0xd0419d80089343 0x38607081329393 0x1eca4eac08d0099 0x284446649d79bae)))) (q (q (q (w 0x1f1430c87929433 0x294e1c9884a9457 0x2fca533c38b1095 0xd8253bc37706e6) (w 0x2eb423f842b14be 0x25dc2a48a770c52 0x13c445585d71162 0x297e6a3884b096e)) (q (w 0x2a1e314842b1759 0x13c452f886f1a8d 0x2a7e0d0845494bf 0x46455ac39115e9) (w 0x24be49787129577 0x2aee42588611575 0xdac022801505c1 0x14543518c5716ea))) (q (q (w 0x185c38f40158742 0x11cc12b42e18e4a 0x284414b8d031952 0x95e026862f074a) (w 0x13451886c310c2 0xcbc52982e10232 0x297c53389d70cc2 0x1a8c0a983610722)) (q (w 0x325c4d9870706f2 0xb84330884b10c2 0xb821b5c61714a6 0x26ce3308a531576) (w 0x95c35f436b86d6 0xd841c8804d1462 0x1c04351837902a6 0x275c197884b10c2))))) (q (q (q (q (w 0xb8408c8a5f14ce 0x325c1b5866114a6 0xdac3df80151366 0x19844eb832f05c2) (w 0x299c425834f14be 0x13c42d9862f14a6 0x1a1464b401590c2 0x1cbc0d18105168e)) (q (w 0x5416c884b10c2 0xdae197866084af 0x95c425839305c1 0x1c1c30b870084af) (w 0x26ce0bd86288d0b 0x212c529c38b13ad 0x5ec3ef8bb094bf 0xb642eb82a710d6))) (q (q (w 0xe2c1b084f1002a 0x2aee425825702a6 0x5ec0f48a5112ad 0xb64314862710d6) (w 0xe441b084f1002a 0x7a6425825702a6 0x13c40bd85bf1441 0x164713820095a3)) (q (w 0x206457f4a5194a2 0x20ca40cc06114d2 0x20640fb89cb15fe 0x2b442e6849914a2) (w 0x5416c817b0c3a 0x54c1c8836109e2 0x20660f4884b04ae 0x2f041eb85bf0989)))) (q (q (q (w 0xf14278801505b2 0x34545088d030b0e 0x7a42ef88190c56 0x275c55d8d4706d6) (w 0xd841c8838b009a 0x5416c8cf910c2 0x212c12b815309e2 0xdae1b583a083d3)) (q (w 0x275c1b1886119e9 0x212c0f4804d06de 0x155c1b58d469033 0xd8c27888610c5e) (w 0x212c0f4836f13ae 0x55c6b588191a06 0xddc12b839305c2 0x7a41bc868506e6))) (q (q (w 0x7a642583911096 0x13d212bc1590e05 0xdf4341436b82b2 0x1a0e08281a68aaf) (w 0x103a342cb270099 0x390c3e7440f883a 0x37543cd48198fde 0x72c6dc86e290c3)) (q (w 0x2aee51b875894a3 0x1e7a568c38d1bd9 0x18dc21b81630722 0x166c02685971c8e) (w 0x13f4654870695cf 0x1341588ad115ce 0x165c7238c030b36 0xad18d22)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14794586003383372562438),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(9,1193225992035504769351963476334033625973735442),(10,128654806835287),(12,174242850776866923983668606799832529756174),(13,98531808126558274660712520),(14,70427603630808318149271692),(19,16241279009),(20,941318849084227671),(23,127558516850856),(30,1982587),(35,123314123386405015691821122),(38,1425454),(41,8707921669663579807883),(50,12953460790),(82,932341339932188702),(83,1080969473349263407),(84,62871263855890825760309384),(86,927837191354318991),(87,1094492921246490777),(90,869293696008462390),(94,8892141389879100956840),(96,131951999590430),(97,1094492920844198035),(99,66498631664601462463430801),(101,4538191806897808728081),(104,4219216619733198971018831429992583),(109,71636972158769917806723212),(110,1427413767118334867879931445728785172833493021),(112,963857191810539654),(113,8117414157133615882380),(114,113812943544462),(127,436884901942657053),(132,1012654900665982928595003260938),(142,14362820694),(143,118477903405421912725274630),(156,105563720712225),(166,56826413324833400558870668),(173,16241320050),(175,117570471175457090184601610),(178,127557778874534),(179,132506923434160),(185,8855279415932480438384),(186,1017931727178555526),(188,102265185861787),(189,133605495595214),(199,121508719665298),(204,66497856869826268782346380),(208,78617229123606),(209,17594266632206),(210,17594266599438),(211,17044175241230),(218,133054799470647),(219,86871888756769),(220,4722659249284775665693),(222,86871620321313),(229,711654513232846881),(231,864776900026572833),(233,4722659247634904195089),(234,3894655970672827581642032573849633),(244,15704932475),(250,9150666048725119484038),(251,94018043199622),(252,98416089710726),(253,124804368777350),(254,1427397433564093841277538068119132134667599886),(255,92918531571846),(256,95117554827398),(257,99515601338502),(261,106994436554919504933109802),(265,1103515515275272358),(269,95668787273862),(270,8633941003394687442977),(272,132505111339181),(276,355810211233259546),(285,436899196600541213),(286,8929188015253968650287),(287,9150639005139001679915),(288,10994736881380184383498),(297,837765199746654346),(298,1053944579064430763),(299,702614324535320603),(300,1085481322133446801),(301,1053944579064422538),(303,133605830860978),(307,39216688520812842345942549993809485964),(308,1089976671128141934),(314,72846488431799445993480224),(318,34760712756848120325087279),(325,117658348617751),(326,16241868914),(328,11879637135),(329,4353823459647710224415),(332,1121531013564604623),(333,132507057684680),(337,936862535235281035),(338,132506923532405),(339,136905506914492),(341,16644980855),(361,7896071217903967928342),(362,3947959051882494025745),(364,1753174),(365,9039926980311222476850),(367,133605831139541),(368,128653464657950),(373,102266662445202),(374,133053390684339),(375,133052988022930),(376,132506990485670),(377,133053390676114),(378,1121523863450353816),(380,436896998114123801),(381,136905372598445),(382,121510196502728),(392,136905372467278),(393,129206643695786),(395,294653608033182348305372545055),(396,7932775552117721653262),(397,106108173934607),(403,62871780292669494613074056),(412,4464621008332886638617),(422,136351858401432),(427,4501415417289308979229),(428,851243555451494426),(431,116010960453811),(437,4501415426636164587549),(438,2914833287466285522969),(452,1085497267400786077),(465,35738154827808),(468,9187293788211378331784),(470,136905372565704),(477,594275901996660088556036481046),(478,4243161012903637934105),(484,869298643206905995),(486,1765453939715137542),(487,1117021364273741935),(490,134706416476306),(493,936862535503962257),(495,968388282986668167),(498,544971293066715168),(502,576944138164639343426764243097),(504,136904835760332),(511,16617195862012337906097615151594356742),(513,14027399334),(514,8670987639222433071242),(517,4464643538427195088921),(519,128656887890123),(522,9187559541275551695048),(524,436866207761702926),(534,1121529909959033000),(535,544965794837422121),(538,8892199941622528737425),(539,302090920856209824533436432410),(543,495439944778072134),(544,495439944778072078),(545,495439944778039310),(546,495439394686681102),(547,1090003616210059433),(548,14027415695),(557,133606502392010),(558,128653062004760),(561,131955220938833),(564,1085496716839846064),(574,131955422773392),(575,121510397894811),(576,716156463526002742),(578,132504976629838),(581,67128488540726147120970056303080964130),(583,576527830432489551),(584,12470512451469814947858),(587,1099008064873668765),(589,134703866249397),(593,130307833077937),(594,67078129041473),(595,8966176083396844109958),(602,14352080331592878678034),(604,316941969902793790093026131999),(605,531473140380483654),(606,531473140380483606),(607,531473140380385302),(608,531472590289027094),(611,968389381894381715),(615,160629894382547443879281153818676974141446),(620,1053909390396850243),(621,72543149586752627638919200),(626,1085497266528444559),(627,38689980096168726517506073),(629,132506923270320),(631,549489738181656650),(632,16242262139),(633,549489738181591066),(634,549489187821797402),(642,4243188036150737166358),(643,517963990832963654),(644,549504033309335631),(645,436881601528569878),(646,4353724365611158724633),(647,1116991675178483841),(648,544988887132012576),(649,16711614645),(650,391843406298734606),(651,355810211233259542),(653,136905372475561),(654,8375371313497647243314),(655,576514084792107088),(656,927847086824210465),(657,29080310734375971270807793811272753174),(658,576514084523606048),(660,9187577551823958278313),(661,1121529362283692178),(663,16242262243),(672,8560307178080120127665),(683,133605428306101),(684,1302657),(685,132506923114545),(688,1080992017700995275),(689,133605428469948),(694,131948845203503),(709,918828892453724301),(710,549504033309073455),(711,129206173704365),(719,302093037066712476841127903264),(722,544971292731129894),(728,8892393620597372199057),(744,132505379938449),(745,851282595832750218),(746,72544182757539843632652302),(757,508960090112655377),(763,1062978719844106413),(764,21270122686145945190439363693699784736),(765,1080949679992610849),(769,8929192519405902348427),(771,1121529913448865973),(775,1121530463204581529),(776,8855279414832968810608),(777,53199119357152700186869899),(796,8255176763),(798,1053944573828915243),(799,114363102126215),(800,9150512907644480372814),(801,1117024664621293736),(803,549505682912428097),(805,1572993),(807,14351864145614343323654),(808,1085495067438227601),(809,14499438098204019736582),(810,14647012050793696149510),(811,14315123789751604543522),(812,14942159955973048975366),(813,15089733908562725388294),(814,1012665177679282912195445588002),(815,1121529913650028701),(816,15704481846),(818,2271877479334687806636249575604240),(819,711631968949428294),(820,5903674262249538740366),(821,3187043),(822,16712097976),(823,9150449853946866901047),(824,3186987),(825,48362678163893039809028237),(826,1053929179525505054),(827,4243165518152532975645),(828,1094498968695120058),(829,72544183117882244614504478),(830,711649014735487006),(831,1080966172666748955),(832,3187015),(833,83015208484878),(834,783718151765753870),(835,15052993570294320398402),(836,1080944184179867760),(837,4464621008333423632416),(838,6789108968389319221393),(839,129207784562893),(840,128656685785184),(843,702641815480746012),(844,1116972981198831736),(845,72845455256526777952116878),(846,1053922586415644778),(847,4058693567217867997198),(848,15839207605),(849,391843406298734618),(850,414381198463688735),(851,1090000867430719627),(852,83572547919905),(853,7932595391639884849166),(854,1116979577060073505),(855,436892596644823057),(856,133606502006965),(862,113813212414094),(872,684627416971264024),(885,9187573055373908082865),(889,396364600662482975),(890,1099010815867715793),(903,1099010266178748593),(904,136349643120727),(910,936862535235543207),(916,136349106577424),(918,111611974123661),(919,17594266632214),(921,80273610948662),(923,837749804301860922),(925,864771402066083904),(928,927821796849270862),(929,864774695634083871),(930,576527830231138359),(931,16712081486),(932,80273610948698),(934,80273610948704),(936,436896997308817433),(938,14832705692),(940,98968060395688),(942,576527829895405623),(944,9150679567226556186822),(945,116009685147786),(947,211686776753045521),(948,16241926258),(949,136903225057464),(950,4538191809096831983633),(951,118211392749703),(952,132504641470609),(953,6973711486325084610614),(955,6862972500922100604950),(960,614088986368839972324651696160),(971,1117010367815032890),(977,16241279006),(981,4538444013425616412704),(998,1080969475833340078),(1006,576527830432440367),(1007,136905372590272),(1011,4464643554371925893176),(1012,1053947878404218944),(1033,783705507583754289),(1034,968361341193633816),(1035,508960089509019718),(1036,70729761370784474388193327),(1037,869298093518168209),(1038,15704481888),(1039,3579078210303484485654),(1040,1117024659184681049),(1041,1058459725644046478),(1042,932357836364963985),(1043,837722313356206107),(1044,133606435258566),(1045,436897547735801887),(1046,136353804386393),(1047,86865781112865),(1048,1117024664151457990),(1049,118211460325511),(1050,116562259992721),(1051,954876934080757899),(1052,128656685785142),(1053,716158662817660982),(1054,1053947874176147489),(1055,1080949679992873053),(1056,29319808824925078294028319),(1057,8855301932278463569979),(1058,114363101986887),(1059,932355637073027214),(1060,118210788794503),(1061,15704998011),(1062,1085481323139948679),(1063,409860003831472142),(1064,932325396946477102),(1065,16643973207),(1066,16644751479),(1067,4169256924873861890073),(1068,481917598943272974),(1069,579412159856348615777823473678),(1070,105563720646689),(1071,1094477525801844870),(1072,864793393237540897),(1073,118211527385238),(1074,72544182690003443488702478),(1075,78617161973782),(1076,102266997989522),(1077,16375980203),(1078,132506923630800),(1079,136905506832562),(1080,132506923581642),(1081,103914385440826),(1082,12952387614),(1083,3948044634570407501871),(1084,851267201528234014),(1085,864741711359246368),(1086,7084387479603508609056),(1087,1121528264315601077),(1088,837755294745616406),(1089,1085496716839944380),(1090,136905506963666),(1091,118211460325578),(1092,8338896711798526165126),(1093,5866722219609308266574),(1094,16644055130),(1095,136353267245134),(1096,117660630048832),(1097,117658348347422),(1098,7416298266895443984529),(1099,136353803870262),(1100,136352327532601),(1101,14315123807345938333762),(1102,436899197137412125),(1103,136350046019614),(1104,1080977170870689822),(1105,7084265876919165763648),(1106,1117025761380720704),(1107,136352327721024),(1108,16643973216),(1109,136905506963634),(1110,133606502391978),(1111,1099011914909532372),(1112,16712098024),(1113,1085497265186119825),(1114,136350046101534),(1115,16644964481),(1116,132504909906065),(1117,1062978719844016334),(1118,132504440135849),(1119,16644055094),(1120,134156593365165),(1121,1085496717578248403),(1122,62871780463815627174445190),(1123,105563720744993),(1124,1080992564033478686),(1125,1053955573106466846),(1126,1302574),(1127,927847083804196911),(1128,927847088032440384),(1129,136349642924089),(1130,576525631207882811),(1131,118211795402899),(1132,132505111175335),(1133,131957100232815),(1134,132505983885488),(1135,9150301215920327696438),(1136,128650310320175),(1137,128654538301536),(1138,1085481323139899537),(1139,129206173802669),(1140,131955691233424),(1141,114363101986951),(1142,4501487472134567878682),(1143,4501523500931586908186),(1144,6494024117452704669832),(1145,136352328261805),(1146,7084382987553988771984),(1147,936862532081139847),(1148,7674750867052342616200),(1149,113812742193233),(1150,4353949547791886106646),(1151,481918149437308975),(1152,995357646566055968),(1153,132506923434153),(1154,9150639008432972570679),(1155,4501523500931586908202),(1156,770182610516664346),(1157,3357663238224448061471),(1158,806209208243904534),(1159,8338820100567148716054),(1160,8596727727235715833911),(1161,1116998270905163831),(1162,9150639005139001606187),(1163,14429634695),(1164,15839232093),(1165,132505379938511),(1166,129207784136843),(1167,129207784038539),(1168,8117283551094550700171),(1169,132506923581610),(1170,66497856833787026402869393),(1171,4722659249284775673885),(1172,355825057190502431),(1173,134156593750236),(1174,7121294485151041167390),(1175,864777997994369054),(1176,576523981604741207),(1177,36876591447815424003498039),(1178,64987621946012021447401622),(1179,62870636581025026764054663),(1180,4464643520833666670617),(1181,4353949547791953354774),(1182,680108418677530662),(1183,15839494325),(1184,8744306190573187645514),(1185,6789163015433339699345),(1186,136905372745894),(1187,132506990543049),(1188,9150688575525389566132),(1189,66497856829283426775498896),(1190,136903493386397),(1191,1080959577744744497),(1192,128656685785135),(1193,132505111437510),(1194,132505916776636),(1195,118211393175694),(1196,114363102093451),(1197,968390482010407111),(1198,1085485721589465289),(1199,128657693171867),(1200,121510196510920),(1201,131955691233486),(1202,118207903088787),(1203,4280162589091381600311),(1204,1121528812528042168),(1205,58337054090517623562469515),(1206,15168250022),(1207,1116998268892332096),(1208,7637843847213575487627),(1209,133605831188693),(1210,133606435012778),(1211,16712106153),(1212,932325396946477086),(1213,131953878589552),(1214,1044959372726902990),(1215,1121529913650372809),(1216,134156727967954),(1217,16376365229),(1218,70729872118832601561677962),(1219,596734554919356978718689050764),(1220,105563720204321),(1221,109412682498185),(1222,968375634912002185),(1223,136905372598448),(1224,1058470171138973835),(1225,72845934799811251266502796),(1226,136904366022857),(1227,576523981604872279),(1228,481939042305957930),(1229,355801964828901393),(1230,702593979610554382),(1231,118211594543254),(1232,963800558974787610),(1233,900821639964467334),(1234,936862535235395729),(1235,124259244040366),(1236,4058720588815631900689),(1237,355801964828868625),(1238,64382089016960390979043464),(1239,132506990485680),(1240,414381198463688730),(1241,1099011914171269308),(1242,133605831123122),(1243,1053947876122378273),(1244,14430052502),(1245,517963990832963606),(1246,55616491349509745386070151),(1247,8892199937224012447774),(1248,136905372827856),(1249,9187347845151808798750),(1250,265742616665235481),(1251,129203220398110),(1252,869296444452053127),(1253,1053956125748215946),(1254,14430126215),(1255,16712081601),(1256,95668787273871),(1257,16712106225),(1258,95662813470735),(1259,128655746359360),(1260,576523981403381807),(1261,54408008319256844086534166),(1262,414381199000559647),(1263,436899197540114461),(1264,98967590600758),(1265,132505044066449),(1266,896308694488260742),(1267,136905641001160),(1268,132506923376816),(1269,16711958697),(1270,133605092409491),(1271,136905507045596),(1272,1121528814138425517),(1273,1117005970171084857),(1274,124258706907271),(1275,3948013091778883608607),(1276,576525630670856271),(1277,11744493598),(1278,1117025764266959021),(1279,64987437370481044064665735),(1280,6862598652675005603862),(1281,62266764043590907841478678),(1282,38690127670121315522838554),(1283,932356186829086859),(1284,133055337078985),(1285,4464503914743112024095),(1286,133055337062601),(1287,129207381893181),(1288,508942495779250208),(1289,14362001441),(1290,133055337103558),(1291,851247403742085146),(1292,716134467521413152),(1293,133057081778349),(1294,132506990280809),(1295,64877025058838),(1296,14430126287),(1297,896278454763905098),(1298,127557778923686),(1299,118211795427475),(1300,409860003831472150),(1301,128655343706179),(1302,436866758121570326),(1303,4501442453732627988506),(1304,292759816382890001),(1305,1085497266461343889),(1306,118210788843673),(1307,14765433011),(1308,1053960524265021644),(1309,1053956675907190982),(1310,9187577560621528006842),(1311,1117010363922989166),(1312,103916332540050),(1313,134155184021661),(1314,8597011493599558443158),(1315,1099010266179010764),(1316,508960090381090833),(1317,16617114724944771795730637837180223498),(1318,133605092925647),(1319,70125372315537141501509776),(1320,711654513232322591),(1321,128655410815040),(1322,128655343706227),(1323,73753440528493400023326749),(1324,8744779075131332714570),(1325,1116963084520243296),(1326,102265051635847),(1327,15704481856),(1328,72845898136035275299995792),(1329,133605092925590),(1330,1117025764669882573),(1331,15705055355),(1332,114363102224523),(1333,133605830910133),(1334,118211594018951),(1335,127558516859049),(1336,7600896253739697168406),(1337,16242106569),(1338,134155184070813),(1339,124807254859944),(1340,2028466291749552967052931537059858),(1341,9039454100151123853394),(1342,9039926980311222476882),(1343,1085496717980844236),(1344,1121528813534765263),(1345,118211392651398),(1346,114912791191690),(1347,1121530463942975676),(1348,465521373494125413362618785932),(1349,64079857652130375701569672),(1350,62871226962395530910769183),(1351,481935193277063238),(1352,14429708423),(1353,36876591452328370553708631),(1354,132502963200081),(1355,127556637827241),(1356,136905372819625),(1357,193140409413007300944476585990),(1358,174242850776866923983668606799832529756177),(1359,7674777888639838052374),(1360,549504033443430435),(1361,4501523517975896342554),(1362,132506923532469),(1363,1117025764334338260),(1364,117655663566870),(1365,544757697290793403921059741836),(1366,515045623493308057539496787994),(1367,1062978719844114637),(1368,14429659271),(1369,118211594150041),(1370,842216563175317526),(1371,936862535235526815),(1372,8634008583232654786698),(1373,120958292951208),(1374,16712097961),(1375,134156593627341),(1376,136904768766126),(1377,132506319511753),(1378,16712098033),(1379,132506990485703),(1380,62871485144761566481203340),(1381,1094506661450473502),(1382,14765400237),(1383,15571107879),(1384,8634004063134514012191),(1385,14832697501),(1386,136903493427381),(1387,596758131703268320425678889042),(1388,932325396946477110),(1389,1121529913046163637),(1390,8375371313497579864114),(1391,1094487969752801310),(1392,136904768495769),(1393,1121511219670540422),(1394,136905372745902),(1397,132505916514461),(1398,129207381631133),(1399,1058460275534192779),(1400,1058459725174284427),(1401,1085497266528559277),(1403,544755278406032920444406988938),(1404,4243192539750297198647),(1405,72846488431799445993488416),(1406,132506990420137),(1407,129756399468732),(1408,869296444452053046),(1409,1121529913046393045),(1410,1121529911972421813),(1411,53199119357155448965939336),(1412,127558517186767),(1413,4722803382617142657056),(1414,1058470171474780360),(1415,265729972281516046),(1416,409845160357371918),(1417,299617459219596615550576746528),(1418,7084252339176946802713),(1419,134156190752941),(1420,64383048328715367900954771),(1421,711654512695975969),(1422,1117024664151195814),(1424,16711491737),(1425,7600923335265207566369),(1426,3357699267022003896351),(1428,118211728736406),(1430,9003074027855427272736),(1433,118210788909194),(1434,36876296263881447094837295),(1435,941365585442832528),(1436,7932816107058786025568),(1437,98416425255046),(1438,1094498968359354514),(1440,48060409819999336426815512),(1441,968361341193633882),(1442,124258102919302),(1443,14430101654),(1444,5903674262249538699403),(1445,864774697849143329),(1446,124259244040358),(1447,70726661885388345387114522),(1448,6789122481387425939603),(1450,118211728736455),(1451,1017931727178678406),(1452,896281202939060246),(1453,128107534688406),(1454,15167774855),(1455,581900130410785320858819879050),(1456,133605428207773),(1457,117657945956491),(1459,136902889504952),(1460,8707921672960638042284),(1461,136905507037410),(1462,129207784546474),(1463,8560181023403812446222),(1464,927828394320977935),(1465,436899193714614286),(1466,391843957598208031),(1468,1085496717980590253),(1469,14362271834),(1470,1116991675178483832),(1471,1121530461661241528),(1472,1085496716772851885),(1473,1089970077414260850),(1474,837768498281513018),(1475,806192165813674015),(1476,810742502202261534),(1477,9150688575523980214422),(1478,864790096045736000),(1479,4243142982560129671199),(1480,62870636662092568835793031),(1481,128103306305670),(1482,133606434980006),(1483,133606435258534),(1484,121510397894802),(1485,7416311777694326096007),(1486,129207784399021),(1487,129207784300717),(1488,136905372442797),(1490,1116978479696125980),(1491,544988887400505424),(1492,837755298839748666),(1493,132506923630768),(1494,136905507045564),(1495,435806883542358030672054009992),(1497,8375371309099063795754),(1498,968389379210018962),(1499,6457072074813548388382),(1500,130307765969102),(1501,1085496716369961130),(1502,134156257697949),(1503,1117025764669620397),(1504,132506319397033),(1505,8892141388778314014750),(1508,869298093518282912),(1509,436884901741330463),(1510,136905372827824),(1512,549504033108009025),(1514,436899747295928345),(1515,16712007861),(1516,113257147531311),(1517,133056612335782),(1518,16712081577),(1520,134156593750204),(1521,36876591447815424607707186),(1522,62265509529859517418168362),(1523,9187577554575019221164),(1524,136905037152437),(1525,1581102),(1526,131948845293658),(1527,16712098027),(1528,136904365695145),(1529,124806650757288),(1530,129207381893308),(1531,98967590600871),(1532,1080977166776803382),(1533,1117025764334076084),(1534,8855148803289835233310),(1535,86869069873182),(1536,900812294585450633),(1537,131957100494959),(1538,6789217058629136621704),(1539,16711688361),(1540,927828388281180175),(1541,211686776753012753),(1542,869296444452053111),(1543,810742502202212376),(1544,120960574726301),(1545,1053941280395296874),(1546,98967590625448),(1547,927840490828922958),(1549,136905372278937),(1550,1085480223561449648),(1551,1121526065225236665),(1552,134156257861819),(1553,85765866643483),(1555,1121528813534429352),(1556,4058499894839288782865),(1557,136905507012792),(1558,7932820613957418115208),(1560,517946946456313882),(1561,580990743364321294),(1562,127558516801583),(1563,4243188036150669549590),(1564,66496823744058005491163275),(1565,517946396499173398),(1566,1053944571010342955),(1567,118211392692362),(1568,98967590600800),(1569,133606435012781),(1570,544755279439118145865691332752),(1571,517946396499173414),(1572,711654509138894875),(1573,294663884419202946561789394975),(1574,1531950),(1575,810742502202146832),(1576,70729023068623182334517265),(1579,391843957598109727),(1581,1049431081818857606),(1582,968367938397724810),(1584,131957099716704),(1585,132505111232681),(1586,576527830432489519),(1587,16712081592),(1588,1085496718383546575),(1589,8855301948225745174700),(1590,4868293345967603203088656224075916),(1591,9187406391946964574286),(1592,968389380619354264),(1594,136902486646953),(1595,8744693534779314937998),(1596,644064778452729887),(1598,1121528812259319953),(1599,833236304170287152),(1600,114363102445583),(1601,114363102011527),(1602,1017931177355690127),(1603,136905574195384),(1605,16711590041),(1606,129206509478058),(1607,576527830432210991),(1608,1085496716705767594),(1612,1094498968627724434),(1613,136905506693301),(1614,1089988765218496535),(1615,131955220668463),(1616,1116971876787626000),(1617,1085481872895901865),(1618,869295894964732061),(1619,132506923172009),(1622,8892285521011907362985),(1623,8634004054889317974046),(1624,56826044448500371395133588),(1625,963879732268687506),(1627,1080949679992332315),(1628,544971292731113504),(1630,644075225155715142),(1631,74959230563730791508213790),(1632,5903647235703502340231),(1633,16712007737),(1634,105563317993505),(1635,1085497268139008167),(1636,136349911801884),(1637,3579060199205053390874),(1638,117653784223767),(1639,33551270455421024510140431),(1640,4353949565386219896854),(1641,8117346603139205382289),(1642,896281202871910422),(1643,134702188298408),(1644,102265185853575),(1645,1094506666081501295),(1646,72845418363038630533013646),(1647,8707655931444491026493),(1648,837719562094108699),(1649,1022375945392742442),(1650,66498483964537087903039633),(1651,55617266144289887205113992),(1652,8117382631936224346265),(1653,4464548950739385712671),(1654,941318849084194848),(1655,842259452384034912),(1656,6789154008234084860039),(1657,7932964730244871307328),(1658,508942496047685664),(1660,133605092925618),(1661,129203220439070),(1662,136905506594969),(1664,8154420235271450837128),(1665,131957099815024),(1667,7859141725703172726920),(1668,869295895300407456),(1669,810742502202245148),(1670,136905573605529),(1671,103915124400186),(1672,1080962878159519856),(1673,995362593965752394),(1674,130304208887976),(1675,70728027219221609805037674),(1676,3579078225698190778397),(1679,864778000343506977),(1680,864776896872423488),(1681,136905372598477),(1682,3948040130970779901981),(1683,98967926169768),(1684,128105185681579),(1685,1089970077414260855),(1686,6862891410292029530143),(1688,1117025764267008173),(1689,1053948423730757738),(1690,43526052304990822048587808),(1691,124807523311784),(1692,869293696008462448),(1693,16643973210),(1694,1121524415555182781),(1695,1053944577990287390),(1696,16711909557),(1697,1116998823144915064),(1698,770158970211262478),(1699,136355146326136),(1700,6161933180681942270087),(1701,1094492369276207272),(1702,128655343706166),(1703,8855491099955487432747),(1704,1089973375009251358),(1705,1116971880411488272),(1706,102265185591326),(1707,136351925067834),(1708,614061785242755238289490698271),(1709,5829603520688892936218),(1712,711652310518341665),(1713,102264782938136),(1714,136355548946544),(1716,12483256374),(1717,98967590600794),(1718,132506923311273),(1719,9150512885652569923662),(1720,1116994970222583835),(1721,4464643554371925901368),(1722,1085462078800461854),(1724,927847086958428193),(1725,465519862336850895076083253388),(1726,869295894763380881),(1727,4501487489178541875226),(1728,869298643206905946),(1729,121509860958346),(1731,70729023113682817101586454),(1732,8892389113697733558444),(1733,66800715464475091397607563),(1734,8892384604052201676945),(1735,3948040130970779901969),(1736,9150675063626324959439),(1737,72845344589573134576918664),(1738,1058470170803527819),(1739,113262180917326),(1740,8929061863884383838235),(1741,124259243778183),(1742,8855274888140710928435),(1743,102265051127866),(1744,8855504605810728960144),(1745,58337459990950886725853323),(1746,702593979610554390),(1747,8855401009271242760281),(1748,7896044216647773003834),(1750,102264246067216),(1751,837722309396783126),(1752,7121294487350735511648),(1753,66496823744058005826723980),(1754,8560226109434778157191),(1755,4464630033127280664598),(1757,7600896290027339202592),(1760,133053390217312),(1761,1117024663345430617),(1762,1116958684795871261),(1763,128655343706208),(1764,3948017612972643278877),(1765,8670879544034477555811),(1766,75264561580639609352175791),(1767,864774697177841687),(1768,864778000075071521),(1769,7084198295981418356761),(1773,1058460275534078091),(1774,136352327991353),(1775,837749804301860987),(1776,55616380669045303061651592),(1777,48362825755862776908226697),(1778,6641602569793717756041),(1779,936862535571259531),(1780,56825306493165181198278796),(1781,105565599522880),(1782,1053947873034772511),(1783,58034269170230913495998497),(1784,7084387480704832512033),(1785,62871558931738411075223692),(1787,1085496712611577990),(1788,8892389113697934983342),(1789,1085484072322023622),(1790,133605830647955),(1791,58035080944080237218766879),(1792,1085496716705276043),(1793,47153494035810483368894497),(1794,7859263322892843270280),(1795,4243043903368260198426),(1797,7933036814230678454406),(1798,4243016880121228550169),(1799,4058644027621966602257),(1800,7637672709877644050571),(1801,133605092483219),(1802,8375758671996754477194),(1803,8744815161659289624774),(1804,131952066560058),(1805,136355146293354),(1806,70376932425838),(1807,510079659085119510680716787846),(1809,74960263297668294092652576),(1810,3947959048583220944910),(1811,14429577351),(1812,4243043903368260165654),(1813,864776896872398881),(1814,9150287688078612226075),(1815,864777996384026657),(1816,927847086018904097),(1817,864770299802632225),(1818,1053921484755968033),(1820,1053947876525031457),(1823,576514084792107040),(1824,128657222721642),(1826,1053955575388168256),(1827,128656685785178),(1829,136905372606609),(1830,1085496717645291693),(1831,128656686456943),(1832,136905574080711),(1833,72544182802608279392100431),(1835,74958714018875625324142618),(1836,70728027169676516144496746),(1838,576514084792041504),(1839,70727768834179844021018648),(1841,44131105699797614385815567),(1842,1080977166776877137),(1845,118210990121095)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574519 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22ec2d68d290b51 0x66a573cb6d0afe 0x5e60bf817900a2 0x2ba62a68cc70a7d) (w 0x1e5257ac5ef1c39 0x2c7e38d87cf02c6 0x5fa593c1631afd 0xba42e64b2b923a)) (q (w 0x15c0bf45cd8932 0x27bc1398758965f 0x231a598c8ab054e 0x1ee259fc1b3032e) (w 0x24bc3954b538d5a 0x19be3378778925f 0x1e2c3da832f101d 0x37627e80dc96cb))) (q (q (w 0x11ea573cae714fd 0x16bc2c385d107de 0x9cc4f74b778b56 0x48c6f04273854e) (w 0x2ec60f08c2c9747 0x2f163bf88570db9 0x2f1e393808d0fad 0x6525e7c12301e9)) (q (w 0xadc05e417982f2 0x2f4e1068b4c817b 0xde44eb821d0f55 0x212c330836306de) (w 0x1eae1978a52843b 0x27bc10ec21d1a8d 0x872529c81d007a 0x1d64529861f12ee)))) (q (q (q (w 0xf40f482e506ee 0xc7a10ec81d1096 0x170c26481050f56 0x87415386291a8e) (w 0x7a433082d70c6a 0x288210ec84b007a 0x30844eb47ab8b8a 0x351c1e2832f0856)) (q (w 0x132c33685c307a2 0xc7408283250992 0x198416b86350646 0x5ec3d582df1096) (w 0x2f4c01e81e9043a 0x7a410e817b0f56 0x1a2c6a3421d807a 0x34542bc431d9a06))) (q (q (w 0x20b425e45798ae2 0x1de430a878c8b87 0x174e2e985768f57 0x1d1a4bbc5830c56) (w 0x2fbc4254a538866 0x7343604bd3807a 0x7360e787030f5e 0x1ea20e7c3870ea9)) (q (w 0x1e825efc7b508be 0x77c0a44c1988be 0x3bc4374c218066 0x18e443040ef81e2) (w 0x30966f58d6303ae 0x2f4c3d2861b0fe9 0x246c6f3895c985f 0x25541e2495d87a2))))) (q (q (q (q (w 0xad45c4495595a6 0xe3409c4c53855e 0x53607b814c98ab 0x13262cc0eb05e5) (w 0xcec1d84c5f8b1a 0x1e842c8879e98e7 0x1ecc3c0878898f7 0x53c18581488f03)) (q (w 0x324e2cb87069913 0x55e0ab8c490df1 0x1e624d8c4011361 0x3520abcc2302ae) (w 0x275c4b7458b8b16 0x312664986fc9847 0x324e37e83690f51 0x318a64ac52715f1))) (q (q (w 0xcb43d64c97858e 0x165c6094ca98dc2 0x32d667087829957 0x329a65dcabd0859) (w 0xf1c3b04cc7856e 0x338644086ee8ec3 0x33de4198e0b110d 0x1b2267fc1d10ffd)) (q (w 0x7a2682c7ff03b2 0x17da68ac4f105ca 0x109c4c745f78b0a 0xc242164d1b979a) (w 0x3476153866d157a 0x26ca694c52d1bf9 0x13144a985bf08de 0x26ce4aa83d71586)))) (q (q (q (w 0x26cc2b1c4ff0ac5 0x1ee41b183690e1a 0x28e651c817a9367 0x1b625eacbd51629) (w 0x1b2e36586e303a2 0x2f565ea81d71a41 0x1ebc697c1c90e05 0x1e125eac6cb17aa)) (q (w 0x240c1664d5b9ab6 0xe54468490382ce 0x357e1bc8bf49abb 0x29fa68ec2731a39) (w 0x316a557c57d155e 0x3dc0a44c5b846a 0x35de24489dc9acf 0xf74503c40d140d))) (q (q (w 0x220c4364d7f9506 0x33b626a8cec9b0b 0x14426a4c0331a91 0x1ee409386d909c6) (w 0x25409281b09b57 0x40418781969b73 0x13d2187c00b00ce 0x13542884dbd82c6)) (q (w 0x2a7614e8a9c9b7f 0x1fb44028a930fc1 0x1f8601e85330a62 0x1c9a25dc4d50975) (w 0x2a1a3f6c6c500fe 0x101c2024a878bae 0x23de01288f69527 0xe941d0829719bd)))))) (q (q (q (q (q (w 0x18e631c879a99bf 0x34ce32586451a65 0x25a425584091bf5 0x29a40314dd5898a) (w 0x24c4ac840900d6 0x1d461e3875080d7 0x256629f82331639 0xfe61fc82350ab9)) (q (w 0x2f9a534c61b0e01 0x18842e54be79a7a 0x26cc6b24d3d9482 0xb6431883a110ae) (w 0x1ee42f9815b0bea 0x75c45449b38bde 0x5b404781b09baf 0x379e70986989bb3))) (q (q (w 0x37d60938dd91b72 0x37f60b58a910d31 0x7643648dd91bea 0x49c45481d10e1a) (w 0xe3c3dc8dd70dda 0x17d416c81b30bde 0x379a6ebc5f302b6 0xb642f78095011e)) (q (w 0x379e2f9815b0bea 0x26c63d289b11015 0x34a4296891d0d31 0x332452e84fd1362) (w 0x17bc69d85f302b6 0x37646fe4a5d82a6 0x1f6c6f381b114ba 0x22a42f78393168e)))) (q (q (q (w 0x379e2fa82d9024e 0x1f6c52e816d1bf9 0xe4c2fa82d9168e 0x21644054a5d8bde) (w 0x13414e85ef0f4a 0x269c5ae80aa9beb 0x1ec6fa852d123e 0x379c3648a5d0362)) (q (w 0x1ee41ca83931152 0x17cc0ad85ef071e 0x2ae2fa82d9024e 0x1b24664829d01fd) (w 0x2ac0ef81db1152 0xe5402683930f4a 0x2ae2f7838f0f72 0x3fe5a284c31679))) (q (q (w 0x2ac3768ddd1365 0xe3c3d2804d1bae 0x2ae2f78393072a 0x1eca48fc5ef0e56) (w 0x2aa154c6c30552 0x26ce2f9815b158a 0x29765fb8bf31289 0x2d762f98ac502b5)) (q (w 0x2afc2d181650789 0x2df467c85df127e 0x2b3415b828f1576 0xb1c2ab8b7c9baf) (w 0x375e5668dd7072e 0xe341658d590099 0x128c51c4d59852e 0x177c5968a398856))))) (q (q (q (q (w 0xadc158885d16fa 0x35643dc8397057a 0x17d416c86311bae 0xa5c4d9872b069e) (w 0x17cc0ad852d1016 0x22a2596c5ef16ba 0x375c16c4d59838a 0xd3c2f9815b0bea)) (q (w 0x375e4d985ef16ba 0x56c6eb89a702f5 0x17d416c8b2d0be6 0x2d342d3871c9baf) (w 0x1f6a38ec3dd1612 0x34ec0b1871d1336 0xaec36487b90386 0xb645968dd7057a))) (q (q (w 0x17bc5ae872b0bea 0xe345a941c39366 0x22e472b471d8bde 0x56c38e82df078a) (w 0xb6456181c30be6 0x1cac69d81630bea 0x2cb64d985ef16ba 0x161c3158afd1a85)) (q (w 0x2b0c16f8397078a 0x17d416c87db165a 0x2d741a785f302b6 0x22a2596c9b30bde) (w 0x1cac5a38105103e 0xb642f78b5d1366 0x2d7438e8d3b0bea 0x1af41e2481f9366)))) (q (q (q (w 0x2cb440f89a69a87 0xb6240fc5f505b2 0x383a596c5f51442 0x3ac5204dd78c76) (w 0x13242ee8cf90c52 0x11646eb86c90ba2 0x1cac1a785f505b2 0x202c59687db0802)) (q (w 0x17bc2f9815b0a5a 0x2d744d9881f1a76 0x70e0e185ae9baf 0x28a40d3871d13a9) (w 0x2d743958d3b02c6 0x133408289b30bde 0x1f6c6eb81c30a6a 0x17bc2fa82d9165a))) (q (q (w 0x34ea0e1cb5d103e 0x21dc3ed49d59452 0x1b240268b531b1a 0x149c3958d590e3a) (w 0x34ec2f7852d1016 0x17d416c8b5d1366 0x1c7640f85f302b6 0x202c3958635164d)) (q (w 0x207c69d85ef0a5a 0x70c2418b5d1366 0x115240fc5f302b6 0x1f6c1ee891b18f2) (w 0x70c249871d103e 0x56c2fa82d91a76 0x2d744d9872b0be6 0xf7467b41c38bde))))))) (q (q (q (q (q (q (w 0x246a40fc17b0e3b 0x207e0bd881f149a 0x56c2fa82d90386 0x176451e41c38be6) (w 0x21de1e285d98926 0x22142e484991481 0x29040cc49b38bae 0x7746ec419985d6)) (q (w 0x26ce4d982a6947b 0x124c526c3dd1a85 0x39442624b2d9442 0xdec1bf800e96bb) (w 0x7cc4cc874e98f3 0xe5439541f383de 0x13dc5524915922a 0xa361c8828c9a87))) (q (q (w 0x18aa4d4c3fd1351 0x9a26acc3770b12 0x23d463342698ed2 0x9a26c6c98f05f6) (w 0xf470e4269807a 0x192c3ba815b0b2a 0x2d1c64e415b8ed2 0x1dd42cd87d9020a)) (q (w 0x1dd4013827f034a 0x15245eb8b82993b 0x1f642398c7d05f6 0x1e325c1c7750b36) (w 0x32745c1881119d6 0x20343b487b70ffa 0x2a720adc26902b6 0x1f243ab88090b32)))) (q (q (q (w 0x9c3258775100a 0x56c36387690f6e 0x240c1108bbe84d3 0x9a42ca880d1b1a) (w 0x9c0ad86c7153a 0x20143b4864b0f6e 0x1e363ba87570f92 0x220c1bc8d990ecd)) (q (w 0x1e342378b730e16 0x16542cd880d0fb2 0x1fc13487f3153a 0x1f243ab815b0d8e) (w 0x1ff43258775100a 0x1e8c3b487b7004e 0x15244be4027851a 0x8bc54b415b85f6))) (q (q (w 0xa360ac86fa84d3 0x1ba2363c0a710b1 0x2572385c6dd0b26 0x1d1401347578782) (w 0x2a4470986d08ed3 0x27723bac5f3004e 0x1aac4d5478d89ee 0x15a429f40818102)) (q (w 0x168c2b946ab8b52 0x35412986ab0a6a 0x278c4c5821b0726 0x320c04d84530d36) (w 0x1aae23989a51c02 0x166437486dd0dce 0xe5436985950b36 0x1ede5ca80268f47))))) (q (q (q (q (w 0x226a3e4c64d0eb9 0x24823ecc4f909f6 0x2d8c51e430f861e 0x35841c98c248fe7) (w 0x397a3fec3990dc6 0xa5c14f86e909d6 0x1b9436d86cf03fa 0x2a1c01346cf8c9a)) (q (w 0x1ec3ba86ce8dcb 0x1f2436f8b410362 0x35840d986d101b2 0x20543ae86de8d9f) (w 0x193436780950362 0x6cc1ca86d30daa 0x5ec3b446cf9ac2 0x1b3c03387f3032e))) (q (q (w 0x6cc6b086d50c9a 0x1dd436f46cf8866 0x1b3c0b68bd10bea 0x31fa367cd610daa) (w 0x1ba40138c2b053e 0x2ac0e185f30aa2 0x2f4436a8d610c9a 0xd8c6b083950da6)) (q (w 0x1b3c1c38385181e 0x1ff43d1839310c2 0x1b8c6b083990d96 0x2cb2367c1b30d52) (w 0x17d40da86df01ca 0x2b220dac09b0daa 0x1b4e23686bd00e6 0x20d41e283d11349)))) (q (q (q (w 0x1da65b580268dbf 0x1b3c36e81b51c39 0x1b2c3d1864d0ffa 0x1aa43718d610732) (w 0x9ec1a941b58366 0x1b8213dc2dd188e 0x372c2de464d836a 0x1bb44e786e88d97)) (q (w 0x1aca367c6450c92 0x19243c245eb8bd6 0x1b3c37147758f16 0x1b240e287fe8d9f) (w 0x302c39047a38e56 0x43c3c547c98d82 0x26ec3fa47f38dd2 0x353c324863c8ffb))) (q (q (w 0x8fe026823f139e 0x192a31ec6491a65 0x18f43fc4805939e 0x9e411f864a8c7b) (w 0x202624482d8847f 0x8fe325838b047d 0x52c367c6cf0c95 0xe3c1d788b50216)) (q (w 0x41432589cf117e 0xe3c45a480d860a 0x192c45f81191023 0x143c180880c9207) (w 0x192c16382c1139e 0x25763188322901b 0xe3c45a87a31815 0x262e32589cf0d92)))))) (q (q (q (q (q (w 0x14bc0a582e71965 0x1f2429f8543037a 0xe3c1d786270b46 0x83418283070602) (w 0x191445f82d712ba 0x273c287880d1316 0x192c16582c70582 0x168c51c8bda875f)) (q (w 0x8341d78abb0c4e 0x143c183880d12ba 0xb1c16b89cf117e 0x30ca1d7c64b0582) (w 0x1bac45b47c9852e 0xe2c387830705da 0x171a1d7c64b075e 0x3cc375c57b1766))) (q (q (w 0xbb417585d7175a 0x18cc31788b710fe 0x1c3e31e864b0716 0x189a406c57b1765) (w 0x3cc319862f0dd6 0x2f0466b46eb85d6 0x17741e289af0b12 0x18f41d786eb0b82)) (q (w 0x192c1c5823f0e1e 0x1bae1df8c1c8b83 0x18bc1e28bb312e5 0x834201495d8c66) (w 0x262e45f86310646 0x414481886305b1 0x152c2d7498b9316 0x189c2bd895d1316)))) (q (q (q (w 0x1bac2e08307146e 0x273c31e83af05ae 0xc1e325823f0e1e 0x4644b68ad31101) (w 0x86c26481b305b2 0x28dc00380f30762 0xbcc62c82070602 0x22d4183852f05da)) (q (w 0xe3c38789cf117e 0x8fc13c864b0716 0x19143d24307875e 0x8fc1a943af8f36) (w 0x18bc16b830706c6 0x192c1b789cf075e 0x14a45f945c1860e 0xbb407985d7110a))) (q (q (w 0x22dc1b783811482 0xc1c2e083030c96 0x17064838026860f 0xf141be85e70c51) (w 0x273c2c485870a1e 0x9ac28746458c96 0x273c31585ad127e 0x14bc2a046eb8c96)) (q (w 0x152c1e985570b5e 0x1bac2c486450a1e 0x150632589cf192e 0x24fc2874645890a) (w 0x1bae32589cf15fa 0x6f41c180fd1295 0x1c3e32581b3036e 0xebc16e8acf0645))))) (q (q (q (q (w 0x2c2416c838b0232 0x14bc50d86eb0b42 0x191445f8631004e 0x121432589cf116a) (w 0xe0c387899c8dd7 0x17741d786291306 0x191448d86eb0716 0x273c45a872900fe)) (q (w 0x1502322c4850c96 0x1506322848508e6 0x192c1c0837d0a1d 0x192c1c785408c8b) (w 0xb744fb888c8a83 0x1bae32589cf117e 0x1bac387c38b075d 0x273c2ac88b50c7a))) (q (q (w 0xb042d646eb8c96 0x194452749078a1e 0xf1448d854b07a6 0x189c2e585870952) (w 0x246c483495d8c96 0x257430e84af0bbe 0x19142ac86eb004e 0x273c242830704f2)) (q (w 0x25722acc5410c96 0xe3c57e86230c3a 0x2bf432546eb8c96 0xe3c33b8ce0920f) (w 0xebc48181b3111a 0xb641c58bc915a6 0x318c584853f08de 0xb1c27b89cf0a9a)))) (q (q (q (w 0x14bc01386230c96 0x12142a085590dd6 0x15644838279060e 0x16b44d78afe875f) (w 0x192c04688108a83 0x18cc31785648ab3 0x1594200888c8acb 0x159631e83af047e)) (q (w 0x192c4e789070af6 0x192c4e785648cef 0x156411f87c88acb 0x150432589cf075e) (w 0x19dc32285650af6 0x2e221d7c64b139e 0x19243cd4565871e 0x192438146778f42))) (q (q (w 0x192462046eb8e12 0xdf443f47c99a22 0x1b0432487ec9023 0x1f22324c0c100fe) (w 0x223632582bf058a 0x3040f286490349 0x6cc1d7864b071e 0x7944e286ea83cb)) (q (w 0x19dc1c780c10216 0x7961d7864b0716 0x1bae3758649161d 0x79436781e303ce) (w 0x19dc1c780c10366 0x7961d7864b0716 0xa5c4468649050d 0xe3c408823f0c66)))))))) (q (q (q (q (q (q (q (w 0x1b3a324c3af0c96 0xec419283451c1a 0x19dc01381e50c92 0x192c1c780c10716) (w 0x20345d641e5875e 0x18cc31781e51156 0x79631e8307047e 0x794319c3af0ee9)) (q (w 0x18f61c7871283cb 0x22ac2eb85290859 0x8fc31786770b82 0xe041b183af060e) (w 0x192c0f2836f06fa 0xebc45b41e58c66 0x14c42dc41e583ca 0x14b45b4423f8a66))) (q (q (w 0xe2c5b443078716 0xebe6a2857286df 0x349c2bb841f07e1 0x187431083b1045e) (w 0x12bc0f2864b0bc6 0x8bc1d843f18c12 0x192c2c2861f0f92 0xfb43e4452983ca)) (q (w 0x14a431583810706 0xfc440285e30bc2 0x192c1a28ae10c12 0x19dc37580c087db) (w 0x79c0d9838b071e 0x273c32583ed03c6 0xb6c01741e78c96 0x301c318862f0c0a)))) (q (q (q (w 0xe9c60f42db8c96 0x6cc6d243ed8c96 0xe045fa83f115a6 0x160c1f685130f92) (w 0xb7416d8c07077e 0x2fbc013838b0cee 0xe3c060810b03ca 0x20143ba81e70d9e)) (q (w 0x1f22060c2790c96 0xf142f08ad5162e 0xb7416d80c10a9e 0x9e45f78c07004e) (w 0x1dd41c5867703ca 0x9a060c64b100a 0x10d40de41e790de 0x5ec4f742db8366))) (q (q (w 0x46426582d887db 0x22d40db8c0b020a 0x13ac1658729117e 0x3614438853512aa) (w 0x2f8425783c5083e 0x192c6b686450c56 0x79406088b70afa 0x1c3a1f8c64b071e)) (q (w 0x18c431785b905ba 0x9c5f085cf117e 0x13ac160850f0d62 0x15f43258d6d0c8a) (w 0x10d606088b703ca 0x156421a8527075d 0xfc42a58c69090a 0x13ac5f08297095e))))) (q (q (q (q (w 0x192c6b686450c56 0x30445b81e50afa 0x79650087828183 0xebe48a81550e19) (w 0x30632580c117d5 0x30470e43f1947e 0x121606089f8886b 0x542287c9ed004d)) (q (w 0xfe42ae85298466 0x14ce5ac85428a63 0x373a2a5c38d0e85 0x1b622acc10f0c9a) (w 0x37fc62945c18c9a 0x5fa30ec2af056a 0x38c13b81970496 0x123e060848e8497))) (q (q (w 0xc240cd84291889 0x30040a5461f8616 0x81c60280fb07ee 0x18c607e8c448c5f) (w 0x7b60f881ed0645 0x114a0f8ca790881 0x3043a24633906a 0x192673187408c8b)) (q (w 0x2352325c8ad004d 0xe3c5b8464d8182 0x305a358c2bf0cef 0x1ac44478c071936) (w 0x326c48f80648d9f 0x1592375c6cf011a 0x2343758677058a 0x1922b2c6b10d9e)))) (q (q (q (w 0x15962b280270be6 0x323a33bc6450efd 0x173c5f046b18182 0x1bae0608af48d9f) (w 0x9a172c2e5004d 0x176c01342e785ce 0x177e2ef80268bb7 0x9a2e4c5c9004d)) (q (w 0x172c01345c78b8e 0x14b629680268b97 0x9a2f4c5b30bd1 0x16cc297470f90be) (w 0x17162e280268a5f 0xe922dfc5bf004d 0x3041cf43a58182 0xbbe2d982ee873f))) (q (q (w 0x149224fc5b3093d 0x30471f45258182 0x175e2eb80268e53 0x17fa2eec5dd004d) (w 0x30430045ff8182 0x17f606085fc8c03 0x1282249c493004d 0x126401344a18b66)) (q (w 0x1d0e0608e5c8933 0xbca28fc0c10a3d 0x16cc17642f38b66 0xba6174802685db) (w 0x22921d0c0c10741 0x16cc35347458b66 0x1dd64f780268d4f 0x2a9a3aec0c10eb9)))))) (q (q (q (q (q (w 0x16cc50a47c98b66 0xb7e16f8026900b 0x9a406c829004d 0x25cc01340af815e) (w 0x20a64da80269023 0x9a42fcb03004d 0x116c013486f92fe 0x21c62d98a7288b7)) (q (w 0x9a446c5b31411 0x16cc50648a5915e 0x22be2d98a64915b 0x2c2a061c0c3004d) (w 0x2b6c01348b58182 0x22fe2d98948916f 0x9a46ac5b313f9 0x3044cb48ab9156))) (q (q (w 0x241e2d98bbe9207 0x9a48acbad004d 0x97c01346798cf2 0x25262d98bfa84bf) (w 0x9a4aecb05004d 0x29ac0134973967a 0xa9e153802692ff 0x9a336c66d004d)) (q (w 0x2fbc013498b9932 0x25d64ba8026932f 0x2762109c213004d 0x2b7c013499d8182) (w 0x26d656580269357 0x12e24e2c0c1197d 0x30450244b98182 0x277666d802693b3)))) (q (q (q (w 0x34aa273c0c109cd 0x310c01349ed8b66 0x27de2d98d9093df 0x34c24fcc5b31715) (w 0x260401349fd8b66 0x28062d98a1a9303 0x9a502c5b31b81 0x16cc6a84a0999f2)) (q (w 0xaae2d982aa941b 0x9a0bdc17b004d 0x3042914a1594ae 0x197e32f80268a47) (w 0x9a50dc0c1195d 0x16cc6e64a399c26 0x660608018947f 0x9a498c0c11261))) (q (q (w 0x3040fe4a4f9a96 0x2216442802683fb 0x9a458c8b1004d 0x3040e94a579936) (w 0x6e606081b883a7 0x9a493c0c1124d 0x181c0134a65972e 0x37606080dc8c0f)) (q (w 0x14aa223c5b3088d 0x30411e452b8b66 0x16cc01e423d8b66 0x13c62d984f0807b) (w 0x180a535cac5004d 0x16cc1ea46038b66 0x9ce139802687ab 0x9a077c0ef004d))))) (q (q (q (q (w 0x32ec013442d885a 0x155e2ab802694e7 0x9a53ccb61004d 0x16cc3d54a879662) (w 0x1f7606087dc8f57 0x9a52dc0c114b5 0x17340134a97957a 0x1d863b080268b9b)) (q (w 0x9a3c0c0c10f01 0x26cc013481f903e 0x158e2b180269367 0x9a54ecd29004d) (w 0x30469a4aa79a7a 0x2af60608c649577 0x1f822fcc0c10bf1 0x3fc01345b38b66))) (q (q (w 0x1f86596802681ff 0x9a562cd1d004d 0x298c01345d98bb2 0x3060608cde94c7) (w 0x9a253c4a7004d 0xc1c013487790ee 0xfb61f68026860f 0x1ada013ccfd004d)) (q (w 0x210c3d046b79942 0x2b5664f84349597 0x1ffa56dc1d71ba5 0xabc0064adf9b8a) (w 0x11643a142b5856a 0x1e542cb879e95eb 0x2c1615584349607 0x126a585c03d0869)))) (q (q (q (w 0x126e31586290b0e 0x2c3e3f584d50fe9 0x13258bc9510869 0x22743864b2d8b32) (w 0x1fba598c7a50ffe 0x5fc0cb4b3d97da 0x16443c54b4181c6 0x1ec47d4b618f12)) (q (w 0x2dae2f8843491f7 0x1e820dac1d70369 0x2f7c5474b839b76 0x1c925c5c1b50f52) (w 0x2c025cac7070376 0x1dea492c383124a 0xe3c3bd4b978716 0x17c45854bad8e26))) (q (q (w 0x19603283b09767 0x2a8a5dfc5f11579 0xd140324bc18092 0x7040e386d50ef6) (w 0x2e5e0e38b9697b7 0x24941e2814110c5 0x2d431583b1084e 0x155e1c18557015e)) (q (w 0xcec49284b30bd1 0x155c5ed80650c52 0x1bdc36a86b30706 0x6ec0e081c50ef6) (w 0x6cc3898785105e 0x2fb6402817a8aaf 0x2fbe0e081d71759 0x1e125facd690869))))))) (q (q (q (q (q (q (w 0x1e125f7c6d517de 0x6ec3c24bfb83a2 0x2fee5fd877b0c7a 0x1e140e281d91759) (w 0x37647358732975b 0x2ec601d81271762 0x376444a80f70e65 0x1dac3108a889803)) (q (w 0xfd45d3878f0c0a 0x23c03380cf08b2 0x13dc41d8c010902 0x2ec416c803b0f0a) (w 0x61c44a4a8995a6 0x2b4c5448db9024a 0x33c03384809513 0x27442014bb18362))) (q (q (w 0x2d40388b070152 0x206c032833b1602 0x20bc3bd8383071a 0x2eb4359803b1512) (w 0x2fbc5fd86f715a6 0x155c1f84a898366 0x2b646a689510152 0x3dc5768071160e)) (q (w 0x249458080b5028a 0xe34032875f0676 0x2e5c3bd838317b6 0x2a240d98713105e) (w 0x36cc39940b58f0a 0x2ec04780951076 0x215444b85328aaf 0x8bc111860d05b2)))) (q (q (q (w 0xb3c6358105024e 0xe3c1ca8cd30362 0xb3e07e85d10aae 0xe545668c6b029d) (w 0x1744167816d0902 0x51a167c38f01fa 0xe1c24089e10456 0xb3c0cd8921070a)) (q (w 0x3082167c557019a 0x12040d8883b0306 0xb3e2ab82cf00ce 0x20ec0c184811841) (w 0xb3c0678bb100ce 0x12046b387328307 0x60e0c1808f012a 0x20ec6698ce913c1))) (q (q (w 0x2d40c180330072 0x1bda05aca890366 0x1e1205ac0b517f6 0x1b541c7877b03ae) (w 0x7043c24183816a 0x2d436a81830e26 0x2d45d686b2816b 0x60e258814a816b)) (q (w 0x1d7a167c3090695 0xaac0bd448193f6 0x2043bf453390aa 0x155e1b184ea8103) (w 0x28dc314835b05d5 0x1d7e0e18d5686b7 0x20be72384fd1891 0x20ee4eb82751a8d))))) (q (q (q (q (w 0x166440582750f65 0x2b4c0e6883b086a 0x349c4a3804d1246 0x246c16182c10562) (w 0x2ba42ef85dd0a82 0x10d213ac5d70c42 0x207c6ac49259076 0x17d416c85f30ebe)) (q (w 0x27ec40f827293f7 0x27ee2fa82d90be6 0x14444f984610d6d 0x2bea288c4d50fce) (w 0x144628887af1132 0x16c251bc7430ffd 0x2f4c21a45b188ee 0x2b362e785fc9513))) (q (q (w 0x10d472389671605 0x7c01f82c31466 0xf416c814b02a2 0x7e10282090696) (w 0x7c43085591875 0x38ca00fc2d90366 0x37ec4a8823d1262 0x134316819112be)) (q (w 0xac4135826d039a 0x16244d78ac70586 0xf040d98a0105b2 0x82400f83c10bd2) (w 0x7e50089fb0b12 0x162448381cf0f91 0xb0c2d641cf8782 0xf1424b81cd08ea)))) (q (q (q (w 0x28042c482090bd2 0x1ee467f870c847b 0x1345198b1684db 0x9ac0e688c7072a) (w 0x12c4259862d092e 0x162400f81cf047a 0x7e500803d13f6 0x27ec1ca8b170099)) (q (w 0x16241618a33007a 0x162424b81cd118e 0x73c00f85cf1402 0x73e1c38906803f) (w 0x8f610483771291 0x28cc24bc6b10a41 0x14dc14a804d039a 0x8845d585730892))) (q (q (w 0xe1c135826511ce 0xf44fd801f120e 0x7e2c4823d1402 0x1ee2224c82d17a9) (w 0xfbc5b745e99a0a 0x1b042d483c50106 0x17fc2fe84d50a8e 0xac4026859b052e)) (q (w 0x18e40ec8dac8c5b 0x246c4a348e79bd6 0x27ec3168e31078a 0x189c2ee85cf05b2) (w 0xb042f4801f0b12 0x18b62c4862b0a02 0x18b44a4c5890a81 0x150616085408c5b)))))) (q (q (q (q (q (w 0x18b40e6495f8b12 0xb0c4a4462d92be 0x1122316c62d1293 0x2a9c2e580eb0306) (w 0x17442ee86250952 0xe041a581cd15e6 0x7c3168377070e 0x6cc2c482050412)) (q (w 0x138c0e487ae803f 0x3ae2e08bd5174a 0x174409381b31269 0x231c579826d01d6) (w 0xd2c1c38589039a 0x3ae10282090702 0x1624483881f0c55 0x7e00f80eb0307))) (q (q (w 0x5b40368389032d 0x7321a5c5890393 0xe5410d834b1292 0x6cc4af82050402) (w 0x1bec6908dc88697 0x9b4715832f0f66 0x27cc12d827700e2 0xb0c519839509d6)) (q (w 0xe4c337800b0b12 0x73212dc95f003e 0x244c192825b16a2 0x6cc4af801f1132) (w 0x38c42308ba684b7 0x2bac27b8ad3109a 0xb6435b81cd0bd2 0x7c4af88990306)))) (q (q (q (w 0x2c1c1c9817c8893 0xb0c6dc80950066 0x96c1a580050892 0x7c0d9895f1226) (w 0x34c01d8afe84b7 0xb0c0478069019a 0x7240e640698b12 0x8041ca821b00d2)) (q (w 0x81412d81250242 0x257c00f89130b12 0x100410540698366 0x1ecc11b866b1376) (w 0x1ce432b89d71c8a 0x13ac13b89f30f62 0x464198832909aa 0x1c41618a33038e))) (q (q (w 0x21744978b531c5e 0xb642c4825d118e 0x257c00f88990306 0x3484014406980d2) (w 0x9b444c832f15e6 0x7c1c083870b12 0x7e03480eb05b2 0x1e4437c81d10f35)) (q (w 0xe5424b804c8053 0x27ec2c481cd1466 0x2f4c1358387139e 0xe1c463801f06ee) (w 0x2f32034c01f139e 0x7c4e781cd0586 0x15542d840eb8b12 0x60c5698aea8307))))) (q (q (q (q (w 0x1f7446641838b12 0x122455982d88393 0x189c2e785bb0906 0x75c2e086b505ba) (w 0x162448a803d03b2 0x60c719885d0726 0x273c07589fb00d2 0x21c4404420b803e)) (q (w 0x2b4c31385cf0b76 0xb74719803d04b7 0x21741c9820b0f22 0x273c4fd80eb0306) (w 0x7c2c48069122a 0x2bb40e487b284bb 0x245401e820b04ba 0x3ac0c1885d0b12))) (q (q (w 0x27ec00f89cf00d2 0xb7412d8aea8393 0xe4c0e487eb0f36 0x27ec075818310ba) (w 0x1a448a803d139e 0x309a034c01f0b12 0x3ae1028bcd0562 0x163c10d80051509)) (q (w 0x2b4c158852f05e2 0x10cc17d8bcd01d6 0x162448a82050e8e 0x73c0c1caeb070e) (w 0x251c22c8a368393 0x18ac27b856312aa 0x21ea0e7c3870b12 0x26bc22c82971972)))) (q (q (q (w 0x1a40e78955128e 0x18ac27b85630306 0x15042c483870392 0x257a0c1c589070e) (w 0x346438a41c98702 0xb6437c87990f36 0x82e2a38600839f 0xac412dcb2d0869)) (q (w 0x9de1d0879084bb 0x3aa178c03d0c89 0x189c48385cf0a3a 0x226443e43298b12) (w 0xd2e27b87430663 0x149c2dc85cf0c4a 0xa343d6444988b2 0x173c2fe832f051b))) (q (q (w 0x248c1d7834b1306 0x16ac22c85470892 0x9941108c3106a6 0xca41b18ba104d6) (w 0x1a42c4834f05ba 0x72401e89fb0306 0x36143aa862a8443 0x3ac2a48ba10a5e)) (q (w 0x19bc13b40eb8b12 0x95e12b87ea84ef 0x9da0acc1590fe9 0x8f448383630442) (w 0x1a40e4818301d6 0x17f43ed40eb8b12 0xcbc2fe422193e6 0x8f40ac870c847b))))))))) (q (q (q (q (q (q (q (q (w 0x13dc57a85ac82b3 0x1d0a13bc58904e6 0xca622c870d15be 0xca411e8d210e85) (w 0x7240c1806913f6 0x16b422c85ab0a8e 0x8f43d743298b12 0x16ac2a383290ffe)) (q (w 0x2f340e489fb0b12 0x14444d843298b12 0x1341a782211032 0x37ea110c5a90a8e) (w 0x27ec11082750a6a 0x72415882c300d2 0x16a420f8e4d09ee 0x2454212881f05b2))) (q (q (w 0x189c257850301d6 0x1624194826b0c56 0x56414642218306 0x27ec2d485470442) (w 0x109407589150392 0x60c31384af0a06 0x1624194826b0c56 0x88633783a082b3)) (q (w 0x1e941358a1d0479 0x27ec2c48d590c56 0x8f412e8a1c84eb 0x9763d2879f1096) (w 0x151c596823d1015 0xe4441d85a9086a 0x189c2578503084a 0x27ec2c4825d06ee)))) (q (q (q (w 0x9d40e4818300d2 0x12a44c0425d82b2 0x97472685030bba 0x564075818304ea) (w 0x1ecc4eb825a84bb 0x189c25785031c9a 0x1e441bb862b0722 0x60c4fd858904ba)) (q (w 0x1e6a12dc1590392 0x24541bb826b04ee 0x1a42c4815904b6 0x9ac13b415981d6) (w 0xddc3c8879b0442 0x16b422c834a8443 0x18940c1826b06ee 0x5642e788c10b12))) (q (q (w 0x1c0a12dc0690392 0x13dc11087eb142a 0x9dc46085890c4a 0x173c460826b04b6) (w 0x7240c1806902b2 0x2cb4492415981d6 0x72403489fb120a 0x10942d682b11c9a)) (q (w 0x18ac31384af0a06 0x5641b189150306 0x202a110c0eb0b12 0x10d44718b2d0fce) (w 0x88440f883b05b2 0x393421285ad0562 0x24542e784af0a06 0x5641b1862b0c4e))))) (q (q (q (q (w 0x1a40c181c901d6 0x37b2075c58913f6 0x5666bc8a1b090a 0x4e442e88e515a5) (w 0x17b42be81588307 0xe141d48b531166 0xec6168a131312 0x6cc09c885d15a6)) (q (w 0x1c406b41598306 0xb2465141838586 0xec0ac8183001e 0x217409c8ad30ba2) (w 0x25520acc4ff0366 0xe0c16581c98ee2 0xcec1a0800e8443 0x644074825b8296))) (q (q (w 0x8840de807701ee 0x273c1c180b5003e 0x6cc27f850102b2 0xec05441598016) (w 0x2a616585d1078a 0x1be4110cd770b95 0x48c07686ff0716 0x97600580071676)) (q (w 0x1c0412e80f904b5 0x13dc03c80a9095e 0xb2c45c425d8016 0xe2c11081ce84eb) (w 0x96c59d81231426 0x3e425484af0fd6 0x294412e80a90376 0x9d403c800709ee)))) (q (q (q (w 0x7c00581b3036e 0x56446380b5139e 0x13544dd85ca839f 0x41459d81231426) (w 0x12a4257825b0e3e 0x1c840e580a901f2 0x9d403c81cf1aea 0x6dc4e780b5003e)) (q (w 0x1c0058159118e 0xcc0a841598366 0xd0400641cf9392 0xdf46f242218676) (w 0x19f411083b102a2 0x162a12dc4b1039e 0x17441e280a90076 0x56439081cb04b6))) (q (q (w 0x6cc0db82750596 0x231c05a89cf003e 0x3411a815084b7 0x188c0c7837d0b56) (w 0x1a5a0c7c2210762 0x2eba11ac74d0376 0xcc0548d01004a 0x29440c78079046a)) (q (w 0x9d405a801f04b6 0x231c0db89cf0596 0x1a7203cc1590366 0x13442589c90fba) (w 0xb2c1c684eb0762 0x42054c9cf0ebe 0xec211ac74d038a 0x8d44e48009058e)))))) (q (q (q (q (q (w 0x2a403b819101f6 0x14040ac81b302fe 0x7c03c838b0706 0x2012054c0b5139e) (w 0x1d5c0a8817b07e6 0x3407d814b0266 0x8840c783c5058e 0x5640d980a9000a)) (q (w 0x7c03c850109fe 0xf12054c0b5139e 0xb2c28084ff0ee2 0x2a40bfc079037a) (w 0x37bc01288948153 0x2a3406a818d00ce 0xec03c81590366 0x4ca12dc85d0272))) (q (q (w 0x168c1fd802d07ae 0x3ec0a881490d42 0x96c1648b8d04bb 0xec0c18159038e) (w 0x6cc03c885d0272 0x524094874c84b7 0x2cba13ac18d00ce 0x32240c8812919de)) (q (w 0xb24620838501f6 0x60c13a8a8d1326 0x96c0d981390076 0x5641e2885d0ba2) (w 0x2a403c84ff0a02 0x4cc2d18db484eb 0x31046448c050d42 0xec0c181590592)))) (q (q (q (w 0x1d320c1c1b300f2 0x6340338149004a 0x9d40c18a8d01aa 0x96c09c803b0366) (w 0x5641e2885d0ba2 0x2a403c84ff0a02 0x2edc66080b08153 0x3540c6806712f2)) (q (w 0x9745e1418381ae 0x4e42e8803b0306 0xf140ac81b310ba 0x1e427f85010152) (w 0x4cc4628bec8307 0x52c317803707e6 0x26fc07d833b180a 0xde1e282bb0596))) (q (q (w 0x63c1d889c90cf9 0x5fc05a801f006e 0x2a40c189cf0706 0x140427f81590366) (w 0x191405a403780f2 0xb8401b88c900f3 0x247c2a788b08153 0x5fe55e872682b3)) (q (w 0x2a40ac838d009a 0x13fc28083c5016a 0x10d2054c03705c2 0x26d41c581599aaa) (w 0x2f2410d418399f6 0x33ec01e817e831f 0xdc054818310ea 0x60e00288888153))))) (q (q (q (q (w 0x13412dc5950c89 0x97650287fb071a 0x9d60ce80370272 0x9d213bc19d14a1) (w 0x4e405a81c10716 0x2af43744275833a 0x17cc01e803704ea 0x4e41c6804d016a)) (q (w 0xe3c2e04275833a 0xe3c01b428d8d9a 0xd2e1dd87f08653 0xd2c1bec59510e9) (w 0x2ecc50980b5021e 0x9d4509828d0652 0x32a409d89ba821f 0x2d450985591876))) (q (q (w 0x43c13a828d10c2 0xa36358804c8277 0x4ec08783930271 0x16f46e587b2821f) (w 0x33cc2648483090a 0xe543d487ad1b06 0x2b24262413b807a 0x23c033849f0653)) (q (w 0x17cc16e813b0016 0x218436f888d016a 0x1ebc1e28adb0726 0x13fc0d981390b82) (w 0x2a209dc10f0a02 0xa32054c275071e 0x4ac59c428d872a 0x9ee1cd827a8697)))) (q (q (q (w 0x2d401e85f30519 0x1aa40eb86df0fa2 0x2a409c85c10276 0x2a627f8501021e) (w 0x1eba087c1d71a5d 0x43e2e0810f162a 0x72c390413b8152 0x9d4054838f051b)) (q (w 0x13c432240a98276 0x1c040dd87ea8277 0x2d40dd825c84eb 0x185412d425d8716) (w 0x1be43848beb0737 0x9761c580b504ba 0x14920bfca0d02fd 0x122400d43a988b2))) (q (q (w 0xebe2c987a08037 0x1cea1ddc5930f15 0x76439d44499c06 0x1c22230c0110e9a) (w 0x51a24bc7a1113a 0x13541e74035806a 0xc3452e44b18d22 0xac4271cc6713a6)) (q (w 0x2f7417a4511856e 0xadc6558c168a3b 0x164421a45419806 0x156619286008aab) (w 0x162e19784d50b3d 0x29222c7cabd0099 0xe341b745a983b2 0x16c66f7874c86df))))))) (q (q (q (q (q (q (w 0x37ea2ddc85d0126 0xa8a2f4c757106e 0x20d422842a3906a 0x100c3f044518126) (w 0x17c0c946038c06 0x78461c462d80aa 0x1a5e0e387b48cd7 0x2bda354c94f0745)) (q (w 0x217235bc3c30952 0xac3db46fb8716 0x12741e184130dff 0x940168457000a) (w 0x1ce607681330942 0x2d123aac1c50d7d 0x130c0948d7f0a5a 0x1bfc09747578e72))) (q (q (w 0x1ce426180ed0eae 0x36bc0ab8a2c8dff 0x20cc49588e88eaf 0x12a407683d5025e) (w 0x1ce426186ff100a 0x13c0f181928fcf 0x2026206845700ae 0x202411ac2350cf9)) (q (w 0x292404c85d036e 0x1154462807b034a 0x4a4404892b11d2 0x3b41ea81050fce) (w 0x1bfc40284a9095a 0x2a0a3f3c7390986 0x1892404c7390252 0x9422b8b4d0ad2)))) (q (q (q (w 0x3b41ea8809025e 0x130c37f88050952 0x1b5a2b4c7630e72 0x1b8237fc7150382) (w 0x15a2404c71f0382 0x1ce426187e715e2 0x1fec3f684188ad3 0x100c52644198d8a)) (q (w 0x130c67b8763187e 0xbdc1a884b48fcf 0xc8419180df0fb2 0x37e2b384f509de) (w 0x16fc06f8605123d 0xf9c1fa8b090a4e 0x255c526820d07fa 0x1c6439184830c06))) (q (q (w 0x37e249871f0e42 0x109c2128775123d 0x1a1420183c5157a 0x1ec052804d17fa) (w 0x232439387e701be 0x414249891b106a 0x1c94389821d01da 0x1ce42618cf70ad2)) (q (w 0x22b420a89f6814b 0x30ea06fc3c30a5e 0xe4443a8715125e 0x2d5c13c80df1502) (w 0x14bc2548b4d0056 0x41438980a5100a 0x2962b487390986 0x28ec29786f50a79))))) (q (q (q (q (w 0x2cf206fc8050786 0xe445ab42f79452 0xe3446343518056 0x19ac5ab83510eae) (w 0x23a4049845700be 0xac0978a3b01be 0xf5405281051666 0xf0c2b4852f01da)) (q (w 0x130c40284a9095a 0x1ce42978b4d0e72 0xe4446d40df8ad2 0x1acc3058d5286a3) (w 0x14dc10d8c29044a 0x68430143e7841a 0x16fc1c580a707ce 0x33dc1c8804d16ae))) (q (q (w 0x124c2f48351086a 0x1409781710cd6 0x87405280df01da 0x41439c84c30ad2) (w 0x8941c8821a86a3 0x1f8430183f702a2 0x7ac0d08cf7000a 0x4141a882a30716)) (q (w 0x130c06f8493014a 0x3b4002812f0e72 0x86c321854283d7 0x81c67b8391004e) (w 0x124c2f480050206 0x1cb402784568207 0x5c41bc819700da 0xa8c41a83268547)))) (q (q (q (w 0x7ac09e813f0206 0x1ce406f84930986 0x40e0768005025e 0x60c03085c506c1) (w 0x10941bc839112ae 0x6840b8849308aa 0x1024212844e827b 0x414081813d0a06)) (q (w 0x130c06f8493014a 0x28a463d41038e72 0x27546ab413d967a 0xfd4458813d086a) (w 0x87467b8425078a 0x2a7a09ec4930bd2 0x16fc52341a1820a 0x293435e83f51612))) (q (q (w 0x1ddc24985e90142 0x40c09e81a1106a 0x124c0528569020a 0x28639c84c301be) (w 0x1e6a081c7dd0d85 0xa8409ec7f910b2 0x106408181c500fe 0x20d442e838d009a)) (q (w 0x2942b4821d020a 0x130c06f84930bd2 0xf1203fc0a10e72 0x114420480551be6) (w 0x1fc38e40558126 0x20d402a407f8e72 0x16fc1c68b5680ab 0x17bc3d183450c12)))))) (q (q (q (q (q (w 0x15442e86fb00fe 0x4bc05081b3016a 0x124c26180ed000a 0x23da03fc73901be) (w 0x1fc3f340939236 0x1fe39c80df0926 0x42050cb310fe9 0x2aec02640a583a6)) (q (w 0x41438884bc81bf 0x40e3c285f50906 0x3b45cc84a11589 0xe5423980de8343) (w 0x12dc0d0810281bf 0x6861ca8b448207 0x28643fd80df08a9 0xb6409684c31116))) (q (q (w 0x1ebc371832d0206 0x1fc07684330f0a 0x1fc096817481bf 0x4142e182d88207) (w 0x14bc08141d38906 0x40e03f80ab03a6 0x269436880a50099 0x124c48d85e9156e)) (q (w 0x74c09684c30206 0x294c03f80ed0156 0x40e48681e8814b 0x1164292874711bd) (w 0x130c399809f08aa 0x1fc0768433025a 0x135c1d488f683a7 0x1b540e982d90262)))) (q (q (q (w 0x29606f80ed014a 0x28c01686bd12d1 0x74e03f80ed0262 0x3754399832d0da1) (w 0x74c09684c30c12 0x3b405283251bba 0x1d1c6d540a580fe 0x37c261845508b2)) (q (w 0x1fc07684331146 0xbe416c41d3814a 0x29436c877b03a6 0x1272052c0df0906) (w 0x2940768b991186 0x74c0968df683a7 0x1fc07680a5081a 0x1ccc42b804c814b))) (q (q (w 0x1a246798815072a 0x74e03f812d01da 0x14bc1ca89dd0869 0x87403f812d02ea) (w 0x229c589878e83d7 0x8945bf891f1aca 0xe5422c804d0436 0x5d429785bf0fc2)) (q (w 0x27c0ce871d0c06 0x4b40e9840d03d6 0x29605280df00fe 0xb403f80a31571) (w 0x294076813116c6 0x5d61e1849c81bf 0xb406f84a10f6d 0x3b405281310056))))) (q (q (q (q (w 0x1c0c1b5879a814b 0xe3c05240df8fd6 0x80c52740a580fe 0x1034250820103fe) (w 0x294093812501da 0x1354050413180fe 0x2b1442584bd01be 0x13f41b48a148143)) (q (w 0x2dec3c286f70ef2 0x18b405085f51122 0x12ac1c783930352 0x128424e8413095a) (w 0xb641fe8483020a 0x29409381751732 0x28609880ed00fe 0xf1c26184c105b1))) (q (q (w 0x214a052c483020a 0x2e6425080a5158a 0x37e07684c305b2 0x28406f81af08ad) (w 0x29422a40a180fe 0xb6466a8b4481bf 0xe54241810516ae 0x4c607681fb00fe)) (q (w 0x4c42fa89a71425 0x1fc076839503f6 0x104a098c0a1016a 0x3b42a284a10a5a) (w 0x1af422b812d0ec6 0x1fc09880a3005a 0xbf4256862c8147 0x331408784710dbe)))) (q (q (q (w 0x115c22a86bd071e 0x2840d98b630986 0x4c603f80a3013e 0xe3c0e68473148d) (w 0x6cc22b840d0c5a 0x12b425580a5013e 0x3b424e8b990786 0x49c16c85f50146)) (q (w 0x28405a807f0262 0x49c16c85f501be 0x1fc051809f0262 0x1c5a03fc0a1016a) (w 0x1fc51040a1938a 0x3292051c0050266 0x4bc0a181e3045a 0x127c0bd40df800a))) (q (q (w 0x19c1c682d08263 0x368c1e4819100da 0x4bc0f1814301be 0x25ac11040df800a) (w 0x4bc0f180df02a2 0x21c40bd40df800a 0x65c031841f078a 0x1b41318d7d015a)) (q (w 0x5d60f183b1055a 0x74e0378d8b032d 0x8dc0e988710789 0xfea0f5c1e3050e) (w 0x11f41e2828787ae 0x7ac0bd819700de 0x1340568c9f16e2 0x3440d822f0566)))))))) (q (q (q (q (q (q (q (w 0x4cc1d8829702ea 0x4fc0a080a303c6 0x4bc06f80fd01f6 0x363c364406f800a) (w 0x386c454888f1a76 0x1ba056c89f0bde 0x2ff442d406f8706 0x300c0268b71034e)) (q (w 0x69c221871a81bf 0x2dc42318543078e 0x88c0bac04d193e 0x206c1d8822f0566) (w 0x7ae0a981e30682 0x5d2150cb0b02f5 0x7ac002821b02a6 0xa840bc42a3820a))) (q (q (w 0xa8a156c1410543 0x28c0378383071a 0x2faa151c005025e 0x27bc06f42b3993e) (w 0x11f421883c510e2 0x30140c380fd001a 0x1441518c5b02a2 0xacc15683b11b42)) (q (w 0x7ac1c681e302a6 0x28c1c1813300be 0x4bc0378171020a 0x301400640df800a) (w 0x78c1d88d7d0192 0x50c1d580cc8193 0xec56981788287 0x32400680cf01f6)))) (q (q (q (w 0x78c06f81431afa 0xe0c0f5805100ae 0x4bc051806f02e2 0x21da064c105000a) (w 0x5d405684310a9e 0x341378d7d08fa 0x25d410d817901f6 0x1942f9838d02f6)) (q (w 0x2b60f180050762 0x5041a2853302f1 0x1bc1c1817103c6 0x324002812f0146) (w 0xe0c0f580c9015a 0x17c0b8805d00a2 0x4cc082806f02a6 0x1be0518005025e))) (q (q (w 0x1d7c00685490c0d 0xe2c03282c10be6 0x2b61e481e30762 0xaac036817b0335) (w 0x2b40a083450442 0x3292056c1e30792 0x2b4064c341058e 0x78c06440ad83c6)) (q (w 0x1401f8c048193 0xfcc09884c481bf 0xefc1e08c4502a2 0xb0400680fb01be) (w 0xf240f18da30596 0x2eec4a882ac81bf 0x1b40c8805f00ba 0x37c0a082210716))))) (q (q (q (q (w 0x13405680c90792 0x78c051806f071a 0x1b60028133025e 0x166c1c1838b0541) (w 0x17bc3a081e3009a 0x4a439983450d32 0x1be1c6814100da 0x2724051c37f12bd)) (q (w 0x4ca037c06f0266 0x245fb8bf3169a 0x4a410040ad8676 0x1bc05180ac8193) (w 0x28e1e1813080df 0x134324859b0d3d 0x305c2d682bb0596 0xf1c1fe8407083a))) (q (q (w 0x243a485450aea 0x345fb800f17e6 0x2b62bf8afd182a 0x1d446e838f0495) (w 0xe2c05682c106fe 0x11d430f40758afe 0x82446e85ad0762 0x1a9c12940ad86f6)) (q (w 0x169c0cb802f0aee 0x2bf420e8429084a 0xaec1bd82090afe 0x15dc2118b4081bf) (w 0xe3c029857f04a6 0x37c1bd82090afe 0x2b410482bb060e 0x14042bf838b00ea)))) (q (q (q (w 0x1d60e1843480a7 0x2cb2056c75d05b1 0x7c422140df872a 0x5d65968bfe8287) (w 0x2aa20c3c4f71589 0x2cd20e1c7bd0232 0xee41da804d165a 0x7ae3c9855f1456)) (q (w 0x7c638c8119143d 0x92e510807f168d 0xa861c5838d03d5 0x28ac21f8a9509b1) (w 0x157c1da83b30722 0x27043e542a38b2e 0x1164059857b1972 0xecc222843f09b2))) (q (q (w 0xa843d3855f076a 0x345405e40b38b2e 0x1ae40598a2b03d2 0x157c1518297057a) (w 0x2f61c987188167 0xed41d981eb1252 0x2ce3dd80b3009a 0x1ef2150c6170f7d)) (q (w 0xab62fa82a38496 0x10d215dc24b0385 0x2cb415080b3055a 0xe540f542fd8722) (w 0x2cc15681f105fa 0x2f32059c0b30546 0x155a0f8c57d0a22 0xcbc1d283e5052e)))))) (q (q (q (q (q (w 0x2b4c152823c8547 0x15f42d589e90a8e 0x7c415187ca847b 0x2cc3e2838d0f4e) (w 0x71c1c687a683e3 0xaea0f8c7c103e2 0x185449942a5855a 0x36f215dc3b70772)) (q (w 0x24a217ec3b7076a 0xa943dd83b50766 0x2f40f8c1f10eca 0x14b40758b68860f) (w 0x2cc3e28395060e 0x1f142be81f10e32 0x17cc15d40b38166 0xe4c3c940b38166))) (q (q (w 0x2ce0f887190166 0x7c61db83b30975 0x1c643df861b05f9 0xbf61c883950f26) (w 0x2b3215dc2bb0f25 0x67c05e43078a8e 0xa7c2ca82890642 0x2f619780b30f8e)) (q (w 0x1f1c2ca82a10869 0x71c3e0419f8166 0xa861c987a70e32 0x312c193c24b0f75) (w 0x1f1c15083930e32 0x17d43de87a70166 0xc9c0e1419f833e 0x17cc1da83b31252)))) (q (q (q (w 0x70e1c987650e32 0x1d940cf87c5132e 0x151c17f85fc8543 0x8341078a650cae) (w 0x1d92107c73d0f86 0x904338820f017a 0xcbc1a7800104c2 0x1b6a000c7650f8a)) (q (w 0xb5c0a7831f026e 0x173c4c085c9014a 0x6cc29685fd0c02 0x29944ac854707f2) (w 0x4142820d0f6e 0x2cc3e3829f0b2a 0x1d943e5852d065e 0x1f1c14f839f0f8a))) (q (q (w 0x1d943e5832f0166 0xa843e5832f074a 0x1f1c3d3829f0c6a 0x70c3b2819f0166) (w 0x1f1c55e87648003 0x85c3db40a58166 0x7dc60a83e3017b 0xf145b682510492)) (q (w 0x22dc437885f0b9a 0x17bc2fa87cb0f7a 0x43e2852d014a 0x63b2819f0386) (w 0xed41d988170f81 0xe2c00040a58f76 0x2cc05287c68003 0x186c21a40a58866))))) (q (q (q (q (w 0x4de00082ba8167 0x40f587c5132e 0x14b45488b56833f 0x67c3e581f10f7a) (w 0x40f581370f8a 0xab43e080a50f76 0x1c62000c0a50f76 0x2943dd8001054a)) (q (w 0x2f4c2c6400185fa 0x6000877c814b 0x4de04381610345 0x41e00081070211) (w 0x16b2084c17b1589 0x14d4402419f8ba2 0x7ae0df85168387 0x13220dfc1bf06d9))) (q (q (w 0xb7c1e241f198ba 0x116a107c5830ad6 0x12640fb4241807a 0x317473584c90493) (w 0x15bc2b5824084c3 0x1ed2120c03d0b9a 0x1f5c0f5c1eb0716 0x2ed2142c7270dd2)) (q (w 0x414096828500fe 0xf4130824d009a 0x132c128824103ee 0x94412081f707b2) (w 0x5ec1ae862a825b 0x906096803d041e 0x2c3441085bf03e1 0x9442e785dd1ae6)))) (q (q (q (w 0x2d9431387fb101e 0x83c1c58635122a 0xf4096824106ba 0x7c624a8b18825b) (w 0x2c12107c47307bd 0x1bcc16c4241807a 0x69a126c3c707ba 0x18dc046844509da)) (q (w 0x299418385c884c3 0xb5c10681e90a5a 0xa162f7831f0642 0x18426489170491) (w 0x2ca42c1845b16da 0xe92030c52d05be 0x2d1c16c424984fe 0x1e2c150c1050232))) (q (q (w 0x2d942528249034a 0x77433442498732 0x57400b8a9a854b 0x1cbc26084d3008a) (w 0x12242f889bb034a 0x4644dd40458002 0xaee5578aa4855b 0x260217ec3fd1979)) (q (w 0xfac54742ff8bbe 0xc1e00085190fb2 0x292a15dc2bb15cd 0x2d6c0b243218002) (w 0x140c212806a82cb 0x20d46ed432782f6 0xd445e38b1086a3 0x32dc3b3836b8d8a))))))) (w 0x1341bc88c70e12 0x1c9c3f8839106c2 0x1cfc38b0726 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,67),(1,14794586003383372562438),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(9,1193225992035504769351963476334033625973735442),(10,128654806835287),(12,18278913346430690420807794767205490702),(13,807172573168907583698521145416),(14,70427603630808318149271692),(15,1117025210349314081),(19,136901345615986),(20,864793393505976353),(23,127558516850856),(26,55616823422429918951276679),(27,132505983500321),(30,1007731),(34,2332717292293835943528368294846486),(35,123314123386405015691821122),(38,1425454),(41,8892389102153331114141),(42,64080706283422559432220811),(48,129207045898354),(50,869298094524858422),(52,132502761431073),(53,936862535705043083),(54,7121154867514808877195),(55,4888538615254234703797827417596050),(58,1085434587788042295),(60,67077927714849),(63,14161666199),(64,532376480631067685484373467153),(73,1085484072321605767),(80,9150449838553838125086),(81,8154429270511809306770),(82,9187316283116817489967),(83,1080969473349263407),(84,121506236358689),(85,136350113128503),(86,117655932354615),(87,968391028410359922),(89,64878568759355),(90,442401),(94,1058454775425720434),(96,71333006696401531641987104),(97,968387732828217458),(99,66498631664601462463430801),(100,7932879158553416450186),(101,4538191806897808728081),(104,4219216619733198971018831429992583),(109,71636972158769917806723212),(110,20272755416868205347821407340079603741),(111,10671218795),(112,963857191810539654),(113,8117414157133615882380),(114,113812943544462),(117,16174653495),(119,136899600736370),(127,559613884382768675350587162738),(129,8633630234125181313046),(131,15089589791725851959306),(132,136903627751538),(135,105563586494497),(142,14362820694),(143,118477903405421912725274630),(150,72544220114969129670107248),(152,8154429271061900673170),(155,409870998947749899),(156,105563720712225),(157,128650578870327),(158,8633913948806540812302),(161,18278913408334342805398905806559264782),(166,56826413324833400894414988),(171,837756402578743323),(172,837756400029253662),(173,9187564040476729917613),(175,117570471175457090184601610),(178,118210990227606),(179,132506923434160),(185,8855279415932480438384),(186,783713204232380446),(188,544750443661998666759114227858),(189,121510464962674),(191,72542412077306790464053278),(193,8338896711798526165131),(195,16711041117),(199,7121289984850552684678),(204,66497783073830679860101260),(207,1085497266796888209),(208,124258102796422),(209,17594266632206),(210,17594266599438),(211,17044175241230),(218,684600475781701665),(219,86871888756769),(220,292766415130451997),(222,86871620321313),(223,2914878327861612371993),(225,1049463522177220723),(228,8892285510014911881361),(229,711654513232846881),(230,105563586428961),(231,58337017197027276717432967),(233,507612241893141447603477659787),(234,3894655970672827581642032573849633),(242,837699219652599830),(243,136903291977842),(244,15704932475),(245,594267740271475998587602804758),(246,64874877313046),(248,64987621918987124745617555),(249,128648968003619),(250,9150666048725119484038),(251,94018043199622),(252,98416089710726),(253,124804368777350),(254,149740858133960219252098669636998284853262),(255,92918531571846),(256,95117554827398),(257,99515601338502),(261,1049405241550372920),(263,1085485721588998279),(265,1103512216605606002),(269,95668787273862),(270,15705235579),(272,869296444452053131),(276,355810211233259546),(282,5829828732011913723937),(285,436899196600541213),(286,596758129821416697581024059447),(287,549504033443586098),(288,16643940462),(292,41210936160181321316501486498067251231),(293,1761487),(294,932354530178687007),(297,837765199746654346),(298,1053944579064430763),(299,85768349900827),(300,1085481322133446801),(301,549502384041549871),(302,8855306435878292037663),(303,124256962101362),(304,37177826616394118884220950),(307,39216688520812842345942549993809485964),(308,13289005225),(310,1116998271174115361),(313,136903963025522),(314,85767947034655),(315,85772107784223),(317,2474738717501760965955032262762529),(318,34760712756848120325087279),(322,4538444040363382857750),(323,1044953325010231432),(325,117658348617751),(326,711654513232322590),(328,11879637135),(329,4353823459647710224415),(332,1121531013564604623),(333,132507057684680),(336,113803144716311),(337,8892389055965251952672),(338,5866771763054372855950),(339,136903963148402),(340,8633940996796946661425),(341,16643973235),(342,4243161012903638130719),(345,131955221340271),(346,810745251450986635),(349,132506923581646),(359,1116998273389240488),(361,7896071217903967928342),(362,3947959051882494025745),(364,1753174),(365,72844901921771755282825249),(367,124259244089458),(368,128653464657950),(370,102816485367922),(371,99517816004722),(372,102816350888050),(373,102266662445202),(374,102266662445171),(375,98968060182643),(376,7718420535),(377,102266595065971),(378,1121523863450353816),(379,72544182753036242931408918),(380,436896998114123801),(381,136905372598445),(382,914309346820218950),(383,129206710607986),(387,960673812940915499691307376719),(391,4462655047742924050855373231497355),(392,136905372467278),(393,129206643695786),(395,294653608033182348305372545055),(396,7932775552117721653262),(397,106108173934607),(398,614090803668355699088503988256),(400,2028456387322359838346022978994186),(403,66801084588508849651146866),(404,532377693172809480414463901836),(408,9150449853953443889184),(412,4464621008332886638617),(421,968361341193633888),(422,136351858401432),(424,1058462474557333643),(427,4501415417289308979229),(428,851243555451494426),(429,134155184005266),(431,116010960453811),(437,2676409324476327312338773562530694236708511760),(438,2914833287466285522969),(439,1062978719843885228),(446,106110456291358),(452,1085497267400786077),(461,517976083514449967),(463,4868360200774833354069659024973936),(464,35738154893344),(465,35738154827808),(466,35737886392352),(468,114905475383328),(470,136905372565704),(471,1080966172600033338),(477,131948845064246),(478,4243161012903637934105),(484,869298643206905995),(486,1765453939715137542),(487,1117021364273741935),(490,134704335569011),(493,936862535503962257),(498,544971293066715168),(502,1121526064017424498),(504,136353804140654),(508,136355549880457),(511,16617195862012337906097615151594356742),(513,14027399334),(514,8670987639222433071242),(517,4464643538427195088921),(519,128656887890123),(534,1121495274805854322),(535,544965794837422121),(538,8188248174),(539,302090920856209824533436432410),(543,495439944778072134),(544,495439944778072078),(545,495439944778039310),(547,1085492317383893107),(548,58034195383254618657792033),(558,128653062004760),(560,7084207329024163233825),(561,131955220938833),(564,1085496716839846064),(574,131955422773392),(575,121510397894811),(576,3624255518),(578,64878367432783),(581,67128488540726147120970056303080964130),(583,67078129066063),(584,12470512451469814947858),(585,118211795902578),(587,72542412068296291466829906),(588,118211661160562),(589,1085488469898657973),(591,116562393710707),(593,130307833077937),(594,67078129041473),(595,8670933598224585375858),(600,9150639016129889771607),(604,29319845736439718850330655),(606,531473140380483606),(607,531473140380385302),(608,531472590289027094),(611,968389381894381715),(615,160629894382547443879281153818676974141446),(621,72543149586752627638919200),(625,136905372303528),(626,1085497266528444559),(627,4353868500592926908441),(629,132506923270320),(631,549489738181656650),(632,15704481907),(633,549489738181591066),(634,549489187821797402),(642,4243188036150737166358),(643,517963990832963654),(644,549504033309335631),(645,436881601528569878),(646,4353724365611158724633),(647,118207567519858),(648,136905372344495),(649,16711614645),(650,391843406298734606),(651,355810211233259542),(653,136905372475561),(654,1121528813937229976),(655,53332488683600),(656,927847086824210465),(657,3549842615918109361077195423080470),(658,53332220182560),(660,8596943934656875757704),(661,1121512318041210995),(662,15772442738),(663,15705333875),(664,74962256302711064495333524),(665,136354274590839),(672,70729761316759426506784879),(677,788213501968785439),(682,67078129066091),(684,833232459436720216),(685,132506923114545),(688,1080992017700995275),(689,117110606110834),(690,7600927850411183169551),(694,131948845203503),(700,1058470170803470504),(709,2474753588802491933437306230726688),(710,549504033309073455),(711,95665699864689),(719,302093037066712476841127903264),(722,544971292731129894),(724,508960090381361169),(728,7084261373319203307553),(729,117655663960165),(733,62568995426430379329896481),(735,134705409843314),(736,105563317084184),(739,134155586912370),(740,134155586650226),(741,134154512908402),(742,1017931725836279922),(744,132505379938449),(745,71335294236808805858263178),(746,72544182757539843632652302),(747,16712114290),(748,1121514519010951282),(749,136905640812658),(750,16443416690),(751,16443154546),(757,5313171253318463701024),(763,129207784669357),(764,2474753587291223978450729214271520),(765,1080949679992610849),(767,545000433883217976),(775,1121530463204581529),(776,8855279414832968810608),(777,53199119357152700186869899),(782,475423383278404302773246763041),(791,63173163291923003515019408),(792,4462657536922256616090412386558096),(793,954876934013198478),(796,12483256416),(798,12952453150),(799,114363102126215),(800,9150512907644480372814),(802,67077927714871),(803,549505682912428097),(805,129758144053362),(806,64878904459323),(807,14351864145614343323654),(808,1085495067438227601),(809,14499438098204019736582),(810,14647012050793696149510),(811,14315123789751604543522),(812,14942159955973048975366),(813,15089733908562725388294),(814,1012665177679282912195445588002),(815,1121525511442636914),(816,15704481846),(818,2271877479334687806636249575604240),(819,711631968949428294),(821,66496713050082214595928203),(822,16711614578),(823,1116998273186873401),(825,48362678163893039809028237),(826,1053929179525505054),(827,927808601166037070),(828,1017931727581429874),(829,72544183117882244614504478),(830,711649014735487006),(831,1080966172666748955),(832,3187015),(833,83015208484878),(835,15052993570294320398402),(836,1080944184179867760),(837,4464621008333423632416),(838,6789108968389319221393),(839,129207784562893),(840,128656685785184),(843,8855301908088200896543),(845,72845455256526777952116878),(846,1053922586415644778),(848,15839207605),(849,391843406298734618),(850,414381198463688735),(852,8855220860884947009568),(853,4888642608866848053558562954346641),(854,1116979577060073505),(855,436892596644823057),(856,67078128787503),(859,527426233476221922196874985610),(867,72542633375179229123436558),(869,39050169883488129383140536749348503602),(871,132506923270261),(873,62569475050789542951002254),(879,7933054828629254725777),(882,136902956515442),(885,67078330368055),(895,6862900447730471485473),(901,1080977170468036632),(903,842271545871089778),(916,53332488683552),(919,17594266632214),(921,80273610948662),(923,837749804301860922),(925,864771402066083904),(928,927821796849270862),(929,53332488618016),(930,1116998268691046464),(931,16712081486),(932,80273610948698),(934,80273610948704),(936,896269657999597593),(938,648571678695366687),(940,98968060395688),(942,67077591982135),(943,1117025211222253623),(944,9150666053676545491015),(948,136904970092658),(949,136903225057464),(950,4538191809096831983633),(951,118211392749703),(952,132504641470609),(953,6973711486325084610614),(954,136905037152370),(955,6862972500922100604950),(960,9150639008432972496928),(966,995345550931353631),(971,1117010367815032890),(977,1116979578671136801),(981,102262836715574),(987,129205905178738),(996,1117022464725647475),(998,1080969475833340078),(1004,117269494288334069109948482),(1006,67078129016879),(1007,136905372590272),(1012,1053947878404218944),(1014,8855148803294063091727),(1017,1080947480969535511),(1022,9150125555743046950934),(1028,711652310518546465),(1030,129208187142258),(1032,124259646742642),(1033,783705507583754289),(1037,869298093518168209),(1038,15704481888),(1039,132505983967346),(1041,1058459725644046478),(1042,932357836364963985),(1043,837722313356206107),(1044,124259109585010),(1045,436897547735801887),(1046,136353804386393),(1047,8634004053788665323613),(1048,1117024664151457990),(1050,116562259992721),(1052,128656685785142),(1054,1053947874176147489),(1055,1080949679992873053),(1056,29319808824925078294028319),(1057,8855301932278463569979),(1058,114363101986887),(1059,932355637073027214),(1060,118210788794503),(1061,15704998011),(1063,409860003831472142),(1064,932325396946477102),(1065,16643973207),(1066,16644751479),(1067,4169256924873861890073),(1068,481917598943272974),(1070,105563720646689),(1072,864793393237540897),(1073,118211527385238),(1074,72544182690003443488702478),(1075,78617161973782),(1076,102266997989522),(1077,16375980203),(1078,132506923630800),(1080,14430052467),(1081,103914385440826),(1082,12952387614),(1084,851267201528234014),(1087,1121528264315601077),(1088,837755294745616406),(1089,1085496716839944380),(1090,136904365981810),(1091,118211460325578),(1094,118211527385203),(1095,136353267245134),(1096,117660630048832),(1097,117658348347422),(1098,7416298266895443984529),(1099,136353803870262),(1100,136352327532601),(1101,14315123807345938333762),(1102,436899197137412125),(1103,136350046019614),(1104,1080977170870689822),(1105,7084265876919165763648),(1106,1099002568255373426),(1107,136352327721024),(1108,16643973216),(1109,136904365719666),(1111,1117025213504659571),(1112,16712007794),(1113,1085497265186119825),(1114,436899747497443360),(1117,1062978719844016334),(1118,132504440135849),(1119,9150688572223633391731),(1122,62871780463815627174445190),(1123,105563720744993),(1124,1080992564033478686),(1125,1053955573106466846),(1126,1302574),(1127,927847083804196911),(1128,927847088032440384),(1129,136349642924089),(1130,1117021912754921587),(1131,118211795402899),(1132,132505111175335),(1133,131957100232815),(1136,128650310320175),(1137,128654538301536),(1139,864793392701202465),(1141,114363101986951),(1142,4501487472134567878682),(1143,4501523500931586908186),(1144,6494024117452704669832),(1145,136352328261805),(1146,7084382987553988771984),(1147,114363102060679),(1148,7674750867052342616200),(1149,113812741693455),(1150,4353949547791886106646),(1151,481918149437308975),(1152,995357646566055968),(1153,63229301448791),(1154,9150639008432972570679),(1155,1117025211356913779),(1156,770182610516664346),(1157,3357663238224448061471),(1158,806209208243904534),(1159,8338820100567148716054),(1160,8596727727235715833911),(1162,136905036890226),(1163,14429634695),(1164,15839232093),(1165,132505379938511),(1166,129207784136843),(1167,136347428249630),(1168,8117283551094550700171),(1169,132506923581610),(1171,292766415130460189),(1173,134156593750236),(1174,7121294485151041167390),(1175,1116998271307816990),(1176,63229301317719),(1179,62870636581025026764054663),(1180,4464643520833666670617),(1181,4353949547791953354774),(1182,680108418677530662),(1183,15839494325),(1184,8744306190573187645514),(1185,6789163015433339699345),(1186,136905372745894),(1189,66497856829283426775498896),(1190,136903493386397),(1191,1080959577744744497),(1192,128656685785135),(1193,132505111437510),(1194,1085484071852146845),(1195,118211393175694),(1196,1117024664151335078),(1197,968390482010407111),(1198,1121511768487010418),(1200,121510196510920),(1201,131955691233486),(1202,118207903088787),(1203,4280162589091381600311),(1206,15168250022),(1207,1116998268892332096),(1208,7637843847213575487627),(1209,1017928976990093426),(1210,129206173646962),(1211,71032509393100882985730186),(1213,131953878589552),(1214,1044959372726902990),(1215,124257364779122),(1217,16376365229),(1218,70729872118832601561677962),(1219,596734554919356978718689050764),(1220,105563720204321),(1221,1017931175476478066),(1222,968375634912002185),(1223,136905372598448),(1224,1058470171138973835),(1226,136904366022857),(1227,16712032370),(1228,481939042305957930),(1229,355801964828901393),(1230,63229099958319),(1231,118211594543254),(1232,963800558974787610),(1233,900821639964467334),(1234,936862535235395729),(1236,7489873543216704512017),(1237,927828392308236318),(1238,64382089016960390979043464),(1241,9187496483183851421810),(1243,1053947876122378273),(1244,14430052502),(1245,517963990832963606),(1246,55616491349509745386070151),(1247,8892199937224012447774),(1248,136905372827856),(1249,9187347845151808798750),(1251,129203220398110),(1252,869296444452053127),(1253,1053956125748215946),(1254,14430126215),(1255,16712081601),(1256,95668787273871),(1257,16712106225),(1260,4501442453181932240922),(1261,54408008319256844086534166),(1262,1080988716816547951),(1263,436899197540114461),(1264,98967590600758),(1265,132505044066449),(1266,896308694488260742),(1267,136905641001160),(1269,16711958697),(1270,810742502201942131),(1272,1121528814138425517),(1273,1117005970171084857),(1274,124258706907271),(1276,9150688560678224183411),(1278,1117021913157574771),(1279,64987437370481044064665735),(1280,132504104575091),(1281,62266764043590907841478678),(1283,1058459725174530187),(1284,118211795632242),(1285,4464503914743112024095),(1286,837756400364838942),(1287,129207381893181),(1288,508942495779250208),(1289,14362001441),(1291,851247403742085146),(1297,896278454763905098),(1298,127557778923686),(1299,118211795427475),(1300,409860003831472150),(1302,436866758121570326),(1303,4501442453732627988506),(1304,292759816382890001),(1305,1085497266461343889),(1306,118210788843673),(1308,118208171499634),(1309,1053956675907190982),(1310,716158662482206859),(1311,75264524664628514315952243),(1312,103916332540050),(1313,134155184021661),(1314,8597011493599558443158),(1315,1099010266179010764),(1319,963869287847886962),(1321,16712081615),(1322,128655343706227),(1323,136902151151730),(1324,8744779075131332714570),(1325,136347630026848),(1326,1121528810447405224),(1327,15704481856),(1328,72845898136035275299995792),(1329,118211795402866),(1330,129208186880114),(1331,15705055355),(1332,85770161840156),(1333,16712081522),(1334,118211594018951),(1335,127558516859049),(1336,7600896253739697168406),(1337,136901278662770),(1338,134155184070813),(1339,124807254859944),(1340,120958427046002),(1341,9039454100151123853394),(1342,9039926980311222476882),(1343,1085496717980844236),(1346,114912791191690),(1347,9187496483181502464114),(1348,136901680873582),(1349,64079857652130375701569672),(1351,481935193277063238),(1352,14429708423),(1353,71032730763038616022532234),(1355,16711491698),(1356,136905372819625),(1358,129203019341938),(1360,549504033443430435),(1361,4501523517975896342554),(1362,132506923532469),(1365,544757697290793403921059741836),(1366,515045623493308057539496787994),(1368,14429659271),(1369,118211594150041),(1370,842216563175317526),(1374,67078129066031),(1375,134156593627341),(1376,136904768766126),(1377,132506319511753),(1378,16711909490),(1380,62871485144761566481203340),(1381,8855301948774091194429),(1383,15571107879),(1384,8634004063134514012191),(1385,14832697501),(1386,1080977168454828079),(1387,596758131703268320425678889042),(1390,8375371313497579864114),(1392,136904768495769),(1393,1121511219670540422),(1394,136905372745902),(1397,132505916514461),(1398,129207381631133),(1399,1058460275534192779),(1404,4243192539750297198647),(1413,7919788142),(1414,1058470171474780360),(1415,136345482371159),(1416,409845160357371918),(1417,299617459219596615550576746528),(1419,1053955570690605103),(1421,711654512695975969),(1422,1117024664151195814),(1423,927843788423544859),(1424,16711491737),(1425,7600923335265207566369),(1426,3357699267022003896351),(1427,36876185511350615042121759),(1429,8670987630424460845202),(1430,11677851755),(1431,837756402512576655),(1435,941365585442832528),(1438,131957099716698),(1439,66498004475292510776819745),(1441,968361341193633882),(1442,124258102919302),(1443,14430101654),(1444,5903674262249538699403),(1445,864774697849143329),(1447,70726661885388345387114522),(1449,1116998271308333089),(1450,118211728736455),(1451,1017931727178678406),(1452,896281202939060246),(1453,128107534688406),(1454,1121530462869315794),(1455,581900130410785320858819879050),(1456,131957099716662),(1458,1117024661869035577),(1459,136902889504952),(1460,8707921672960638042284),(1461,67077927714903),(1462,129207784546474),(1464,927828394320977935),(1465,436899193714614286),(1466,391843957598208031),(1467,8892375595203612434608),(1468,1085496717980590253),(1469,14362271834),(1470,1116991675178483832),(1472,1085496716772851885),(1473,8855364999164310536224),(1474,837768498281513018),(1475,806192165813674015),(1476,810742502202261534),(1477,4868288394206634112059699387482145),(1478,864790096045736000),(1479,4243142982560129671199),(1480,62870636662092568835793031),(1481,128103306305670),(1482,8633787881006215995425),(1484,121510397894802),(1485,7416311777694326096007),(1486,129207784399021),(1487,129207784300717),(1488,136905372442797),(1489,64986551913254707258335368),(1492,837755298839748666),(1493,132506923630768),(1500,130307765969102),(1502,134156257697949),(1503,549502384041812015),(1504,36876480659258539616886795),(1506,62265288029301453409869856),(1507,8855364983772758269967),(1508,869298093518282912),(1509,436884901741330463),(1510,136905372827824),(1511,64987511238522682488291475),(1512,549504033108009025),(1513,16711630971),(1515,16712007861),(1516,113257147531311),(1518,16712081577),(1519,8855365002463449587776),(1520,134156593750204),(1521,36876591447815424607707186),(1522,62265509529859517418168362),(1523,9187577551823958417580),(1524,136905037152437),(1525,1581102),(1528,136904365695145),(1529,124806650757288),(1530,102262501130294),(1531,98967590600871),(1532,1080977166776803382),(1535,86869069873182),(1537,131957100494959),(1538,6789217058629136621704),(1539,16711688361),(1540,927828388281180175),(1542,869296444452053111),(1543,810742502202212376),(1544,120960574726301),(1545,1053941280395296874),(1546,98967590625448),(1547,927840490828922958),(1548,8855274878243026100282),(1549,136905372278937),(1553,1117021363334135872),(1554,864793393238073377),(1555,1121528813534429352),(1558,7932820613957418115208),(1559,12483256440),(1560,517946946456313882),(1562,127558516801583),(1563,4243188036150669549590),(1565,517946396499173398),(1566,1053944571010342955),(1568,98967590600800),(1570,544755279439118145865691332752),(1573,294663884419202946561789394975),(1574,1531950),(1575,810742502202146832),(1576,70729023068623182334517265),(1578,96217871876129),(1579,391843957598109727),(1581,128102769434758),(1582,968367938397724810),(1583,783693413291532353),(1584,131957099716704),(1585,132505111232681),(1587,16712081592),(1590,4868293345967603203088656224075916),(1591,9187406391946964574286),(1592,968389380619354264),(1593,7121289988699447361689),(1594,136902486646953),(1595,8744693534779314937998),(1596,869298643206906003),(1597,1080992565912526906),(1600,114363102445583),(1601,114363102011527),(1602,1017931177355690127),(1603,136905574195384),(1604,815239503753166984),(1605,16711590041),(1606,129206509478058),(1608,1085496716705767594),(1609,7600923335263932358715),(1610,8375339773454902059063),(1615,131955220668463),(1618,869295894964732061),(1619,132506923172009),(1622,8892285521011907362985),(1624,56826044448500371395133588),(1626,102258205515803),(1628,544971292731113504),(1633,16712007737),(1634,105563317993505),(1635,132506923163817),(1636,136349911801884),(1637,3579060199205053390874),(1638,117653784223767),(1639,33551270455421024510140431),(1640,4353949565386219896854),(1644,102265185853575),(1646,72845418363038630533013646),(1649,1022375945392742442),(1650,66498483964537087903039633),(1651,55617266144289887205113992),(1652,8117382631936224346265),(1654,941318849084186656),(1656,6789154008234084860039),(1657,7932964730244871307328),(1658,508942496047685664),(1661,129203220439070),(1665,131957099815024),(1667,7859141725703172726920),(1668,869295895300407456),(1669,810742502202245148),(1670,136905573605529),(1671,103915124400186),(1672,1080962878159519856),(1673,995362593965752394),(1674,128655411290235),(1675,70728027219221609805037674),(1676,3579078225698190778397),(1677,136905372573872),(1679,864778000343506977),(1680,864776896872423488),(1681,136905372598477),(1682,3948040130970779901981),(1683,98967926169768),(1686,6862891410292029530143),(1691,124807523311784),(1692,869293696008462448),(1693,16643973210),(1695,1053944577990287390),(1696,16711909557),(1697,132506923212893),(1699,136355146326136),(1700,6161933180681942343815),(1702,128655343706166),(1703,8855491099955487432747),(1706,102265185591326),(1707,136351925067834),(1709,711621523521404954),(1710,927847087025807424),(1711,1058466872469971101),(1713,102264782938136),(1714,136355548946544),(1715,5903665252851260743816),(1716,12483256374),(1717,98967590600794),(1718,132506923311273),(1719,9150512885652569923662),(1720,1116994970222583835),(1722,1085462078800461854),(1724,927847086958428193),(1725,465519862336850895076083253388),(1726,869295894763380881),(1728,869298643206905946),(1729,121509860958346),(1730,1085496718383448252),(1731,70729023113682817101586454),(1732,8892389113697733558444),(1737,72845344589573134576918664),(1738,1058470170803527819),(1739,113262180917326),(1741,124259243778183),(1742,8855274888140710928435),(1743,102265051127866),(1747,8855401009271242760281),(1748,7896044216647773003834),(1750,102264246067216),(1752,7121294487350735511648),(1753,66496823744058005826723980),(1755,4464630033127280664598),(1756,5903674260600472608903),(1759,544988887064903712),(1761,1117024663345430617),(1763,128655343706208),(1768,864778000075071521),(1774,136352327991353),(1775,837749804301860987),(1776,55616380669045303061651592),(1777,48362825755862776908226697),(1780,56825306493165181198278796),(1781,105565599522880),(1783,58034269170230913495998497),(1784,7084387480704832512033),(1787,1085496712611577990),(1788,8892389113697934983342),(1792,1085496716705276043),(1794,7859263322892843270280),(1795,4243043903368260198426),(1800,7637672709877644050571),(1802,8375758671996754477194),(1803,8744815161659289624774),(1804,131952066560058),(1805,136355146293354),(1807,510079659085119510680716787846),(1809,74960263297668294092652576),(1810,3947959048583220944910),(1811,14429577351),(1812,4243043903368260165654),(1813,864776896872398881),(1814,9150287688078612226075),(1815,864777996384026657),(1816,927847086018904097),(1817,864770299802632225),(1818,1053921484755968033),(1820,1053947876525031457),(1824,128657222721642),(1826,1053955575388168256),(1827,128656685785178),(1829,136905372606609),(1831,128656686456943),(1833,72544182802608279392100431),(1836,70728027169676516144496746),(1842,1080977166776877137),(1845,118210990121095)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2574519 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2c445e383510fd9 0x1c244638391009a 0xe2c393839f0c22 0x1a243f8812d0726) (w 0xdaa1d9c4990926 0x231c1c8804d0196 0x2d943da86110e12 0x28240f3838b073e)) (q (w 0xe4c12887270fe2 0x30c1e240cb8766 0x1a240968a09191a 0x132061c03d0196) (w 0x1c9c1c886e903d6 0x143c082812b0246 0x32c34480c30fae 0xa5c06840c3807a))) (q (q (w 0x15dc54284230746 0x1ed4002876d0d8a 0x16fc53685830e4e 0x2db41bc8625118e) (w 0x298c1e2817b0b06 0x6fc37481291cd6 0xe2c1b187270f6a 0x13409683610726)) (q (w 0x1f5c061878b0722 0x3461f187b68197 0x13442481bf0dd1 0x30c3c587270722) (w 0x1f5c1c9838b0f6a 0xe4c6af8176837f 0x28240df83d9078a 0x30c003800502f6)))) (q (q (q (w 0xb7c0c140c38196 0xe44325852d0b06 0x92c06182e903f2 0x30e681803d025a) (w 0xae48b802b01a1 0x30e681803d0186 0x1f92065c4590a3d 0x2332068c5f51472)) (q (w 0xe3c3da412d993e 0x60e6e1872882ef 0x34420dfc5d50099 0x9ea0f5c3410676) (w 0x1ec02681fd073a 0x40d981b1072a 0x76c24b87fa84f7 0xe5435442e9869e))) (q (q (w 0x26c56a436b83a2 0xe540ef804d0362 0x1e2c2fa87b506d6 0x1c241c78acb12f6) (w 0xdae1c981210ff6 0x6fc2968b5f1689 0x2c003809b129e 0x25ea0dfc07b0f42)) (q (w 0x13464f84350726 0xe7e5af81a0873b 0x2be417485270362 0x267440383930f42) (w 0x1fc400580070912 0x1343f2878b0242 0x76c0df81b085d3 0xe3c3da839306d6))))) (q (q (q (q (w 0x6c20dfc7e50242 0x6fa0efc1df0136 0x1f942fa839d05d2 0xe720dfc3950f16) (w 0x17cc51c42e9872a 0xba40908b4686d7 0x1e2c0df82e986d6 0xdae2448496837f)) (q (w 0x6fc0b5883f0ff5 0x5de2fd8176873b 0xba63c582e90fc9 0xdac3fd80ef0305) (w 0x1fc40bb82e9096e 0x6fc0b5800702e6 0x182077c7fb073a 0x1d445a241738256))) (q (q (w 0x5cc3fd87e50f16 0x1c1ca88db13ba 0x1e2a0bbc0ef0dd2 0x122407786e905f2) (w 0x1fec3f881770fca 0x2d5c2418adc81df 0xe5431d8637133e 0x4b41c987a105ba)) (q (w 0x5dc077812b0f16 0x17cc06840ef800e 0x1fc430d80ef086a 0x143a068ce190f16) (w 0x24ec3d041778246 0x41428741838be6 0x78c07b8942837f 0x1b140e286a285d3)))) (q (q (q (w 0xb9c2ef831485f3 0xbe41748c791a22 0x1fec68c870901ee 0x1c9c3f2878b0fe2) (w 0x3a465842e981a2 0xba41bf814b0762 0x346438481e301ee 0x1f943c587f10ff6)) (q (w 0x2b4a174c0d10e4e 0x64407481490076 0x1b1403882f98336 0x7ac63c86a3038a) (w 0x3dc0f182e90682 0x1fc43fd8d190e12 0x34439387e50f16 0x1e2c66587b483d7))) (q (q (w 0x1ba40e086a285d3 0x1c9c3f282e903d6 0x7ae3c587fb01a2 0x34439381bf0e5d) (w 0x30c4bd41bf83d6 0x1ba40bb81ea8187 0x1fec06887270382 0x12645e741bf837e)) (q (w 0xdae000865483d7 0x1962001c0010005 0x432d439d8002 0xed6000889a8767) (w 0x193a1dbc0010d0d 0x432943b98002 0x57e000815e8787 0x7f200cc0010031)))))) (q (q (q (q (q (w 0x400941fd8002 0x11e00080468027 0x1f6206ec00101b9 0x30c21a40018002) (w 0x359412587d70b36 0x92c0848391009a 0x37630d80dc8187 0x9621a7c34f0239)) (q (w 0x6740ab42598722 0x1b6005806c82af 0x2e6213bc2770519 0x17b420541318262) (w 0xf7e2fa8322851b 0x162a1f1c5f30fb9 0x6ec06e43e78bda 0xfde2198ad081bb))) (q (q (w 0x52a1fdc24b0239 0x101e2568e051346 0x2d82204c11911f9 0x1c1a205c8c90232) (w 0x34fc21a44138b22 0x106669f87dc882b 0x10ee0d2843b097d 0x6c21dac3b90769)) (q (w 0x16d418f4445923a 0x10d2227c32f0bfe 0x12c1aa44519142 0x71c3fd404b86a6) (w 0x1a2222dc7b50e4e 0x52c0a780f70066 0x42c0c1449783c2 0x92c4d044a1865a)))) (q (q (q (w 0x19fc61887a08957 0x1f424b86c4896b 0x1cbc082815f0086 0xcac32b87530346) (w 0x19fc3a98803064a 0xd9c1b284a10dd2 0x1e8425a83991596 0xcae2cd8bea8087)) (q (w 0x125e09a839518a9 0x1c9c23982cb02cd 0x4e40de87250e36 0x16542cd8b2d026a) (w 0x125c1c784b5809a 0x1aac4db44bb8382 0x12ec468810f0f6a 0x2cb40eb81350366))) (q (q (w 0x125c25a804d0b2a 0xe3c66244bb8382 0x70424b84b50976 0x164c3444497826a) (w 0x71439344b58e82 0xeac27544bb8d8a 0xe3459687250757 0x642269c38f125a)) (q (w 0x19f464880e900ee 0x3ec0a5806d04a6 0x134c1d882c1137e 0x1c6c0de838b0366) (w 0x2cb4392804d0b36 0x1de1c7892d071a 0x311425780930295 0x94c07d83151922))))) (q (q (q (q (w 0x141d882c1137e 0x24c50089c88127 0x24b403b800705e6 0x166c38d81bd0366) (w 0xe2c0268b2d0e4a 0x35b41c6838f02ea 0xe341c78b2d0e4a 0x2cb46b686c280ef)) (q (w 0xdec6274093871a 0x23dc0a540e986fe 0x168c5b48535118a 0x18bc43642f38b4e) (w 0xb0462780fb05e6 0x3a40de81b30762 0x1aec04980e90756 0x12ec03b81c50d86))) (q (q (w 0x134596859b0b2a 0x1de1c6838f0716 0x1de03b838f1635 0x1ed4049c5951199) (w 0x76404986c481d3 0xbce03b885d01d2 0x279218ac39510b9 0x52c0a481a10462)) (q (w 0xe4c1cf43ab8a5a 0x2e0447a85ae873f 0x12be225844d0a6a 0x12bc2a18c5b0291) (w 0x254a25dc21b0296 0x246c1e284d387a6 0x94c07a8c910d6e 0x12ec103820505da)))) (q (q (q (w 0x3dc0d883ab073e 0xe4c008812102d6 0x149c57c852c8023 0x168456783de84a7) (w 0x94c4b9857105ba 0x41403f8a130757 0x103471981b112ae 0x2c04f816d15de)) (q (w 0x2cb436181cd0366 0x1aec1c986b5016a 0xbcc18a804d0b36 0x2da226cc07710ba) (w 0x15242d0814711e6 0x862a2853d0042 0x3f47198a1304a6 0xf84092891b1092))) (q (q (w 0x1ad426c80110c7e 0x1b0c35d8393016a 0xc540268b2d0b36 0x217424b85c10366) (w 0x461798077039a 0x284c18acaf90f59 0x246a26cc7910ede 0xbb463180f50d6e)) (q (w 0x6c425d820704d2 0x13640fd816b01ee 0xe5405a852d0a4e 0x73442e81b312e2) (w 0x3d642e8d5d0726 0x112c0a3822d18c5 0x3dc0d884bb095e 0x21740e6839502d6))))))) (q (q (q (q (q (q (w 0x2d22257c3e10366 0xf84257873b1146 0x6cc6ae843301ea 0x111207ac1cd10ba) (w 0xe7c0d8409f813e 0xf8404f873b02d6 0x217204fc1b3072a 0x3f4010439f9aba)) (q (w 0xe5431f83931236 0x3d41cf809f0342 0x860e6885d0366 0x1e4204fc0df0f65) (w 0x10343d683930756 0x3574082807f15de 0x49c05a873b1426 0x27c01081250242))) (q (q (w 0x2174179801103b2 0x4624b80770b82 0x37a40a58747059d 0x522010c0f70ce6) (w 0xa94010809f8072 0x166c37e816b01ee 0x860908395009a 0x1d0406fc59b1199)) (q (w 0x6864f98c3a81eb 0x6846438ba118dd 0x174446c41a18c42 0x14b425388110436) (w 0x41409387950342 0x261c0c881930726 0x1bf40b68067147a 0xe5402680b50b36)))) (q (q (q (w 0x8407a808f0366 0x22010c5c10366 0xcc16482c31912 0x3540c488828343) (w 0x1bf40d080cd0ee2 0xe546dc804d0b36 0x8404a81250066 0x125c2e08d5d03a2)) (q (w 0x25ca010c1b30022 0x8409641898a5a 0x3f427f89208043 0x3f46a4412d86a2) (w 0x49401988350062 0x4b43448c8307c2 0xe54026859501a2 0x17ea096c1b30136))) (q (q (w 0x1704074812d0126 0x24e0108011092e 0x54c54e86371545 0x38ac224812103be) (w 0x18fc24b85c11c02 0x284c04d845307fa 0x24c23989a507ba 0xa92074c0210022)) (q (w 0x3a46fb812d8242 0x24c70084730c7e 0x170400880210136 0x320c6f74021892e) (w 0x1c9a049ce0108e6 0x32542a240e98d2e 0xc471781291426 0xf840198219016a))))) (q (q (q (q (w 0x1c544e384970b82 0x3a42ca804d0722 0x2caa0d0c0210022 0x18c50980b504a6) (w 0x19c20683dd1c5e 0x68433e8a07049e 0x13468f83910e2a 0x8404980e90b2a)) (q (w 0x33444ba41a18022 0x93c20681191c5e 0xf841ee8def1426 0x766010863b078e) (w 0x149c16e8be31425 0xc42a287910252 0xcc10c83910f6e 0x7645038def1c5e))) (q (q (w 0x18dc0d081c7016a 0x13424b85c10c76 0x4404980e90b2a 0x3a42ca88510042) (w 0x24e01080110126 0x2eaa04bc09703a9 0x25c12782950a6e 0x442cd804d057a)) (q (w 0x24c6bc859301d2 0x2ee429e41a18042 0x19c06981a11176 0xaf404b81b31a3e) (w 0x166c026859301d2 0x4401080931af2 0x68429d8a7e8343 0x19c14a80d308ea)))) (q (q (q (w 0x347c0d98def049e 0x164c07482bd012e 0x35e42cd804d0022 0x15620d0c0210126) (w 0x2d4c2a3814709aa 0x251429f8a13005a 0xcc31d8d9b0a8a 0x6cc5c885d101fa)) (q (w 0x86468f84970b82 0x164c07482bd0342 0x35e42cd804d0022 0x38ba016c0210126) (w 0x284c08284d51376 0x14d45a988490062 0x14b42b585ab179a 0xcc10c8295005a))) (q (q (w 0x3a415e80970342 0x35e42cd8593009a 0x125c2e080110126 0x71c38a402d8042) (w 0xaf45d540318f22 0x18741c280c68127 0x8940a840979a3e 0x3f40d98bf70072)) (q (w 0x31e68f8aed1ba2 0x20a42ee856b0c49 0xd4a0d0c2d705ba 0x15ac1b188290c2a) (w 0x68411b86250c52 0x2d41c883950062 0x31744b38a128343 0x38bc60a80390292)))))) (q (q (q (q (q (w 0x6cc2e785dd0bce 0x75668f8dd101fa 0xd6c07982ed0b8d 0x290c31281a10ad6) (w 0xc405a824f03aa 0xe5468f8aed0722 0xa5460880c681e7 0x2b4c07e809701e6)) (q (w 0xe546e88d1f106a 0x66a04bc471013a 0x2972063c071070e 0x3ce4e98c1b0bca) (w 0x347c07e85291755 0x6cc6e8885d0072 0x174465641a1856e 0x347c01c8d930342))) (q (q (w 0x6cc15b885d1ba2 0x7560908d668343 0x36da0ecc6b10e81 0x36743c542198232) (w 0x1f3c2c987f0849f 0xbce16e8938859f 0xed21adc15f0001 0x105c024848709be)) (q (w 0x1a9444e87290e86 0x126a024c4fd0346 0x318a1c8c38515a6 0x57439742c98592) (w 0x4dc083872e873f 0xeae14f8018820f 0xed64328e650885 0x105e3d681630f21)))) (q (q (q (w 0x5c1f583b90001 0x574274843f0882 0xf0c08f4017826e 0x10fe5768788823f) (w 0xd941b3821f0cc9 0x87e1f28cb90b4a 0xd9609480331911 0x1c521b3c0fd0789)) (q (w 0x125c21a44459a5a 0x11c41c58d5488e3 0xe3c05a81c1123e 0x2ffc2b2885888e3) (w 0x96c3938297157a 0x24b41d882db0e4e 0x1bfc5e9824b016a 0x6cc0e588750716))) (q (q (w 0xe3c23881c11386 0xb1443c83b088eb 0x72c1cc89c308ea 0x6cc238838f037a) (w 0x5ec55544758382 0x17cc32644878bb2 0xdfc03884870937 0xe2c37f84750412)) (q (w 0x92c1c781bd0396 0x2d40d9849708e2 0x11d61cd80b488e3 0x1b9c23a89f10dd1) (w 0xafc02686d707c6 0x2d41cc854b0716 0xdec16d44a7807a 0xb6e28d8c0f067a))))) (q (q (q (q (w 0x12be16283430761 0x1341c584750dad 0x129c16d86e9071a 0x295c16dc6cd037a) (w 0x12ba253c4710396 0x6cc2538c0f0706 0x129e23881cb037a 0x35c03d86831319)) (q (w 0x1764243883501a6 0xafc6be86d702c6 0x8241c5837f00e2 0x1b840d982db094e) (w 0x11c436681cb037a 0xb6e1a68d7c8397 0xd36238838b1ac5 0x10d4195824b0db9))) (q (q (w 0xc3418085ca894f 0x1bb42f784a6895f 0x11c41a680b50396 0xd3617880b48397) (w 0x5ea0e5c38f0395 0x247c21a44718c8a 0x1fac3c68178894f 0xbc425784830932)) (q (w 0xc2c3cd872111c6 0xbc429685c88617 0x11cc70b8b56895f 0x1fec1078a3307ba) (w 0x1342cd85950fa2 0xc0418584af041f 0x31041bd83b1061a 0x310216dc38b05b6)))) (q (q (q (w 0xb6c19e82f10cbe 0x35f46d8420f841e 0x7445843018762 0xbc424385d9106a) (w 0x83c62088e300e2 0xb6c180833d074e 0xe3c1c681b30716 0x296a00ec0b50396)) (q (w 0xd0c471838b1b8e 0xe340e581b3194a 0x6cc652420f803a 0x166c51287d085b7) (w 0xc041788a648603 0x83c16d8233044a 0x1340e580b5003a 0x371c3ee401d871a))) (q (q (w 0x22a4015820f8ff2 0x1343fd859505e2 0x1fec2ca82f114ae 0xb14620804d0596) (w 0xe3400e838b057e 0x1eda16dc0b50396 0x83c17f80610986 0x86c1788a571152)) (q (w 0x31042ca838b05b6 0xb2c16282bf0ff6 0x1340e580b5003a 0x14b4017401d871a) (w 0x72e10e8434805f 0x6f41c7801d04ed 0x1b40ff401d871e 0x2e8c0a7820f8252)))))))) (q (q (q (q (q (q (q (w 0x6cc00e80390682 0x1cc43183c484ef 0x5140a080cd01aa 0xb6e1d8817901fa) (w 0x31e07b80c7001d 0x19c1e283d10161 0x2cbc265819700e6 0xb6c07e81411c4e)) (q (w 0xec419d80c702f2 0x37a2058c383071a 0x3dc007807112ca 0x225456940c78246) (w 0x20d406b414182f2 0x1324058818d0262 0x31c0a080fd028a 0x163a058c3b10676))) (q (q (w 0x377c6888c0d071a 0x4a4036806f0402 0xec419d80c70162 0xe0c13b81b3003a) (w 0x4a44de406f8716 0x3ec091814a8163 0x80c036814a818f 0xcec07d80b1018e)) (q (w 0x10b43758b7c8163 0x3c2ca8ddf08ea 0x2e1469c800d0012 0x2d400e838b0162) (w 0x13415f82770366 0x3102037c06f0572 0x2c66858b890376 0x1654063c6390869)))) (q (q (q (w 0x22a405a80690ff6 0xe34026801d068a 0xafc1d8838b0376 0x1bc40d80b10366) (w 0x2cc13a4141803a 0xafc1d883451992 0x2c40d9838b0df2 0x504037801d1036)) (q (w 0x9de2c08a32831b 0x166c3848b950dfa 0x1340c685950b32 0xafc0a08703071a) (w 0x1bc00e881b0162 0x1c9c13b871a8283 0x2cb42ca859b0e4a 0x63615f838d009a))) (q (q (w 0x1c6c33a823b0e3d 0x193437789c70496 0xec41a280b5123e 0xe2c22282bf031a) (w 0x7440d80b10366 0x5060a0872100de 0xe040a0418d874e 0x282407c8a4084ef)) (q (w 0x3e601c8a8b02a2 0x1bc0d98b890716 0x740c682770282 0xb6e2ca864c831b) (w 0x21d439084450e4e 0x6342f9806f0716 0x23fc3928d6d016a 0x111443a818d05ba))))) (q (q (q (q (w 0x1c8413b8b890716 0x5041b1806f016a 0x1fe20c6c06f04ba 0x35b40f483e3172a) (w 0xe341c5804d05da 0x1bc05a80b1031a 0xdba0c6c1410702 0x2c213bc5830a5a)) (q (w 0x74037818d01f2 0xe040a083a70366 0x3422058c38b0282 0x2c419d81b30596) (w 0x6ec38440f9803a 0x6cc68441418e4e 0x63600e80b10676 0x10d20a0c1410ff5))) (q (q (w 0x9742ef86091992 0x74058833b0376 0x1bc07c81410b2a 0x6ee0c682b9009a) (w 0x9742ef860914b5 0x1342ca801d0676 0x3e40a080b10376 0x6ee0c682b900de)) (q (w 0x9a12ec595094d 0x7405a825d0936 0x1340dd87150b2a 0x504058818d0572) (w 0x1112058c06f01f2 0x2c413a86390c36 0xe2c0588d5500de 0xb4401b894a80df)))) (q (q (q (w 0xec407d8209040e 0xcec03781b706f6 0x2c61c681b3003a 0x4a44e480350011) (w 0x48c0368234806b 0x3e603781b7003a 0xec20a0c38b19b1 0x6361a08147045a)) (q (w 0x63461689e5098d 0x50407c823501e2 0x6cc0ca819b00a2 0x50603781b7003a) (w 0x31e40c6c3410295 0x5041bf803501f2 0x74058806f036e 0x8840a541bb8366))) (q (q (w 0xd407c81bb046a 0x1bc0db814106fe 0xd60d9801d0162 0x132a0a0c1291735) (w 0x63401f41bb87e6 0x1bc00e81b30376 0x3e40d9814901f2 0x504569403f803a)) (q (w 0x740d98035007e 0x310201ac06f036e 0xb044df8c4f038a 0x3411a403f858e) (w 0x1bac05a41418012 0xec41a08140831b 0x2d40d9838300d2 0x3dc058803f036e)))))) (q (q (q (q (q (w 0x1bc0db801d006a 0xd141078a44807f 0x8c62d406995c2 0x322011c14f0996) (w 0x1a40a0802300da 0x2c40d9834515c2 0x6dc00e803501ee 0x4a407c402380de)) (q (w 0x16545f5401d803a 0xe2c1cd879a806b 0x1fec00e80b500c2 0x761c6804d007e) (w 0xe34026881318a1 0xe2c390801d0d82 0x7601f87fb00de 0x8c3d185ef02b1))) (q (q (w 0x7403b838b016a 0x36b421a403f80de 0x1dc01187a30bde 0x2d401f81c50716) (w 0x761c7806f003a 0xbaa011cabd0ff5 0x10d201fc86919ce 0x10a406640698156)) (q (w 0xf6447c406d81aa 0x1cc03883c50012 0x21740d989fe80df 0x7409c8a91003a) (w 0x7409c40b19522 0x3f403740c99522 0xcc1b2814f0292 0x2c4064812910ba)))) (q (q (q (w 0x231c548801d0366 0x1e6a037ca91003a 0x7442e40318062 0xcc09c40b19522) (w 0x2c6548801d0162 0x18aa064c5771c71 0x8ac004826b084e 0xf140368365029e)) (q (w 0x52407e8e271cd6 0x231c09c80b10252 0x6cc00e885d00de 0x27341e280a31522) (w 0x3f441a80071cd6 0x2c40d981290292 0x2a4442e88c70272 0x18e2003c06f003a))) (q (q (w 0x125c5ec406f9be2 0x74559810e8147 0x143a058c17d01e2 0x1c0c12b83691862) (w 0x49c00387af0e9a 0x28e207cc01d021e 0x166c07c84490c8a 0x2c40ef80b50a42)) (q (w 0xe540268029000e 0x740878127039a 0x166c5a38b228163 0x43c0938395009a) (w 0x1d463640f9803a 0xec1e2843118ee 0x2f443d94075819e 0x18ac055836311da))))) (q (q (q (q (w 0xf1421385770eea 0x298c193807510c6 0x13401480f90c8a 0x17c0a980b5072a) (w 0x23c0d8805d00a2 0x43c09381cd0162 0x2d3a07cc1b3003a 0x218c1e284270aee)) (q (w 0x166c618832700ea 0xe5402686330a42 0x14402f8153016a 0x2c404781b100ba) (w 0x6cc0878127039a 0x3e43d7870306d2 0x298a028c01d0052 0x1c0c1b480511862))) (q (q (w 0x2d40a980f90f5e 0x49c058808f0362 0x6cc0878029039a 0x38041a54051803a) (w 0x16543e887fb168e 0x14b433c405d8b36 0x13402e80b505e2 0x1764034405d872a)) (q (w 0x238c05a805f85e2 0x184a02ec39500ba 0x49c031825504c6 0x5b451e808f00ce) (w 0x2d0c0da8cf280eb 0x762058c01d024e 0x1342f98ab3092a 0x2d4003839514c6)))) (q (q (q (w 0x235c39d40f98162 0x2c407c8b4b036a 0x3e602e8007003a 0x14ac26289631591) (w 0x30ec4b7832518ce 0x4a605a801d0366 0x24840cc84b30b95 0x125c094817b0926)) (q (w 0x2d2c2e08861036a 0x23c0338105024e 0x3e4005816d147a 0x3e602e8051003a) (w 0x49c2e0849700bd 0x2d1c02e80b5003a 0x1ac36f405d81f2 0x17e5a380b1106a))) (q (q (w 0x33c069822d0081 0x3e60b6830e8083 0x2c407c80a902f5 0x11c2058c1b3024e) (w 0x4a600e85c1092e 0x160c2c38b8b136d 0x13341e382fd0862 0x6b4094819301ce)) (q (w 0x10424b873b0f52 0x6cc5a585c1036a 0x28f405a8007003a 0xefc02e805f0162) (w 0x36ca020c05100e6 0x10b4034412982d6 0x66c0a983631862 0x1cdc05a81b30326))))))) (q (q (q (q (q (q (w 0x1a405a4141800e 0x1d042cd81fb1156 0x7e41ca804d000e 0x28f40d980730252) (w 0x127c5594069800e 0x6cc039812900d2 0x200413d406980be 0x23fc4a887b30e9e)) (q (w 0x1404034417d85ba 0x17402f80b10082 0x4a4430404180a2 0x132034c1b30e6e) (w 0xe541b185d302fa 0x6cc06c816b01c6 0x2acc0da40e3803a 0x38c3a4873b093e))) (q (q (w 0x17c05a8007003a 0x61431540e3947a 0xa7c712807b0362 0x5046098395009a) (w 0x7fc34484b50aea 0x7dc3a082030402 0x740d9873b03f6 0x38c51c8a3d000e)) (q (w 0x10742e8842700d2 0x740398041084a 0x17c0588a3d000e 0x5f2020c05100ba) (w 0xb740ca83630d96 0x120c24c80e70be6 0x5ac1ca84c9009a 0x2d400e81b301b2)))) (q (q (q (w 0x1322071ca3d0822 0x2d5451a4141893e 0x1d2439d81b502fb 0x17c003801d01c6) (w 0x2dc61640e3947a 0x1cdc4308069054a 0x1c00e81b301c6 0x17402f80b1147a)) (q (w 0x30b2020c04100a2 0x2a40a0816b1bc6 0x17c058804102f6 0x10602e80510366) (w 0x5ac2cd827b1471 0x2d1c3a687d101b2 0x1d2c05a8007147a 0x743d7879b0fee))) (q (q (w 0x1440208395009a 0x28c178817a80bf 0x1a436986de80d3 0xd2c0d785c101f2) (w 0xe54026805f024e 0x6cc05a805d0082 0x3842020c051003a 0x5ac70f405d82da)) (q (w 0x1c23080070366 0x17e00e8cc5024e 0xe54026859b00f1 0x74125817b1c62) (w 0xf1c1da813c80d3 0x161c053859b0996 0x38c41ca804d0b06 0x331409381b100f6))))) (q (q (q (q (w 0x10402f816d003a 0x129a051c0510366 0x1342cd819d158a 0x7405a8e31072a) (w 0x2aca053c04100d2 0x11f455f80a707aa 0x16c00580a30862 0x331409381b1009e)) (q (w 0x17c0b68069003a 0x5f402881b30082 0x6c4027819301fa 0x49c0d9805f02da) (w 0x104034801d198a 0x101c1e2404f80a2 0x6cc51a84c907a2 0x221a02fc127000e))) (q (q (w 0x118409484230852 0x1a4027805d00be 0x1440208cc5024e 0x106003801d0366) (w 0x13e1c383850019 0xf1423c858101e5 0x2b145a94051884e 0x17600e85ef0be6)) (q (w 0x2bb45908bf31175 0x1465698c8b00a2 0x1f241cb809312c5 0x14445d852d0a6a) (w 0xf1c5698a8f1c72 0xfbc4c48d7908b2 0x7409c88c710ba 0x15f423c40518082)))) (q (q (q (w 0x2a3c71c8051084e 0x26246bc8459078e 0x1461f7801d0082 0x12a40bc836311dd) (w 0x58c2e880b50926 0x131439087fb130e 0x13401680910996 0x164c2cb859b1c72)) (q (w 0x262401881390366 0x16c403380511af2 0x10442e88c7000e 0x124c262405f803a) (w 0x17c21a406985e2 0x131405a813100ba 0x17c03480510082 0x132a02ec051016a))) (q (q (w 0x4e4028805d0246 0x146125801d0082 0x13202ec09d0099 0x3c4672405f84b2) (w 0x3dc51384c9078a 0x121406440698246 0x3c13280b50be6 0xe407881910612)) (q (w 0x6cc61684c90296 0x35e44c480f70246 0x92c0bd8041003a 0xf14039842b083e) (w 0x6cc44a8069144e 0x7442e80f70246 0x10400e88c70082 0x5ec4388ad28123)))))) (q (q (q (q (q (w 0x7402088c70496 0x27630e804c8127 0x92c00e848f1af1 0x116c05a85f30082) (w 0x36a051c041003a 0xb0c34d85ad165e 0x5e40a98358814f 0xb2400640b18326)) (q (w 0x28c05380b101f6 0x19c01880510366 0x231c00380910b62 0x24c00e804110ba) (w 0xe402740a3816a 0x64c0bc8b2f019e 0x16c403380510366 0x217446380070122))) (q (q (w 0x29e049801d0082 0x1344ba8e251c71 0xad403d805b00b2 0x4fc06b80cf052e) (w 0x35e401880510366 0x2442d880670496 0x3ec051885d000e 0x10400e88c7014e)) (q (w 0x35c115814e8147 0x6cc051804f0072 0x2442d8806700a2 0x74463885d000e) (w 0x9bc133404f8082 0xe401d800d078a 0x2cfc59780cf01a6 0x29c07d80fd009e)))) (q (q (q (w 0x21742d880670126 0x1c00e81b3118e 0x4e404880510082 0x309201dc01d0082) (w 0xa2020c03b003a 0x5dc6ef8a3d14d2 0x37ac31c81d111ce 0x49c01d8007003a)) (q (w 0x1bc01d803d0082 0x65a01dc01d0076 0x5c41a8806702f6 0x7aa020c03b0366) (w 0x16c4387816f01ee 0x231c09c803b000e 0xde4020404f803a 0x13c00e88c710ba))) (q (q (w 0x231c09c80af0076 0xde459f4041803a 0x18c2dd805182f6 0x19c0b8800b000e) (w 0x231c01d885d009e 0xdc40c84063803a 0x20d4028409181f6 0x33c115815101fa)) (q (w 0x164006803911e2 0x21740338091048e 0x4e4463804f02e2 0x1460d9803b003a) (w 0x103c1158d071069 0x24e01c80cf019a 0x5ec07e895b00a9 0xdd40cb819103a6))))) (q (q (q (q (w 0x18c02d8093001a 0x19c020809100a2 0xec0d9804f02e2 0x7442e88c70272) (w 0x13e17783608083 0x5342d88171048e 0x6cc104807106ea 0x231c09c803b000e)) (q (w 0x146020801d10ba 0x6cc01d8091009d 0x5c4005804106f2 0xec00e8139118e) (w 0x1064388040809f 0xf14212835d167d 0x8ac0a880fd0082 0x13c02c88f1019e))) (q (q (w 0x5c4048800d0072 0x231c09c803b0366 0x36028801d10ba 0x3dc048809f001d) (w 0x342d8816f0246 0x4e401d80070366 0x14400e885d118e 0x3c17181f0801b)) (q (w 0x3dc44a8039078a 0x16c4616816f0246 0x144006806700e6 0x6cc09c88c710ba) (w 0xe4c01d8007003a 0x7fc54340078076 0x2ac2f9817b0406 0x3d421a81fb0e66)))) (q (q (q (w 0xe4c0fd8b571bbe 0x8bc036400d872a 0x36548800c803b 0xee2088d8319c9) (w 0xf14039842b0325 0x17440cf85af16b6 0x1ea45ef83188083 0x327c068858d0f5e)) (q (w 0x1ec1ca804d071e 0xf409582a50136 0x2b4c0c9404f8932 0x10414880b902ca) (w 0x77424a80e7009e 0x3409582a502d6 0x106006812b0992 0xf143c48ad312ed))) (q (q (w 0x1dfc4dc829f1c4a 0x17cc01d877b0ef2 0x132424c849501ce 0xe54026838f0726) (w 0x26c03d816b03ba 0x104006812b054a 0x26e414d89c08077 0x126424a82ab0ba2)) (q (w 0x10401d80d10992 0xbd2006c00d0256 0xee5c9860d0462 0x77449084ad01f1) (w 0x10425481308083 0x28f4093800b00fe 0x103c03a404f801a 0x2b4c49084b31256))))))))) (q (q (q (q (q (q (q (q (w 0xca423b85d108e6 0xe541c981dd009e 0x28f40938067011e 0x9ac6bd404f801a) (w 0x1460698c6d0f9a 0x1fc02089630261 0x258a020ca3d0016 0xfbc56980f90496)) (q (w 0x23c0288041098a 0x28f4093800b02da 0x34027806703ba 0xeaa006c38f072a) (w 0x299c41e40418b2a 0x25443ae8788809f 0x284c0278395009a 0x2612028c0071c72))) (q (q (w 0x14470a805587c2 0xfc04a80051316 0x1c1c0d980070726 0x1ecc71a803303a2) (w 0xfe4db8e39024a 0x1600280551905 0xfc002895105e1 0xe540268789012a)) (q (w 0x1671c87b31c6a 0x278c66e83911825 0xfe0d988db01ca 0x290417583051bd1) (w 0x4fc41a80ce80ab 0x2c2c2e5405981fa 0x1643358de90c42 0xe54028807f007e)))) (q (q (q (w 0x15451e808f1c82 0x1434e816d00ce 0x38e40d980070726 0x1ecc71a81d10e0e) (w 0x2dc0ea4005936e 0xfe0b580f71bd2 0x16bc1848233001d 0x9c405b80bb1bc2)) (q (w 0x188c05f85ac801f 0xfc00781290292 0x7f414b829f100e 0x4b40ef807b12a2) (w 0x36409080f702d6 0x1e24026879f000a 0x74438383950726 0x1ecc71c89b71c6a))) (q (q (w 0x160d988010e9e 0x4ca007c0f702a1 0x1f52012c0251cb2 0xfe41a85d11ca6) (w 0x3c012814701fa 0x390402780cd01ae 0xd041628039000e 0x141bf837b1826)) (q (w 0x62c0a8400f8366 0x304c1a08039001e 0x140d9837b06fe 0xec40628c04801f) (w 0x6cc0388c130676 0x96002800f1036 0x73c0a58d170265 0x304c07d8de91afa))))) (q (q (q (q (w 0x206c00381b31afa 0x1460128005001e 0x34c49b80570d39 0x37a40cd84f70196) (w 0x202c26a80250366 0xafc0038a13068a 0x206c028833b1826 0x35a02ac005001e)) (q (w 0x15407e8145007e 0x14419d8c13057e 0x1c720804f0366 0x94002800f1036) (w 0xfc07b82f8807f 0x3e0d9800f004a 0x13c24b8e410869 0x3e00786e7000e))) (q (q (w 0x13c00780110869 0x12007c0071c82 0x3e0078b95071e 0x1fba012c34518cd) (w 0xe34026808d109e 0x1f541c5879f001e 0xe3c3928e410496 0x92c601403f886a)) (q (w 0xfc1258e4e809f 0xe2c6c3403f843a 0xfc3f18119001e 0x1fbc1c787250f12) (w 0x1461998102807f 0xe9414b820b0b5d 0x167c403852508b2 0x17cc01f87b3001e)))) (q (q (q (w 0x31d4026405589e2 0x1666f5843480af 0x191a02dcc2f0869 0x10d2031c2d910a6) (w 0x14b415d40679096 0x13dc53c882e80db 0x1ce21d852480e3 0x10d203aca5f0869)) (q (w 0x113c25e407f9356 0x2462828798811f 0x1eb43c18e290f31 0x2049c10d077a) (w 0x141c1f4801b0d02 0x344200dc7290a4a 0x25660b8a5d0b26 0x16dc16e84890f31))) (q (q (w 0x209c3f5409f8b72 0xb4c04787fc8147 0x2ae1a780a78232 0x2e22058cb251679) (w 0x283421a40b7954a 0x24bc2cf87268173 0x45c1d940bb8e2e 0x1144ec80470226)) (q (w 0xf0c1e640478036 0x3164988a12817f 0x32d40238bc1109d 0x122455087850ef2) (w 0x28a023c03d0be2 0x11c08c86a3008a 0xf42f885b31542 0x1bda023c2d90912)))))) (q (q (q (q (q (w 0x1cc43c2877901ba 0x1cbc08c8ccd0f0e 0x6e2064c157023a 0x1e0c38087f5065e) (w 0x33620987088197 0x282067cb0f097d 0x284a050c71706d2 0x3743c140d18eba)) (q (w 0x1e1c39887790dee 0x1d0c21c84f281a7 0x1c1410f870c81af 0x367c27e82dd0de2) (w 0x36e01e80d71a42 0x1e643d68e070e01 0x266c19880d301b6 0x231c2ce82290346))) (q (q (w 0x1e1206dc157033a 0x2c9c38340dd81a6 0x367c27c84fd0922 0xcc400180d70d26) (w 0x4440f981a3026e 0x212c3978119022a 0x3740ab819d118e 0x32408280608007)) (q (w 0xf9206bc1570e5e 0x1eb43fa870106d2 0x37406b80030f32 0xe06d819d118e) (w 0x22cc45f82070599 0x15f448384eb17c2 0xe8c2ad8b7c81af 0x35c1b18385070e)))) (q (q (q (w 0x2bac49f8bf281b7 0x2bc6388a0881bb 0x153445e8b770926 0x29e457589e1056e) (w 0x67421988550a66 0xe3af82410006 0x19c001819d072d 0xe219824100da)) (q (w 0x1de42cb82a30f3d 0x2df2033c7910f4a 0x10dc66380eb1a86 0x10cc3ff83cf0f1e) (w 0x38e2cd804d0c6e 0x37468580eb0ded 0x10dc27b84fd154a 0xe4206ec57d0c6e))) (q (q (w 0x2fcc08e870310e2 0x30c4075825306d2 0xaec66380dd0f0a 0x58c2cd804d0866) (w 0x57c043884e81bb 0xc7c02a84df0002 0x20e421b82dd065e 0x374348874f1002)) (q (w 0x165c31d86370866 0x13dc49f400182c6 0x10dc2be8cc7171a 0x1dec3d78e4501d6) (w 0x18dc21980e30002 0x19c0b1859b009a 0x10f40d340018006 0x58c05a811909ea))))) (q (q (q (q (w 0x1c50980310912 0xc31b819d0002 0x165c036879e8003 0x19e21980030002) (w 0x1cbc08e810514c5 0x2ddc22c85250962 0x15042a688bd18c6 0x1a4421b80711826)) (q (w 0x165c31b806d07ee 0xc2cd8001009a 0x19e03381630866 0x41408c80610239) (w 0x58c06ec72f00e3 0x1b400287f881c7 0xcc0768132800b 0x19a019c1510296))) (q (q (w 0x165c2198001000a 0xa8c3c140018006 0x6744c440058fea 0x1eb4723800500cf) (w 0x621980030002 0x1ea43ed82a30efd 0x1612580468007 0x4002803d0ced)) (q (w 0x13dc53d892a81cf 0xf43cd8797116a 0x3b608e84890a4e 0x35c315828f0711) (w 0x27e2078c57d047a 0x2b0c56986290722 0x47408280f10a5e 0x1a8c18f83631926)))) (q (q (q (w 0x1dfc4f982dd1862 0x1ea43ca8b1f0fb6 0x3c631d8001033a 0x4643d28797011d) (w 0x1e443bc824b023a 0x23e07380f10c76 0x1ffc3dc88410f1d 0x3d626a8d5a81e7)) (q (w 0x213c03d8ced1559 0x67407a82ad0f0a 0x474079848902c6 0xf4078808f0496) (w 0x365c320408f81ce 0x6e437e40e78002 0x14940578d6e81e3 0x153445e845916ee))) (q (q (w 0x29e42a08c1718c6 0x1f5459687d101e2 0x3c60bd80eb00da 0x27cc0788b250239) (w 0x1ea43ca80e70efe 0x2e12073c08f0002 0x39a078caeb14f2 0x246c26940f38496)) (q (w 0xea207ac4ff15a6 0xadc2d7879b0f2e 0x220407a80f10a9a 0x4741cb87790232) (w 0x39c047819d01e6 0x37dc173825e81e3 0x2de44c889f5149e 0x3ce125852d198e))))))) (q (q (q (q (q (q (w 0x39c12580f50191 0x11542c384e481ef 0xadc63140f99476 0x39c12580c881f7) (w 0xe445758a4e8207 0x3e41e980fb0206 0xe5c079824b01ee 0x3de04780e7033a)) (q (w 0x22f422589090529 0x293c1b184a3042a 0xe4457585630c4a 0x246c2ee80c901ea) (w 0x58c30d80f708de 0xe5c079824b01e2 0x23e04780e7033a 0x92c0558b0f0239))) (q (q (w 0x34ec3cc80010f9e 0x33a055c08f0f06 0x29e46b588bd078e 0x47466680cb01ea) (w 0x67407583970496 0x1eb43cc80010f9e 0x2ac04787831a76 0x2ae0ce8d78811f)) (q (w 0xdc53c8aeb1881 0xff41ed40c993c6 0xbc45528aa311c6 0x278c01b80a31882) (w 0x21742398067003e 0x2d400080ab033a 0x71c01e80071426 0x219c229401f811e)))) (q (q (q (w 0x7c20b8aa307fa 0x2ac2398067007a 0x4640ce885d0002 0x23c0038a13016a) (w 0x71c06488c6803f 0x217400080ab003e 0x69a00fc08f033a 0x1ebc26a824d1902)) (q (w 0xc45a98163003e 0x2ac23980b50232 0x1c509885d00ce 0x60ce8001011e) (w 0x1e8200fcc9f0bf1 0x23e1558795091e 0x1a424f84ad02f1 0x1a60f084c910e2))) (q (q (w 0x10dc27b86af0d8a 0x210c082811d086a 0x60c35186e906c6 0x1e2c5b284a11862) (w 0xf40b182ab033a 0xf4155848f0002 0x16a403e835a8193 0x2b4c03486bb0346)) (q (w 0x47426f810510e2 0xc7c36e83631926 0xbcc61883e70b3e 0x1f6c3bf89f305ba) (w 0x3243eb87d30e7e 0x23c0b182ab033a 0x129203ec001007a 0x1f443fd808f8b26))))) (q (q (q (q (w 0xaac01e800100fa 0x1f4167843480fb 0x1f601e80010556 0xfea064c24b0f2d) (w 0x33e2cf80cb89aa 0x39e337859f0f35 0x1603e84330009 0xfea073c0c901cd)) (q (w 0x1fc43f5878307ce 0xf400080050fea 0x1224149400580fa 0x31600380c480fb) (w 0xc405a8899171d 0x1c0e38a13033a 0x123c3d44005800a 0x4641fd40f1807a))) (q (q (w 0x1dec07bca2901e7 0x1e443d680f101f3 0x284c6db87ae81e3 0x284c05a8119000e) (w 0x1d143da80f1000e 0x400287ad0f72 0x3c60008d64800b 0x1e2c21a80e31805)) (q (w 0x1fc44bd87a101e2 0x355a078c0050002 0x124459341039452 0x13e404383b30d2a) (w 0x202c20086a50882 0x40c03881150222 0x18d431d875b0f1e 0x223c454845f10a6)))) (q (q (q (w 0x288c26541039aae 0x1e242008a29020a 0x17bc514810500c2 0x223c42a8d570206) (w 0xa12081cd3b1152 0x45e425810d80e2 0x1e943bc866f091e 0x40c2c980b3000a)) (q (w 0x300a059c00501e2 0x365c3bf843501ba 0x40c0ce80b3163e 0x2ce000800501e2) (w 0x1e0c19781170949 0x40c05982cf0fea 0x2ce07880050002 0x2152078cc7b0869))) (q (q (w 0x45e05981038496 0x19bc3d0810d01cd 0x2cc00087a50ef2 0x1e2a073c005022e) (w 0x39c002800101c6 0x48e0918060821b 0x39c00280e30f1d 0x277c34686f681c7)) (q (w 0x225c51481050bd6 0x234c44c87330246 0x4340738325065e 0x2cc4c889f501c6) (w 0x167a071c0050a5a 0x374091c785112e 0x317a06ec1630c36 0x43412580dd01c6)))))) (q (q (q (q (q (w 0x2cc00280e70c36 0x407840dd822e 0x38e06e884b022e 0x1fec12582e90239) (w 0x38c0b180b30002 0x3de07b878e81cf 0x44c1db865d0025 0x28a44ec84f908ce)) (q (w 0x1cc43c484b91b7e 0x226419a83370f0e 0x48a009c163065e 0x92c08e8013164a) (w 0x45c05980e701ee 0x4e07180dd1096 0x92c08e828507cd 0xcbc3f880710fd6))) (q (q (w 0x2cf425240dd8fea 0x4c3c180dd1096 0x1400080b3022e 0x1ea42c9896e8027) (w 0x400987b51bd6 0x4c3d6879101f2 0x1bc24787fa8027 0x2154000819d1af2)) (q (w 0x4c0e38013000e 0x25b41b3853080df 0x2a4a059c52d14ca 0x38e2035c46d00d6) (w 0x83405940dd8aaa 0x69c03d882318ae 0x217405188990232 0x231c0d980010272)))) (q (q (q (w 0x1bc0e38005033a 0x4c0038a13016a 0x67406e87fa80df 0x212c0038855038e) (w 0x1be009800100de 0x1c50985ed091d 0x43da8deb0f52 0x376009806f0f72)) (q (w 0x93403d88471061 0x135405a8119034e 0x674296885d0f5e 0x1ee40008417000a) (w 0x4c0038a1300de 0x16440c6400581ba 0x1ee43da80050f66 0x4009806f1bd6))) (q (q (w 0x1630a86b08003 0x203a009c3bb0efd 0x62037c80b0b22 0x249c3834019852e) (w 0x38e42580f081bb 0x13ca073c2a30f49 0x3de3cc81571b3e 0x36fa07cc6a30239)) (q (w 0x2f94026410d97f2 0x2cdc1898a3f046e 0x2eac446847b052e 0x4742be82bb10da) (w 0x42a4819d0be2 0x44e0008bd3086a 0x21b430285e10ba1 0x44c0008549022f))))) (q (q (q (q (w 0x1345b882888227 0x88c5f48bf70562 0x348c2c38425052e 0x6744ca83ad1a36) (w 0x48e0008945041a 0x263c633851111e9 0x4a62a4897d02b6 0x4089852f0246)) (q (w 0xb2415e8c268247 0x48c096ce4b131e 0x44e00081130a5e 0x29aa091c5db0c1d) (w 0x2089c0010226 0x472098c5f11512 0x204359413396d6 0x45e984350be6))) (q (q (w 0x4de2f984a48103 0x118c09880810239 0x17cc04740818226 0x2fe209ec7850263) (w 0x4f43fd413f8c8a 0x45e9813f0fa2 0x4dc3c5413f8226 0x1b5a09bc00117a6)) (q (w 0x343c082810b00d2 0x13dc5d480170e5e 0x1e643bc8b830e86 0x5e0ce879d0e6a) (w 0xeda034c1311969 0x13743a184fb020e 0x2b4c21f410789c2 0x2dcc22086f70802)))) (q (q (q (w 0x1ccc12182948217 0x47c26580d90a72 0x21c0458a29020a 0x27b4157810b00f6) (w 0x41c36a8c8b1562 0x154425b85f30e62 0x126c3c34141886a 0x5140a08524828b)) (q (w 0x50409887828283 0x2f4c2a8801700d2 0x13dc507413190e2 0x2fc43a183a10a5e) (w 0x3641ea4017802e 0x12dc082811f0992 0x42c043808b145a 0x178c17a89ed026a))) (q (q (w 0x17cc39887830c0a 0x1b54083882a81b3 0x1e0c39880d9068e 0x514438860d0be6) (w 0xf1400b8069094a 0x183430283250bc2 0x4dc4388bd30262 0x44c0008081027e)) (q (w 0x5e0008bd30cee 0xe5a034c13d0fa1 0x67409b8069002e 0x4cc000811317a6) (w 0x1e5200bc00117a6 0x42407c40699832 0x399403481630103 0x2043c2406997f2)))))))) (q (q (q (q (q (w 0x29644d940818146 0x10045e9817b07da 0xee206cc7990f2a 0x1d0c18380870116) (w 0x46429281a5073e 0x1de43cf80d9023a 0x1e7439a87990f2a 0x22e0c384b8810f)) (q (w 0x21e0438109023a 0x1fc40848b7b011d 0x20403480870f9e 0x44c00b8bd3132e) (w 0x98c27540698002 0x2066fc89231b12 0x152408b852f0259 0x2f342c489e0810f))) (q (q (w 0x319c28882f5067e 0x2faa047c54917ba 0x1e0c3bf87791216 0xa9c1398be681b3) (w 0x3e60bd85d71366 0x2f4c07c875d0239 0x100418d8440820f 0x117c39780711016)) (q (w 0x223c69d8d651ae2 0x41c454875f0bde 0x17dc13b8b548217 0x14b41c682df168a) (w 0x42c21a8a670056 0x1cc3e7411382f6 0x47e51487eb161e 0x1e5c3cd80730f29)))) (q (q (q (w 0x44c08e8119023e 0xbc406c81070216 0xfc6e3407381b2 0x41e10b8bf681b3) (w 0x1baa079c0f300e5 0x3cc3978d71007a 0x69447d852481e7 0x2a24079410b849a)) (q (w 0x19343bc40f38be6 0x1cc125811d0be2 0x35a41f840f381e6 0x7940398105168e) (w 0x78c1c180648227 0xa2c1a2878501a6 0x4145a38113033a 0x42a032c1e500e6))) (q (q (w 0x34e08c807309aa 0x28a43fa87eb00ca 0x44e032811d0232 0x1e9403280d30239) (w 0x92c089879b0226 0x35f43bb40d380e6 0x35ac089c345071a 0x44c5c2411f8dc2)) (q (w 0x301c08f81631b52 0x28c08584d714ae 0x47408c872f02ae 0x34c03280f300e6) (w 0x2cb2032c0730496 0xa0c1914073871a 0x164c3fd40d38a2a 0xebc3ca40f38fa2))))) (q (q (q (w 0x19401a878a8227 0x165433f86a2806b 0xd41c6811d009a 0x18c201ac24b00ca) (w 0x11ac2398a010706 0x1bdc55681e31236 0x28bc44e807b09ee 0x26ec244884f0516)) (q (w 0x1de444b8783196a 0x34a08fc11d033a 0x13416e81190c76 0x18dc01a811f071a) (w 0x242069c11d00ca 0x47c08c80d30192 0xd40328637023a 0x14b404040918496))) (q (q (w 0x194596803f0193 0x2461c68091006a 0xf22024c0490df9 0x12a43a081790072) (w 0x289c07e84071c0a 0x13240f18053078a 0x45443889170092 0x1b7453881050222)) (q (w 0x2c7c10c82f3023a 0x1cfc3bf87db0f9e 0x327c4a887d30f2a 0x18ec0ce804d0b36) (w 0xe61c6809100ca 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,136352328269855),(1,74962293205209711850930208),(2,531487983250399279),(3,1761313),(4,98967590600839),(6,118208171581585),(7,128649974784033),(8,79172287078433),(9,131955220668470),(10,128654806835287),(11,510089331487624945313427750943),(12,3590258876880532227482329226141710),(13,2393609089666657316080981912436768),(14,70427492918818678030581896),(15,39881018352019772192298728357137604640),(16,8670834493190568681505),(17,1080930988697845807),(18,136905372475545),(19,136901345615986),(20,864793393505976353),(21,129207045775474),(22,8670834486043743100961),(23,1058473467459207282),(24,864793393640194081),(25,529902114440249911282972655761),(26,8855369506618805059615),(27,132505983500321),(28,74960522097052219838038047),(29,1121501870533189766),(30,1007731),(31,128655813328993),(32,279804674422274725315143262222),(33,4868238853331764740568018046943263),(34,2332717292293835943528368294846486),(35,64684394056142070961405983),(37,549472143847866379),(38,1425454),(39,131957100568687),(40,70726698891498369059069974),(42,579392512634829883031243128887),(43,136902486597678),(44,864793390956265536),(45,102262635413614),(46,113809185431598),(47,132505043869742),(48,129207045898354),(49,9150548897958525255745),(50,869296990046126111),(51,105559156334623),(52,62266764097607715157966879),(53,71032730763038616022532241),(54,132506923417714),(55,1117024664687673455),(56,8670807446850034196503),(57,12952920171),(58,128650780196928),(59,869273900369584161),(60,67077927714849),(62,35667554839643913395298335),(63,7600770194187588878366),(64,1085496717980680366),(67,136905372082291),(69,616528597529056619529702211615),(71,1121528811252736054),(72,74961038637450513759862815),(73,58035302048259961837051929),(74,9187406389198185627759),(75,581894992476020427438175297569),(78,475423383278327734429534240801),(79,460550571205613790633027887159),(80,74960485077432492164890653),(81,102261024088091),(82,9187316283116817489967),(83,5030567478075221698962512482328607),(84,121506236358689),(85,927847081589350431),(86,117655932354615),(87,968391028410359922),(88,594281945112999017728685899807),(89,5030631863956390169297917020676210),(90,442401),(91,72846451592382538562387998),(92,6862900429039982198814),(93,41210936123054000617917601696044023838),(94,1058454775425720434),(95,23576710133406149531222022),(96,71333006696401531641987104),(97,1080982120619196528),(98,63229301317665),(99,102262501130336),(100,1085496715296227442),(101,932347385568043097),(102,1080992563899260956),(103,34397547221214921367701552965437816864),(104,963837397849006113),(107,614091105937014906895457296499),(108,1053948428160032874),(109,41210956511936725436234490330061742112),(110,70727916309024102689472544),(111,10671218767),(112,963857191810539654),(113,1080992565912584250),(114,113812943544462),(115,614091105936987817669942501408),(116,8855301933377975492641),(117,16174653495),(118,337600155745872322666711019698478121435168),(119,1080951331609247855),(120,8855491099956159103034),(121,131955220668512),(122,132505983901853),(123,6862891424036998823967),(124,9187446935889892556914),(125,132505111224489),(127,559613884382768675350587162738),(129,16644694135),(131,98967590592647),(132,136903627751538),(133,62565490229754365370163222),(134,72543149780425005882327072),(135,105563586494497),(137,1080977172749738042),(139,1121528814138884241),(142,14362820694),(145,1121523862712033394),(148,75264524619585371485241488),(153,963872583026892910),(156,105563720712225),(157,128650578870327),(161,18278913408334342805398905806559264782),(171,102265050619931),(172,837756400029253662),(179,132506923434160),(185,1058464120603566194),(186,783713204232380446),(191,72542412077306790464053278),(196,1058461373636427890),(199,7121289984850552684678),(208,596758130411793599123986063393),(210,17594266599438),(211,17044175241230),(219,86871888756769),(222,86871620321313),(223,1080944732324888602),(225,1049463522177220723),(228,8892285510014911881361),(229,128657289822318),(243,136903291977842),(244,15704932475),(246,64874877313046),(250,9150666048725119484038),(253,124804368777350),(265,1103512216605606002),(269,95668787273862),(270,15705235579),(285,436899196600541213),(287,549504033443586098),(292,41210936160181321316501486498067251231),(293,1761487),(295,1080966172868739123),(297,8670992081792520380471),(301,549502384041549871),(303,124256962101362),(304,37177826616394118884220950),(308,13289005225),(310,1116998271174115361),(313,136903963025522),(314,85767947034655),(318,34760712756848120325087279),(323,1044953325010231432),(325,117658348617751),(326,544983388365709337),(332,1121531013564604623),(336,113803144716311),(337,8892389055965251952672),(339,136903963148402),(340,8633940996796946661425),(341,16643973235),(345,131955221340271),(362,3947959051882494025745),(364,1753174),(365,531487985532100655),(367,124259244089458),(368,128653464657950),(370,102816485367922),(373,102266662445202),(379,72544182753036242931408918),(381,136905372598445),(392,136905372467278),(393,129206643695786),(394,58032682534039750116335671),(395,294653608033182348305372545055),(398,614090803668355699088503988256),(400,2028456387322359838346022978994186),(405,12952920143),(412,4464621008332886638617),(422,7718420513),(424,1058462474557333643),(427,4501415417289308979229),(431,116010960453811),(437,1787947744971800582),(438,2914833287466285522969),(439,1062978719843885228),(446,106110456291358),(462,1823976541990764550),(466,35737886392352),(469,2292184662246825320349705143836686),(495,391843407506751510),(502,1121526064017424498),(508,136355549880457),(509,13893058646),(511,16617195862012337906097615151594356742),(513,14027399334),(514,8670987639222433071242),(516,35667554821614120716255263),(517,8855491084562257862679),(522,8633913982896099409950),(523,864793387331739675),(524,70729023347884846165123102),(534,1121495274805854322),(535,544965794837422121),(538,8188248174),(545,495439944778039310),(546,6862900449929494741025),(547,1085492317383893107),(552,8855364983773429940254),(557,1080969474289303585),(558,128653062004760),(564,1085496716839846064),(575,121510397894811),(576,3624255518),(578,64878367432783),(581,67128488540726147120970056303080964130),(594,67078129041473),(595,1116959785179602974),(597,932275361583194138),(607,531473140380385302),(608,531472590289027094),(615,160629894382547443879281153818676974141446),(621,72543149586752627638919200),(625,136905372303528),(627,4353868500592926908441),(631,549489738181656650),(632,15704481907),(634,549489187821797402),(644,549504033309335631),(645,436881601528569878),(646,4353724365611158724633),(649,16711614645),(651,355810211233259542),(654,1121528813937229976),(657,3549842615918109361077195423080470),(658,53332220182560),(662,15772442738),(663,15705333875),(682,67078129066091),(688,1080992017700995275),(689,117110606110834),(694,131948845203503),(700,1058470170803470504),(710,549504033309073455),(729,117655663960165),(735,134705409843314),(736,105563317084184),(740,134155586650226),(742,1017931725836279922),(747,16712114290),(751,16443154546),(763,129207784669357),(764,2474753587291223978450729214271520),(796,12483256416),(798,12952453150),(802,67077927714871),(803,549505682912428097),(806,64878904459323),(808,1085495067438227601),(815,1121525511442636914),(816,15704481846),(819,711631968949428294),(822,16711614578),(826,1053929179525505054),(829,72544183117882244614504478),(831,1080966172666748955),(837,4464621008333423632416),(839,129207784562893),(848,15839207605),(849,391843406298734618),(854,1116979577060073505),(856,67078128787503),(867,72542633375179229123436558),(871,132506923270261),(882,136902956515442),(885,67078330368055),(895,6862900447730471485473),(901,1080977170468036632),(903,842271545871089778),(919,17594266632214),(938,648571678695366687),(940,98968060395688),(943,1117025211222253623),(944,9150666053676545491015),(948,136904970092658),(949,136903225057464),(953,6973711486325084610614),(960,9150639008432972496928),(971,1117010367815032890),(981,102262836715574),(987,129205905178738),(1006,67078129016879),(1007,136905372590272),(1012,1053947878404218944),(1017,1080947480969535511),(1028,711652310518546465),(1030,129208187142258),(1032,124259646742642),(1037,869298093518168209),(1038,15704481888),(1039,132505983967346),(1042,932357836364963985),(1044,124259109585010),(1046,136353804386393),(1058,114363101986887),(1061,15704998011),(1066,16644751479),(1067,4169256924873861890073),(1070,105563720646689),(1076,102266997989522),(1077,16375980203),(1078,132506923630800),(1080,14430052467),(1081,103914385440826),(1082,12952387614),(1087,1121528264315601077),(1090,136904365981810),(1095,136353267245134),(1096,117660630048832),(1097,117658348347422),(1099,136353803870262),(1102,436899197137412125),(1103,136350046019614),(1104,1080977170870689822),(1106,1099002568255373426),(1107,136352327721024),(1108,16643973216),(1109,136904365719666),(1111,1117025213504659571),(1112,16712007794),(1114,436899747497443360),(1123,105563720744993),(1124,1080992564033478686),(1125,1053955573106466846),(1126,1302574),(1127,927847083804196911),(1130,1117021912754921587),(1132,132505111175335),(1133,131957100232815),(1136,128650310320175),(1137,128654538301536),(1141,114363101986951),(1145,136352328261805),(1146,7084382987553988771984),(1152,995357646566055968),(1153,63229301448791),(1154,9150639008432972570679),(1158,806209208243904534),(1159,8338820100567148716054),(1160,8596727727235715833911),(1162,136905036890226),(1164,15839232093),(1167,136347428249630),(1171,292766415130460189),(1175,1116998271307816990),(1182,680108418677530662),(1183,15839494325),(1184,8744306190573187645514),(1190,136903493386397),(1192,128656685785135),(1194,1085484071852146845),(1196,1117024664151335078),(1198,1121511768487010418),(1200,121510196510920),(1206,15168250022),(1213,131953878589552),(1215,124257364779122),(1217,16376365229),(1220,105563720204321),(1221,1017931175476478066),(1227,16712032370),(1228,481939042305957930),(1236,7489873543216704512017),(1237,927828392308236318),(1238,64382089016960390979043464),(1245,517963990832963606),(1248,136905372827856),(1251,129203220398110),(1253,1053956125748215946),(1255,16712081601),(1256,95668787273871),(1257,16712106225),(1261,54408008319256844086534166),(1262,1080988716816547951),(1264,98967590600758),(1265,132505044066449),(1267,136905641001160),(1269,16711958697),(1273,1117005970171084857),(1278,1117021913157574771),(1281,62266764043590907841478678),(1285,4464503914743112024095),(1286,837756400364838942),(1288,508942495779250208),(1289,14362001441),(1291,851247403742085146),(1298,127557778923686),(1304,292759816382890001),(1305,1085497266461343889),(1309,1053956675907190982),(1312,103916332540050),(1313,134155184021661),(1315,1099010266179010764),(1319,963869287847886962),(1321,16712081615),(1322,128655343706227),(1326,1121528810447405224),(1328,72845898136035275299995792),(1330,129208186880114),(1331,15705055355),(1333,16712081522),(1335,127558516859049),(1336,7600896253739697168406),(1337,136901278662770),(1338,134155184070813),(1339,124807254859944),(1340,120958427046002),(1342,9039926980311222476882),(1348,136901680873582),(1352,14429708423),(1355,16711491698),(1356,136905372819625),(1360,549504033443430435),(1366,515045623493308057539496787994),(1370,842216563175317526),(1374,67078129066031),(1376,136904768766126),(1377,132506319511753),(1378,16711909490),(1385,14832697501),(1386,1080977168454828079),(1387,596758131703268320425678889042),(1393,1121511219670540422),(1394,136905372745902),(1398,129207381631133),(1404,4243192539750297198647),(1413,7919788142),(1414,1058470171474780360),(1415,136345482371159),(1417,299617459219596615550576746528),(1419,1053955570690605103),(1422,1117024664151195814),(1423,927843788423544859),(1424,16711491737),(1426,3357699267022003896351),(1430,11677851755),(1442,124258102919302),(1449,1116998271308333089),(1452,896281202939060246),(1454,1121530462869315794),(1459,136902889504952),(1460,8707921672960638042284),(1461,67077927714903),(1462,129207784546474),(1466,391843957598208031),(1474,837768498281513018),(1475,806192165813674015),(1476,810742502202261534),(1478,864790096045736000),(1484,121510397894802),(1486,129207784399021),(1487,129207784300717),(1488,136905372442797),(1493,132506923630768),(1502,134156257697949),(1503,549502384041812015),(1506,62265288029301453409869856),(1508,869298093518282912),(1509,436884901741330463),(1510,136905372827824),(1513,16711630971),(1515,16712007861),(1520,134156593750204),(1521,36876591447815424607707186),(1525,1581102),(1528,136904365695145),(1529,124806650757288),(1530,102262501130294),(1531,98967590600871),(1532,1080977166776803382),(1537,131957100494959),(1540,927828388281180175),(1545,1053941280395296874),(1553,1117021363334135872),(1559,12483256440),(1562,127558516801583),(1563,4243188036150669549590),(1565,517946396499173398),(1566,1053944571010342955),(1568,98967590600800),(1573,294663884419202946561789394975),(1574,1531950),(1579,391843957598109727),(1584,131957099716704),(1585,132505111232681),(1587,16712081592),(1593,7121289988699447361689),(1597,1080992565912526906),(1602,1017931177355690127),(1604,815239503753166984),(1605,16711590041),(1606,129206509478058),(1615,131955220668463),(1619,132506923172009),(1633,16712007737),(1635,132506923163817),(1636,136349911801884),(1639,33551270455421024510140431),(1649,1022375945392742442),(1652,8117382631936224346265),(1656,6789154008234084860039),(1658,508942496047685664),(1661,129203220439070),(1670,136905573605529),(1672,1080962878159519856),(1673,995362593965752394),(1674,128655411290235),(1682,3948040130970779901981),(1683,98967926169768),(1691,124807523311784),(1693,16643973210),(1695,1053944577990287390),(1696,16711909557),(1699,136355146326136),(1702,128655343706166),(1703,8855491099955487432747),(1706,102265185591326),(1714,136355548946544),(1716,12483256374),(1717,98967590600794),(1718,132506923311273),(1722,1085462078800461854),(1724,927847086958428193),(1728,869298643206905946),(1730,1085496718383448252),(1738,1058470170803527819),(1747,8855401009271242760281),(1748,7896044216647773003834),(1750,102264246067216),(1761,1117024663345430617),(1774,136352327991353),(1777,48362825755862776908226697),(1805,136355146293354),(1809,74960263297668294092652576),(1813,864776896872398881),(1814,9150287688078612226075),(1820,1053947876525031457)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2574519 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x25443bf807114e1 0x24401c8beb0b36 0x2c943f5403980ca 0x1e6c1fd80390f0a) (w 0x15b402640498072 0x19419587d080a7 0xaca01cc0490072 0xe44e78065006a)) (q (w 0xe600380d0806b 0x1932024c035016a 0xd3401a40658bea 0x1fc46e189ba80e3) (w 0x2d408c80710b2a 0x13401a80071426 0x1c0328a1280e3 0x2f4c0244065816a))) (q (q (w 0xa0c1ef407180e2 0x19fc048c119034e 0x284c0388595049e 0x13401a80b5000e) (w 0x17d42844071871a 0x2cb400788e281a3 0xa0450b83b081a7 0x44661d8409064a)) (q (w 0x35ac6c08c731011 0x6cc0ce81630146 0x17d40d98110822b 0x18540038a130232) (w 0x4540ab4111816a 0xb2c51985810222 0x194069804d13c6 0x24208ac03500e2)))) (q (q (q (w 0x1c50980110146 0xd403280b505ba 0x2c7c0884091809a 0x166c04882cb022a) (w 0x1c4032819d009a 0x1e5a032c38d006a 0x26ec3cc4025804a 0x9450980b50232)) (q (w 0x1943cd819d0dfe 0x9601a800700e2 0x362007c00f0ff1 0x17d43ee40658c32) (w 0x2642268b4480e3 0xd441e2840501ca 0xe0c035c56300d6 0x186c53382750a5a))) (q (q (w 0x24601280350092 0x212c038c071001d 0x1340038a13016a 0x1d540514099806a) (w 0xfd447540a382c6 0x2f240c783c5005e 0x1a3c1c180b30ac6 0x6cc0d3807b132e)) (q (w 0x1c50980b50232 0xd40ce81b7037a 0x26405180250a5a 0x2461c680350122) (w 0x62443483050065 0x19fc0df898b05d6 0x16540e080770dd2 0x1344ee88db00a6))))) (q (q (q (q (w 0xd400381b3033a 0xce048838d004a 0x13400380711425 0x14e01a80b500ca) (w 0xafc1fc89d101a9 0x293c0178b1d0ac2 0x36b42ef881b0af2 0x158c0e28809114a)) (q (w 0x186c31c82750706 0x14c296804917a6 0xd400381b3033a 0xacc1c68033004a) (w 0x9406440338066 0xce1c680530066 0x1ad41cc887300d5 0x6743cd8445038a))) (q (q (w 0x9404c852d006a 0xc9467840498066 0x20344878b4507f2 0x30bc13083c70f6e) (w 0x1243ca80d117a6 0x4640d987a10f32 0x1bfc0038a13016a 0xd4019879b033a)) (q (w 0x9404c852d009a 0x9404c852d0102 0xfc3fc4025871a 0x941c78d548067) (w 0xfe2fa83fa806b 0x126012837d0e4d 0xdba029c0730065 0x135445a40658afa)))) (q (q (q (w 0x92c69b811d1232 0x1c7c39080651ada 0x944e7872b0afa 0xfc21a804901d6) (w 0xfc21a8053006a 0xfea01ac38f006a 0xd431e403f8be2 0x3ac0324035804a)) (q (w 0x28342f984508093 0x14e1c78035004a 0x149c69b86cf0b71 0x14c2f98d6d0092) (w 0xe3c38a8a0d05ba 0x13c43ee4049804a 0x12401988750be6 0x247c2284049804a))) (q (q (w 0x33ec4d5815880a7 0x1c7a032c38f004a 0x3e4449406b890a 0x9438d806b123e) (w 0x1241c780650066 0xce012863d006a 0xd6455835f1109 0x1b9a024c2eb0b91)) (q (w 0x7d2032c80b051a 0x9e410d406b83f6 0x1ce122804c80e3 0xe5a03bc2790599) (w 0x9e446d409184f2 0x28e13c88f48133 0x2982064c8250099 0x9e456040d984f2)))))) (q (q (q (q (q (w 0x44613c8ae481f3 0x2da208ac2791689 0x9e4501411f84f2 0x20613c8080825b) (w 0x132098c5230099 0x2e7c026413597e2 0x4f6537804c826f 0x5d207fc27901fd)) (q (w 0x9e4017413f84f2 0x25e04b804c805f 0x1320a0c1a10099 0x9e406d4145998e) (w 0x34e13c80d281b7 0x35a07dc0fb0099 0x23c02640d784f2 0x23e0038a12809b))) (q (q (w 0x2fac2ca80c50e3d 0x3160198025138e 0x35b401b893f1711 0x27f406287270afa) (w 0x31601289c70066 0x271a0a3c54f16cd 0x23c2fa80250172 0x152432840b98066)) (q (w 0x166c00887270e36 0xcc06280b90b2a 0x46012872117d6 0x9400880d30829) (w 0x2fac019808f0bea 0x2d40194011871e 0x9602c80118022 0x29ca019ca1112f5)))) (q (q (q (w 0x19b2013c65f004e 0x233438a4059864a 0x31600880b98002 0x2ea0a4c8cd0e2d) (w 0x2334395872109aa 0x135400d40bb85b2 0x6e3dc87af0f5a 0x247c06286150175)) (q (w 0x2ee12580110002 0x1854008800100a5 0x14e05d80c5119a 0x33a46f1809d01a9) (w 0x25c5698aad02a6 0x17438f848901ca 0x1c8421a88a1005a 0x247c42e8139118e))) (q (q (w 0x2834029808f0366 0xb646680110002 0x1bba029c2a30e55 0x14c38b4097924e) (w 0x3ac01b80b680a7 0x439080530282 0xb6466802d0022 0x1e82029c91f02fd)) (q (w 0xb43d287910d16 0xb6c3da409d8022 0x44000802d123e 0x9f432240b7813a) (w 0xb41978615074a 0x203a05bc0b7013a 0x448f80b7157a 0x27430a802d0022))))) (q (q (q (q (w 0x1e842ca8b0a813b 0xb40088001123e 0x1934010856c816f 0xb4029891f016e) (w 0x14e04e80110002 0x43c8891f0c99 0x149c18a409d8022 0xb6400887910102)) (q (w 0xb404e88cf0496 0x39a04ec01100a6 0x44000891f0c9a 0x1e6205bc09d00a6) (w 0x1e54040824b01da 0xb6457c87f48177 0x149c15187db0496 0x166c05d809d0102))) (q (q (w 0x247c0168053016e 0x2c2a04ec0110002 0x44018879b0042 0x46c1088322816f) (w 0x9b4217848a8177 0xe7433181690302 0x7bc11c80bb06d6 0xd8c1aa83530096)) (q (w 0x16e424685cf17c2 0x157c11f85bd04a6 0x185416e808f123e 0x94c3f5404b8a4e) (w 0xb402580808177 0x247c029809d016e 0x271a016c0110002 0xb40088001119a)))) (q (q (q (w 0x1840b980fe8097 0x92029c52d0056 0x960088001123e 0x27625f83c70229) (w 0x10d205bc105024a 0x247c012832f0066 0x4025852d0102 0xba019c02d0022)) (q (w 0xbac1e082070aba 0x3bc0c4898b093a 0x271c029852d0b2a 0x16a017c0110002) (w 0x44000891f0066 0x12c2968081005e 0x89c61a4033805a 0x14e29683f914ca))) (q (q (w 0x14b4040802f0049 0x2fda012c02d0096 0x53c64488f3044a 0x299205bc0b700b7) (w 0x13542e080b71222 0x23c0d9852d03ae 0x24f402d40b780a6 0x44000891f041a)) (q (w 0x20402980330366 0x356016804b0a5a 0x47c09082130091 0x25641038205029e) (w 0x44e380d5163a 0x14c01981b30022 0xb4025852d0102 0x247c05b80c68093))))))) (q (q (q (q (q (q (w 0xbc0088001138e 0xcc025852d0102 0x622017c025005a 0x54409080fd093a) (w 0x17040248325029e 0xbc3ff826d03ae 0x4400089c7004a 0x14c01980070366)) (q (w 0xb4025852d0102 0x860108434804b 0x1912016c3250a25 0xb6412587a90b26) (w 0x945e984170d46 0x17840e1402f8022 0xb62019c6090c1a 0xbc3da404984a6))) (q (q (w 0x1c2a017c0110e2e 0x44c64582dd0a1a 0x441258069012a 0x92025c5f3004a) (w 0x35aa04ac5f31512 0x9205bcb85164a 0x24c36b40c79916 0x24e16c80111b52)) (q (w 0x46405b80c71876 0x9409a804b05b2 0xa2c61b40b7826e 0x92c64582d90d9a) (w 0x2e2438f864d1142 0xbc2f980b70e2a 0x940488137026a 0x276c5c240b78022)))) (q (q (q (w 0x12c16c81190a26 0xc9409b8025026a 0x12c2898b888097 0x4d409b80b7064a) (w 0xbc00880250122 0x4412580168097 0x35044b08b5c802f 0x144a05bc5e310e2)) (q (w 0x2dc2c180c78d42 0x12a45ae40b7804a 0x21c41e285e11306 0x35421180c081ab) (w 0x942c280730aee 0x1434590870a8183 0x15c1ee811305ba 0xca02bc5f3004a))) (q (q (w 0x15c5f980c1064a 0xce0128017016e 0x2dd202bcc8b0125 0xb6402b82dd005a) (w 0x244017804b0066 0x2bb2016c011004a 0x1e6407b84891a26 0x4642f9813080af)) (q (w 0x12c019807305b2 0x2de0088091005e 0x1bf2060c1470c19 0x304646841f15da) (w 0x10c2c980570a16 0xff404a80b7064a 0x2f4c2c280730aee 0x12c01982d90232))))) (q (q (q (q (w 0x440128091005e 0x9459080928087 0xcc16c81191876 0x10c5f985511986) (w 0x440128091005a 0x2282016c04b005e 0x1242f9864d0496 0x12c01687150e3e)) (q (w 0x4dc6458c40805b 0x14343718025026a 0x1e6c16e80110f5e 0x92c079402f8be6) (w 0x5e00887af002e 0x149c00b8be305b1 0x1c8416e87eb005e 0x17cc5e9802d0f36))) (q (q (w 0x5e00880250122 0x3ac0a28bd714b9 0x4404880170a92 0x92c56a4017804a) (w 0x26ea016cbd3119a 0x1fc46458da70fe6 0x27ac04a85951a22 0x21aa017c2d9004a)) (q (w 0x15cc20f854f13ce 0x16142fb8579186a 0xb40178209040a 0x9400b88cd0be6) (w 0x942f9802c805f 0x1e8457c87f0805b 0xb6429380950b2a 0x5c01788cd005a)))) (q (q (q (w 0x23342f98bd30046 0x319a011c025002e 0x3ac5d581170146 0x5c46680230a92) (w 0x24200bc0250022 0x71c5c440218042 0x4dc09c8c8b171a 0x82011c8cd026a)) (q (w 0x945e985f30022 0x5c01280110046 0x43c0548a428043 0x38aa011c5e31916) (w 0x23c008802904a6 0x1e4412987ac8053 0x17cc04f402d8022 0x2fcc2c28bbc805f))) (q (q (w 0x170401785cf1a1a 0xa4011802d03ae 0x2f4c00880210a4e 0x8600b808f004a) (w 0x27ac62082db026d 0x5c01285f30046 0x843fd80110f36 0x23c010879b0176)) (q (w 0x149c0174021802e 0x18142e782990252 0x842a4886d022e 0x4400b8007011e) (w 0xc200bc02517a6 0xcfc52e4021919a 0x82011cc671642 0x44c03440218022)))))) (q (q (q (q (q (w 0x1292014c0110f22 0x265c012402d97a6 0x29543224017802e 0x15543d94025802e) (w 0x2954008802f8f6a 0x2322018c5f3002e 0x13c16c840b05ee 0x233400b802518f6)) (q (w 0x23240e38c608067 0xc40198025119a 0x23340744025802e 0xc600785910ff6) (w 0xce403829f0f01 0x94021c0990869 0x962f9801714aa 0x22ac01a830310fd))) (q (q (w 0x3c201ac025002e 0x2f4c05c4049802e 0xa2024c0110092 0xb6446687150496) (w 0x388a014c0490bea 0x1e443d08029053e 0x2f4c55e40498022 0x13e00880908097)) (q (w 0x33d41b18901054d 0xb64125879500af 0x94024804b0bea 0xa43d080110f22) (w 0x5c07140298f36 0xa6014808f0bea 0x1260088001094d 0x448f8017005d)))) (q (q (q (w 0x33c3fc404b8022 0x300c0378591065e 0x247c00b804b086a 0x1c9a025c0110002) (w 0x10c0088001119a 0x448f80170096 0x1084064404b8022 0x3945698a470c4a)) (q (w 0x247c2aa405d80ba 0x12c00780110002 0x10c466404b802e 0x247c00b804b0e4e) (w 0x2332021c0110002 0x186469f800f0066 0x4400080430fd2 0x422019c029002e))) (q (q (w 0xbc44880438496 0x5c0128bd30022 0x1641d2402f8066 0x17454485910552) (w 0x9400b85d70022 0x4460180688097 0x3340aa84aa80b3 0xa402c804b005a)) (q (w 0x12e0178033002e 0x17d416c824b00d1 0x44017804b0c76 0x12e466867a805f) (w 0x1c6c1f686751281 0x1c9402588930496 0x2f4c008802f1192 0x5c01a88cd0a4e))))) (q (q (q (q (w 0x1ed2017c033004a 0xa2016c011005a 0x16412582d90162 0x233439380110f6a) (w 0xbc0168017005e 0x92c16c85f50066 0xbc3da872700b2 0xa600b88cd0022)) (q (w 0x4401480310071 0xa600b803317a6 0xcc5e9824b0159 0xb600b80290132) (w 0x1c8439380570e35 0x42416c402f8e2e 0x26643f840318bea 0x2af44038d4f0fae))) (q (q (w 0x945e9802d0062 0xa401980350a4e 0x40a44025802e 0x1d7c3d987dd0022) (w 0x4400b87e9004a 0x5c52a80488053 0x11641e38a3a805b 0x3d429288af0cce)) (q (w 0x92c16c80cb004a 0x44000872b002e 0x4400080171196 0x17c42e80a10dde) (w 0x4390802d1196 0x31400b80250022 0x191c395402d919a 0x2e2422c80fa8063)))) (q (q (q (w 0x3d40758a790a4a 0xc44d580cb012e 0x1c84497872b1a7e 0x4400080170e2a) (w 0xb401280290ebe 0x17c03f4031919a 0x3c30c88cd10ba 0x400b80310042)) (q (w 0xb4012875f0022 0x5c20c8724801f 0x943af80110002 0x5c4254021801e) (w 0x26b2018c049005b 0x12fc1e281db020a 0xf1c1e982d900ca 0x28c134822d144a))) (q (q (w 0x153463188d901b2 0x1494609845913c6 0x3ac02a80f514f2 0x32c06e880b120a) (w 0x23843cf89051016 0x44018859912a2 0xa4012875f002e 0x10d2010c021001e)) (q (w 0x5c01080d3005a 0x3e00780250ebe 0x14bc088813d09c5 0x3c2a480eb002e) (w 0x940078a6b004a 0x400bc713001f 0x8646680018022 0x92c21980470f05)))))))) (q (q (q (q (q (q (q (w 0x96466800f0e26 0x92c08e808b0f05 0x9400787850ef2 0x2d400784810042) (w 0x26c3634021801e 0x1f74392402580f6 0x1dec6b4858c8053 0x40c010800f0022)) (q (w 0x202016c00f0f16 0x22d424484f715ae 0x1eac125811d0f06 0x3c3c780cb0042) (w 0xc429680808063 0x3c3c281030042 0x1f74010402d805a 0x3c6a687890206))) (q (q (w 0xb600780b5005a 0x82018ca4110fd 0x17c40524033809e 0xd6016824b023a) (w 0x2b1201cc5950265 0x443bd40479732 0xd43c54049801e 0x8400780110ef6)) (q (w 0xbaa01ac02d132e 0x11c0f340318062 0xc6016824b0062 0xd5c37b8ad31589) (w 0x2c01287831396 0x1e242c6803f0062 0x1dec3bc878b187a 0xb45e9800f0022)))) (q (q (q (w 0x2e01080350066 0x2e0058a530059 0x1dec389801300d1 0x4e005800f0022) (w 0x22743c14021919a 0x20c359800d0dee 0x13241e384830886 0x2c3bf87790996)) (q (w 0x153c1434025801e 0x402016ca9115c6 0x144c5698195129a 0xd8c1b483250dee) (w 0xec0168cf51422 0x4ac09381a90356 0x1e3c3bc8a91004a 0x327c00780110ef6))) (q (q (w 0x2c5fc87ab003e 0x84008877b0f16 0x1eac01c800f0026 0x4e010800f0f16) (w 0x4e009800f0f09 0x2fe43c78d690bf1 0x1240058c9f001e 0x15c3bf401f8042)) (q (w 0x12400f800b001e 0x3c3c580130042 0x3c05a800f0f0a 0x7e358871a8027) (w 0x86005801100d1 0x4c00780110099 0x842cd877e804b 0x2c00780250092))))) (q (q (q (q (w 0x3c05a80170002 0x1200bc8cd0003 0x3c3bc877f0556 0x3612002c0170016) (w 0x14bc17d8ba10806 0x2c8407c8a5d00e2 0x319c4e9830d0a92 0x442a4851d0026)) (q (w 0x860098005002e 0x845b58a910239 0x2c007877f0b36 0x5c002800117a6) (w 0x1dfc06f8000800b 0x2fd2010c00f0016 0x1aca010c021001e 0x8ec37b800d05aa))) (q (q (w 0x1b446687890802 0x1e1401088550f06 0x443bd87790efe 0x14000800b001e) (w 0x144cb40018026 0x338c08840058002 0x5c0028789187a 0x1dfc00080130f06)) (q (w 0xe2c000c00f0016 0x2e1728000800b 0x2006c3730001 0x1c3c000400f84a2) (w 0x4e1b080008023 0x200bc3790001 0xe4c0004021989a 0xb61ae8000804b)))) (q (q (q (w 0x2018c3770001 0x235400040338ee6 0xe64ae8000806b 0x201dc97f0001) (w 0x29dc000403f9b2a 0x1265ce8000808f 0x2025cd150001 0x29d4000404d8b9a)) (q (w 0x1560618000809f 0x282a000cab50001 0x225a02bc2d905ae 0xb643338b0f00fa) (w 0x135405340598556 0x17616c87b90ef6 0x1fea02fc0050ef5 0x2f2c3fc4045808a))) (q (q (w 0x2643d98111120a 0x8409d859904fe 0x692032c0050a5e 0x19409d89510542) (w 0x842f980290042 0x1664323402989e2 0xaac3c7877b0042 0x13c42978111000a)) (q (w 0x19601080290f12 0x1e1c398804100bd 0x1cc41d5405f8042 0x17c3c540698f0e) (w 0xa4389806500bf 0x17c455e802080cb 0x92c48182d880df 0x1e242cc80651812)))))) (q (q (q (q (q (w 0x35d2014c0210052 0x1438b80eb0546 0xc9406040658052 0xf412d40719422) (w 0x19601080650e4e 0x1ac2001c0050005 0xf401080030be6 0xb418940038052)) (q (w 0x1784223876b078a 0x21c30280770146 0x4445e689c10a92 0x84075857d0006) (w 0x82001c029000a 0xc2f9803d15aa 0x46421980448007 0xf412d87f10ea6))) (q (q (w 0x8412582d914a6 0xa016c00300ca 0x17cc00d40458496 0xc00287b10866) (w 0x6e02282d9005a 0x8401e825b0491 0xb400180650be6 0x36c71640038036)) (q (w 0x1439782a30fea 0xb6408c801b0006 0x84032802d008a 0x1a43bd40038052) (w 0x843bf859b000a 0x1e144d485768037 0x2a640638d270d66 0x1e2c2be8bcd010e)))) (q (q (q (w 0x1dfc604859b0036 0xc38980290042 0xb645df878a8037 0x10cc125803d0622) (w 0x1400180210036 0x11a400689e08037 0xd400c8ca702ce 0x1dfc604859b00be)) (q (w 0x1e1c39887130042 0x6c01480050ef6 0xcc31540198006 0x1e1444b88b509ee) (w 0x1e0c037878b0afa 0x6412582d9007a 0xe01480030036 0x274a00ccb170041))) (q (q (w 0x6e244811114fa 0x8e011847305f5 0x21fa014c9051795 0x103401f400d801a) (w 0x1c02e87ae805b 0xa019c08f0be2 0xd60108c9f069a 0xf404785f10035)) (q (w 0xd401080670066 0x8201fc0050006 0x13ba00dc5f10036 0xc841ff81430836) (w 0x134435640458796 0x13042d9801b008a 0x12244dd815d02c2 0x7b401e8067034e))))) (q (q (q (q (w 0xe64055859b011a 0x1c0108035007e 0x23c05a81190be2 0xff422b401b8006) (w 0xd60d384f500f6 0x17c40108abd08b5 0xfe01e8003011e 0x84405f4045800a)) (q (w 0xd462b816102ba 0xf1c1f58aa1065e 0x1c02c89bb0066 0xf45a984330be2) (w 0x23c05a81190912 0xd600b80d68067 0x4e401180330041 0x114033801b10ba))) (q (q (w 0x7a00dc0050006 0x34a00fc08f0be2 0x7c0118079006a 0x231c09c8021007a) (w 0x6c001803f10ba 0x4a001c025000a 0x2c01c856b08fe 0x2b1402383490c4e)) (q (w 0x1da42eb866d152e 0x452005c0030212 0xc010852d07ae 0x184026812e8027) (w 0xc01580030a5a 0x84296809c8037 0x7e42a82d90006 0x2410b8b590f6d)))) (q (q (q (w 0x14b400f803b0092 0xb641458855105a 0x2600580030036 0x1b743e784e70fa1) (w 0x6e001806c8017 0x1c5c3bd836d0f51 0x4b4010401f8db2 0x8c00084da8047)) (q (w 0x8e00189c70042 0x15200fc01f0041 0x4e400f40339422 0xd60018108803f) (w 0x8401cc9510395 0xfe0288646807b 0xb6414580010015 0x609c8009007a))) (q (q (w 0x22a43c78bf91625 0x15401080351896 0x8402a8bc50006 0x16fc262400b8006) (w 0x13c4aa83d71586 0x332400b8563006b 0x223c40f8d3b1a4a 0x2c08488a91c36)) (q (w 0x30240d2400b8006 0x2c16c828b0bea 0x4e401080090002 0x2401c4001803e) (w 0xcc010400b8042 0x2c44f8a6b0006 0x1c4c19681390006 0x2e00086cd003e))))))) (q (q (q (q (q (w 0x1c9c075803f1ae9 0x2c145889310ae 0x7c00086cd0e26 0x8400489510272) (w 0x261258001804a 0xf4c4b681070229 0x97c4148049161a 0x2e00180210a5a)) (q (w 0x443ac83e10179 0x2c01d802d0092 0x4005c0030a5a 0x19b454b83488023) (w 0x7e0088003001a 0x1c5c3bd810b0f5d 0x12944868014805b 0x1e3a019c0210132))) (q (q (w 0x8436a878b0672 0xb64416802d0066 0x21546ee80110516 0x7e0008009003e) (w 0xb2019c0010fbe 0x2441680010516 0x278c35f402d8066 0x117440e875909ce)) (q (w 0x5625280150096 0x544708ccf0349 0x560108a3101d6 0x1b543c184e70f09) (w 0xb843754015802a 0x5409f87130e56 0xb640088021005a 0x21546ee801f0516)))) (q (q (q (w 0xc00080090066 0x600280250272 0x84011851713e5 0x1e3a004c003138e) (w 0x2408c8785021a 0x4600189968013 0x1ac1e2800f16d9 0xac02682df0026)) (q (w 0xb62007c0030a5a 0x44005800f0012 0x1b2004c003138e 0x2600480030016) (w 0x3e0008003004d 0xf1c3b085531019 0x2e344c480d104c2 0x12401d8d7908b6))) (q (q (w 0x84296800b0036 0x46400188c7001e 0x463d78009011e 0x4e2be80370c55) (w 0x2994642801d0165 0x56001852d0002 0x89402d80e102a1 0xec6208015042e)) (q (w 0x14b400580530092 0x1c0d980010042 0x5c009800f10ba 0x71c0018009118e) (w 0x271c00480b50022 0x2e1c16c40078006 0x20442548b5d03ce 0x22c4192854f078a))))) (q (q (q (q (w 0xc448a842b0182 0x175c686842d04e6 0x1c0018001001a 0x3ac6868a4e8013) (w 0x152409185d70086 0x2600480010006 0x10b401886e500e1 0x400685d71a1a)) (q (w 0x1dec010878b0006 0xc458400b800e 0x26004800b0a92 0x92c17088930b19) (w 0xc0038021005e 0x29ac00487270e2e 0x312c44740098006 0x2e2528d650206))) (q (q (w 0x8404c80091845 0xc74005400d800e 0x8404c8009001a 0x2114267400b800e) (w 0x10403d8089010a 0x92c16c8855112e 0x11645fc846708ca 0x1e2c33087830bf2)) (q (w 0x1e1c3bd87850f1e 0x264004800b0e62 0x1d2005c0070042 0x8445387b30b32) (w 0x7a2006c009000e 0x3e6a3821d00ae 0x1c004800d0032 0x5c05781c88023)))) (q (q (q (w 0xa5c14e870d0d92 0x17bc44783171a4a 0x444548e1b1a76 0x400180210496) (w 0x340058009000e 0x238413f80288023 0x4640d284a50b32 0x3c00882d910aa)) (q (w 0x240038021001a 0x5c0578034801b 0x92c3bf8d250dee 0x1e240018001103e) (w 0x19840318783000e 0x1e143c4878f0b32 0x1c010800d0ef6 0x191a000c00b0012))) (q (w 0x1c4c48f872b05c2 0x24000813f0e2e 0x600380030042 0x1c71c86171311) (w 0x8406984350002 0x23c05a85f5000e 0x280250002 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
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
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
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
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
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
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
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
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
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
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h91 h95 h97 h108 h109 h112 h114 h115 h126 h184
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u51 := (R u115 Z2594 115)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u206 := (R u184 Z3826 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u214 := (R u184 Z3831 184)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3397 u213 213)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3761 u212 212)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s2574519 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z4143,(R u1 Z14 1),(R u1 Z14 1)⟩,(R u82 Z902 82),Z1866,(R Z3096 u188 188)⟩,⟨Z309,Z1142,(R Z2063 u112 112),Z3633⟩,⟨(R Z509 u66 66),(R u82 Z1316 82),(R u126 Z2375 126),(R Z3951 u109 109)⟩,⟨Z671,(R u126 Z1541 126),Z2783,(R Z4039 u91 91)⟩⟩,⟨⟨(R u65 Z117 65),(R u18 Z972 18),(R u98 Z1937 98),(R u126 Z3222 126)⟩,⟨Z342,Z1192,(R (R Z2116 u97 97) u109 109),Z3849⟩,⟨Z539,(R (R Z1366 u31 31) u155 155),(R Z2458 u176 176),(R Z3972 u112 112)⟩,⟨(R (R Z747 u31 31) u143 143),(R (R Z1629 u31 31) u160 160),Z2897,Z4061⟩⟩,⟨⟨(R Z191 u66 66),Z1048,(R Z1982 u167 167),(R (R u63 (R Z3247 u31 31) 63) u191 191)⟩,⟨Z387,Z1223,(R Z2196 u171 171),(R Z3909 u112 112)⟩,⟨Z594,Z1437,(R (R u115 Z2643 115) u119 119),Z3994⟩,⟨Z784,(R u98 Z1736 98),Z2947,(R Z4085 u112 112)⟩⟩,⟨⟨(R u65 Z239 65),(R u18 Z1081 18),Z2020,Z3428⟩,⟨(R u65 Z434 65),Z1260,Z2241,(R Z3930 u109 109)⟩,⟨Z633,(R Z1498 u125 125),(R Z2721 u181 181),Z4018⟩,⟨Z814,(R u115 Z1791 115),(R u126 Z3003 126),Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4159,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z910 82),Z1882,(R (R (R Z3120 u108 108) u123 123) u128 128)⟩,⟨Z317,(R (R Z1154 u31 31) u151 151),Z2076,Z3642⟩,⟨Z517,(R u82 Z1325 82),(R u63 Z2390 63),Z3957⟩,⟨Z705,Z1547,(R u126 Z2794 126),(R Z4045 u91 91)⟩⟩,⟨⟨(R u65 Z127 65),(R u82 Z1000 82),(R u98 Z1944 98),(R (R u126 (R Z3226 u125 125) 126) u128 128)⟩,⟨Z347,Z1202,(R u98 Z2148 98),Z3895⟩,⟨Z547,Z1398,(R Z2511 u51 51),Z3978⟩,⟨(R u95 Z756 95),(R u95 Z1634 95),(R (R Z2906 u119 119) u128 128),Z4067⟩⟩,⟨⟨(R u1 Z207 1),Z1058,Z1988,(R u63 Z3272 63)⟩,⟨Z398,Z1227,(R (R (R Z2219 u108 108) u111 111) u123 123),Z3916⟩,⟨(R Z613 u108 108),(R Z1441 u91 91),(R u115 Z2678 115),(R Z3998 u109 109)⟩,⟨Z789,Z1751,(R (R Z2960 u123 123) u125 125),Z4097⟩⟩,⟨⟨Z276,(R u82 Z1109 82),Z2031,Z3491⟩,⟨(R u65 Z443 65),Z1280,Z2285,Z3936⟩,⟨Z640,Z1503,Z2732,Z4023⟩,⟨(R Z826 u112 112),(R u34 Z1800 34),(R Z3015 u114 114),Z4122⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4165,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z934,(R (R Z1900 u97 97) u109 109),(R u63 Z3135 63)⟩,⟨Z329,Z1161,Z2088,Z3697⟩,⟨Z524,(R u82 Z1332 82),(R u63 Z2398 63),Z3963⟩,⟨Z718,(R u127 (R u95 Z1594 95) 127),(R u63 Z2808 63),Z4050⟩⟩,⟨⟨Z139,(R u82 Z1010 82),Z1955,(R u63 Z3233 63)⟩,⟨Z352,Z1212,(R u98 Z2161 98),Z3900⟩,⟨(R Z562 u91 91),Z1403,(R u34 (R u18 Z2551 18) 34),(R Z3983 u91 91)⟩,⟨(R Z772 u111 111),(R Z1658 u128 128),(R Z2911 u128 128),Z4071⟩⟩,⟨⟨(R u65 Z225 65),Z1069,(R Z2006 u111 111),Z3318⟩,⟨Z402,Z1231,Z2226,Z3921⟩,⟨(R Z617 u108 108),Z1464,(R u115 Z2682 115),Z4008⟩,⟨Z793,Z1777,Z2969,(R Z4105 u112 112)⟩⟩,⟨⟨Z287,(R u82 Z1119 82),Z2044,Z3517⟩,⟨(R u65 Z450 65),Z1286,(R Z2299 u173 173),Z3941⟩,⟨Z652,Z1532,(R (R Z2747 u119 119) u125 125),Z4029⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1828 98),(R u63 Z3030 63),(R Z4129 u109 109)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u115 Z962 115),(R u34 Z1910 34),(R u63 Z3139 63)⟩,⟨Z333,Z1184,Z2106,Z3765⟩,⟨Z531,Z1351,Z2446,Z3967⟩,⟨Z722,Z1606,(R u63 Z2821 63),(R Z4055 u109 109)⟩⟩,⟨⟨Z184,Z1025,Z1962,(R u63 Z3239 63)⟩,⟨Z382,Z1216,Z2174,Z3904⟩,⟨Z575,Z1413,(R u115 Z2630 115),Z3987⟩,⟨Z780,(R u34 (R u1 Z1669 1) 34),(R Z2934 u185 185),Z4077⟩⟩,⟨⟨(R u65 Z232 65),Z1074,Z2011,Z3325⟩,⟨Z406,Z1236,Z2233,Z3925⟩,⟨Z628,(R (R Z1473 u31 31) u157 157),Z2692,Z4012⟩,⟨Z797,Z1781,Z2994,Z4111⟩⟩,⟨⟨(R Z298 u66 66),Z1129,(R Z2058 u112 112),Z3559⟩,⟨Z489,(R u18 Z1297 18),Z2330,Z3945⟩,⟨(R Z667 u109 109),(R u126 Z1536 126),(R (R Z2752 u119 119) u125 125),(R Z4034 u91 91)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1841 98),Z3081,(R Z4136 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4145,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z903 82),Z1867,Z3112⟩,⟨Z310,Z1148,Z2064,Z3637⟩,⟨(R Z510 u66 66),(R u82 Z1319 82),(R (R Z2377 u109 109) u112 112),(R Z3952 u112 112)⟩,⟨Z702,(R u126 Z1542 126),(R u126 Z2787 126),(R (R Z4040 u91 91) u109 109)⟩⟩,⟨⟨(R u65 Z118 65),(R u82 Z997 82),(R u98 Z1938 98),(R u126 Z3223 126)⟩,⟨Z344,Z1197,Z2117,Z3854⟩,⟨Z542,(R (R Z1367 u31 31) u155 155),(R Z2459 u176 176),Z3973⟩,⟨(R (R Z748 u31 31) u143 143),(R (R Z1630 u31 31) u160 160),Z2898,Z4062⟩⟩,⟨⟨Z194,Z1052,(R Z1983 u167 167),(R u63 Z3269 63)⟩,⟨Z389,Z1224,Z2211,Z3913⟩,⟨Z599,Z1438,(R (R (R u115 Z2645 115) u119 119) u123 123),Z3995⟩,⟨Z785,(R u98 Z1739 98),Z2948,Z4087⟩⟩,⟨⟨Z244,(R u82 Z1103 82),Z2021,Z3445⟩,⟨(R u65 Z437 65),Z1267,Z2242,(R Z3931 u112 112)⟩,⟨Z634,Z1500,(R Z2722 u181 181),Z4019⟩,⟨Z815,(R u115 Z1792 115),(R u126 Z3004 126),Z4119⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4160,(R u65 Z28 65),(R u65 Z28 65)⟩,(R (R u82 (R Z916 u66 66) 82) u114 114),Z1888,(R (R Z3121 u108 108) u123 123)⟩,⟨Z318,(R (R Z1155 u31 31) u151 151),Z2077,Z3644⟩,⟨Z518,(R u82 Z1328 82),(R u63 Z2392 63),Z3958⟩,⟨Z714,(R u127 (R u95 Z1583 95) 127),Z2795,(R Z4046 u91 91)⟩⟩,⟨⟨(R u65 Z128 65),(R u82 Z1007 82),(R u98 Z1948 98),(R (R u126 (R Z3227 u125 125) 126) u128 128)⟩,⟨Z349,Z1205,(R u98 Z2151 98),Z3896⟩,⟨Z551,Z1399,(R Z2512 u51 51),Z3979⟩,⟨(R u95 Z762 95),(R u95 Z1637 95),(R (R Z2907 u119 119) u128 128),Z4068⟩⟩,⟨⟨(R u1 Z211 1),Z1059,Z1991,(R u63 Z3273 63)⟩,⟨Z399,Z1228,(R (R (R Z2221 u108 108) u111 111) u123 123),Z3918⟩,⟨(R Z614 u108 108),(R Z1442 u91 91),(R u115 Z2679 115),(R Z3999 u112 112)⟩,⟨Z790,Z1764,(R (R Z2961 u123 123) u125 125),Z4099⟩⟩,⟨⟨Z277,(R u82 Z1113 82),Z2040,Z3495⟩,⟨(R u65 Z446 65),(R Z1282 u91 91),Z2286,Z3937⟩,⟨Z645,Z1512,Z2733,(R Z4024 u109 109)⟩,⟨(R Z827 u112 112),(R u34 Z1801 34),(R u63 Z3019 63),(R (R Z4124 u109 109) u112 112)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z940 u51 51),(R (R Z1903 u97 97) u109 109),(R u63 Z3136 63)⟩,⟨Z330,(R u95 Z1163 95),Z2093,Z3703⟩,⟨Z525,(R u82 Z1334 82),(R u63 Z2399 63),(R Z3964 u91 91)⟩,⟨Z719,(R u127 (R u95 Z1595 95) 127),(R u63 Z2814 63),Z4051⟩⟩,⟨⟨Z172,(R u82 Z1011 82),Z1958,(R u63 Z3234 63)⟩,⟨Z362,Z1213,(R u98 Z2163 98),(R Z3901 u91 91)⟩,⟨(R Z564 u91 91),Z1404,(R u34 (R u18 Z2561 18) 34),(R Z3984 u91 91)⟩,⟨Z777,(R u34 (R u1 Z1663 1) 34),Z2912,Z4074⟩⟩,⟨⟨(R u65 Z226 65),Z1070,(R (R Z2008 u111 111) u119 119),Z3319⟩,⟨Z403,Z1232,Z2228,Z3922⟩,⟨Z618,(R (R Z1469 u31 31) u157 157),(R u115 Z2683 115),Z4009⟩,⟨Z794,(R u115 Z1778 115),(R Z2990 u62 62),Z4106⟩⟩,⟨⟨Z288,(R u82 Z1120 82),Z2047,Z3546⟩,⟨(R u65 Z452 65),(R Z1287 u91 91),(R Z2300 u173 173),Z3942⟩,⟨Z656,(R u126 Z1533 126),(R (R Z2748 u119 119) u125 125),Z4030⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1829 98),(R u63 Z3031 63),(R Z4130 u109 109)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z964 u91 91),(R u34 Z1916 34),(R u63 Z3140 63)⟩,⟨Z335,Z1187,(R (R Z2111 u97 97) u109 109),Z3773⟩,⟨Z532,Z1361,Z2448,Z3969⟩,⟨Z723,Z1620,(R u63 Z2826 63),(R Z4056 u112 112)⟩⟩,⟨⟨Z185,Z1032,Z1965,(R u63 Z3241 63)⟩,⟨Z383,Z1217,(R Z2191 u171 171),Z3906⟩,⟨Z584,Z1432,(R u115 Z2636 115),Z3988⟩,⟨Z781,(R u34 Z1719 34),(R Z2935 u185 185),Z4079⟩⟩,⟨⟨(R u65 Z233 65),Z1075,Z2013,Z3327⟩,⟨(R u1 Z417 1),Z1247,Z2235,Z3926⟩,⟨Z630,(R u95 Z1474 95),Z2693,Z4013⟩,⟨Z804,(R u115 Z1782 115),Z2995,Z4112⟩⟩,⟨⟨Z300,Z1130,(R Z2059 u112 112),Z3560⟩,⟨Z497,(R u18 Z1299 18),Z2331,Z3946⟩,⟨(R Z668 u109 109),Z1538,Z2753,(R Z4035 u91 91)⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z1850 u108 108),(R Z3092 u188 188),(R Z4137 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4147,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z906 82),Z1875,(R (R (R Z3118 u108 108) u123 123) u128 128)⟩,⟨Z314,(R (R Z1151 u31 31) u151 151),Z2065,Z3639⟩,⟨Z512,(R u82 Z1322 82),(R u63 Z2385 63),Z3953⟩,⟨Z703,(R u126 Z1545 126),(R u126 Z2788 126),(R (R Z4041 u91 91) u112 112)⟩⟩,⟨⟨(R u65 Z125 65),(R u82 Z998 82),(R u98 Z1942 98),(R (R u126 (R Z3224 u125 125) 126) u128 128)⟩,⟨Z345,Z1199,(R u34 Z2119 34),Z3866⟩,⟨Z543,Z1394,(R Z2460 u176 176),Z3976⟩,⟨(R (R Z749 u31 31) u143 143),(R (R Z1631 u31 31) u160 160),Z2901,Z4063⟩⟩,⟨⟨(R u1 Z205 1),Z1053,(R Z1984 u167 167),(R u63 Z3270 63)⟩,⟨Z391,Z1225,(R (R (R Z2217 u108 108) u111 111) u123 123),Z3914⟩,⟨Z605,Z1439,(R (R (R u115 Z2646 115) u119 119) u123 123),Z3996⟩,⟨Z786,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2958,Z4093⟩⟩,⟨⟨Z247,(R u82 Z1107 82),Z2025,Z3488⟩,⟨(R u65 Z440 65),Z1268,Z2281,Z3932⟩,⟨Z637,Z1501,(R Z2724 u181 181),Z4020⟩,⟨Z817,(R Z1794 u97 97),Z3007,Z4120⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4162,(R u65 Z29 65),(R u65 Z29 65)⟩,Z917,Z1894,(R (R (R Z3122 u108 108) u123 123) u128 128)⟩,⟨Z320,(R u95 Z1157 95),Z2080,Z3651⟩,⟨Z519,(R u82 Z1329 82),(R u63 Z2394 63),Z3959⟩,⟨Z715,(R u127 (R u95 Z1588 95) 127),(R u126 Z2799 126),(R Z4047 u91 91)⟩⟩,⟨⟨(R u65 Z129 65),(R u82 Z1008 82),(R u98 Z1949 98),(R (R u126 Z3229 126) u128 128)⟩,⟨Z350,Z1210,(R u98 Z2152 98),Z3897⟩,⟨Z556,Z1400,(R u115 Z2525 115),Z3981⟩,⟨(R u95 Z764 95),(R u95 Z1638 95),(R (R Z2909 u119 119) u128 128),(R Z4069 u109 109)⟩⟩,⟨⟨(R u1 Z212 1),Z1064,Z1997,(R u63 Z3274 63)⟩,⟨Z400,Z1229,(R (R Z2222 u111 111) u123 123),Z3919⟩,⟨(R Z615 u108 108),(R Z1444 u91 91),(R u115 Z2680 115),(R Z4000 u112 112)⟩,⟨Z791,(R Z1769 u51 51),(R (R Z2964 u123 123) u125 125),Z4103⟩⟩,⟨⟨Z281,(R u82 Z1114 82),Z2041,Z3496⟩,⟨(R u65 Z447 65),(R Z1283 u91 91),Z2296,Z3938⟩,⟨Z646,Z1514,Z2736,(R Z4025 u112 112)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1810 34),(R u63 Z3024 63),(R Z4125 u109 109)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u115 Z950 115),Z1905,(R u63 Z3137 63)⟩,⟨Z331,(R Z1178 u119 119),Z2094,Z3706⟩,⟨Z529,Z1337,(R u63 Z2401 63),Z3965⟩,⟨Z720,(R u127 (R u95 Z1599 95) 127),(R u63 Z2815 63),Z4053⟩⟩,⟨⟨Z175,(R u82 Z1012 82),Z1959,(R u63 Z3237 63)⟩,⟨(R Z377 u136 136),Z1214,(R Z2166 u108 108),Z3902⟩,⟨Z565,Z1407,(R u115 Z2623 115),Z3985⟩,⟨Z778,(R u34 (R u1 Z1666 1) 34),Z2922,Z4075⟩⟩,⟨⟨(R u65 Z227 65),Z1071,(R (R Z2009 u111 111) u119 119),Z3321⟩,⟨Z404,Z1233,Z2229,(R Z3923 u91 91)⟩,⟨Z621,(R (R Z1470 u31 31) u157 157),Z2690,Z4010⟩,⟨Z795,Z1779,(R Z2991 u62 62),Z4109⟩⟩,⟨⟨Z293,(R u82 Z1121 82),Z2053,Z3547⟩,⟨Z455,Z1288,(R Z2302 u173 173),Z3943⟩,⟨Z658,Z1534,(R Z2749 u119 119),Z4031⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1837 98),(R u63 Z3037 63),(R Z4131 u109 109)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z970,(R u98 Z1932 98),(R u126 Z3220 126)⟩,⟨Z336,Z1190,(R (R Z2112 u97 97) u109 109),Z3823⟩,⟨Z534,(R (R Z1363 u31 31) u155 155),Z2453,Z3970⟩,⟨Z724,Z1623,Z2859,Z4057⟩⟩,⟨⟨Z186,Z1037,Z1974,(R u63 Z3242 63)⟩,⟨Z384,Z1218,(R Z2193 u171 171),Z3907⟩,⟨Z592,Z1433,(R (R (R u115 Z2641 115) u119 119) u123 123),Z3989⟩,⟨Z782,(R u34 (R Z1729 u2 2) 34),(R Z2938 u185 185),Z4081⟩⟩,⟨⟨(R u65 Z237 65),Z1076,Z2016,Z3328⟩,⟨(R u1 Z421 1),Z1248,Z2236,Z3928⟩,⟨Z631,(R u95 Z1475 95),(R Z2699 u114 114),Z4014⟩,⟨Z805,(R u115 Z1789 115),(R u126 Z2997 126),(R Z4114 u109 109)⟩⟩,⟨⟨Z302,Z1136,(R Z2061 u112 112),Z3613⟩,⟨Z498,(R u18 Z1303 18),Z2333,Z3949⟩,⟨(R Z669 u109 109),(R u126 Z1539 126),(R u126 Z2781 126),(R Z4036 u91 91)⟩,⟨(R u18 (R Z900 u2 2) 18),Z1852,(R Z3093 u188 188),(R Z4138 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4158,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z907 82),Z1881,(R (R Z3119 u123 123) u128 128)⟩,⟨Z315,(R (R Z1153 u31 31) u151 151),Z2070,Z3641⟩,⟨Z513,(R u82 Z1323 82),(R u63 Z2388 63),Z3956⟩,⟨Z704,(R u126 Z1546 126),(R u126 Z2793 126),(R Z4042 u91 91)⟩⟩,⟨⟨(R u65 Z126 65),(R u82 Z999 82),(R u98 Z1943 98),(R (R u126 (R Z3225 u125 125) 126) u128 128)⟩,⟨Z346,Z1200,(R u34 Z2125 34),Z3868⟩,⟨Z545,Z1395,Z2488,Z3977⟩,⟨(R (R Z750 u31 31) u143 143),(R u95 Z1633 95),Z2904,Z4065⟩⟩,⟨⟨(R u1 Z206 1),Z1057,Z1985,(R u63 Z3271 63)⟩,⟨Z395,Z1226,(R (R Z2218 u108 108) u111 111),Z3915⟩,⟨Z612,Z1440,Z2647,(R Z3997 u109 109)⟩,⟨Z787,Z1746,(R (R Z2959 u123 123) u125 125),Z4095⟩⟩,⟨⟨Z275,(R u82 Z1108 82),Z2028,Z3489⟩,⟨(R u65 Z441 65),Z1271,Z2283,Z3935⟩,⟨Z638,Z1502,(R Z2726 u181 181),Z4022⟩,⟨Z820,Z1799,(R u126 Z3010 126),Z4121⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4163,(R u65 Z31 65),(R u65 Z31 65)⟩,Z922,(R (R Z1899 u97 97) u109 109),(R (R Z3123 u108 108) u128 128)⟩,⟨Z328,(R u95 Z1160 95),Z2083,Z3670⟩,⟨Z522,(R u82 Z1331 82),(R u63 Z2396 63),Z3962⟩,⟨Z716,(R u127 (R u95 Z1589 95) 127),(R Z2802 u114 114),(R Z4048 u91 91)⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z1009 82),(R u98 Z1950 98),(R u63 Z3232 63)⟩,⟨Z351,Z1211,(R u98 Z2160 98),Z3899⟩,⟨(R Z559 u91 91),Z1401,(R (R Z2539 u97 97) u114 114),Z3982⟩,⟨(R u95 Z767 95),(R u95 Z1640 95),(R (R Z2910 u119 119) u128 128),(R Z4070 u112 112)⟩⟩,⟨⟨(R u65 Z221 65),Z1065,(R (R Z2005 u111 111) u119 119),Z3317⟩,⟨Z401,Z1230,Z2224,Z3920⟩,⟨(R Z616 u108 108),Z1447,(R u115 Z2681 115),Z4007⟩,⟨Z792,(R Z1770 u51 51),Z2965,(R Z4104 u109 109)⟩⟩,⟨⟨Z282,(R u82 Z1115 82),Z2043,Z3498⟩,⟨(R u65 Z449 65),(R Z1285 u91 91),(R Z2297 u173 173),Z3940⟩,⟨Z650,(R u126 Z1530 126),Z2745,Z4026⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1826 98),(R u63 Z3025 63),(R Z4128 u109 109)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u115 Z953 115),(R u34 Z1906 34),(R u63 Z3138 63)⟩,⟨Z332,Z1182,Z2100,Z3756⟩,⟨Z530,Z1350,(R u63 Z2402 63),Z3966⟩,⟨Z721,(R u95 (R Z1600 u91 91) 95),(R u63 Z2820 63),Z4054⟩⟩,⟨⟨Z176,Z1023,Z1961,(R u63 Z3238 63)⟩,⟨Z380,Z1215,Z2170,Z3903⟩,⟨Z572,Z1412,(R u115 Z2624 115),Z3986⟩,⟨Z779,(R u34 (R u1 Z1668 1) 34),(R Z2933 u185 185),Z4076⟩⟩,⟨⟨(R u65 Z231 65),Z1072,(R (R Z2010 u111 111) u119 119),Z3323⟩,⟨Z405,Z1235,Z2230,Z3924⟩,⟨Z622,(R (R Z1471 u31 31) u157 157),Z2691,Z4011⟩,⟨Z796,(R u115 Z1780 115),(R u126 Z2992 126),Z4110⟩⟩,⟨⟨(R Z296 u66 66),Z1126,Z2056,Z3553⟩,⟨Z486,(R u18 Z1290 18),Z2329,(R Z3944 u91 91)⟩,⟨(R Z666 u109 109),(R u126 Z1535 126),(R (R Z2750 u119 119) u125 125),Z4032⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1838 98),Z3071,(R Z4133 u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u18 Z971 18),(R u98 Z1936 98),(R u126 Z3221 126)⟩,⟨Z341,Z1191,(R (R Z2115 u97 97) u109 109),Z3847⟩,⟨Z536,(R (R Z1364 u31 31) u155 155),(R Z2456 u176 176),(R Z3971 u109 109)⟩,⟨Z729,(R (R Z1628 u31 31) u160 160),Z2869,Z4060⟩⟩,⟨⟨(R Z190 u66 66),Z1038,(R Z1979 u167 167),(R u63 Z3244 63)⟩,⟨Z386,Z1222,(R Z2195 u171 171),(R Z3908 u109 109)⟩,⟨Z593,Z1436,(R (R (R u115 Z2642 115) u119 119) u123 123),Z3993⟩,⟨Z783,(R u98 Z1735 98),Z2946,(R Z4083 u109 109)⟩⟩,⟨⟨(R u65 Z238 65),(R u18 Z1077 18),Z2019,Z3424⟩,⟨(R u1 Z423 1),Z1259,Z2240,Z3929⟩,⟨Z632,Z1478,Z2700,(R Z4017 u91 91)⟩,⟨Z808,Z1790,(R u126 Z2998 126),(R Z4115 u112 112)⟩⟩,⟨⟨Z308,Z1139,(R Z2062 u112 112),Z3632⟩,⟨Z504,(R u18 Z1306 18),(R u126 Z2374 126),Z3950⟩,⟨(R Z670 u109 109),Z1540,Z2782,(R Z4038 u91 91)⟩,⟨(R u82 Z901 82),Z1854,(R Z3094 u188 188),(R Z4139 u112 112)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
