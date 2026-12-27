import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2457762 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3277173) (lf 90119) (lf 90119)) (lf 15906218155) (lf 120410416439435) (lf 138554573168812)) (node (node (lf 13892706439) (lf 102266795671606) (lf 13892706439) (lf 13892706439)) (lf 4094107701) (lf 50033483997203) (lf 139104664576181)) (node (node (lf 14429642887) (lf 138555109113976) (lf 14429642887) (lf 14429642887)) (lf 9150449853405433594008) (lf 119311441764505) (lf 1056889)) (node (lf 1581213) (lf 11806492703664705568816) (lf 1827023) (lf 3522881))) (node (node (node (lf 11208417415) (lf 3506557) (lf 11208417415) (lf 11208417415)) (lf 1450033) (lf 15906480331) (lf 111225898279995991999184944)) (node (node (lf 5570224147) (lf 131953878499386) (lf 5570224147) (lf 5570224147)) (lf 31339772796967) (lf 981902380739747986) (lf 136905641238745)) (node (lf 14564139161) (lf 138001260044443) (lf 122610379350227) (lf 3514795)) (node (lf 56628540153895) (lf 56630151028807) (lf 61029942616103) (lf 3457359))) (node (node (node (lf 80396297311661228071944203) (lf 119856431841296) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 16174686353) (lf 114912858300559) (lf 1666395641519816754)) (node (node (lf 46731190542357) (lf 1687630) (lf 46731190542357) (lf 46731190542357)) (lf 1515577) (lf 16443449557) (lf 1135045111048782010)) (node (lf 102814874558603) (lf 68723570745373) (lf 8389369947) (lf 3391773)) (node (lf 7046766631) (lf 1035941177416278150) (lf 62129454243913) (lf 3318163))) (node (node (node (lf 918828891648401546) (lf 131951596797976) (lf 918828891648401546) (lf 918828891648401546)) (lf 100617462112403) (lf 7583965201) (lf 1126033512673722546)) (node (node (lf 47832447000599) (lf 136354072559706) (lf 47832447000599) (lf 47832447000599)) (lf 101717107974297) (lf 999917878962176150) (lf 1139548160517701820)) (node (lf 10478164998020038557708) (lf 139100905906333) (lf 995415378645057692) (lf 3359031)) (node (lf 163831125213227) (lf 13490512009) (lf 136905372803241) (lf 3211625)))) (node (node (node (node (lf 1204363) (lf 3375481) (lf 1204363) (lf 1204363)) (lf 15906349229) (lf 5436448843) (lf 7584211023)) (node (node (lf 26939175837705) (lf 119858981978166) (lf 26939175837705) (lf 26939175837705)) (lf 12416622771) (lf 63228026183699) (lf 136905641074869)) (node (lf 1253401) (lf 1531963) (lf 136903762026649) (lf 1056833)) (node (lf 10537345169) (lf 12953559217) (lf 1585337443887579224) (lf 3260741))) (node (node (node (lf 13745036271623) (lf 3408255) (lf 13745036271623) (lf 13745036271623)) (lf 62126769446953) (lf 14027432077) (lf 132507057856689)) (node (node (lf 12013707411) (lf 113262583201856) (lf 12013707411) (lf 12013707411)) (lf 11437260579666835947542) (lf 5973385299) (lf 136905574121688)) (node (lf 50029725442067) (lf 1126003273486385306) (lf 122610245066907) (lf 3358987)) (node (lf 12282306727) (lf 47834057990151) (lf 13208364209916567142438) (lf 3359063))) (node (node (node (lf 11476787339) (lf 133050571571216) (lf 11476787339) (lf 11476787339)) (lf 132504104607913) (lf 999913480378728590) (lf 134706483716307)) (node (node (lf 99516339626131) (lf 138552290541646) (lf 99516339626131) (lf 99516339626131)) (lf 35737953558553) (lf 16443416725) (lf 14020102025498824900668)) (node (lf 12550627467) (lf 139101174472891) (lf 6241820701) (lf 3195173)) (node (lf 7046766601) (lf 5436416071) (lf 66528037642313) (lf 3473761))) (node (node (node (lf 43431850270727) (lf 100066027552796) (lf 43431850270727) (lf 43431850270727)) (lf 102816619585683) (lf 114912858284177) (lf 66528306159669)) (node (node (lf 10268893331) (lf 133056342933606) (lf 10268893331) (lf 10268893331)) (lf 136902151184567) (lf 5973401685) (lf 1056831)) (node (lf 1269911) (lf 9298023808194401632412) (lf 1826911) (lf 3211577)) (node (lf 102815948431499) (lf 15638143177) (lf 1117020816129196200) (lf 3309933)))) (node (node (node (node (lf 4764852231) (lf 3506553) (lf 4764852231) (lf 4764852231)) (lf 11879669903) (lf 6241787981) (lf 62129856946225)) (node (node (lf 114910844559501) (lf 136351656640566) (lf 114910844559501) (lf 114910844559501)) (lf 12685090997) (lf 118211795902611) (lf 1135041812513849524)) (node (lf 10330573028832560988168) (lf 11584834533905444192282) (lf 1117012018962530456) (lf 3219847)) (node (lf 105563586494608) (lf 696397) (lf 1859683) (lf 3342663))) (node (node (node (lf 900812294115631238) (lf 3539327) (lf 900812294115631238) (lf 900812294115631238)) (lf 12953460909) (lf 1695823) (lf 132506990739632)) (node (node (lf 14161207443) (lf 1572928) (lf 14161207443) (lf 14161207443)) (lf 101717107957911) (lf 7852466261) (lf 136904768684216)) (node (lf 50031738707979) (lf 35738222026797) (lf 9224371956933029675210) (lf 3178773)) (node (lf 127005875314855) (lf 118211393167559) (lf 127008828350631) (lf 3490135))) (node (node (node (lf 13624500363) (lf 100065759117336) (lf 13624500363) (lf 13624500363)) (lf 1466419) (lf 5436465229) (lf 138005018599603)) (node (node (lf 954862087250813074) (lf 131955757547606) (lf 954862087250813074) (lf 954862087250813074)) (lf 35737953542169) (lf 103366625961301253300994070) (lf 139105067245757)) (node (lf 120409073868939) (lf 139100906021037) (lf 139103053766869) (lf 3326245)) (node (lf 15637749927) (lf 7047094345) (lf 13282196222757367775272) (lf 3162467))) (node (node (node (lf 9731956871) (lf 117658213859356) (lf 9731956871) (lf 9731956871)) (lf 837769598330101906) (lf 941365585509941392) (lf 68727329169461)) (node (node (lf 12282175639) (lf 1982578) (lf 12282175639) (lf 12282175639)) (lf 106115288703129) (lf 66526426882121) (lf 1720445433782452286)) (node (lf 1826967) (lf 4362592311) (lf 6376087639) (lf 3506491)) (node (lf 3288703019) (lf 50033081294923) (lf 68727060930605) (lf 3457393)))) (node (node (node (node (lf 13355786375) (lf 3375485) (lf 13355786375) (lf 13355786375)) (lf 11812552870) (lf 7315496973) (lf 62129722695729)) (node (node (lf 7674638247921714299016) (lf 117660227125306) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 16443220149) (lf 120410953375891) (lf 13872528070710125199448)) (node (lf 14563877015) (lf 138001394393259) (lf 51133398278219) (lf 3326211)) (node (lf 1482921) (lf 1745101) (lf 1982691) (lf 3457357))) (node (node (node (lf 5033271307) (lf 102264245534736) (lf 5033271307) (lf 5033271307)) (lf 11879653521) (lf 100949364644900102929465414) (lf 1990771)) (node (node (lf 7748434236364146507923) (lf 138551351017536) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 101167352135846) (lf 14832804051) (lf 16980598971)) (node (lf 12550643867) (lf 68723839311925) (lf 9224371956382669815962) (lf 3490073)) (node (lf 127005875298439) (lf 118211393151111) (lf 127558852591782) (lf 3440987))) (node (node (node (lf 42333143965709) (lf 117657945423896) (lf 42333143965709) (lf 42333143965709)) (lf 63225878470707) (lf 62127843434513) (lf 1126034063570518194)) (node (node (lf 30238247673875) (lf 126458467762266) (lf 30238247673875) (lf 30238247673875)) (lf 66524816023577) (lf 119311441748119) (lf 139104664395965)) (node (lf 10478020865789331144716) (lf 106115557073053) (lf 139103053766813) (lf 3244331)) (node (lf 15637881001) (lf 99135754527527676485877768) (lf 132506789404841) (lf 3359079))) (node (node (node (lf 1171595) (lf 131951865233436) (lf 1171595) (lf 1171595)) (lf 1089973376620322962) (lf 1728595) (lf 139104933028083)) (node (node (lf 12282159251) (lf 136355548954736) (lf 12282159251) (lf 12282159251)) (lf 136902151184537) (lf 8120901705) (lf 8658067569)) (node (lf 14966546575) (lf 35738222010417) (lf 14967070927) (lf 3408193)) (node (lf 7315365933) (lf 1486237360156401674) (lf 139104396091597) (lf 3391859))))) (node (node (node (node (node (lf 141838208024582) (lf 3309941) (lf 141838208024582) (lf 141838208024582)) (lf 12685025453) (lf 113263389532298) (lf 131957301805228)) (node (node (lf 13892706439) (lf 105565330604086) (lf 13892706439) (lf 13892706439)) (lf 3825639445) (lf 63227623530515) (lf 134706483601589)) (node (lf 14429905047) (lf 9150418326558640242840) (lf 136903762043081) (lf 8658034753)) (node (lf 1253521) (lf 11806492703664571351088) (lf 6241853521) (lf 3547567))) (node (node (node (lf 13355901063) (lf 3539325) (lf 13355901063) (lf 13355901063)) (lf 35737416605713) (lf 13758980237) (lf 111225898279995991998988336)) (node (node (lf 3422773267) (lf 133053390143546) (lf 3422773267) (lf 3422773267)) (lf 34638441930791) (lf 1089988771796639890) (lf 136905641238713)) (node (lf 7969822186296669536392) (lf 846779546229620890) (lf 121510733439179) (lf 3547567)) (node (lf 56628540137479) (lf 56630687899719) (lf 61029808365639) (lf 3490127))) (node (node (node (lf 11476770955) (lf 126453501706256) (lf 11476770955) (lf 11476770955)) (lf 132504104607917) (lf 122609573945543) (lf 1666395641519685682)) (node (node (lf 10182981059645284720658) (lf 131955220676686) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 35737953558581) (lf 14564368533) (lf 2072701)) (node (lf 120407060603019) (lf 106115557187765) (lf 6241869853) (lf 3490077)) (node (lf 3825606697) (lf 1035945575462789254) (lf 62129454243881) (lf 3375457))) (node (node (node (lf 918828892453732493) (lf 133051108442136) (lf 918828892453732493) (lf 918828892453732493)) (lf 133602945179827) (lf 132505178595533) (lf 2007157)) (node (node (lf 47832446984211) (lf 138553095848026) (lf 47832446984211) (lf 47832446984211)) (lf 136901614297269) (lf 999917878962077846) (lf 1139544861982818492)) (node (lf 14832345243) (lf 7084401006900703232156) (lf 1135028616763703452) (lf 3424567)) (node (lf 163830185680906) (lf 14564335817) (lf 136904835670185) (lf 3309929)))) (node (node (node (node (lf 9799024774) (lf 3408249) (lf 9799024774) (lf 9799024774)) (lf 15906218125) (lf 6241755211) (lf 7449927759)) (node (node (lf 10035389090457605750792) (lf 126456051843126) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 12685058227) (lf 12470512453668838203410) (lf 1135043461982863572)) (node (lf 48932092846101) (lf 11584834534455804051498) (lf 136903761928345) (lf 3162371)) (node (lf 12953297049) (lf 12953526449) (lf 1585337443887579216) (lf 3293509))) (node (node (node (lf 22541666230281) (lf 3441023) (lf 22541666230281) (lf 22541666230281)) (lf 62125695639569) (lf 15906611405) (lf 132507057660081)) (node (node (lf 14161191059) (lf 117660629778496) (lf 14161191059) (lf 14161191059)) (lf 11437260579666835849238) (lf 6241820755) (lf 136905574121656)) (node (lf 50029725442059) (lf 1126002723126591642) (lf 138003407855819) (lf 3375377)) (node (lf 11342766215) (lf 56630151012359) (lf 13208364209366475784230) (lf 3408215))) (node (node (node (lf 13624270987) (lf 136349106503696) (lf 13624270987) (lf 13624270987)) (lf 132503030800529) (lf 999913480378695822) (lf 134706483716275)) (node (node (lf 117108525703317) (lf 119861129461846) (lf 117108525703317) (lf 117108525703317)) (lf 66524816023607) (lf 9003002018649834406036) (lf 14020102025498824769596)) (node (lf 14698111115) (lf 103916399665309) (lf 8389369933) (lf 3227941)) (node (lf 11879653543) (lf 5973286983) (lf 66528037642281) (lf 3490145))) (node (node (node (lf 9731956875) (lf 102265050841116) (lf 9731956875) (lf 9731956875)) (lf 133603213631667) (lf 132505178595473) (lf 68727329415253)) (node (node (lf 100615582834835) (lf 136354877866086) (lf 100615582834835) (lf 100615582834835)) (lf 101717107875993) (lf 5973401673) (lf 909407)) (node (lf 1269903) (lf 9298010295745849426076) (lf 778331) (lf 3359035)) (node (lf 12550758539) (lf 15638012041) (lf 1117024664621220008) (lf 3342701)))) (node (node (node (node (lf 2617434119) (lf 3539321) (lf 2617434119) (lf 2617434119)) (lf 11879637135) (lf 7315529805) (lf 62129856913489)) (node (node (lf 11879456905) (lf 138550679928886) (lf 11879456905) (lf 11879456905)) (lf 12416622741) (lf 133605361361107) (lf 1135043461982617780)) (node (lf 10330573028832560971784) (lf 103916399648939) (lf 1117012018962432152) (lf 3227907)) (node (lf 434221) (lf 178126521466952) (lf 23757373539) (lf 3424585))) (node (node (node (lf 900812294652502150) (lf 83572547584016) (lf 900812294652502150) (lf 900812294652502150)) (lf 11879686289) (lf 61028331806795) (lf 132506990543024)) (node (node (lf 12013756563) (lf 131954281152576) (lf 12013756563) (lf 12013756563)) (lf 101717107859607) (lf 5973385237) (lf 1121530463204868280)) (node (lf 10404224881745549475850) (lf 35738222026781) (lf 8191345281055680184474) (lf 3277077)) (node (lf 12282290311) (lf 127007486189767) (lf 127558852821190) (lf 3539287))) (node (node (node (lf 7453250302387237781643) (lf 102264782405656) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 32439284441139) (lf 5436465225) (lf 138005018468531)) (node (node (lf 954862087519248530) (lf 133055269191766) (lf 954862087519248530) (lf 954862087519248530)) (lf 66524816023605) (lf 12617996333166656897046) (lf 139105067180253)) (node (lf 8043618171440365453450) (lf 139100906021021) (lf 121510733455517) (lf 3162407)) (node (lf 12416589993) (lf 5436416009) (lf 13282196226605859799080) (lf 3228003))) (node (node (node (lf 1187983) (lf 119857237147676) (lf 1187983) (lf 1187983)) (lf 1089973376620331187) (lf 1080978823360118928) (lf 13724918087124272185396)) (node (node (lf 14429659287) (lf 2031736) (lf 14429659287) (lf 14429659287)) (lf 136902151184565) (lf 66526426882073) (lf 2056415)) (node (lf 1826959) (lf 4228341815) (lf 6376087631) (lf 3522875)) (node (lf 4094042157) (lf 43435877294091) (lf 68726792233005) (lf 3482023)))) (node (node (node (node (lf 10134610055) (lf 3391869) (lf 10134610055) (lf 10134610055)) (lf 11812552846) (lf 100344827939109294114947084) (lf 62129722499121)) (node (node (lf 1204243) (lf 119859250413626) (lf 1204243) (lf 1204243)) (lf 9002857885867424759956) (lf 133605092909203) (lf 13872528070710125199416)) (node (lf 10268876937) (lf 102816351084699) (lf 12765570287955625001034) (lf 3350935)) (node (lf 1482925) (lf 14228750536) (lf 1892455) (lf 3359055))) (node (node (node (lf 5033287691) (lf 105562780467216) (lf 5033287691) (lf 5033287691)) (lf 16174686377) (lf 100949364644900102929465358) (lf 64329148555347)) (node (node (lf 1220629) (lf 117661569302606) (lf 1220629) (lf 1220629)) (lf 101167352135830) (lf 16443416787) (lf 16846315739)) (node (lf 14698127515) (lf 68723839311917) (lf 1810525) (lf 3522841)) (node (lf 1035927981128999046) (lf 127007486173319) (lf 127008761233574) (lf 3473755))) (node (node (node (lf 112711552868493) (lf 119856968712216) (lf 112711552868493) (lf 112711552868493)) (lf 11289668611578937106450) (lf 7583965261) (lf 1126034063570387122)) (node (node (lf 47830433718291) (lf 1785946) (lf 47830433718291) (lf 47830433718291)) (lf 66524279021593) (lf 119311441649815) (lf 1139548161054703836)) (node (lf 10478164980977407000588) (lf 139101174472877) (lf 139103053717661) (lf 3326251)) (node (lf 15637749897) (lf 14027399367) (lf 136904835915977) (lf 3424615))) (node (node (node (lf 13892706443) (lf 133051376877596) (lf 13892706443) (lf 13892706443)) (lf 1482805) (lf 50033618231379) (lf 136905641320661)) (node (node (lf 14429642899) (lf 138554572243056) (lf 14429642899) (lf 14429642899)) (lf 136901614182553) (lf 5973286937) (lf 1056893)) (node (lf 122056126677134) (lf 96718788228421268288241712) (lf 1827035) (lf 3440961)) (node (lf 11879686315) (lf 120410416455883) (lf 139104396091565) (lf 3424627))))) (node (node (node (node (node (lf 1138823) (lf 3342709) (lf 1138823) (lf 1138823)) (lf 11879686285) (lf 119860459298954) (lf 138554371571884)) (node (node (lf 1695887) (lf 113261912113206) (lf 1695887) (lf 1695887)) (lf 7852204085) (lf 63228026216531) (lf 139104933028053)) (node (lf 118209782145159) (lf 9150449853405433495704) (lf 119311441666201) (lf 1056881)) (node (lf 1581209) (lf 106115557171377) (lf 12987084340327049003088) (lf 3178821))) (node (node (node (lf 13356032135) (lf 3359103) (lf 13356032135) (lf 13356032135)) (lf 62126769446957) (lf 14832771277) (lf 111225898279995991730552880)) (node (node (lf 5570256915) (lf 136351925076026) (lf 5570256915) (lf 5570256915)) (lf 34638441930775) (lf 1089990970819895442) (lf 136905641107641)) (node (lf 1269787) (lf 1126003273486450858) (lf 121510733439131) (lf 3383707)) (node (lf 1324087979945549830) (lf 56629748359175) (lf 13208364209916567371846) (lf 3162451))) (node (node (node (lf 13624254603) (lf 1179664) (lf 13624254603) (lf 13624254603)) (lf 132503030833297) (lf 114912858267791) (lf 1666395090623021106)) (node (node (lf 86321931657363) (lf 133054732320846) (lf 86321931657363) (lf 86321931657363)) (lf 31339772813337) (lf 16443482325) (lf 68727329235005)) (node (lf 12550627475) (lf 106115557187757) (lf 68725718605853) (lf 3522845)) (node (lf 7046832169) (lf 1035945575865442438) (lf 66527500755017) (lf 3408225))) (node (node (node (lf 1171471) (lf 136349643374616) (lf 1171471) (lf 1171471)) (lf 102816485367955) (lf 114912858316945) (lf 68727597867123)) (node (node (lf 47832446984199) (lf 1884262) (lf 47832446984199) (lf 47832446984199)) (lf 106115288719529) (lf 999917328870719638) (lf 1056879)) (node (lf 12684861589) (lf 9298023808194401697964) (lf 1135028616763637916) (lf 3506487)) (node (lf 12550774955) (lf 15638077641) (lf 1117024664621465768) (lf 3342697)))) (node (node (node (node (lf 2617319431) (lf 3424633) (lf 2617319431) (lf 2617319431)) (lf 8707709976289488486540) (lf 7315497035) (lf 1974385)) (node (node (lf 9731956873) (lf 1490998) (lf 9731956873) (lf 9731956873)) (lf 12148170901) (lf 120410953392339) (lf 1135043461982863540)) (node (lf 10330573011789929414664) (lf 11584834534455804051482) (lf 1117012018962530504) (lf 3187075)) (node (lf 12953297041) (lf 106115490054320) (lf 1585337443887546448) (lf 3342661))) (node (node (node (lf 40133852274697) (lf 3473791) (lf 40133852274697) (lf 40133852274697)) (lf 62126769446929) (lf 14832738445) (lf 132506789224625)) (node (node (lf 10403111059) (lf 119859653066816) (lf 10403111059) (lf 10403111059)) (lf 11437260579116744491030) (lf 7852433491) (lf 136905573990584)) (node (lf 50031738724379) (lf 1548349) (lf 120410684874907) (lf 3490065)) (node (lf 15503532199) (lf 56630687883271) (lf 128108608643239) (lf 3424599))) (node (node (node (lf 11476885643) (lf 138548129792016) (lf 11476885643) (lf 11476885643)) (lf 132504104607889) (lf 999912930287337614) (lf 134706483585203)) (node (node (lf 117110136316053) (lf 126458199326806) (lf 117110136316053) (lf 117110136316053)) (lf 31339772715033) (lf 1761367) (lf 14020102025498287898684)) (node (lf 14698373275) (lf 139100906021045) (lf 6241755165) (lf 3260709)) (node (lf 12416524455) (lf 7047028807) (lf 62129453998121) (lf 3514795))) (node (node (node (lf 113809185431691) (lf 105563585773596) (lf 113809185431691) (lf 113809185431691)) (lf 133602945163411) (lf 132505178579089) (lf 68727597867093)) (node (node (lf 118207768879251) (lf 138553901154406) (lf 118207768879251) (lf 118207768879251)) (lf 136901614297257) (lf 8120901719) (lf 909375)) (node (lf 1826971) (lf 9298023808193998979228) (lf 778327) (lf 3391803)) (node (lf 102266125508746) (lf 8560262142083443769480) (lf 1941613) (lf 3375473)))) (node (node (node (node (lf 4764917767) (lf 3187075) (lf 4764917767) (lf 4764917767)) (lf 11476983951) (lf 5436448781) (lf 62129856913457)) (node (node (lf 14026940553) (lf 105565599039546) (lf 14026940553) (lf 14026940553)) (lf 16443187381) (lf 133604958691475) (lf 2039929)) (node (lf 10268893333) (lf 138001394393267) (lf 1117012018828214424) (lf 3285391)) (node (lf 160532187676712) (lf 1679561) (lf 23757471843) (lf 3162443))) (node (node (node (lf 900812294652559497) (lf 85771570872336) (lf 900812294652559497) (lf 900812294652559497)) (lf 16174686381) (lf 61028331806791) (lf 132506722107568)) (node (node (lf 14161240211) (lf 133053792796736) (lf 14161240211) (lf 14161240211)) (lf 100617327796375) (lf 7852499029) (lf 16980599027)) (node (lf 10537361555) (lf 68723839311931) (lf 9224371956933029675162) (lf 3211543)) (node (lf 15503646887) (lf 127008023060679) (lf 127558852821158) (lf 3359067))) (node (node (node (lf 15944059559947) (lf 105563317338136) (lf 15944059559947) (lf 15944059559947)) (lf 63225878454323) (lf 7583965263) (lf 133605898215603)) (node (node (lf 954862087519273109) (lf 136353804124246) (lf 954862087519273109) (lf 954862087519273109)) (lf 66524279119897) (lf 12617996333166656798742) (lf 139105067180221)) (node (lf 1286173) (lf 106115557138589) (lf 139103053766861) (lf 3326247)) (node (lf 15637815465) (lf 7047159881) (lf 136905372803303) (lf 3309923))) (node (node (node (lf 13892722831) (lf 126454307012636) (lf 13892722831) (lf 13892722831)) (lf 1089971177462849682) (lf 1080978823360086160) (lf 13724936101522781667380)) (node (node (lf 100615582834823) (lf 2064508) (lf 100615582834823) (lf 100615582834823)) (lf 136901614280857) (lf 8120901717) (lf 2048222)) (node (lf 10403111055) (lf 1581121) (lf 6376054863) (lf 3350935)) (node (lf 3288702989) (lf 50033081278475) (lf 1639371844329504812) (lf 3506545)))) (node (node (node (node (lf 11208351879) (lf 3416479) (lf 11208351879) (lf 11208351879)) (lf 11812520078) (lf 14027432139) (lf 62129454063665)) (node (node (lf 5570207763) (lf 126456320278586) (lf 5570207763) (lf 5570207763)) (lf 1499191) (lf 133605361344659) (lf 13872528070710125068344)) (node (lf 14563877013) (lf 138001260109995) (lf 12765570287955625000986) (lf 3449251)) (node (lf 12081004712) (lf 1630279) (lf 57731273482311) (lf 3408207))) (node (node (node (lf 2885902347) (lf 113259361976336) (lf 2885902347) (lf 2885902347)) (lf 12953460881) (lf 100949364644900102929432590) (lf 64329148424243)) (node (node (lf 15944596496403) (lf 119860592590926) (lf 15944596496403) (lf 15944596496403)) (lf 101167352037526) (lf 14295916693) (lf 16846315707)) (node (lf 102814874558611) (lf 68723839311901) (lf 6241869909) (lf 3244315)) (node (lf 1384489) (lf 127008023044231) (lf 1908841) (lf 3490139))) (node (node (node (lf 112711552966797) (lf 126454038577176) (lf 112711552966797) (lf 112711552966797)) (lf 11289920813158069854226) (lf 7583965257) (lf 1099011914909499570)) (node (node (lf 30238247673863) (lf 131956025983066) (lf 30238247673863) (lf 30238247673863)) (lf 94298575369917379513745432) (lf 118211661586583) (lf 1139548161054703804)) (node (lf 10478164998020038606868) (lf 139101174472861) (lf 139103053652125) (lf 3211569)) (node (lf 8560118009301034123400) (lf 14564270279) (lf 136904835915945) (lf 3457383))) (node (node (node (lf 13892706443) (lf 136349911810076) (lf 13892706443) (lf 13892706443)) (lf 3825639475) (lf 47834460741651) (lf 136905641320629)) (node (node (lf 118209782145171) (lf 136355683172466) (lf 118209782145171) (lf 118209782145171)) (lf 7084382990303170461848) (lf 8120901657) (lf 8658067521)) (node (lf 1286297) (lf 11806492703664705601592) (lf 14967038159) (lf 3473729)) (node (lf 12684992683) (lf 113813212455051) (lf 132507057627309) (lf 3506547))))) (node (node (node (node (node (lf 1204359) (lf 3252619) (lf 1204359) (lf 1204359)) (lf 15906250925) (lf 1679437) (lf 7584211047)) (node (node (lf 1187857) (lf 117659958689846) (lf 1187857) (lf 1187857)) (lf 7852236853) (lf 50033618214931) (lf 139104933028021)) (node (lf 7896026202252887867526) (lf 9150449853405299277976) (lf 136903762043033) (lf 8657969217)) (node (lf 1581201) (lf 12953559225) (lf 1585318752055656528) (lf 3227973))) (node (node (node (lf 7305658333200028598407) (lf 3383707) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 35737416572945) (lf 15906513101) (lf 132507057856721)) (node (node (lf 10134659219) (lf 138550948364346) (lf 10134659219) (lf 10134659219)) (lf 11437260579666835947558) (lf 1089990970954113170) (lf 136904835801273)) (node (lf 32437539397651) (lf 1126003273486450842) (lf 121510733373595) (lf 3424519)) (node (lf 1324114368224616454) (lf 56630687948871) (lf 13208364209916567371814) (lf 3342675))) (node (node (node (lf 10403045515) (lf 131951059927056) (lf 10403045515) (lf 10403045515)) (lf 106114751733905) (lf 999913480378728646) (lf 138005152948403)) (node (node (lf 99516071190675) (lf 136353267253326) (lf 99516071190675) (lf 99516071190675)) (lf 35737953558569) (lf 14832803989) (lf 14020102025498824900700)) (node (lf 14698111123) (lf 106115557187741) (lf 8389369941) (lf 3178789)) (node (lf 7046897705) (lf 1646665) (lf 66527500754985) (lf 3440993))) (node (node (node (lf 43431850270731) (lf 138548666662936) (lf 43431850270731) (lf 43431850270731)) (lf 133603213615283) (lf 132505178595529) (lf 66528306159701)) (node (node (lf 10256632912558071889926) (lf 131956831289446) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 106115288719513) (lf 1777753) (lf 1056863)) (node (lf 8117414155484147122316) (lf 9298023808194401697948) (lf 1135028616360984732) (lf 3522871)) (node (lf 11611234443) (lf 14027399305) (lf 1080992019110232232) (lf 3244397)))) (node (node (node (node (lf 1543626759) (lf 3449251) (lf 1543626759) (lf 1543626759)) (lf 11879669927) (lf 5167996941) (lf 62129856946257)) (node (node (lf 14026940559) (lf 131953610063926) (lf 14026940559) (lf 14026940559)) (lf 16443154611) (lf 133605092925651) (lf 1117027414004367540)) (node (lf 10330573028832560988180) (lf 11584834534455803985946) (lf 977398781112287384) (lf 3195139)) (node (lf 12953264273) (lf 630857) (lf 1585337443753328720) (lf 3162439))) (node (node (node (lf 756688309946753158) (lf 3506559) (lf 756688309946753158) (lf 756688309946753158)) (lf 11215908654132547092496) (lf 15906480269) (lf 132506990739664)) (node (node (lf 12013723795) (lf 126456722931776) (lf 12013723795) (lf 12013723795)) (lf 101717107957927) (lf 6241853525) (lf 1121530463204868280)) (node (lf 50031738707987) (lf 35738222026805) (lf 138003407790235) (lf 3522833)) (node (lf 100616656707719) (lf 12027736546106405347334) (lf 128108608413863) (lf 3473751))) (node (node (node (lf 13624369291) (lf 85772107743256) (lf 13624369291) (lf 13624369291)) (lf 8855301943827363070096) (lf 1712209) (lf 138005018599635)) (node (node (lf 117110136348821) (lf 1753174) (lf 117110136348821) (lf 117110136348821)) (lf 66524279136281) (lf 12617996333166656897094) (lf 139105067245805)) (node (lf 120409073868947) (lf 103916399599773) (lf 8389369885) (lf 3309861)) (node (lf 11342766217) (lf 5973352521) (lf 13282160193960348811304) (lf 3539297))) (node (node (node (lf 9731956871) (lf 113260167282716) (lf 9731956871) (lf 9731956871)) (lf 133603213598867) (lf 132505178546321) (lf 68727597867061)) (node (node (lf 10268893319) (lf 1966192) (lf 10268893319) (lf 10268893319)) (lf 136901614297241) (lf 5973401625) (lf 778303)) (node (lf 1237135) (lf 4362592315) (lf 778319) (lf 3440955)) (node (lf 1417261) (lf 1663051) (lf 68727060930637) (lf 3441009)))) (node (node (node (node (lf 79187223900077411688054791) (lf 3219847) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 96768433111182) (lf 7315628109) (lf 62129856716849)) (node (node (lf 14027202705) (lf 113262180548666) (lf 14027202705) (lf 14027202705)) (lf 12685058197) (lf 133605361377491) (lf 66528305946681)) (node (lf 12416393367) (lf 103916399583387) (lf 1794139) (lf 3293443)) (node (lf 1417385) (lf 1745097) (lf 1884387) (lf 3342667))) (node (node (node (lf 1138699) (lf 100065222246416) (lf 1138699) (lf 1138699)) (lf 12953460905) (lf 61028197556295) (lf 1085497268139327664)) (node (node (lf 14161436819) (lf 136352327729216) (lf 14161436819) (lf 14161436819)) (lf 828762948696850582) (lf 14564368595) (lf 16980599003)) (node (lf 10537361547) (lf 68723570860061) (lf 9224371956933029609626) (lf 3375385)) (node (lf 15503515783) (lf 127008023109831) (lf 1044962122311188646) (lf 3391835))) (node (node (node (lf 24740957921293) (lf 113259898847256) (lf 24740957921293) (lf 24740957921293)) (lf 32439284424723) (lf 5436465169) (lf 1126034063570518226)) (node (node (lf 1237015) (lf 138552827412566) (lf 1237015) (lf 1237015)) (lf 66524816023593) (lf 12617996332616565440534) (lf 139104664527037)) (node (lf 33537051025429) (lf 139101174472885) (lf 121510733389981) (lf 3162411)) (node (lf 12416524425) (lf 7047028745) (lf 132506789404873) (lf 3342691))) (node (node (node (lf 13892722831) (lf 1277980) (lf 13892722831) (lf 13892722831)) (lf 1089973376486105234) (lf 1080978823225868432) (lf 13724936103172250435636)) (node (node (lf 118209782161559) (lf 133057014022256) (lf 118209782161559) (lf 118209782161559)) (lf 136902151184553) (lf 5973385241) (lf 8658067577)) (node (lf 14966546583) (lf 35738356260921) (lf 14967070935) (lf 3375425)) (node (lf 7315267629) (lf 1486230763086635018) (lf 1639378441399271468) (lf 3359091)))) (node (node (node (node (lf 13355835527) (lf 3441021) (lf 13355835527) (lf 13355835527)) (lf 11409866894) (lf 14832738507) (lf 111225898279995991999184976)) (node (node (lf 1812127763) (lf 1523770) (lf 1812127763) (lf 1812127763)) (lf 34638441930803) (lf 1089990970954121427) (lf 13872528070709319761976)) (node (lf 119309428007061) (lf 138001260109979) (lf 12765570287955624935450) (lf 3482023)) (node (lf 1368103) (lf 47834058006599) (lf 61029942616135) (lf 3440975))) (node (node (node (lf 5033385995) (lf 117657408552976) (lf 5033385995) (lf 5033385995)) (lf 16174817457) (lf 114912858300615) (lf 1666395641519816786)) (node (node (lf 29139004497941) (lf 126457662455886) (lf 29139004497941) (lf 29139004497941)) (lf 100617260679318) (lf 14832836821) (lf 16846119099)) (node (lf 120407060603027) (lf 68723570810909) (lf 6241869901) (lf 3375389)) (node (lf 3288670247) (lf 963883583378350214) (lf 66528037642343) (lf 3539291))) (node (node (node (lf 918820095555379338) (lf 1245208) (lf 918820095555379338) (lf 918820095555379338)) (lf 102816619602099) (lf 5436416017) (lf 9224471048769685307570)) (node (node (lf 47830433718279) (lf 133055537627226) (lf 47830433718279) (lf 47830433718279)) (lf 106115288719541) (lf 999917878962176198) (lf 1139548161054572732)) (node (lf 10478164998020038606860) (lf 139100905971869) (lf 1135028616763703500) (lf 3162419)) (node (lf 1400875) (lf 15638012103) (lf 136905372803273) (lf 3506535))) (node (node (node (lf 1171591) (lf 138548935098396) (lf 1171591) (lf 1171591)) (lf 7852171315) (lf 63228026200147) (lf 139104664576213)) (node (node (lf 12282159239) (lf 138554706460786) (lf 12282159239) (lf 12282159239)) (lf 9150449853405433594024) (lf 136903762043093) (lf 8658034801)) (node (lf 1286289) (lf 11806492703664705601584) (lf 1827031) (lf 3506497)) (node (lf 11611234445) (lf 120410282221707) (lf 139104127393965) (lf 3539315))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1824481c56f0871 0x182445f490588aa 0xf8c1cd49078c0e 0x11341ed84489213) (w 0x1f6641387d89217 0x16fc486c4fd10b9 0x24464138776921f 0x244e47c84fd10c1)) (q (w 0x23aa3c0c7230f01 0x203c406490d921a 0x1a6c48bc77b122b 0x203c3f749198702) (w 0x145248dc625101a 0x14141cd491d87c6 0x247e40787c68a0b 0x248e2c68921901a))) (q (q (w 0x16fc34c49258d3a 0x1c9441286f0924f 0x24a641388088e4b 0x203638e880d0d39) (w 0x2092495c8270f85 0x1bc43e1892d904e 0x2022498c58d125f 0x209c3b549338fb2)) (q (w 0x210a49ac7c30ed7 0x1f7249bc8e708c2 0x24b440447dd8e3e 0x1d8249cc6f1125b) (w 0xb0415d49299252 0x24f61f285ea9277 0x112a49fc1d10bd5 0x12c00549418036)))) (q (q (q (w 0x112c20e89089287 0x1194234839a928b 0x251e390881088d3 0x17dc3c388070fcd) (w 0x1f3439647878726 0x118448d89268e5b 0x246e2df8607045a 0x252607a81b30579)) (q (w 0x252e46e854310f1 0x16324a6c82f0de1 0xdc4440494f88c2 0x15b4465495186de) (w 0x251422649538ad6 0x150c0be8870928b 0x13b427e88cb10b2 0x2a4aac58d0b16))) (q (q (w 0x20543af495784de 0x65412e87470ebf 0x2566081817a84bb 0x17a24adc2cb054d) (w 0xdea4aec3df0b5e 0xa54349495f866a 0x18d4213863092c3 0xf6c1f184e292c7)) (q (w 0xf04231839a92cb 0xa24138496787b6 0x7f410086dc92d3 0x25b63b5877692d7) (w 0x1ccc38a874d0329 0x1d360da85b48e67 0x78e386875703c5 0x196a3abc5070d61))))) (q (q (q (q (w 0x1e241c9496f8cf2 0x7ac00547158e2a 0xc9c19482690f13 0x206c40e87c492e3) (w 0x25d603c800a92e7 0xdfa4bbc0851109 0x1f343e5497986de 0x162c4bec77f12f7)) (q (w 0x1e863f987a092ff 0x6723d1c7cd0f45 0x1c743b1498186ae 0x206c40e87788e3b) (w 0x1ed641387b48ec7 0x1c843b849838f86 0x1db640e876c930b 0x20624c2c9850f79))) (q (q (w 0x25fc1bf49878f6a 0x262e09b800a9313 0x1d1a399c7330185 0x1e320f1c19503c6) (w 0x1d441c9898d8e36 0x26461db8446931f 0x1bc24c9c4990015 0x1404282482b9056)) (q (w 0x14160da82188a03 0x2656386879507ed 0x2a4cbc0851179 0x52c005499980f6) (w 0x1d824cec1471337 0x251c34e499f904e 0x268648b869c928f 0xaac4d1c99f0eed)))) (q (q (q (w 0x269e128830c934b 0x1eb24d4c7210ec9 0x209c3d449ab901e 0x1ec24d7c809135b) (w 0x26ac3cf4947928e 0x221c16588d49363 0x6d415f49b39156 0x26de2aa839a936b)) (q (w 0x26e644384ed1121 0x206a4ddc9ad0f85 0x141c35649bd903a 0x27060e8819c937f) (w 0x162a4e1c2ef0575 0x672390c7210f96 0x6724e2c343046e 0x21410d49c78462))) (q (q (w 0x272e3c283929393 0x1c6e0ca871b0ea1 0x1d461c982830f1a 0x5244e6c1450015) (w 0x274633c86ac939f 0xe344e9c237138d 0x1ac433e89c093ab 0xd0c0ce49c18d5a)) (q (w 0x1c443a4819493af 0x1d261a483268e23 0xca419186bd04e9 0x276e4be837e93b3) (w 0x22624eec14d02f5 0x126427049df8ada 0x278e20f840293c3 0x5244f2c07902f5)))))) (q (q (q (q (q (w 0x22a24f4c00b13cf 0xdc44bb49eb810a 0x273c0bd497793d6 0x2142c0817a93d7) (w 0x27be35b86f493db 0xe324f8c0b30015 0x100400549f3847e 0x27de026800a93eb)) (q (w 0x2a4fcc2690015 0x2c44fa49fb828e 0x27fe2b6858a93fb 0x1f0c500c8270f35) (w 0x1eda502c43d1407 0x281e3d587b7903a 0x282647685d511f5 0x672505c6790d51))) (q (q (w 0x17642dc4a0d8352 0x7444ae4a0f835a 0x284610e844b12bb 0x87a509c1b50b71) (w 0xf0c0288a15836a 0x285e03e844b0892 0x2866474848511b1 0x286e19a833310fd)) (q (w 0x1bc41bf89111049 0x21d250ec33d1223 0x87a50fc89d0666 0xcf447a4a2183d6) (w 0x16fc2d44a2390ee 0x34e14680d2944b 0x1f4513c1eb0435 0x28ae4b386349453)))) (q (q (q (w 0x28b62ae836102cd 0x18cc31883e50bd1 0x28c630388ee945f 0x28ce147864704ed) (w 0x28d60d482370439 0x23e2417c7cd105d 0xc9251bc7050e02 0xaea51cc34304be)) (q (w 0x28f60758a3b84d2 0x28fe1f183e90c69 0x11341f1841d08ed 0x1c7c3f84a418896) (w 0xe5c1cc84769487 0x291e1dd844a948b 0xc0618281990601 0xc160cb819b0605))) (q (q (w 0xc9419480b304e9 0x1fee40787fa9493 0x1fda525c41d0809 0x29363bb87f7904e) (w 0x18c4527c4270c09 0x294e0ec8a518c6a 0x109c52ac5e90c69 0x295e5178605072a)) (q (w 0x278e29a89e30a71 0x15b44674a59810a 0x29763b1837c94b7 0x266252fc9210b1d) (w 0x202434f4a618102 0x29962b788c094c7 0x404533c0fb0015 0x29ae08088ce94d3))))) (q (q (q (q (w 0x29b61448291064d 0x672405c9bd1015 0x87410f81e503a6 0x29c640a870a94df) (w 0x29ce0ca80030e8e 0x1a7253ac6670d39 0x20743fc4a7789fa 0x23cc16588b08ff3)) (q (w 0x1c34385800294f3 0x1c361ed83c28e17 0x3fc53dc0f90015 0x2036406881e94fb) (w 0x190a53fc0230895 0x24a434f4a818cca 0x1c342244a838556 0x1004542c44d0e1b))) (q (q (w 0x2a260fd81ec950f 0x159a545c21f043a 0xb2c4324a8d8972 0xdac1c64a8f8592) (w 0x664549c2491523 0x53429a4a95832e 0x2a66233839a952f 0x29da391c7230ee5)) (q (w 0x13f452f8773859e 0x29de06b817a94bf 0x163c54dc9210d3d 0x1c7e38f877c8b1f) (w 0x1df60cf81df043d 0x1b7a38fc71f0fe1 0x26da3f8c663065a 0x8c00549b78aa2)))) (q (q (q (w 0x2a7e260868e953b 0x2a860fe82030435 0x1a3a551c1cb0435 0x2a9637086db0532) (w 0x2162553c2590619 0xa744d982cf030a 0x2aa625d84a29367 0x9d2555c2e50719)) (q (w 0x18ac3014aad851e 0x3bc074800a8c57 0x2ac6391830a955f 0x18d2559c9b70a6d) (w 0x13143704ab58442 0x1e1440a87a4956f 0x11842df858e8f4b 0x1e5640a87948b1f))) (q (q (w 0x238255cc6651191 0x1fc00549fb93f6 0x2af62de85b69577 0x22da55fc3490dbd) (w 0x840bd4ac1859e 0x130c06a4ac38102 0xf02562c0b90526 0x13942708ac787ba)) (q (w 0x1aec24b85389593 0x1f6e40787da9597 0x1392566c3b70899 0xe6a567c021004a) (w 0x25942708ad1897e 0x2142244ad3884a 0x2b5e1d8844695ab 0x17a256cc19b049d))))))) (q (q (q (q (q (q (w 0x2b6e317863303aa 0x139256ec20306c5 0x65c1834adf8772 0x2b8e25c839a95c3) (w 0x1aa435882950d21 0x2b9e279869c95cb 0x1b6c36f82090c05 0x2bae0fe821695d3)) (q (w 0x1aa435681d90bcd 0x74c0ea86b095db 0x87410f81e7049e 0x2bc6042844c95df) (w 0xe4c0018a710f09 0x2f4016802914e3 0x2bce08781110182 0x94e129825714e5))) (q (q (w 0x1b6412bc2990d25 0x2bde13582be95eb 0xcaa57cc5bd0d55 0x263c0ca4afb84d6) (w 0x232c0968870931f 0x1bec38488b895fb 0x2c061ee83be95ff 0x15924edc9db0b11)) (q (w 0x1fd22b1c5630732 0x131432b45658f9a 0x2c1624985351607 0x2c1e35481d90d59) (w 0x2c2629c841f0a69 0x2c2e35e826b0cc1 0xaea586c2df13a5 0x24b434e4b0f84c2)))) (q (q (q (w 0x2c46332892d8de2 0x20a2589c92f0b11 0x1bc428d8b158f6e 0x2c5e2b586fb0a82) (w 0x2c661f883f514e1 0x2c6e1f283db0b71 0x2c7637e833d06f9 0x2c7e147864d0d1d)) (q (w 0x268638189a106f9 0xc9a590c42b0c09 0x12144434b23829a 0x2c962bd857f1112) (w 0x1612593c2490c61 0x182422a843b1406 0x641f080329653 0x175431a401983ae))) (q (q (w 0x13544dd858c83af 0x121c23d8a709657 0x8842de863488f7 0x2cb616c83810d3e) (w 0x18d431782071641 0x2cc60f3819c965f 0x2cce0db81ad0016 0x28fc31885fd0735)) (q (w 0xa3c14c8324966b 0x13f4491869e966f 0x1bd259cc5bf1247 0x1ad436d4b3b8d7a) (w 0x15f41db84e4967b 0x2a8e551821e967f 0x2d0602780470891 0x2d0e28e89830b11))))) (q (q (q (q (w 0xfdc38c87750f2d 0x15943e54b458006 0x2d1e13586588acb 0x2d262c68a030871) (w 0x16224d4c9a90f61 0x187a3d6c7ad123e 0x17642da491f88aa 0x114c2c64b4b8362)) (q (w 0x1f542ca85a4969b 0x1bc441787b0969f 0x2d4641486f0905f 0x2c4a5a9c54f1625) (w 0x20744144b558a82 0x1b1c40dc6f11036 0x1e363c683929053 0x1b323b0c92b0ec1))) (q (q (w 0x189c35447638ec6 0x2d660708b2a96af 0x2096412892b0b09 0x20c23d8c7cd0f61) (w 0x1bc4188892b8e46 0x1f3c3c08b1c96b7 0x1d9e3c18766963b 0x2d7637882a91062)) (q (w 0x13825afc0e1059e 0x111a5b0c4df0046 0xc325b1c449003e 0x15942c24b65866e) (w 0xf0426f4b678c3e 0x2d8c1e14b6996c2 0x260c2c54b63888e 0x1f4440a878496d7)))) (q (q (q (w 0x26ac26947858726 0x2c415d4b6d8f8e 0x16d40e686b096df 0x6c42da4b718bba) (w 0x19625bac5dd16e7 0xefa5bbc67d04c6 0x2de62d985b5004a 0x16ea5bdc3bb0b75)) (q (w 0x1aa249fc5b3127e 0x19e459e4b7d8baa 0x17043e08b4e96ff 0x3c001847b0e2e) (w 0x133c26a83f5090e 0x1e6c3d48905087a 0x1f0c3e688270fbe 0xe9c2b685850f96))) (q (q (w 0x7442f3479b88aa 0x1f2e33186ca8f53 0x2d3e33e82630cb5 0x2e0626a89bb0b09) (w 0x1a4a3c5c78b0725 0x2e0e32b8661051e 0x26361c9898d0ea9 0x1a623c3c1f70f0d)) (q (w 0x7042e94b859242 0x1bc22e9c5a50b56 0x1e941c94825904a 0x1e96502858c8727) (w 0x1ef2502c5090d59 0x54429c47bd8f9a 0x24ae49586f0970f 0x1622265c0cb0995)))))) (q (q (q (q (q (w 0x24ac1864b1d963a 0x2e26196838c9257 0x2c563788b150a39 0x137a5c5c5bd0c61) (w 0x17543174b8d876e 0x2e461ce843c971f 0x2e4e15d80210571 0x34a5cac2e90d59)) (q (w 0x15dc56540d38152 0x2e5e2c08ad49597 0x2bc24c8c57d1321 0x131457a4af18b02) (w 0x249e37f892695eb 0x2b7a02ec05d1459 0x16045614a2d8afa 0x1dce38087729587))) (q (q (w 0x257a4a7c705129d 0xdc44ad495f86de 0x26ce4d988d492b7 0x246a56fc6bb1609) (w 0x1c14594491b8e06 0x254e4a98954960b 0x2caa4aac70114bd 0x1c244ed4a5f8ada)) (q (w 0x2ca62b78b4893b7 0x2e02595c56b16a9 0x1c145b34b498ada 0x2d0e2b58b4296ab) (w 0x2ce250ec6fd1439 0x13bc5ac4b398e02 0x2bbe03c8aee96b3 0xa2c7c7050b1d)))) (q (q (q (w 0x1c6400147178e2e 0x1c3e38780028e33 0x5a001c7130005 0x1ca402040178e4e) (w 0x1c4e3a381948083 0x652393c74b0329 0x1e4c1ec41958e9e 0x106e3cc841a87b3)) (q (w 0x1bc2394c8310de1 0x20743a046f1905a 0x5e40780168e83 0x106a1ecc80f07b1) (w 0x209c020441b8fe6 0x1ce63e687388083 0x1cba3a1c7cd0e85 0x1e0c39d472f8f06))) (q (q (w 0x1d163c187448e77 0x1e3a3a3c8150fa1 0x20543a9474b902a 0x1c3e40b870e8e9f) (w 0xa3a9c8070fa5 0x201c3934003900e 0x1c5e3e087168e4f 0x1d523c1c7c10f15)) (q (w 0x1dd43ad47558eea 0x1c663ba87188eb7 0x18aa3bac4bb163d 0x1bf44af462b884e) (w 0x1e3e2b78b048f17 0x285a3c9c70112a5 0x1bec5954799800a 0x81c0cb8a548f83))))) (q (q (q (q (w 0x2d923e6cadb0c0a 0xac44b447d1825a 0x1fce199837c8fa7 0x263a403c42b0c65) (w 0x1dda2e3c5c50b8e 0xffc29b480f8e4a 0x1a744d784d287ff 0x205e25c8b02902b)) (q (w 0x207632c84bb0cc1 0x111c413c04b0809 0x81c302482d8896 0xc9a418c62f0c6a) (w 0xcec38d49538272 0x1b344c3851e8677 0x257e19b8545025a 0x2d424d7c67b16f9))) (q (q (w 0x1d8c1bf4a178f6e 0x2c0e05884a094ab 0xe02582c0b70941 0x245c34f4b1f901e) (w 0x11e432d4b2b8702 0x54a5b3c25116cb 0x3e415d4b81800e 0x16b415c4b9984da)) (q (w 0xba45cc4b9b8d56 0x2e7e2ea8b2e973b 0x295249dc2511275 0x18bc31a85ed0442) (w 0xd243704a558baa 0x2e261608b889743 0x2a5d1c47909a5 0x2a5d2c0fd020a)))) (q (q (q (w 0x11e429a4ba7877a 0x2eae1de84e49753 0x182c03483ab0879 0x2eb63c0837c8757) (w 0x20525d7c8190d95 0xbdc0ce481581c2 0x112a5d9c2f31763 0x101402580050786)) (q (w 0x3842694bb596c6 0x2ee600e800a976f 0x67240ac2cf1029 0xe7c58c4bbb8492) (w 0x1fc434e4bbd8752 0x26b43c0880906fa 0x1e0c3f44bbf8f66 0x2f060fc87e98bea))) (q (q (w 0x173e38887e10b9d 0x2f0e2f885ef131d 0x2de25e2c68515d1 0x11e42704bc78baa) (w 0xe0438f86249793 0x2f2e1ce84e48e3f 0x16d25e6c2030339 0x20925e7c5bd033e)) (q (w 0x1382412c60908aa 0xe6a5e8c57f01e6 0x6722adc55b0aba 0x12925e9c24b048a) (w 0x2f5627184df0162 0xed45ebc5d70b65 0x2f6e1da85b297b3 0x2f761ef83db0c5d)))))))) (q (q (q (q (q (q (q (w 0x2f7e31983e50c61 0x18d25f0c0f309c5 0xa1433a424d849a 0x19625f1c6990d3e) (w 0x6c415e4be58d02 0x1044205843897cf 0xec007871897d3 0x20c25f5c43d0872)) (q (w 0x122a5f6c3950bae 0x2fbe26784d50142 0x2842458beb0f4d 0x100a050c4cf09aa) (w 0x98c0ce448b8842 0x2fc60e5819c8f4f 0xfe25f9c0b10015 0x2fd621e84390076))) (q (q (w 0x1e1a5d5c1051755 0x16fc30f8625082e 0x1f9638d87e48f0f 0x1b2c5fbc9730b11) (w 0xdf44be858897f3 0x2ff606b84d297f7 0x16d25ffc0d30245 0xca2600c5bb07be)) (q (w 0x2db42c44c038692 0x301619989da96db 0x9d2603c44f0c5d 0x302619583290516) (w 0xe02605c1cd0339 0x2cc15d4c0d8eee 0x196c09289a6981f 0x25e24d3c6bb0a6a)))) (q (q (q (w 0x18da407c335101e 0xe9c2674c118bda 0x1a5e34b86ca9827 0x2f5260ac5ef0c3d) (w 0x2f5260bc39707b6 0x190a60cc397076a 0x100c29b4c1b88f2 0x307e1488c0a983b)) (q (w 0xdf2610c3510339 0xe6a3f8c92d0fe2 0x1aaa2abc5570aa6 0xdf436582c10cc6) (w 0x1f3c3e28781137a 0x175452a844f0b16 0x2fd43ca89ca94ab 0x1c86390894c9847))) (q (q (w 0x1b32612c2e90719 0xcdc2c58c2792e6 0x17e436d4c298a9e 0xaf414482769857) (w 0x3fc0dc8c2d857e 0x30be27386ac8373 0x2e42618c2c10701 0x2e460bd84e300ca)) (q (w 0xe6a619c2c10d55 0x13fc1cd4c358bbe 0x176c2d94c378a06 0x2f6e2ed8bda9873) (w 0x30ee2d983dd16f1 0x142e28585090735 0x242261ec4c515c9 0x2b92484c4bf084a))))) (q (q (q (q (w 0xdf261fc3970bbe 0xcd44bc4c41866a 0x1a1c17186aa9887 0x311e1a686de988b) (w 0xf945724c498d0e 0x1c643cb4c4b872e 0x20ac3fd863e989b 0x314613482be989f)) (q (w 0xc9a629c2e30d59 0x1a4262ac34b04be 0xd843704c578532 0x316e176819c98b3) (w 0x67262ec2ed0d61 0xcd44ed4c5f8d0e 0x16244c1851e93b7 0x318e227863498c3))) (q (q (w 0x2c62632c0231601 0x12146094c6781c6 0x20be305882f1827 0x1b2a629c67d18a5) (w 0xcd452a4a5d94ba 0x2fb61f18bec94ab 0x162a634c2090dbd 0x10842984c6b8aca)) (q (w 0x15545bf4c6d8856 0x15dc6368c368aab 0xe6a636c6bb092e 0xbbc3564c6f884a) (w 0x31ce135832698e3 0x31d633e82670cb5 0x155661b8c6d0aa9 0xfe23c2c7850b29)))) (q (q (q (w 0x3c1c8847d189a 0x10f405084cf0076 0x1f0c50089ad120a 0xee22a85851692) (w 0x1962050c5fb0db9 0xe321c8c657160a 0x1d1c38943f9868a 0x2dc005447d8b2a)) (q (w 0x31360ea85e6960b 0x1b6a636c3b70b65 0xe3c1d74c779212 0x27c38c8b450f22) (w 0x146c28e8015007e 0x16ea04fc4d3099e 0x6fc4c7438f8b32 0x1a2634486ac8f23))) (q (q (w 0x25061dc894109c5 0x2bb61cb868515d9 0x19da5a2c4bb0735 0x164c31f864504fe) (w 0x2ede2778bb698f3 0x162a5e2cbc50735 0x250c2254c7b88c2 0x31f605783269287)) (q (w 0x188a63fc299064d 0x541d74c818aca 0x27a1d7c4d3099e 0xec45ea409f890a) (w 0x1242244c83872e 0x1a7c30a8380990b 0x321e4d684ce8c2b 0x1622644c6650d95)))))) (q (q (q (q (q (w 0xd6c4c049219242 0x322e1cb85609303 0x323611282290e35 0x972647c63d0551) (w 0x200c339425d84fa 0x35c5d14c918f06 0x126c07e84e09747 0x325633d86569927)) (q (w 0x264464bc4210c5d 0x2a6264cc4630baa 0x119c56b4a9988c6 0x326e24d84e095af) (w 0x112a64ec1d30c69 0x209e1db8991104e 0x20b264fcc110d99 0xa2c1384ca18762))) (q (q (w 0x325e64b88309947 0x20c2652c26f0655 0xe5435d882d07be 0x1ed404f4ca788ce) (w 0x27e2c487c3135a 0x1632654c7831005 0x32b630f8cab8aca 0x31b2657c4ed0b19)) (q (w 0xeec2dc4cb18baa 0x32d625b84a49967 0x15f427180b11719 0x2b459f4cb7876e) (w 0xfa449f4cb9816a 0x2e142c64cbb8b66 0x32f63d887fc970b 0x67265fc0290219)))) (q (q (q (w 0xbec3584cc18bf6 0xecc61c4cc38bba 0x3316213839a9873 0x180a663c2d30e35) (w 0x18741c04cc98732 0x24543bb858d0d3e 0x2534415872512f6 0x332e2b286248c3b)) (q (w 0x333e2308ccd929e 0x2f82668c48509a5 0x12142674be18a02 0x335633289a099a7) (w 0x281e28d8a0709ad 0x1ab266bc6b90de9 0x1a1c36f4cd98d0e 0x33764c1858699b7))) (q (q (w 0x18ba66fc723061d 0x2eca670c39b0856 0x17542d94ce38bf6 0x339e17b86b099cb) (w 0x309e2a78c270b11 0x1aac674c4c10d21 0x1184640894e99d7 0x33b62a78bf89903)) (q (w 0x1904241829f04b5 0x1f5c3af85930c7e 0x96e5e1871b0e26 0x2f0a241c80d0d95) (w 0x96a336c66f0cda 0xcfc19b85cb0b92 0x1a7434c89270682 0x1ba433286cb0d8e))))) (q (q (q (q (w 0x1f144de87c30fee 0x1a7a12dc7c7122a 0x1d7e37485cb05b6 0x2fca406c12d0a39) (w 0xa2c5f84cef8042 0x276e2a089da97e3 0x12cc141809d0e65 0x14740e181f50216)) (q (w 0xdf44bc815f02ba 0x1f0c3c087450f6a 0x1d42085c3330f9e 0x70c0fa84150966) (w 0x2c720fac15f02ba 0xb6444844158a9e 0x1cce07988508967 0x1d462a0897f1885))) (q (q (w 0x22444dc84fd0e65 0x25fe19b86cc8e67 0xee427184b71289 0x1d8c62149b9945a) (w 0x13f416c8bfa963b 0x33c61a5819c97f7 0xce41be4cf3869e 0x150c6024cf585a6)) (q (w 0xcbc168837c980b 0xca4145832a85a3 0x2a84145819c99ef 0x33ee2a18b4299f3) (w 0x33f626084b70cad 0x87267fc0710439 0x8d410d4d018c5a 0x51c074817a9a07)))) (q (q (q (w 0x341e03e844c9a0b 0x87a684c4b70941 0x1b7a685caa30376 0x15042c24d0d8516) (w 0x862372c6eb0dca 0x6b42da46eb83da 0x344648a86989a1f 0xf0a689c0850895)) (q (w 0x2c44f14d158046 0x2c0e25b8b029a2f 0x146a68cc9ad14c5 0x144a68dc5891306) (w 0x2f8a288c511072e 0xf643e345139952 0xc9a1ecc02d0b1a 0x24cc2d44be384de))) (q (q (w 0x32a62df89338d3e 0x6ea68ec60705b2 0x6b410c4d1f83a2 0x348e1a289d69a43) (w 0x349619480b30649 0xe6a693c2030c65 0x26dc29a43b38766 0x30f43544d298d6e)) (q (w 0x34ae12c8640987b 0x34b626f8cef09c5 0x16ec2de819f1505 0x165c3304d2f8b66) (w 0x65c11a8a2e9a63 0x2e1e35f8b869a67 0x34d631a896308e1 0x5ea69bc41d08e1))))))) (q (q (q (q (q (q (w 0xdb269cc0fb028e 0xe0269dc2030516 0x32d42714d3d934a 0x34fe057800a996b) (w 0x14e429b84b918dd 0x140108a8a98df 0x6ec0cb81ec9a83 0x9c26a1ca8b1a16)) (q (w 0x35163308657051e 0x292e5788a4b0895 0x6726a3c2e90321 0xe2c0c84d498402) (w 0x35360268a8a9a97 0x2b224d2c9a506f9 0x125c3304d4f8932 0x195c14786609aa3))) (q (q (w 0x9c43304d53892e 0x30226a9c4971aa6 0x6cc5454c0983d6 0x355e0da82bc9aab) (w 0x128c6acc4250a65 0x16d43168a4508ee 0x1aec10e8599012e 0xf6c1e18c6f036a)) (q (w 0x2c2008af1172e 0x5ec08180f901fe 0x356e53280850ad2 0x11dc11f85570321) (w 0x3cc26e8533084a 0x5ec10e809714b6 0x2e5c1ed80850ad2 0x3576532840115e2)))) (q (q (q (w 0x1bbc3738a8f1349 0x357e50d889e934b 0xe34458888d134a 0x1adc2ab8c3d06d6) (w 0x79c1078199039a 0x6ec29c8b870a66 0x137426d8d0b1a3e 0x35c0798acb076e)) (q (w 0xf6c042856902f6 0x67c2008af1172e 0x286c3328a5c934b 0x235c2a788d51366) (w 0x22c435889df11a6 0x1afc35d86b710e2 0x61408c81170b5e 0x41c1e18c6f02fa))) (q (q (w 0xf6c6ae89a5110e 0x242008af1172e 0x5ec2b686ef0dce 0x356c53280850ad2) (w 0x296c69c800a8dcf 0x299404285690dce 0x15b42b4817b14d6 0x2bc22b4ca65010a)) (q (w 0x296c1dc8a2d0a5a 0x52c0a3800b1a82 0x29940428569029a 0x21408089b88ad3) (w 0x145404c8d468dcf 0xe6421181210032 0x350c2028a890576 0x18c2211c3b1087e))))) (q (q (q (q (w 0x4846a549a58402 0x277e11f81909367 0x11241db80511a15 0x15a446d4a2d8896) (w 0xb2469e45698ad6 0x29962df88e094b7 0xca4195834304e9 0xfa42dc4a6b8d7e)) (q (w 0x2b2e1db85ba9513 0x113422483db18dd 0x31be35d8d52987b 0x1bd269eccb509c9) (w 0x10ac2b04d418d6a 0x190a6a1c6df0dba 0x61c4224d4784b2 0x354e21284769a97))) (q (q (w 0xa9a6adc7f90c85 0x90c1fc4d5d84b2 0xfa41ef84e29ac3 0x1b6636c8c569ac7) (w 0x1394270801f158d 0x7400f85ba958f 0x359e332869a9acb 0x32826b4c6bf0651)) (q (w 0x5ea650c39512ca 0x14da6b5c1470162 0x2e1e5c384a30972 0x35b60028009020d) (w 0x34fa6b7ca7d02f5 0x35c615e82b901fe 0x34a2405c80b0d91 0x112a6b9c39b0926)))) (q (q (q (w 0x35d6233883107be 0xf0a6bbc5d50b69 0x13f42414d7988ce 0x20452344838cca) (w 0x17fe2ff86e0948f 0x18cc6bdc2090339 0x35fe20f84049afb 0x16d46c0c6390b31)) (q (w 0xf7c1e14d83833e 0x361e1ee83c29b0b 0x15602a805714e5 0x15e09480bd02b9) (w 0x10f26c4c5df0c5d 0x115441e4d8b874e 0x363e22c86249b1b 0x32b638284551959))) (q (q (w 0x364638284550b19 0x1622656c6091959 0x74c3554d938a9e 0x247e382891e9b2b) (w 0x365e1f183e50d5d 0x2ac619a8ab10e51 0x1ba42a18b6b0a3d 0x1ae45d04d998dde)) (q (w 0x366e0fe81ec9743 0x36760a686bf0655 0x367e44d83731111 0x86c10c80471771) (w 0x36862428b429773 0x2aea6d1c3450339 0x369e5508da580f2 0xca26d4c1e50339)))))) (q (q (q (q (q (w 0x34945dc4dab8f12 0x36be0f28dad8652 0x2ee2405c80b0d35 0x6144584db1846a) (w 0x6cc07a82be9b67 0x196440e896081eb 0x36de18c82189b6b 0x36e6074814502f5)) (q (w 0x36ee0bd86f3064d 0x86410e81e71575 0x13b44554dbd846a 0x2f426e0c57f1b7f) (w 0x248434e4dc38242 0x371e60083be9b8b 0x372645783a71155 0x160445583a71151))) (q (q (w 0xa441924dcb8afe 0x74c0e682189b9b 0x37462a18c6a9b9f 0x29226a6cd4d043d) (w 0x12e42504dd386a2 0x2ade55b868e9bab 0x22726ebc0b3057d 0xe741d385bd1426)) (q (w 0x280448a843d0d3e 0x13b42c687c30f8e 0x2f4444b84571132 0x48403280851072) (w 0x1bb4374817b0306 0xbbc45282c10dde 0x2ef26eccdb306de 0x245421e843b14ea)))) (q (q (q (w 0x16343e187c71402 0x194039883908ae 0x225c44d84ed1516 0x15fc2c0857b1132) (w 0x2dc45288a31bb2 0x1bb4374826904da 0x36cc1b782c10dde 0x2ef604d800905de)) (q (w 0xafa6eccda90655 0x115c4614bbd977a 0x25ec1c1858b045a 0x1b2c41188210f02) (w 0x21ca1c1c6ef0dd2 0x19941c1854f0a82 0x211447a88f311e2 0xcb41b682091a66))) (q (q (w 0x60c10a80850646 0x1afc35e817b02fa 0xe0e6ec86f30d72 0x34ca410c3a7190d) (w 0xdbc44f4c878bf6 0x6d41c18db31bb3 0x6141608bbd055e 0xbac17782e11b66)) (q (w 0x150c2c788a08707 0x226c435823509da 0x15ec0be821b1132 0x60c0bd88390afe) (w 0x2a2a2c7c07903ce 0x376e0d98bbd80fe 0x285444e4ddd8016 0x377403c81e70b1e))))) (q (q (q (q (w 0xca22c7c8a5033a 0x6746eec1e51542 0xbac170817b0de6 0xdbc160858f1b4a) (w 0xbac17782e11b66 0x1afc29b43838706 0x36cc1b8888c8b1f 0x6721c1c3831bbf)) (q (w 0x45c1c14de185f6 0x37361448dcc8707 0x378e0e981cd042d 0x230a346cab70d19) (w 0x21fa55bc45708c2 0x87a6f2c5410a86 0x37a66ef8de78366 0x227a6f5c149113d))) (q (q (w 0x37ac0058ded828a 0x150c63586249bd7 0x21ac44d85bf08c2 0x2294450889d1072) (w 0x1ba40a28135028e 0x31ae1b786ef0dda 0x18944358dd11135 0x16fc23081370296)) (q (w 0x228444e88390016 0x1bbc37686e9114a 0x37aa635cc6b06de 0xe0c6d9836f1bd2) (w 0xdbc6f683829ba3 0x1fc03c800b1b66 0xb840ce43839ba2 0xe0a6f4c2eb1ba3)))) (q (q (q (w 0x377c17082eb1b52 0xe0e6d9836f113e 0x5f46e1849702a5 0xb8400380f504ee) (w 0x2cc10a82be9b67 0x2e5a6e1c1030016 0x14542118ddf948a 0x83c0e682e9145e)) (q (w 0x40c15f81b50782 0x108e0c8820107ba 0x2641838465186d 0x66c0ff8423030e) (w 0xf041078019039a 0xf7408182bf036a 0x13840a3813503da 0x2cc6e180b509ca))) (q (q (w 0x15fc08183830016 0x7fe12089b28033 0xb8c4528d1d1142 0xdbc429889d033a) (w 0x67c09a83830dd2 0x6d41ce84e7039a 0x139427080b3057e 0x108e081857f016a)) (q (w 0x22ca0ffc1ff09c1 0xb8c45b81ff1952 0x1ba421188af033a 0x67c09a82c10dda) (w 0xe7427084e7039a 0xafc0da80b509ca 0x15fc081838b0166 0x7fc119819083ff))))))))) (q (q (q (q (q (q (q (q (w 0x4d41c1821b0716 0x163200cc0190016 0x1bbc374894f1b1a 0x108e0da8ac683ff) (w 0x33ea00cc16b0031 0x376445844658dd2 0x32a62df8cac9367 0x21f443a887910de)) (q (w 0x237465488d89b1b 0x363423288e1117a 0x11544634ca98dde 0x1f0c2d4858b0b7e) (w 0x14743dd87b50fba 0x370e37786ed0dd2 0x376643e84fd109d 0x216a6e1c5431b85))) (q (q (w 0x86a6f6c8e109fa 0x11c4d9838b009a 0x2e5c56440198032 0x26ce081857f036a) (w 0x17a26f7c4591671 0x16642da4df19ac6 0x1ba422b87a49be7 0x22c23d2c6ef0dda)) (q (w 0x29942d44df58302 0x376448689130a86 0x37d40c882e90c6a 0x28043ed87c30b16) (w 0x115c3d28b910f3e 0xe0c37786ed0dd2 0xe7424c895900ca 0x2dc15f819f09c6)))) (q (q (q (w 0x2996081857f09c2 0x2adc4638b391185 0x215c45f82e90c6a 0xb043778a651152) (w 0x4b46e14a658706 0xba431a8835108e 0x20ec42088430302 0xf0460b8d6314ca)) (q (w 0xafc0cf81b50426 0x11e424c80b7073a 0x1cc27084e31926 0x256403c800b010a) (w 0x29961b7857f0206 0x1264420812d08c9 0x14cc3604b9188f2 0x1b8c201c4031b87))) (q (q (w 0xe6426084bf1bef 0x145437a826d0402 0x108c1ee82bf0432 0x20d40ce8b9109ca) (w 0xb7c172838b070e 0xe0c41d818105d2 0x1e4005808500e6 0xdbc2bf810312b2)) (q (w 0x6444f8a6509ce 0x12fc1008df69723 0x67410c86f50732 0xe2c1c38a9f0a2a) (w 0x1e9445482e905ca 0x2dc272839d07ba 0x6d415f828904da 0x216a6fbc4e70706))))) (q (q (q (q (w 0x265c46e88d91bde 0x32a46c6812d11c2 0x17c0ce820d0bda 0x60416f83870c6a) (w 0x17e1c182c10dde 0x22dc6f78a3f1165 0x17c42a88a9115e 0x14546f8891d072a)) (q (w 0xdbc1c182c10dde 0x124424c847909ce 0x2b1c05b82bf039a 0x17e081857f12b2) (w 0x1bd41cd805d0d81 0xb8c2818191033a 0x854109805f05d2 0x2dc05582bf039a))) (q (q (w 0x2b1c24c849b0922 0x40c03283831bee 0x256403c808500e6 0x18ca02ec36f0afe) (w 0x2e4202fc39908e2 0x1e40058a6500ba 0x227c2bf801912b2 0x74c0f68d208033)) (q (w 0xafc1448307032e 0x118459c405d836a 0x299622284e4932f 0xc1c0d98289057d) (w 0x1a9432b4b918706 0x146ed4ca989c2 0x2ef400540198032 0x22541b98882977b)))) (q (q (q (w 0xdcc446495192a2 0x6600c889f1b1b 0x1e926edc54310d5 0x138427284e7073a) (w 0x37de06e8af29bdf 0x2b226fcc04d03d9 0xa441914dfb8936 0x86c1c582fd0512)) (q (w 0x2c0f58dfd9bc6 0xe0c080810302d2 0x32d26ffcda50032 0x1af410f8acf004a) (w 0x15fc0bd814d1b9a 0x32d61b888b0959f 0x380e6a58e01911a 0x85c42282330339))) (q (q (w 0xafc144831b1bc6 0x524701800b0366 0x15fc6d28dff02f6 0xd3c0ce4dff8032) (w 0xe1c14881911c07 0xafc0e682150646 0x2b142704e0584d2 0x5ec0398844958b)) (q (w 0x15fc6ff814501f6 0x1fc0bd4dff8032 0x15fc704c1011c0f 0x126452c8d389c17) (w 0x53435f8e0b0016 0x1bd252cc1eb0afe 0xc745624d398afe 0x3ec2bf83831a72)))))) (q (q (q (q (q (w 0x640f58e0b0016 0x217c4cb88ee958b 0x28fc706c8e511e6 0xe0c16086ef0a2a) (w 0x138c5158e0c9c1f 0xc0c0ec85b51c1e 0x15fc1c182c10dde 0x38345d881909c1b)) (q (w 0x2ec607d80870706 0x3712706c2f31c01 0x19944aa4e0f8cca 0x115c2a789549c23) (w 0x217c47889558cca 0x23d4460887711e6 0x1ae45d88e0d111a 0x640f28dff0706))) (q (q (w 0x1bd410a8211010a 0x3ec0bd8215057e 0x166424880b70afe 0x382c0058ac50936) (w 0xafa562c01903d6 0xc8469c4bb18366 0x5ea562c019158a 0x3802706c57f14ce)) (q (w 0x5bc10a800b18a2 0x4e40c08e0b1c1a 0x2b1600c81eb158a 0x52403c89591bf9) (w 0x2b3c4e64dfd8afe 0xa24148832302d2 0x37f46d28de305fa 0x2b3e1c18019158a)))) (q (q (q (w 0x2b3c005807f1bcd 0xe0c00c8ac51bfa 0x1fc0d98216959f 0xa244ec4de78016) (w 0x379c10d816b0646 0x37f4567838b070e 0x2b3e1c18019158a 0x1940428def1181)) (q (w 0x3ec05b8dff02f6 0x5141c383230afe 0x379e5678019158a 0x1942bf8def12ed) (w 0x25dc2118c5092ef 0x5140bd80851bfe 0x2b3c07d857f0032 0x381417e44239bce))) (q (q (w 0x2dc19182911b9e 0x3ec0bd8de70846 0x21c5628acf028a 0x642bf83831bfe) (w 0x108e0a68d688033 0x15fc080801f02f5 0xb9416f819c92ef 0x2b3e35e8be2958b)) (q (w 0x3794439854f11c5 0x231c22b884a97c7 0x2ae655c88c49ad3 0x21226f3c66511e1) (w 0x37126f7c84d0cca 0x217a6fec6ef0dd2 0x1af469e4dff89fa 0x38160fd819c9a7b))))) (q (q (q (q (w 0x19e436e4e0d83a6 0xc8c05789d89c27 0x1eb63d68cd093b3 0x2db637786e916d9) (w 0x1fd421e83cd0c49 0x22c395872d1402 0x1bbc37686e9005a 0xfc423d472b88b2)) (q (w 0x7945d9472d87ea 0x1bd4190821e9c2b 0x1b7421586029c2f 0x2fc41954e198dbe) (w 0x386e132832297e3 0x1e92605ca6d1815 0x274c10e4e1d874e 0x2d963318b649c3f))) (q (q (w 0x22b2710c0e114bd 0x224a711c88906e2 0x196a712c8b906e2 0x389e56786bd016a) (w 0x3752714c6b91c31 0x6dc10e4e2b8a4a 0x1af46f94e2d9aca 0x6c010821c9be7)) (q (w 0x672718cd3f1c5f 0x38d611d8e33846a 0x156c21289b70ac1 0xfa43d44e37898a) (w 0x38ee35586ad1c73 0xe5c71ec7a90d61 0x38fe71d86910982 0x11ce239839508e9)))) (q (q (q (w 0xae223ac39908e1 0x81c10c4e41841e 0x11542c54e438402 0x87402481ec9c8b) (w 0x7340cb8dcf1c8f 0x16fc3104dcf83a6 0x133c4d884388c43 0x26c61a4838c8873)) (q (w 0x38de36e8e370dc1 0x1aaa724c5d50c61 0x392e34386e30522 0xf02726c46f0735) (w 0x393e2528bd5000e 0x1b7a4edc56913b5 0x30dc6844e5186be 0x39562ee85b49ca7))) (q (q (w 0x263a40ac4f31029 0xda2016c02d0056 0xfe21b3c3670336 0x107c416436985d2) (w 0x395e3798b630786 0x396637d87011201 0x396e2ad83610dc5 0x397638482c9163d)) (q (w 0x214a72fc485140d 0x2142730c8a509e6 0x34b2731c89109e6 0x1ac2732c005004a) (w 0x13bc4324e6785d2 0x13f442c4e6989da 0x193405b82769cd7 0xdbc458464d851e))))))) (q (q (q (q (q (q (w 0x179c316821a9cdb 0x6040a94e6f87ca 0x39c605a8bb9009a 0x39ce7348e6b11a9) (w 0x2cc15d8e7585d2 0x86c270804d02a6 0x6040b5816902da 0x2032738ce7109ce)) (q (w 0x21f42a1846116d6 0xf025b5c6ef0dd2 0x12941cb8a45172e 0x39ac27084e30ca6) (w 0x2e54734891316d6 0x2cc0a98a33009e 0xaec37a81b50366 0x6040b4816d057a))) (q (q (w 0x39c41c5823f09ce 0x21c73683091b1a 0x28cc5ca8e72810f 0xaec27086f50166) (w 0x194e273816902da 0x39c41c5808708f2 0x21e73683091b1a 0x193427e8b951095)) (q (w 0x20cc0b486530576 0x39c41c58087047a 0x39b46c6830909ce 0x215c27788ba810f) (w 0x28ce14782b88ca7 0x2e54270864d0575 0x13bc47088cb05d2 0x216c0b4816d09fa)))) (q (q (q (w 0x363418484e7010e 0xba446a40879cda 0x2c0d982bd0032 0x39c60b481470296) (w 0x216273bc4fd09de 0xaf400c82e91cd2 0x51c0a5800b0366 0x36340438e7702d2)) (q (w 0xf7c5b440879cda 0x1e44c94e7789be 0x40c4ac8e0b09c2 0x177c02f49938af6) (w 0x2e547338e3f0d22 0x39e6277885e80bf 0x233a73dc4ef10c5 0x21c4c98e7d9cf2))) (q (q (w 0x39d24c9c4e71b1a 0x1e45824e758032 0x256470584e10576 0x17a582c1030afe) (w 0x67436886470412 0x6d4147838d0dea 0xaec04282130352 0x17e5ca817b057a)) (q (w 0x27541c48aeb06d5 0xad414782770cf2 0x8c4550838c95d7 0x2a840ce4e7f9382) (w 0x397a740ce3f13e6 0x194c42d885d074e 0x2f8c73d86ef09de 0x2bf455b8d989d07))))) (q (q (q (q (w 0x3a0c4658871107e 0x18c225805307de 0x83c1ca8c4b0016 0xa644f9838d0f52) (w 0x6a406b8e810336 0x39fc07f8e671b0a 0x60457582b9036a 0x17c07c816f0612)) (q (w 0x2c147398b95030e 0x264c6c68e75010e 0xe324c9c4e71cda 0x1a1c37a86d1138e) (w 0x3a0e1ad819c938f 0xae40d489c71325 0x17c07c816f15d6 0x2e540c381810612))) (q (q (w 0x21c73a8b051ce6 0x264e2738d8d1cda 0x271e118835b0719 0x3a1e1478e85833a) (w 0xa3c7438e7f1d01 0x28d415e82bb036a 0x2e544c9817302e2 0x139c73a8b051ce6)) (q (w 0x21e0438e6d1b1a 0x9da4c9c0490431 0x39d615e82b9015e 0x37042768be11155) (w 0xfac1f086b1116e 0x6a40d98031072a 0x2f8607884e7057a 0x2f443568dbf116d)))) (q (q (q (w 0x48c06984bd0992 0x139c0c1817d17c2 0xe0c4a880f10576 0x21c1b78309030a) (w 0x34e03e8a2c810f 0xae24c9c9930439 0x1912516ce75062a 0x2f862428cd1197a)) (q (w 0x32f60ea81d10439 0x112a6dfc9cf12b1 0x35d26e0cd851cde 0x10144854d75872a) (w 0x260c4ff4e7f872a 0x112c1f7844f0a3e 0x15c42c0808515e2 0x27fe2f08a509307))) (q (q (w 0x28ea709c6b51c25 0x1e45134a3b81f2 0x5ec3798a6c9d03 0x5141328dba9d0f) (w 0x5ec37983289b77 0xca2744c14903d6 0x5ec379838d041e 0x36ec744800a9d17)) (q (w 0xe9c52f4e8d8686 0x13541d38a189d1f 0x38426984790cc2 0x1f0c4d688c1119e) (w 0x3a4637786e90b12 0x3a4e27386b11ce5 0x3a4c42f8e911119 0x6b40ce4e919a3e)))))) (q (q (q (q (q (w 0x165a748ce911d2b 0xc4c7488e979d2a 0xd141a4821b17c6 0x16040c081850712) (w 0x3a2c379857b0afe 0x3a340a28a3b02f6 0xe247404e8b8016 0x3a540dd4e8d9d12)) (q (w 0x37741938e87055e 0x3a460e686f302da 0xe1c74889cd02f5 0x3802745ce8d1d16) (w 0x3a2e745800b1476 0x7ac7448bf11d01 0x1bcc0b68ddd1d16 0x734743819c97e3))) (q (q (w 0x5ec3798bf11bba 0x7ac69f4bf1939e 0x24e2744c3270652 0xa6a49cc9270c0e) (w 0x1b2c05d82510cc6 0x1db44de815d061a 0x26223a0c3370e82 0xe6428749898666)) (q (w 0x18aa746c3951d17 0x1364581462b840e 0x1b6626286d89607 0x2562624c6b91891) (w 0x15f456649598afe 0x291e2c08a46959b 0x3542735c4ed1cd5 0x15f45c64d518d76)))) (q (q (q (w 0x310e37e8c42971b 0x3292682c57b1a09 0x15f456b4ca58d7a 0x247e304891e95af) (w 0x36226b5c57b1ad5 0x1bdc6444d8988ce 0x33462b88cd09913 0x305a748c1051761)) (q (w 0x15cc6094c1787c6 0x25062be89409827 0x33d2641c57d1905 0xdbc1684cf58dee) (w 0x329e3798ca685a3 0x32b2373c57d0dcd 0x1bcc69e4cad8ade 0x39163828e449a7b))) (q (q (w 0xdf26c7c6091b1d 0x15b45ac4e958e12 0x209e2be882696b3 0x20ba0dcc0070371) (w 0xdbc60245738ae6 0x34e00280d2905f 0x27fa602c57d1941 0x1bfc49c4ca1832e)) (q (w 0x2c4637b8b109273 0x2972412c7051049 0x15ac3a84a5d8dfa 0x2fee3808bfa8ea3) (w 0x281a640c7051901 0x1bec6764a078ae2 0x3a6e2c08a4a9d33 0x203a1ecc45f07b1))))) (q (q (q (q (w 0xdc452d4e9d86de 0x30f62bc8c3c94b7 0x3472558c36f1561 0x15d421c4d1d8e06) (w 0x2e163808b848873 0x2c4a72ec3711cb9 0x1c0c5df4e9f8e12 0x36462b78d90977f)) (q (w 0x1e1a596c7031659 0xdbc52a47878c0e 0x42e043810a94ab 0x1e6a04fc56b013d) (w 0x1ae4601479b8c0e 0x2ede2b68bb69807 0x320a669c57119a5 0x1afc69e45038a06))) (q (q (w 0x34f62b78e449907 0x2d62137c26f1c4d 0x15ac4174e278e12 0x34e2be80d2905f) (w 0x36fa604c0091811 0x15bc4124dbf8afe 0x30a637d8c28904b 0x3a6a3a8c7090ea1)) (q (w 0x13ec1ec4e45810a 0x3a6e37e8e9c87b3 0x2ac24dcc57d1371 0x1bdc2414ab18dfa) (w 0x397e2b88e5e8907 0x37026d9c0051b65 0x1bfc3c34dc19546 0x29563848a548f0f)))) (q (q (q (w 0x1e6a085c12d0215 0xccc488479b8e0a 0x3a8610086029d3b 0x149e02785270809) (w 0x3a8e40e86930cb1 0x251a752c1b31859 0x85a4a3ccd30cca 0x12142324d9b9b36)) (q (w 0x3aa61db8d0a9d4f 0x1bb403483a90879 0x19453b43a98dde 0x29de37487a514be) (w 0x147a755c53b0a69 0x8fc69a472d8e5a 0x15340fc898e9d5b 0x2f40ad81590a92))) (q (q (w 0x32f40ce4127824e 0x1b541ab863102b3 0x1440f6415b9542 0x36860968da09d5f) (w 0x1ba46d04eb18a86 0x145c04da1810e 0x3ace182838c9703 0x3ad601285af1a3d)) (q (w 0x309e37786e9184d 0x28d40d480790dd5 0x3ade1ab838c8dd7 0x3aee0ce8eb985be) (w 0x2132375c5fb0dd6 0x21ba75ec8c908ae 0x309a75fc83508ae 0x3af475f8ec1866e)))))))) (q (q (q (q (q (q (q (w 0x8040f64ec3810e 0x86c763c0511d8b 0x2e52764c085172e 0x1342f489590a1e) (w 0x18140f683950732 0x3b247614ecb8402 0x60431985ed0dd6 0x113c6c68309030e)) (q (w 0x3b060438ec09d87 0x3b2610c89931d89 0x674766c2df0719 0x3b0e7618e6c9d9f) (w 0x2c3a768c3a70b51 0x1f5c2ca4ed381f2 0x1f645f58c130b56 0x2d243e18a01135a))) (q (q (w 0x1bbc37686e90b0a 0x15ec4ce817a9693 0x2e5c6bc8af097d7 0x3b562de8a509af3) (w 0x1ab476bce8b08e1 0x3b2c517863317be 0x6740ad829914a2 0xe340c381710dea)) (q (w 0x28d418482b301e2 0x363410e81b51cda 0xaea0adc21b03ce 0x6741c68ecb8516) (w 0x79c0ad8ed9958a 0x363451a821b12b2 0x3094517415b9cda 0x28d410d82011542)))) (q (q (q (w 0x7b476dc21d036a 0x3634184821b02b6 0x150c396415b9cda 0x235a396c6ef025a) (w 0x37e276ec8711852 0x2dc5644df98612 0x3b7e00c82bb0016 0x363410d8edb1bf1)) (q (w 0x35e20adc15b1cda 0x3b4c081800b00a2 0x3b6c51a821b1db2 0xdac10e81b3036a) (w 0xd5c1c381811db6 0x3b6c562819d071a 0x3634184815b146a 0x5bc765415b9cda))) (q (q (w 0x56c6c682df071a 0x3a2c02f4df99cda 0x5ac0b784711dbe 0x17a4174818502e6) (w 0x8643188bdf036a 0x36346be81fd0412 0x1cc03c807f010a 0x39b46fc819d02b6)) (q (w 0x16ec328859880bf 0xefc37a81b5057e 0x3ab26becbdf1a66 0xe9c47645e98bd2) (w 0xe9c4374e8b9192 0x133c7458ec110ea 0x1ba42c687c3135a 0x2e423c80870dde))))) (q (q (q (q (w 0x17a41cb800b01aa 0x3b7476481b5055e 0xba46be85ed0dd6 0x5cc0b5816f0032) (w 0x17c1c681850302 0xc243778df9033a 0x2147368ec31b1a 0x56c039807900fe)) (q (w 0x6a40b782bc80bf 0x56c6c6805f05ca 0x11e432e405f9cda 0x11142dd415b8cc6) (w 0x1bae1e084e28bd3 0x35f60da81a9145d 0x8626fcc01b0579 0x37e469f4ead9c8e))) (q (q (w 0x264c761c2bd0572 0x369c1b54ecb843a 0x1e121b5cb9d0302 0x1b2436585ef0956) (w 0x16ac2e088b90dd2 0x26ac3ed84cf0b52 0x10f43ce879f137a 0x6445788ab074e)) (q (w 0x2e640cf81b508b2 0x369410c88a91076 0x7f4032808500e6 0xdac45983651542) (w 0x1bb433186790532 0xdbc04383090dde 0xcb431c805f1b1a 0x1cc3d2883a86d7)))) (q (q (q (w 0xbb40ce8aa100ca 0xdbc04386ab188a 0x10343cd44ab9b1a 0x150c28f8b55081b) (w 0x21c37786ed025a 0x2e646d2478588aa 0xd7c0ce81d9197a 0x16f43c2886d06c2)) (q (w 0xdac31c8dcb0956 0x15fc455805f1166 0x15ec45685811152 0xdbc6c686b50dea) (w 0x1e161718c5a8957 0x8644c98d7103fa 0x14642c2479b836a 0x26ac3e18905099e))) (q (q (w 0x1eec3dc87b50f42 0x22b422a8dcb0956 0x16042bd88ab1152 0x1ba435a86f50afe) (w 0x17c45980870dde 0xdbc6c6879b115e 0x241420686cc8957 0x1f0c3e28a01137a)) (q (w 0x1bbc37485410b0a 0xea206c3a708aa 0xee37786ed0dd2 0x14d41f784790871) (w 0x4ec01d853b0a6e 0x1034456857b0d76 0x18e404386ed074e 0x33e201dc45506de)))))) (q (q (q (q (q (w 0xaf415d8da50352 0x363400c81031732 0xd941718e3a881b 0x22a4042821d1542) (w 0x22e420688ab0076 0x1e6c45784ab06ce 0x17c1b783091166 0xee1b5832d1b1a)) (q (w 0x3b2c206c1b51c75 0x17c1b5803b05d2 0x3094458403b9b1a 0xee6c6836f0076) (w 0x3e41b5c26d057d 0x12ae1d38a768873 0x391428cce7f0785 0x1e6e0288a848b0b))) (q (q (w 0x6a414c8e831c7d 0x3094765840d036a 0x17c01d8e6d05d2 0x150c6d0403b9b1a) (w 0x1e7e20682bc8f3b 0x2cc0d989f71771 0x1eee00c82bb057a 0x17aa482c04d1771)) (q (w 0x2aea4fbc5b51802 0xb944fb859904da 0xec02f82bd057e 0x8744c98d8d1cda) (w 0x2d5400d8a7a96ab 0x2d566c6821d1326 0xafa0ffc08703fd 0x25ec0ff4b9d94fa)))) (q (q (q (w 0x1ba42df869f1022 0x7fe47282c1010e 0x10f450087c3129d 0x23544258459074e) (w 0x1bb40ff88c711d6 0x19401d80870dde 0x387447341ff8032 0x7fc42388c311a2)) (q (w 0x21c03980850032 0x8740328b5500be 0x264c10e8d8d1d86 0x235470e884a83ff) (w 0x12ac4684b55918e 0x363404381690206 0x346426a44ab88ae 0x1bbc37483a70b7e))) (q (q (w 0x33e63748e8e98b7 0x3b4c0ce4d1988aa 0x23b42df89009b43 0x7fc0da88e49b4f) (w 0x362c4684dcb9b1a 0x362e37786ed1186 0x24ce37686e91265 0x51c70ec5431081)) (q (w 0x3e44bd89ed0b12 0x1442d4800b0fbe 0x344c5cb821b073a 0x20d42df8581010a) (w 0x1154230884b107a 0x1bbc37686e9126e 0x67c01d805f010e 0x36340ff81b50366))))) (q (q (q (q (w 0x113c73681870302 0x1eec0a385188fbf 0x3b0e00580f913da 0x344c5cb821b00a2) (w 0x211c55b8581010a 0x6cc02f844f0fbe 0x61c6c681ff036a 0xfbc38647df9cda)) (q (w 0x23742a18d991306 0x4943dd814711a2 0x1ba42c0808513da 0xe9c5a4470d81f2) (w 0x11e41f789b311a2 0x4b423285431b32 0x239c0d9819f010e 0x362a3ddcd8d036a))) (q (q (w 0x51c0bd8edf00ca 0x230c3dd88dd0af6 0x26c07c870d08e6 0x6d447381b30012) (w 0x60443c8d8d03fe 0x16343e18a01030e 0x1ba4043805f1cda 0x5ea386c7df0dde)) (q (w 0x12ae2bd899d0956 0xfbc24389b311a1 0x11946cc87bb08f2 0x230c25588dd025a) (w 0x239c0d9808708e6 0x121e4238d8d036a 0x113448589590785 0x1eee028804d0957)))) (q (q (q (w 0x1e424385810436 0x17c43c870d0016 0x36340ff81b50366 0x1f7c73681870302) (w 0x1c362c087ba890f 0x1604042821b1d86 0x36340ff81b3036a 0x3e40bd81471c8a)) (q (w 0x21410d870d0016 0x7fc0da81b30b02 0x15fc76f470d9b1a 0x28923ddc0f90012) (w 0x29dc45f49838dda 0x210c50c857b028e 0x1f644d684cf1306 0x1bbc374858d0f86))) (q (q (w 0xcdc3328e989693 0x2aca6c5c0870dde 0xfbc6c588ed0d6e 0x51c0bd80650876) (w 0x23a43ce88d90af6 0x363407c86ed117e 0x21c2c687c31402 0x2302559c6ef0dd2)) (q (w 0x21c5a48ab3074e 0x27ec2bd8a769567 0x23f41d38c1311c2 0x2acc47588c71096) (w 0x11cc1e283ed0012 0x61c017805f0bca 0x1f0c4d685110352 0x1c340d987bb0b1a))))))) (q (q (q (q (q (q (w 0x6d47368185090e 0xec0ff819f1b1a 0x1f7c37786e9010e 0x198435d88e093f7) (w 0x11e42e085910e5a 0xeac26785a90b56 0x23ac463884b074e 0x29de04386ef0dda)) (q (w 0x15ec559c6bb0de9 0x4b439684649693 0x210c1d48b4911b2 0x1a7c2df85c9117e) (w 0x2e6413682c114ee 0x26b4500818713f6 0x24543e187d90f6a 0x121c386858d0f8e))) (q (q (w 0x67c6c681b51cda 0x1ba4043803b03fe 0x17da4fdc7df0dde 0x19c3f5843b07e6) (w 0x7dc3368a730e36 0xeac312861f05aa 0x16fc4c18b390742 0x235441f875f124e)) (q (w 0x27ec42c88cd1176 0x28043ec8a43122a 0x16343e187c90f8e 0x1bb4374809b0f76) (w 0x67c01d80870dde 0x36340ff81b50366 0x1f7c7368187030a 0x49a04dc70d090e)))) (q (q (q (w 0x199c38b878d0832 0x49e00588d3006e 0x1e4252899d12b1 0x2b242718edf096e) (w 0x6d40d9857f0206 0xe841d5812687e7 0x8bc16e83f31176 0x1c6c388875d0ed2)) (q (w 0x7dc0e18285032a 0x189430f869f073a 0x1f6452189151306 0x1f243e387451402) (w 0x16345c287cf0f86 0x21c37786ed0dd2 0x6cc0cf837306de 0x2382093c5bf1b1a))) (q (q (w 0x39c4117c47916d6 0x15fc0818ac912b2 0x2c46a884b00f2 0x6cc01d8dcb024e) (w 0x6046c681ff036a 0x121c3ef8e6d030e 0x2382093c09b0e1a 0x33e43ce80d717d6)) (q (w 0x2c46388fd00f2 0x6d40d9808711d6 0x36c26942dd9b1a 0x65431d80370e2e) (w 0xa1442b88c50016 0xe9c1d681f70386 0x169c312861f0d3e 0x1ba42df8983124e))))) (q (q (q (q (w 0x1f644d686ef0dda 0x24543e48a430f86 0x2e8c69442858f8e 0x23b42bd899d02f6) (w 0x1e43ce8d8b11b2 0x26b4142800b11d2 0x1bbc374858d0f86 0x6d40d9819f010e)) (q (w 0x14441f682dd1b1a 0x179409384cd078a 0x6cc017803b036a 0x36340ff81a9030a) (w 0x1c3423984870fbe 0x26c736805f030e 0x26dc40b8390824f 0x19b44648b3d0d6a))) (q (q (w 0x198c2c881c30bda 0x187c34f83a3074e 0x260c49385a70c4a 0x133437686e90b7e) (w 0x150c396880c850b 0x26dc1ff42dd8dde 0x3b021b9c6b51ae6 0x23b419b8e990cda)) (q (w 0x23642bd899d06e6 0xb7604386ef05ba 0xb742e4839f07b1 0x22fc421875f0752) (w 0x2454142800b10ba 0x28043da87d91486 0x16343e187c90f8e 0x67c04386ef0dd2)))) (q (q (q (w 0x49c04d84870fbe 0x1794239851107da 0x61c017803b00be 0xf140d48e6d030a) (w 0x6cc38681b5099a 0x16aa017cd8d03fe 0x1c5c3ec87d50b2a 0x163400780db0f86)) (q (w 0x2d5401b83a719f2 0x23ac0058865118e 0x1bb437484cd005e 0x67c01d80870dde) (w 0x36340ff81b50366 0x1f7c7368187030a 0x49c31c809b0e1a 0x2b2424b822e801f))) (q (q (w 0x2354425857f0206 0x119446d402f9b1a 0x125c4ac8479024a 0x21c2bf81031592) (w 0x1c340ff81b50366 0x17e03c8d8d024e 0x169c31281f708f9 0xb6c16a87d91486)) (q (w 0x32b459c87c30f92 0x17c42c88bb0b1a 0x21c37786ed0dd2 0x18e43ef8185033e) (w 0x1c34093802f0b7e 0x6d47368181030e 0xec6c681ff0366 0x2c243800f1b96)))))) (q (q (q (q (q (w 0x36340ff81b30136 0x21fc1318e84801f 0x40c15d87bb07e6 0xe9c1d088710cda) (w 0x1f0c3ec8983073a 0x2e1465682c105b6 0x21bc2df8b390b1a 0x3c43e884f10ea)) (q (w 0x6143ef84870e1a 0x21c37786e90302 0x6a40cf8e6d0076 0x36340ff81b50366) (w 0x44c0448160801f 0xee0338716805f 0x174202fc0690115 0x6cc00540898fca))) (q (q (w 0x3182093cd710137 0x8be09681ff8a86 0x21b40938401115a 0x1bbc3748ed302fe) (w 0x6744548d8d010e 0xdbc00782390466 0xacc10f428587de 0x2e5c5a0805113da)) (q (w 0x363407f8b9085ab 0x22bc2df893285b7 0x3e415f805d033e 0x21c18482db0016) (w 0x22dc1c182c11b1a 0xb8c14482d506de 0x8cc0ce80731b1a 0x344c1ce800f0472)))) (q (q (q (w 0x22a45cb82850b02 0x210202ec36f1076 0x6042008835045e 0x1bbc3748da1024e) (w 0x8dc1188d8d010e 0xfbc007823d107a 0x8f441e8b970716 0x3c230845500ba)) (q (w 0x3684093405d889e 0x8c411b838b045f 0xb566aa800a850b 0x3c6c682851cd9) (w 0xb6e14c86aa850b 0xaea16ec08314fd 0x16621b7c6ab051e 0xae21b9c2b904c6))) (q (q (w 0xe86131867d081a 0x2f0a1d1cd110fdd 0x16fc47e43a98b82 0x274c00743c591d2) (w 0x1ba41d1862487b3 0x3c11080870dda 0x371c2dd43a380ba 0x36345868e6c87db)) (q (w 0x3e460743f3801e 0xffe0938a7d13da 0x14c299842d00c5 0x1740438cf88833) (w 0x1e40a5817b01ae 0x100420c442d8af6 0x10342168aa91182 0x8f450a821f11ca))))) (q (q (q (q (w 0x8c40ce83a10012 0x233c30683f3046e 0x2564736857b0302 0x3c03c8d8d0296) (w 0x143c6ef83ec8833 0x2e5435583e90bce 0x83c02882b915d6 0x8f418485990832)) (q (w 0x3c44ac8009000a 0x6741d0818102f6 0x52c1f982370462 0x3c736857b00f2) (w 0x231a20ccd8d0c1a 0x284c4758cf9150e 0x1f2452186250b7a 0x235452f858d073a))) (q (q (w 0x25640bd80d70832 0x1ba400280790296 0x363404386ef0dda 0x15ec02e800f0442) (w 0x8c41f98d8d045e 0x8be0078e6d046e 0x399c35584c10a1d 0x189220cc10301e2)) (q (w 0x1ba420c85bd1956 0x88404386ef0dda 0x39b41f9800f00ba 0x11ec45e44199b1a) (w 0x3a2c1d383ad0bde 0x1bbc26984d51432 0x2bf46cc88ca885b 0x29041f7842d10e2)))) (q (q (q (w 0x284c15c820f00a6 0x1aac62283dd051e 0x189431185bd1cce 0x1f0c3e489ad1486) (w 0x1bbc37686e90b1a 0x8bc02e8221010e 0x40c06b8079006e 0xf1c6c6860d0742)) (q (w 0x8f420c839500c6 0x8dc142819d0302 0x39b4007823107e6 0xe86479817102d2) (w 0x26cc2708a451239 0x366446a83ef0afe 0x21f423c8485025a 0x18340c0818516d6))) (q (q (w 0x212c15e800500ba 0x23f411788e1047a 0xa14118819d04c6 0xaec0078e6d046e) (w 0x8be1f98d8d0742 0x1034142c28f0339 0xe8415e82bb045e 0xfcc7368231046e)) (q (w 0x8be306800f1b1a 0x233443a879d11b1 0x290c31285bf078a 0x1bb437487930f92) (w 0x1a5402e800f0442 0xe862bd857f045e 0x0 0x0))))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,218254266155014),(7,11811676219),(11,127242025229758921382625287),(12,14429921343),(22,25390246351217788077613065),(23,386607293668238145668766643469147292467217),(29,14942218493972044701702),(32,124824321182498850242396171),(42,15717511525130361974661126),(43,85837127803408787347546131),(46,62127843303483),(47,82209907568657337390530567),(67,5973205051),(68,36271648864101102147436584),(77,100616522317962),(79,316947410437921443199100575822),(80,9335178535360469106861),(105,968388282986971275),(122,100617260572807),(133,7160007531152248088733600763568157),(147,101167351873674),(172,128105185640590),(173,1094498966211305555),(202,222104838832168),(220,1089998115900416135),(235,1121528813870252208),(241,234211372765085706),(250,47189460052425859839010432891090083866),(255,38689094625429940554932250),(279,65978281484347),(294,1085495067505336465),(297,17833685210871661313736710),(299,1135043461982617789),(301,7160000111673110308158931550593053),(302,34456489031063754745643026),(311,1099011912359174291),(322,134702188298408),(360,11806492703664504217625),(362,837770145803911306),(365,1121523863249158325),(366,999913480378310791),(384,1116998273120780440),(386,1116994424628682904),(413,15089999637986056503336),(435,1135012671898730652),(436,9187347846252058771629),(437,1094475325906272403),(439,9187523484988258820246),(441,1022418282765263014),(449,12416393279),(455,133056410730662),(456,75566866831521262576779476),(457,186372858675272),(464,73148498593347457857871931),(465,4464634545523873275963),(468,309519165997612324659009060904),(469,100949106390483070995275783),(471,6937391252185562137352696987500616),(473,1040448076048335047),(482,9150675058121249792105),(492,106114952192059),(502,8523413693231168536710),(508,869297544769175725),(511,113811803005066),(513,343046335293566558866409551844277203714186),(518,9187577558970179969191),(522,316950432457304545898778787869),(525,128452353245149422426865676),(529,120409141239978),(540,133602945056915),(562,3357703783266551832602),(564,116562259992721),(570,959381633421082768),(573,27506272503542194532073478),(577,37783396492987538130534425),(581,130305953980554),(597,569519521092125412628926414982),(601,9150404751430072582169),(613,73752592536779443454320793),(640,119311441690777),(641,9187568539678377894089),(642,127005875372202),(645,136903761952921),(648,136354006220952),(649,62476312257366017395436919340032163912),(652,4665503920111680214165294519763078),(659,121509726740635),(682,9335174031209609765079),(683,121510733349021),(685,139103053611165),(689,138553297944732),(690,3023201),(692,95),(697,316947410474810426097557692478),(706,569519521498007838639399190662),(711,8191345281055143190682),(739,36573880323514957748928556),(743,33853797224871843798024232),(745,7302553858654636839461814853500998),(756,8523413690482456576143),(767,9335178522163913654445),(778,62480206489913438793579396460169379896),(782,2596448044913133987488011886510136),(784,911162559004888583535338512432),(789,15906513073),(806,134704335896755),(809,963883580156223566),(836,1121515068766748853),(838,75567014414489848808702132),(843,940873120095347681622732800057),(876,134706416558269),(882,12987070838873948618832),(883,14430101639),(885,569519521424225365398324953222),(888,1909596618132013118),(901,213856219643910),(903,216055242899462),(905,213308745809960),(906,220457719136328),(907,222652312666118),(908,224851335921670),(909,224853617901608),(910,3449143),(911,2596428236965589632700717736591408),(912,4722861930511877144638),(913,3547451),(914,1860057022230937662),(915,218256548134952),(916,1945625415150977086),(917,279798327856941718981478326286),(919,3547409),(921,1116992773280178230),(924,3514649),(925,3547417),(928,567622228614437842636289078379729201111066),(929,3514653),(930,3547421),(931,3187043),(932,9335178507319298637978),(933,3187015),(934,127558852821175),(935,3186983),(936,4612095889978306289712),(937,3252579),(938,3350823),(939,1121523864993988761),(941,3350827),(944,2892087),(945,11843386224800560807996),(947,3547447),(949,3383611),(950,3416379),(953,1693419988129865753),(954,136355885244595),(958,9529810983),(960,3547457),(961,222656742391880),(962,136901614297260),(963,7464233779847732961745848897241160),(964,102815814008966),(965,11806479192865622130736),(966,224306009833544),(967,4169378540207890579470),(968,25390246441294180282368039),(970,3187019),(972,67103279131938002254094475),(973,569519521350402341061121892486),(974,4243161012352271736861),(975,9187577558970179969174),(976,3481935),(977,3514703),(978,3246982779830578323470),(979,1094475326778867880),(980,1080992019110232231),(982,316947410142773538019747749910),(984,3514711),(986,3383643),(987,3416411),(990,3514715),(992,563010432668467262),(997,14020628948305098539068),(998,76171477306276165937889480),(1000,94905288935628472513347613),(1001,837771247530205330),(1004,3383655),(1005,3449191),(1006,3481959),(1012,4132561611054912176172),(1016,3568463639063061007711388376271473690089603128),(1017,96718788228421268221132829),(1019,3383667),(1020,3416435),(1021,3449203),(1027,1085489020191482032),(1029,316950433453554850310979551288),(1030,104575551798932480008347677),(1031,316950433047627377855248687152),(1034,316949224343168704206558650393),(1035,1126033512673812693),(1037,1715941834155081790),(1038,1126033512673747122),(1040,124825391327876395779637327),(1042,508957341333971006),(1043,8523377664984039940300),(1044,316950433269060387975448985662),(1045,1891582219622531134),(1046,8191336267808910180550),(1047,3357703773920434716701),(1048,1135039612819472588),(1153,12322920481182758551622),(1154,96767426314379),(1155,126457662546031),(1156,14832836817),(1157,999912930287362190),(1158,1117019161626460249),(1159,8486186887577791701081),(1160,38689684934738452953923632),(1161,1117024659184681049),(1162,3449209),(1163,3088705),(1164,316949224343213728106862280752),(1165,36574286196931021798645777),(1166,1117012018828288152),(1167,1657386792527921231),(1168,1697927434571841624),(1169,38690090808160014964293657),(1170,38690090862203211029807160),(1171,13872496542763753201752),(1172,3088695),(1173,316945898985363894700081561626),(1174,316949224343240765649289986104),(1175,1589841044588707902),(1176,4722861930511608709182),(1178,2892091),(1179,1080990364070625361),(1180,36574286196931022201487422),(1181,100615380738099),(1182,1117024664621293736),(1183,9150666051479267770566),(1184,972895730972352647),(1185,67103057766503318954328198),(1186,8191331766408306016398),(1187,2596457950851484363689409118781496),(1188,101167351931015),(1189,1080983767806247005),(1190,1927611016641495102),(1191,1585329197550338065),(1192,105565600006207),(1193,1126003273486450845),(1194,309521584070495362819591184401),(1195,1094477525801844870),(1196,118209782169742),(1197,11437526296992653131814),(1198,136355079839911),(1199,316950432973840415854866948125),(1200,1135043461982617785),(1201,132506722082992),(1202,999917328803635350),(1203,8892366588004559020166),(1204,837771247731761298),(1205,1139548161054187691),(1206,2629947),(1207,9335178538109382574258),(1208,9224218816401340842118),(1209,3121505),(1210,9799065734),(1211,118210855911559),(1212,11806492703664571375664),(1213,3514721),(1214,2892097),(1215,114852675792881974466011165),(1216,139101174472872),(1218,2842939),(1219,3121499),(1220,2596381189803045088713258345824285),(1221,86322065850502),(1222,162183602864200),(1223,3099395317540793450536),(1224,1040449725382910154),(1225,11812520075),(1226,1751943141101494282),(1227,36574175471425633317494801),(1228,113809252540550),(1229,120406926311558),(1230,14698111110),(1231,3383607),(1232,36574286084320138648584248),(1233,2629943),(1234,1085495065357689003),(1235,52177148344207201612295091968966885435),(1236,2810167),(1237,3449175),(1238,3383639),(1239,9187573055923462799573),(1240,1139516821147680944),(1241,64987511373657061601894534),(1242,127005875388566),(1243,139103053766856),(1244,968387729405624455),(1245,2892119),(1246,3416445),(1247,1121530462063755417),(1248,9187573042176412975271),(1249,1121496924475826326),(1250,869298644482138284),(1251,139101174431917),(1252,13892976810),(1253,213310893555784),(1254,102814740201606),(1255,12550627462),(1256,1139547611231617208),(1257,12953485489),(1258,106115490054324),(1259,869298644482097320),(1260,56826413423925238221193367),(1261,37782289566731082345701424),(1262,999919526350078094),(1263,1085464827445575824),(1264,8191340775807120490643),(1265,75566055066686831400796298),(1266,122056126677131),(1267,122058341269643),(1268,999901931680972934),(1269,999901931680940166),(1270,13892796566),(1271,16980361435),(1272,98416693690502),(1273,132504104698040),(1274,986402131471908998),(1275,9150666051479267508390),(1276,842273747645841542),(1278,8080624277619236593798),(1279,9298280541959792984233),(1280,3383631),(1281,2892111),(1282,1121530461929537689),(1283,27808651550416138681237526),(1284,9298280537558256320614),(1285,1139547611231748312),(1286,100617394946215),(1287,132506654916777),(1288,74961997998758837861351566),(1289,127558852591799),(1290,127005875323022),(1291,1562819446824484926),(1293,1134992872366907451),(1294,37782990570027481072795677),(1295,8486340029205837258813),(1296,102815478431883),(1297,138548934615101),(1298,108203325476542386792874022),(1299,102816149520523),(1300,113812004274315),(1301,72846340956976084891861126),(1302,75869024256231153060970662),(1303,9150670557827942449320),(1304,16107036775),(1305,1103483076057931942),(1306,106115154387086),(1307,16644964481),(1308,9224241334399477915818),(1309,102816686727315),(1310,842274297670213779),(1311,132505715417264),(1312,72543740508641409404895374),(1313,3481969),(1314,131955691233424),(1315,127007553347719),(1316,75566792796825545340256426),(1317,8191336267258549878922),(1318,3039553),(1319,138554371612844),(1320,1135039612819210412),(1321,9298244482376448442537),(1322,616566985867709921997995122747),(1323,76171477306276163790143656),(1324,120410953179307),(1325,38688024552122086167093270),(1326,37783211921949166332772408),(1327,4722762847470978908182),(1328,13892731023),(1329,15200693644016407478328),(1330,67103316034434448909058191),(1331,118207634555014),(1332,14429642890),(1333,599229174824033439647664390290),(1334,1126002723596443802),(1335,842274847224807566),(1336,3099395317538511470598),(1338,113643749955256794804297784),(1340,136352327213111),(1341,100615448510598),(1342,12282159242),(1344,13651153631026661179442),(1345,2596448042192239092483072089964566),(1346,69521425946094037854437510),(1348,1040450824424702118),(1349,102265722617994),(1350,1135028616293875868),(1351,1116976274834137143),(1352,623980117333645621126086623388),(1353,5111763965556690314089785361506460),(1354,76171218835662161023672476),(1355,9224371956933029675195),(1356,132505379938511),(1357,13023977843318680387640),(1358,109411541598346),(1359,1117027414004408500),(1360,12684992654),(1361,11409891470),(1362,76473782579687914410311892),(1363,94904919870141509616984090),(1365,869298094457880745),(1366,1103514961828012178),(1367,10268893322),(1368,37782990570027480871485482),(1369,16309272795),(1370,132506722107441),(1371,131955220422673),(1372,9298248997517256466510),(1373,9799065738),(1374,1040455772025438313),(1375,9335178535359059861691),(1376,9150449786876590481433),(1377,113810661916807),(1378,106115288719532),(1379,69521425950599287017750671),(1380,69521425950599287017750662),(1381,1040455773166624934),(1382,1040449725315760270),(1383,1094478076094660755),(1384,121510599164104),(1385,8191349782456284356758),(1386,122059751022794),(1387,1085485721589465289),(1388,8855301946026721869968),(1389,9150670557827942711496),(1390,7084401006900703273116),(1391,8966135555399117086874),(1392,9150449853405299318936),(1393,121510196510920),(1394,9298280542513307254996),(1395,113643749955257344492765209),(1396,9335178535360402260172),(1398,9335174029561080512725),(1399,75264487681049130479779979),(1400,13893189830),(1401,5679292589441038684265956960772106),(1402,136355885326525),(1403,1094477526070509718),(1404,136905573728361),(1405,9224466514380846350490),(1406,8043744272225300602907),(1407,16913006721),(1408,977398780709625990),(1409,119861331779735),(1410,972895729361543322),(1411,136905573990569),(1412,9224371956382669840538),(1413,1094498968359362743),(1415,828762948898046099),(1416,309521584070634995852476137528),(1417,4722861930511877210174),(1418,316945898985499019732876509210),(1419,4612181464419681255486),(1420,27506161805062804009533446),(1421,127007620407462),(1422,316950432973831394361021521968),(1423,38689684934738452953890864),(1424,138554371711148),(1425,1126020315983863986),(1426,1004402780179947574),(1427,1085497268139204777),(1428,38689684907725102667874374),(1429,316949223900419812743795114032),(1430,7626978365443625745080110658600985),(1431,1135039612819579088),(1432,98967523491979),(1433,1040430481446068370),(1434,8892375597952793968813),(1435,1126034609567867050),(1436,36574175471425634928361497),(1437,16309272763),(1438,1139544862452711644),(1439,1040449725517127830),(1440,999913480378343563),(1441,4722780864069048614938),(1442,134704336044232),(1443,9224471048769685119159),(1444,1990875),(1445,1085494518957400233),(1446,12987084340326780493897),(1447,9224493566766748197045),(1448,1873567821113049150),(1449,38690238409134202941849629),(1451,9187577559523492823249),(1452,4722758340022389628953),(1453,316945898985363894149721702426),(1454,316945898985363892500789870614),(1455,2596448044005849295427189585887257),(1456,999917878962176135),(1457,69521425946094587946287304),(1458,1126033509451735123),(1459,1126034063569346611),(1460,69521425955105635693084872),(1462,3394597274164025352214),(1463,950360688727310483),(1464,1121523315976634537),(1465,1044962122311065769),(1466,1121523315976364201),(1467,9224493566767821938869),(1468,8560329705974331457736),(1469,1040455772629418119),(1470,1121530463808970968),(1471,1139547611231781084),(1472,981886983818403975),(1473,76171551124784806201295058),(1474,4464634540575400067152),(1475,41543283761114278759935602358188392587),(1476,106114683740217),(1477,132506990280809),(1478,1040450275608510671),(1479,1121528814205984976),(1481,101167352135815),(1482,1121530462130938039),(1483,13960339658),(1484,133603012305043),(1485,75264635322574957228515506),(1486,100617260679306),(1487,9298280541963484373200),(1488,1139540462862344379),(1490,118209782145162),(1491,1040449724778430602),(1492,9224371956933029216339),(1493,8523395679382683443335),(1494,15975456864323064266808),(1495,15200693646216236073020),(1496,100617260548231),(1497,136902151184556),(1498,569519521498007839193517621448),(1499,1540278906819895321),(1500,96768433021074),(1501,1085473625149415596),(1502,102265722650762),(1503,6957492967278382196123699555844152),(1504,4132561611054912176189),(1505,37783101318056363772248104),(1506,76473782584190413452181704),(1507,75264524642109967228846280),(1508,999917878961684563),(1509,999917328870326343),(1510,103915929870504),(1511,127008760471591),(1512,118761685926041),(1513,132503232192657),(1514,73148203422957272563351750),(1515,1085494518957547718),(1516,1085494518957662409),(1517,1121523315976626377),(1518,132506990485703),(1519,132506990485680),(1520,284755831186615783449415794710),(1521,138553096110173),(1522,9335178534809706602674),(1523,1040432681274646678),(1524,100949364644907249755070534),(1526,1135039612752437449),(1527,6937420966373282454330931436748870),(1528,6899834467178045816895),(1529,116008611299462),(1530,6775141881294514705235927282319430),(1531,1715941833081323608),(1532,38690238436155800974721084),(1533,36573474445595293937795097),(1534,12618253041644019048530),(1535,534854176828931903333271257224),(1536,127008761258150),(1537,1139516821147566234),(1538,981902930159935638),(1539,132506990739537),(1540,9224462010781151740043),(1541,9224214311701463752858),(1542,15200693613227263066160),(1544,1085495067505197165),(1545,103367400792108542938767439),(1546,911162559152462536124746301517),(1547,8929224050653896777929),(1548,73148535482366097423524041),(1549,1666447868389384242),(1550,619037123143232543382744285322),(1551,103916265373863),(1552,1139514622124392616),(1553,55497500121836570693486735591016562758),(1554,1121502422705299632),(1555,4612172455569883889693),(1556,4612172458869559615517),(1557,9335178535360469369037),(1558,8929061901822569136274),(1559,136905573728345),(1560,11806749443478283337776),(1561,136905574121529),(1562,1121528814004502732),(1563,136903762043084),(1564,1121523315976560841),(1565,8560329705974532849870),(1566,9224358438986180673678),(1567,9298280542513911234761),(1568,96718788498638895332155448),(1569,1441220604597854256),(1570,1139547610493149365),(1571,9335178535359059812533),(1572,1139547609687875765),(1573,9298280542512233455817),(1574,1080992019110232241),(1575,316947713149072761414828572734),(1576,842273746773524627),(1577,1121529912375042229),(1578,9224214310602556022938),(1579,1135041812513849533),(1580,9335178530961013186717),(1581,2454451367623817491130021256298518),(1582,1121523865061089449),(1583,1139547611365474472),(1585,132506721845329),(1586,977398780709626007),(1587,1845914700889494800027449255190534),(1588,9335178535360200933549),(1589,41210936217145907301946027787164311600),(1590,1044962122311327951),(1591,73450582456316567458594962),(1592,1121530462130856089),(1593,9224466514930870706330),(1594,9224493566766748229813),(1595,9335178535360133800145),(1596,7545972555182002948031948809470034),(1597,12987084350772543717393),(1598,9224218816399394660499),(1599,9224475521579966939290),(1600,34156213174249932995297297),(1601,9261233907786281304210),(1602,8191291231262544846987),(1603,1139547061341700269),(1604,14020088512500852293692),(1605,995415378108162204),(1606,1842034374364004401),(1607,767558189680284468151704805398),(1608,36272091640008665385730100),(1609,8966117537701804040339),(1610,9224493566767822184658),(1611,1135039612819472587),(1612,9187564043225576104141),(1613,8966117537701803770003),(1614,1085495067505270953),(1615,7707912406611942490279523723739196),(1616,1135044011469701289),(1617,851282596369686674),(1618,1094477525197996179),(1619,9298289550262921715913),(1620,5071218968503064195191080536711318),(1622,508966138500808783),(1623,12987084355170590187600),(1624,9187564043226314367183),(1625,1044962121035858055),(1626,12885418039),(1627,1040450275608486035),(1628,1040449725315375251),(1629,9150666051479267909830),(1630,15637749902),(1631,84628054112583101765001223),(1632,1139543212782157992),(1633,1121523315305160857),(1634,130306356682952),(1635,15089981623587278520360),(1636,131957301878956),(1637,106692426456441132325404720),(1638,2596428236965589695763758111391761),(1639,316946806270213585908661616657),(1640,12618090910408166268950),(1641,12618090910408166268998),(1642,309521584070535900716010537016),(1643,16980361403),(1644,1139547609419415733),(1645,9335178538107838890165),(1646,1562800753918804048),(1647,15975159623998677270554),(1648,8892375600151817486536),(1649,9335174030111305900217),(1650,1121528813870399686),(1651,1121523865061171369),(1652,1135041812513890484),(1653,76171514204269013099806900),(1654,38690238436155800706056221),(1655,116009685147786),(1656,851283145454321821),(1657,103916399558813),(1658,11806479223652350410805),(1659,1126002723327918234),(1660,31133086873890827478229014),(1661,4722776358819750715418),(1662,1126033512673779925),(1663,96768164503687),(1664,1085495617328038030),(1665,132502762373262),(1666,120406792102030),(1667,999912930287337611),(1668,981904030141407378),(1669,1035927981263011974),(1670,9335178535359059763379),(1671,127558852821161),(1673,122059751022790),(1674,1035945575462789271),(1675,619037123106280479849310216330),(1676,34155954829757059619610646),(1677,38689094629935190389702730),(1678,299615645461891774238419107865),(1679,1049465169229701254),(1680,127005405561001),(1681,106115557187752),(1682,1126003273486385299),(1683,1085497266528559277),(1684,9335052420824927109274),(1685,13651113095330338922551),(1686,8191327264457341853834),(1687,38386042693122816755359914631568482326),(1688,1126033512942158002),(1689,1117025214578606253),(1690,8892375591904674709648),(1691,941365585442832528),(1692,2048215),(1693,9298023808193931911324),(1694,193521630543951),(1695,98416425255046),(1696,16980533470),(1697,76473782561660320150421660),(1698,75566829861463123251609746),(1699,13651113095329265180727),(1700,130304208887976),(1701,1581072),(1702,102265722724494),(1703,569519521534905829837226795142),(1704,1094498968963571890),(1705,1080985420631179408),(1707,127005942538390),(1708,67103463608387038451679386),(1709,1878064824006098994),(1710,93695994050526330485137446),(1711,1135009371148263485),(1712,1085473625619234989),(1713,1049460773398061206),(1714,127008760782983),(1715,113643749973274493660758072),(1716,1117005966950203473),(1717,120410684416142),(1718,963870386017198219),(1719,999899732926120074),(1722,9298244502719494168718),(1723,1121528813870399654),(1724,8892366589103936454790),(1725,130304812941480),(1726,9150670557824788332711),(1727,121510666264714),(1728,1859699),(1729,127558851911719),(1730,1049465171377447046),(1731,1035947225669755014),(1732,1121528814205788361),(1734,12214329403),(1735,111225898279992691517685777),(1736,193521630511183),(1737,12987084357369613451293),(1738,1121530463204548777),(1739,1121530461661241528),(1740,3357667750071486357530),(1741,6973707026161065902218),(1742,120409074057386),(1743,981886985562701887),(1745,869298644482162856),(1746,1196175),(1747,9298276032309361516649),(1748,102816418193576),(1749,9224218816399394619526),(1750,1126003273486434474),(1751,1126003273486434477),(1752,1085462629361868946),(1753,64986625826348284874268807),(1754,76171551124784806201073842),(1755,1130507422869618854),(1756,999901931882307726),(1757,6936818044360979538062),(1758,132502762340498),(1759,968376736503939206),(1760,576949579732933302138698842246),(1761,5111788739168145639693879095017626),(1762,38690090862203211298308152),(1764,8486466149785069477952),(1766,1126002723596443818),(1767,12483764393),(1768,833266547921584281),(1769,626473226671194738295756398762),(1770,995415378779332754),(1771,824250001677009043),(1772,1116978479696125980),(1773,837755298839748666),(1774,1126002722790916238),(1776,1121498024121827481),(1777,101716235460750),(1778,138548934844507),(1779,133049296560245),(1780,101717107900569),(1781,10402971706),(1782,1117012564556595289),(1783,9298248963432396005392),(1784,74961998034795331998515350),(1785,1130531065322496166),(1786,1286208),(1787,46524764892700989860755427303318700039),(1788,828762947891355783),(1789,601708380518645410685210747014),(1790,4464634533977927442488),(1791,10201538649),(1792,12886392895),(1793,851283145991192733),(1794,98967926169768),(1795,122056126677127),(1796,122060220350599),(1797,14429667463),(1798,101716906614955),(1799,316950433453550339013965709368),(1800,37783396492987539472703513),(1801,1139547611231781052),(1802,1121502422638207147),(1803,999901932754788494),(1804,9335178535360401997996),(1805,6936818044362321772691),(1806,981863889845329936),(1807,106114953035918),(1808,38688873246482259216097305),(1809,981890284097585215),(1810,1135012671428460607),(1811,3210093795282921119769),(1812,9335151511560124850348),(1813,995413179554291858),(1814,127008761053319),(1815,11812397191),(1816,98418103083146),(1817,132503232192680),(1818,16174710961),(1819,9335178530960275210428),(1820,1080992019110371495),(1821,9187577558973266985127),(1822,75264487744112721684529319),(1823,623997044361407791257462669479),(1824,828762948696940715),(1825,15906218150),(1826,119860660584586),(1827,837766299258282150),(1828,1121528814205984944),(1829,9335174027362191507637),(1830,1085484072456257681),(1831,40213812376413816909377341111314006216),(1832,9335178535359059763357),(1833,9187460452737296728210),(1834,1121523315976249510),(1835,5091454329735835829346296296702086),(1836,16913465473),(1837,9335151509361906786461),(1838,4058707070318893465625),(1839,34760011924705551143452694),(1840,9150422813659485626426),(1841,9150404799260976144438),(1842,999917878961823879),(1843,1121523865061171383),(1844,136349643120727),(1845,117657945710681),(1846,12885418043),(1847,8597218681173321253006),(1849,136353804386393),(1850,8929061902373466046630),(1851,70428415494743934782554318),(1852,10201276503),(1853,1089954680358510679),(1854,14362542169),(1855,8191336267258751205514),(1856,12550799499),(1857,1139516821281865896),(1858,1139516820946321576),(1859,6899915549014574153870),(1860,9224218816399394660486),(1861,9298194954321929101383),(1862,119311374590104),(1863,38689426653311919091998742),(1864,118209782366343),(1865,1044952773643403353),(1866,1441187619047702584),(1867,124806650757287),(1868,4612208487667115458589),(1869,4612181466067807723568),(1870,316945898985377406598475284509),(1871,4058707085164515172414),(1872,131957301805227),(1873,76171551124784806201032882),(1874,8929061901821495361671),(1875,34759975017706604103704602),(1876,64987400652649226709352582),(1877,9224371956382669422685),(1878,102266393952422),(1879,111612913877163),(1880,38689869388681037228761117),(1881,74960522106096258035064984),(1882,128106460790951),(1883,1139516820946329776),(1884,1139516820879220912),(1885,9334921796642242134184),(1886,1135020365459718225),(1887,927827294809628700),(1890,130304611541130),(1891,130305752514731),(1892,130304611582118),(1893,101167352119462),(1894,869298094457921712),(1895,7121289989798959087784),(1896,108202919607636519172038694),(1897,101167352160403),(1898,1135039609061081193),(1899,65592121861922765657014416)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2457762,get4 s2457762 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2457762 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11e43718ad31365 0x1e7423286c1119a 0xf142f6887511b2 0x290c31286230b7e) (w 0x52c027858d0f92 0xe840bd86f5024a 0xaec14782630516 0xb7c0c08d57057a)) (q (w 0xc2437786ed0dd2 0x3c1108d8d010e 0x14117869500ba 0x8dc118819d00f2) (w 0x3b4c09343a1801e 0x36341d083d905be 0x253c42443a19cda 0x169c2c8863b0cba))) (q (q (w 0x67c736823d0dda 0x1f646c682b5001e 0x134c23c87f512f6 0xe8406b87ed135a) (w 0xe8c33180870dde 0x253c42143a3845e 0x39b411e83a307b3 0x25ec6c6800f036a)) (q (w 0xe8e04386ef0fea 0x25ec1d185bf07b1 0x8bc04386ef0fea 0x3c0da8e6d047a) (w 0x16fc47243a39b1a 0x1ba41d1862507b3 0x8bc02e82210dda 0xe8e6c6800f036a)))) (q (q (q (w 0x20fc46685bf1999 0x1bb437481b50746 0x17411080870dde 0x36341d08103045e) (w 0xe860078e6d047a 0xe8e469866511ad 0x25ec04386ef0b19 0x3c11086250fea)) (q (w 0xf6437486ed00ba 0xb7c1b9405d845e 0xe8402e89f7033a 0x1a547368231046e) (w 0x3c6c6860d045e 0x21e522850e80bb 0x16d41f6862d172d 0xdce35a8be4845f))) (q (q (w 0x1f321d0c45719f1 0x1a0c32e43d9889e 0x1bbc37481fe87e7 0x106600c82ba83ff) (w 0x3c736823f11dd 0xc4c15b400f80ba 0x10b627e8dfc80bb 0x27ca239c9210d3d)) (q (w 0x115c491447d865a 0x262243c6ef0dd2 0x6a415b409980ee 0x17de007889e8bcb) (w 0xaea30fc2491555 0x1af4192463b81ee 0x1a0e2fd86e08cdb 0x1c362fd868d0141))))) (q (q (q (q (w 0x27da388c2010649 0x97c0ce472d836a 0xfe611883f88ebb 0x23da3afc4bb0d21) (w 0x348a3b4c8fb0cca 0x83c1c647938352 0xa6a3cec3431472 0xe323ddc4bd0976)) (q (w 0x1f6617b87cd846e 0x1a6a3efce63110d 0x1ba463d47e58b7e 0x1cd407346ef8dde) (w 0x1f2c35640e78e1e 0x1f2e120821a8e6b 0x1fae1a5825f0645 0x19b23f7c25b0b11))) (q (q (w 0x8c15e466d84d6 0x6bc3ae82ba8feb 0x32343c648658042 0x231635c86dc9177) (w 0x2312490ce2f0015 0x122438549238d1a 0x13941ee8ad08913 0x3324347493389c2)) (q (w 0x260e71486b91246 0x37e24d9c39d1579 0xf8c35849fb803a 0x97c3484a1987ca) (w 0x17740ce469184d6 0x5060a087ea9473 0xaea539c34d1841 0x29de1348323015a)))) (q (q (q (w 0x29fe4c182071245 0xae2543c0fd0575 0x11e47554aa9836a 0xaf40d8875c9557) (w 0x206c6444abd8576 0x2d94365481b8dee 0x15dc37a4ad18a3a 0x2bae3928bae95a7)) (q (w 0x1ac2586c57d0de9 0x17745aac6ab19d2 0x3845414b6585ee 0x355a541c2cf09e6) (w 0x1441174b6b8206 0x21450a821d1516 0x16640dc81b507da 0x2e4612c82a8845f))) (q (q (w 0x2e8e35c834d064d 0x2d1e35e8c7f168d 0x28425d7ccb70015 0x1adc36f4a11810a) (w 0xbac0d482bc97cb 0xafc60f82ba97d7 0x26064c089f2981f 0x178435586d7164d)) (q (w 0x1aaa4c0c98113e6 0x338c4c04c218cf2 0x31ee5d9898098c3 0x11c263fc3491189) (w 0x8740478cab810a 0x264a65bc0070376 0x33360058cc98376 0x338e0cf81df0431)))))) (q (q (q (q (q (w 0x1d94277897b0b0d 0x15a446780e11722 0x337428e4d11801e 0x221c242812d09de) (w 0x15a4688888910d2 0x12e45b088f110be 0x2f7c6668e5b0736 0x18cc212853b089e)) (q (w 0x33444dd8586910f 0x2d8266ec0e109de 0x337444c8ccd15c6 0x228c42988811136) (w 0x14ec2128cb7110e 0x31fc37186f30d6e 0x1754353844f0142 0x18c45ef86330d46))) (q (q (w 0xbdc17c82e90582 0x384c12185691302 0x221e6308c7b06b6 0x6724c0c259113d) (w 0x1b8c1218ae3852a 0x1c82593cb270c62 0x150c43b4b618e02 0x24c263dc8db18c3)) (q (w 0x13f44794c7f8e02 0x60443e4cb790be 0x1d944bd85870a86 0x22440078259054e) (w 0x344647e88e1114a 0x22346aac00f1ab9 0x16343e787671abb 0x1c042b482c1113e)))) (q (q (q (w 0x15a41608d1111e2 0x3992688c19f196e 0x7b410d4d718de6 0x34426b9c005003a) (w 0x373c764819d05e2 0xaac4464ac5958a 0x18d42278ac49a23 0x221c59385fb0716)) (q (w 0x2b1635a86b70d72 0xe14593c6d50c61 0x1b4c11f8630870b 0xe321c2c385158a) (w 0xe1611f8385164e 0x125c58489330a69 0x1be437849338aee 0x3c4954ac5801e))) (q (q (w 0x2c2626089609257 0x339a593c2e90571 0x17545284d8b8bba 0x351e2428d469b1b) (w 0x2392617c663185d 0x22c26d0c43d074e 0x1d8a6e3c8f50f16 0x2c7a3b1c78b0dfa)) (q (w 0xabc10c478b8596 0xbd46f04325864a 0x3a0451d8126963f 0x377e03987ca9b97) (w 0x37861d3860b0879 0x390a570c19b15c1 0x6ac10e4df9836a 0x398e2a387828357))))) (q (q (q (q (w 0xcea732c2d91d29 0x116c60a43398672 0x30561048dac8677 0x672736cc8d1009) (w 0x1e32738c2330472 0x1b22755c54b0a8e 0x13e45a64ec18672 0x398e2a58e62969b)) (q (w 0x2dea761c6391ce9 0x71c0444b7b836e 0x71e13283268113 0x27da769c013034d) (w 0x69a76cc5b5197a 0x1ac51341a78e9e 0x3b6e2a0858a944f 0xfb276ec07d0435))) (q (q (w 0x20c5454edf9aca 0x206434b8b129dc3 0x2d3438d8eab0e4a 0x1c943e18cf506fa) (w 0x33ba34bc7250eee 0x10042244ee38802 0x2fc2036c06d1dcb 0x17543554ee7842a)) (q (w 0x39560d68e549dd3 0x3bae724820114a1 0x1bd266fccdf0e51 0x8b46c74eed8af2) (w 0x198440e84a09ddf 0x26f43db8ad09de3 0x391e7238d2095a3 0x398c0ca4ef3835a)))) (q (q (q (w 0x19f417986ac9cc7 0x1be42308eda9deb 0x11842a787209db7 0x25e277bc6f90ad2) (w 0xa244f94ef98442 0x2f7c2ad4efb8516 0x18d277ec5fb0dc2 0x22ea1f3c3eb07ce)) (q (w 0x7468f4eff88b6 0x3c0e00787249e03 0x2032782c5dd0b2d 0x12b433b4f078a86) (w 0x1d3e3a787128cef 0x3c2617d85e10d65 0x78a60dc6631835 0x3c55341f183e2))) (q (q (w 0x1ad433c86de954f 0x1ddc3b58aa69e17 0x242c6a984489e1b 0x1f3c3918aa69aa7) (w 0x3c2a187209e1f 0x28fc215839a9e23 0x16542d34f138c66 0x3c562a086ca8b4f)) (q (w 0x2a6278bc7470b25 0x19dc3224f198d0a 0x1d1c40285930c82 0x9c2322c7130e36) (w 0x12fc7894271816e 0x36d66da82ba8cef 0x18cc31a85fd1869 0x30d42368e4c986b))))))) (q (q (q (q (q (q (w 0x32440c987e888db 0x1b3436584130962 0x276c3bc83cf137a 0x1c2400789790ea2) (w 0x9720c9c541066a 0x3c187830b0146 0x976598821a8147 0x355c15c89931c61)) (q (w 0xa3c71f47e9836a 0xa4436e4b319c76 0x2f7c71b4c91852a 0x3ac0054e318c66) (w 0x30841f48c4c9c9b 0xfa43564c4d93a2 0x3c4e62286870bce 0xdca5b9c1d916e5))) (q (q (w 0x12c433a437384c6 0x18d2258c69b0d3e 0xae2237c5d708de 0x39d278dc28b0522) (w 0x28c44724f1d8352 0x22e43e088ac9e3f 0x3c8e16588689e43 0xca2792c20306d9)) (q (w 0x13b44794f279a76 0x3cae2428a809e53 0x3cb6480854111c1 0x1a72797cea311e1) (w 0x3cc6404837d0d8a 0x672799c1e514a1 0x115c4634f358282 0x3cde2c4858b09da)))) (q (q (q (w 0x223279cc14f0015 0x9ac4784f3b8596 0x3cfe041821c9e7b 0x89e16382270701) (w 0x59a7a0c07d1545 0x15ec4394f438086 0x3d1e2bd88da9e8b 0x3d2610482031c91)) (q (w 0x87a236c24508d9 0x348c4f94f4b8106 0x1624276884a9e9b 0x3afc6574f379e6e) (w 0x3af46574f4f90fa 0x3cdc7a7854f1202 0x3cde55b8844995f 0x29424ffc24913fd))) (q (q (w 0x32846914f4f8442 0x3d4e1f580309ea3 0x6727aac4571085 0x96c3774f578bc2) (w 0x17742dc4f598a9e 0x3d7616588f29eb7 0x22f27afc4ef10a9 0x16342a08f6188ae)) (q (w 0xfa42874f638b12 0x3d9635686ab097e 0x2baa7b3c5410f59 0x92c31a4aeb8a82) (w 0x8cc10d424b8bc2 0x12cc4284f6983ca 0x2b0442a44b3951e 0xb2442f4ac1951e))))) (q (q (q (q (w 0x3db622b88409ed7 0x3dbe11c81a90439 0xe427b8c67911e1 0x2c1c0ce4f738cf2) (w 0xd443884f758cf2 0x37a415d47118de6 0x1a0e1a886829bd3 0x3dde42582cb106d)) (q (w 0x122a631c5bd18c5 0x159448f448b80a2 0x332c69e45659a7a 0x1504420491f88aa) (w 0x15243c64ccb909a 0x1d746f445498a9a 0x37a62a088f48a9b 0x39d27bcc33310ed))) (q (q (w 0x331c1be4f7b8362 0x175435845498a92 0x1b2c2098bc0998f 0x2e8c0ce4bc18d8e) (w 0x1edc204851e9efb 0x102629f8b510e42 0x31527bec75d1ef9 0x54479c4c558de6)) (q (w 0x3dfe19c8eaa9e73 0x1ac2106c32d0419 0x17fa7c0c39b0bbe 0x15761b086f30aba) (w 0x301a2ffc1d11ce9 0x98c31d4c078b7a 0xd8477e4f8385c2 0x2f9e1758be69dfb)))) (q (q (q (w 0x16d2348c6910d59 0x24aa7c2c1d9039a 0x15ec45e4f8784b2 0x16044604f898b02) (w 0x3e3609c88769f17 0xe001873d0265 0x1ab2099c57b1111 0x1a7a39ec2f50cfa)) (q (w 0x3e3e38482cb09da 0x23ba7c8c267064d 0x3c8c43e4f9388aa 0x221416588c69e47) (w 0x3a763848e9c9f2b 0x3e5e318820914a1 0x3e6647a854111b5 0x195c32c80b712d1))) (q (q (w 0x195c138865892d3 0x19f477442718de6 0x3e7633e86aa9f37 0x2e3a7cfc54310d9) (w 0x15fc4674fa18bf2 0xd245dd89829f47 0x230460988e49777 0x1bcc6d183269827)) (q (w 0x23bc44388f29b47 0x1c0437d8fa591ea 0x23bc3f288f29f4f 0xd5c70c47e591ca) (w 0xa6432c4fa98336 0x233a7d5c6f30516 0x3c415e4fad9e52 0x3dc5ff863a9f5f)))))) (q (q (q (q (q (w 0x3ec60e582bc97ff 0x23ba7d9c4630c65 0x1a0470c4fb58e0a 0x3ee6379819b1f6f) (w 0x20fa7ddc4611261 0x235c4688ef79dee 0x90c1c64fbd90e2 0x3f067b286de9f7f)) (q (w 0x231a7e1c3a711cd 0x22927e2c85709fa 0x13f44194fc789fa 0x162c7e284571096) (w 0xb8c66c4fc98b12 0xe340b88fb09f97 0x13f44804fb185ca 0x3f1c4294fcd90ce))) (q (q (w 0x21bc2a788c89f8f 0x16242a08ebc9f9f 0x153c43c4fd18b1a 0x15047e64fd391f6) (w 0x13bc46b4fd59f92 0x3f547e84fd790ce 0x3f1422a89129fab 0x21727ecc5890b16)) (q (w 0x5c415d4fdb89de 0x3f7e78d8e749fbb 0x238c46e825b11bd 0x143a12dc8e110e6) (w 0x30844e88cfd0bc6 0x245425a85128bc7 0x16fc49c845d0822 0x144e63f8b131056)))) (q (q (q (w 0x23ec46e8f6711ed 0x178e35a85e291bf 0x2b227b3c4c109c1 0x3f8615e84e5004a) (w 0x3d8a7f1c4551261 0x3f5466588e31bda 0x32ec2714f639f92 0x3f9e212855e9fcb)) (q (w 0x100a0a1c1430a65 0x100e2cc86f51596 0x18d4360843f0a65 0x100c5648df10dea) (w 0x12fc1cc819d0486 0x139427083dd0a2a 0x1c00480b3016e 0x23da201cc2d057e))) (q (q (w 0x3f927f4c8fb1622 0x3b8c4c84fe5876e 0x24fc49e8b8d1832 0x27dc1db8c6d1976) (w 0x32ee0cc8f7a927f 0x249a771cfe911f1 0x212c49b88471bde 0x6c451686f49ef7)) (q (w 0xb94124838d0332 0x3fae2cc8aca9fd3 0x3efa7f6c3b709c5 0x1c945314fbf86b6) (w 0x22f42a1886e94c7 0x274458186569fdf 0x14527f8c6b50cf2 0x145627084e507ba))))) (q (q (q (q (w 0x20e27f9c5bf14c5 0x229444e88a1132e 0x376e6ed889a9feb 0x9247fbc5d914a1) (w 0x136c5804ff9832e 0x3ac5874ffb8046 0x2c3e27688ce81d7 0x2ffa7fece3f1ce9)) (q (w 0x138415e848f039e 0x7542da4bff81ee 0x11847e94fff8362 0x202458989311ef6) (w 0x13b47de4fd38e4a 0x2a4a7dec6951fa6 0x153c75f4a93832e 0x13bc46850019d7a))) (q (q (w 0x118443c500390c2 0x13bc44c5005906a 0x2d4c802500790a6 0x3eec47d50099262) (w 0x21c2804d009109a 0x24e2805c84f09de 0x3fd4429500d8cca 0x1aec0a589329feb)) (q (w 0x404603d817aa01f 0x149a809c6bf0de9 0x1ad46534527883e 0x10660818418994f) (w 0xc3a186c00f0619 0x3c188430f801e 0xc2e007830a8623 0x344a3e8c00f0fa1)))) (q (q (q (w 0x1af463a4d138b02 0x2b4e35d8ad298eb 0x3bba2bac5751bc1 0x15ac7834de18e0e) (w 0xdbe171836e9ddf 0x2d1a5b2c19916c9 0x1be419d4b4784be 0x15be2b78b4c8677)) (q (w 0x3b6a310c6ff0c41 0xdc411346f98ad6 0x276e00789da844f 0x248a386c19b0e19) (w 0x160450849238d72 0x2d360fe8c0e9423 0x2d6a48fc609123d 0x1c044924b5b801e))) (q (q (w 0x26263848988924b 0x3682607c705199d 0x15b466e4ccf8ae2 0x202e37b880a99bb) (w 0x2baa3c5c3710f15 0x1bec20a4aeb8df6 0x337e0078cde882b 0x3f923d6c56b0f59)) (q (w 0x3c6f54da18afa 0x29fe35c8a7e9bd7 0x27fa666c1971999 0x15b465749ff910e) (w 0x269e00789a68adb 0x16123a0c00f0e81 0x15f449f45858b02 0x2e460078b90927f)))))))) (q (q (q (q (q (q (q (w 0x15ba499c6bb1265 0x181c310456f8e02 0x32be37d8f148c43 0x1d8a625c3e31895) (w 0x1c1448f4763866a 0x1e7616f879c923f 0x26224a3c6f7128d 0x15c45f04989801e)) (q (w 0x1e2e381878a8ae3 0x10ea2b5c56b15d5 0x40042c4443b88ae 0x115c2ba4aeb8b1a) (w 0x58605f816097c3 0x234223ac39708e9 0x2ae449348df91be 0x3dea76dc8c3117e))) (q (q (w 0xe6460e4f0788c2 0x30764f184a30972 0x189478ac4611089 0x275e4eb8c249ef7) (w 0x20d642085431069 0x252c80284611c39 0x33ea70ecb131262 0x16fc6074cfb825a)) (q (w 0x199e333898e981f 0x38727f2c5fb0c65 0x265c4724e1d93de 0x23cc42288ef10be) (w 0x40167778876932f 0x17fa50bca171ddd 0x17fe6f8819905ca 0x26c280ac12d10ed)))) (q (q (q (w 0x199447a501785ca 0x8045dd9016a033 0xd244918c031a92 0x398673088989777) (w 0x14ca80bc12d10fd 0x2c446d3501b896e 0xe9c46c501d94c6 0x15d280fc4d519a2)) (q (w 0x4b446c502188b2 0x5bc10b502390ea 0x39d415c82bd0626 0x8dc1c681990352) (w 0xad4191502585ca 0xadc18d817aa04f 0x83c0f5821114fa 0x2fc40b49026a053))) (q (q (w 0x29dc6d2821f0366 0x3f4c2fb838b2052 0x39cc0c081871e3e 0x27e41914a77830a) (w 0x86c03c816b00fe 0x17dc7e9502783ca 0x29dc766819d204e 0x6040c38f1f204a)) (q (w 0xf1253bc1851ce6 0x245434f8da70cca 0x253c23087c7124a 0x3f4e813819c9b4f) (w 0x40942cc872d14ed 0x2274607883894ef 0x303e00786ed1142 0x303c813c4ed1131))))) (q (q (q (q (w 0x182c4615029801e 0xf12483c90711ce 0x21aa80eca63203a 0x228c45088391eb2) (w 0x348c7de800f114e 0x61c4798e731e3e 0x28b27acc181030a 0x28b60da86f51e36)) (q (w 0x29dc1c390251eb2 0xabc0b5832294ef 0x67410082190436 0x27cc11f82df145e) (w 0xb9c4f94f1b8c3e 0x20444bd8aea9eb3 0x23c447a86650d3a 0x6040c3808511e6))) (q (q (w 0x674100821b1ce6 0x8fc16082df145e 0x29dc7ac861f13e6 0x16ec22283ec95d7) (w 0x8042cc8d650c66 0xb7c10c821d033a 0x2bac4f981b5047e 0x172575ca770c3e)) (q (w 0x6a451a821902de 0x2bac1c483871a46 0x28bc1048a5680bb 0x17454a83891eb3) (w 0x29de53b8aeb070e 0x3ef60ce81a91d59 0xe2453b835506b2 0x2bac1c3805d145a)))) (q (q (q (w 0xf9e1f3803080bb 0x3b8a516ca951eb1 0x3c7c5894a77a03a 0x8f46078ab317c6) (w 0x88402e8b3b1ce6 0x3c7dd4aeb8302 0x23ac452884b0c0e 0x8f47398aeb11f2)) (q (w 0x2bae0c2805d1676 0x1cb40da86510571 0xe2c11b8aeb0dea 0x181c7f94aeb80ba) (w 0x17459d85f69dc7 0x6040c390089eb3 0x3d6678f8f591ce6 0x63c2768ef710e1))) (q (q (w 0x13b446b4ef78316 0x62c0c790091dee 0x234427690089def 0x23cc0c5818f1dee) (w 0x2cec78f8f590bee 0x19445ce4ef780ba 0x264c3f482e50e5a 0x2bac77b86f5036a)) (q (w 0x16fc7bd4aeb80ba 0x3bde28988ec973b 0x28b611f8a2d13e5 0x295c7acc1d11d59) (w 0x2fdc4bf4f7b94a2 0x21dc47a8e7317c6 0x34cc2f6889f0302 0x2cec11f8ab31ef6)))))) (q (q (q (q (q (w 0x36f27ddc05d15d6 0x22921b5ca7d06d6 0xdac0f6447388e6 0x8fc0da82191326) (w 0x1745758fbb1676 0x28b41ac8f7a9f77 0x28b659d823f13e6 0xb9c516823f0fd1)) (q (w 0x17602e8aeb1f76 0x36fa575cde70d35 0xaf409381b300f2 0x40c20c801904d2) (w 0xaf412f8a0c9b7f 0x3f4a506c3f90576 0xb7c172838b070e 0x3eee02e8103141a))) (q (q (w 0x1894460844f1dc9 0x239442285bf1b1e 0x1b0478f87250fda 0x6cc109800b0dea) (w 0x9844778103185a 0x274c11e822100ba 0x40c15d4fd39f76 0x1742fb8fd31fe7)) (q (w 0x16a27e9c8f31f76 0x67c15a80b71796 0x3fcc1458e7504ee 0x17dc41587db0b7e) (w 0x23cc47288ef1e3e 0x3f4c02e8fbb071a 0x1c944048aea9797 0x17dc2df88f51e3e)))) (q (q (q (w 0x23bc5e582c11f76 0x17da5e5c8f311ca 0x11846654fbb9f76 0x6147e685129fa7) (w 0x2d4a7f9cf1f0c72 0x61442f500989fa 0x253a804d009203b 0x63442f884509fa)) (q (w 0x3fcc80488770316 0x3c7c7dd87250f86 0x2f2e47788e51796 0x23ca7ddc2510cb9) (w 0x2d9c4064bcb9796 0x2d9e3b587b5061a 0x16fc27e84611709 0x227442988390cca))) (q (q (w 0x66478e4ff39146 0xd64118838c9e3b 0x40260c68ff486b3 0x2b2c6d081d1127d) (w 0x3ffc3f4493f98da 0x2f2c2cc872d05ca 0x3ffe1728cba9b43 0x1fa4328823713ed)) (q (w 0xafa812c1b50572 0x264c3288ba5974a 0x4094172838b0e5a 0x1746d086f5036a) (w 0x8dc3f44bcb9796 0x139c5e44da185ca 0x6641728a929793 0xb946918f1a9527))))) (q (q (q (q (w 0x372e5e5823f1b96 0x21410d804d1d89 0x258c4b2847113da 0x40c0c385ff0c6a) (w 0x8fc5498a2f047e 0x2a4e5e5805d1b96 0xe6c238848d14c9 0xacc2ff863512ca)) (q (w 0x8042fe8ec90436 0x1b047bd8d3306b2 0x3c722ffc6f5047e 0x6342ff4a6585ca) (w 0x2f2c02e8dcb1526 0x123c7b3865c8bff 0x37c431a89650736 0x17f476482b3055e))) (q (q (w 0x165c7bd82e51a66 0x1742ff8b3b145a 0x100a2fecbcb047e 0x6740f2836b0206) (w 0x36843f482df05ce 0x17f40da82191326 0x17602e8bcb047e 0x2eec6a4816b0435)) (q (w 0x26c476682e51246 0x5a415b436b8692 0x29fc3ae8ba30f3a 0xdac1c58231046e) (w 0xdae02e83490d72 0x187c11f8c871d9d 0x100c59d836a8807 0x22921b5c05d0692)))) (q (q (q (w 0x3ae2201c00f2052 0x3874201819d0442 0x271c0c381851ce6 0x299478f805d0302) (w 0x100e02e8d4106d6 0xb9c1608187132d 0x13b446844038806 0x409c45245fd91f2)) (q (w 0x187e532819c8bff 0x1e76110823d181d 0x402423989ef1bb5 0x16fc0ce89c70582) (w 0x271a4cbc8a5113a 0x3ae40ce899705ce 0x17400788a50f3a 0x199a4cbc36b14ca))) (q (q (w 0x24b42e583c50cd2 0x7bc4e382c114c6 0x24c4208845d033a 0x150c47045cb9626) (w 0x63443e89ef0ccf 0x25ec589894f1096 0x253c4224a2d929a 0x3ae411e894d12f6)) (q (w 0x29944cb8a2d0b96 0x171a2e5c05d06d6 0x298c4968a750cd2 0x265e0f789c70582) (w 0x3ae411e81811c39 0x20242088997033a 0x3c0c0078b131262 0x23e447388f71142))))))) (q (q (q (q (q (q (w 0x3c7c1b58a650b96 0x172e02e8d4100ba 0x265e1ce819f1449 0x3dc17384e3057a) (w 0x13f42738a2d90be 0x29fe007882b0fb6 0xd5c46c86b71c31 0x21d43ba819d1e22)) (q (w 0x18ec27089c7126e 0x3dc173818f0316 0x3c7c44f8a7f121a 0x100c53285cb09ce) (w 0x63e479836b00ba 0xb9c0c58bff1d09 0x28b253fc8530eeb 0x29fc007882b0fb6))) (q (q (w 0x28b602e84e709fa 0x1dd627387751219 0xdcc3ba8a2d11e5 0x165c78f836b031e) (w 0x23bc2e5805d0806 0x9764e9825c831f 0x187a1b9c19f1515 0x8fc6438eb91a82)) (q (w 0x63e02e836b031e 0x335c2cc8a650e59 0xdae02e818f1a82 0xafc05b84750a29) (w 0x23c22283bf01fa 0x3f9400f800b05ce 0x16ec4c9821d1cea 0x8fc0da8eb9033a)))) (q (q (q (w 0xe147f485990bae 0xdac37a8d4119ae 0x2a1a02ec05d031e 0x153c3f7418f84d2) (w 0x100e5ce88e486d7 0x20ac48a8f071261 0x229c7f988a08a2b 0x403445145cb914a)) (q (w 0x175e45388a1113a 0x2a1a30fc1a91325 0x16fc6b3477584da 0x3f34489880910c6) (w 0x29dc39284fd121a 0x243430389128fdf 0x278607e89e0945b 0x29fe0a4817f1e4d))) (q (q (w 0x22e445a836b10d9 0x403445a4a939166 0x2e7645788b31172 0x219c42e900d10c5) (w 0x29dc5ce82d910c2 0x2f2e07c8c509777 0x93c15a834f0645 0x7ac7408aa3043e)) (q (w 0x5ec0c8814900f2 0x17400580790292 0x219c644886297ff 0xf121bbc2d906ee) (w 0x1a7434f83a319a2 0x26b44de891506ee 0x1f0c3e287c704b6 0x5fc5498be30b12))))) (q (q (q (q (w 0xf16739817b01ae 0x5ec1e280d711bd 0x85a1e2ce73139e 0x7ac19582b514fe) (w 0x5ec53e807302f6 0x1cc1e286bf029a 0x1da21e2c05d17fe 0x3cdc4928def1b4e)) (q (w 0xb040bd89ed00e6 0xf1451d80f9028a 0x39cc5dd43c59ce6 0x199449348df9e3e) (w 0x2184433885d10c6 0xf1446f49279012 0x5fc43543c580ba 0x228c2e5836b86d6))) (q (q (w 0x39cc00788a71142 0xb6449343c5878a 0x3c7c73987ef0e4a 0x17473983c5173a) (w 0x165c5a38ea2878b 0xf122e5c26b0d7a 0x2acc44d47ef9676 0x16fc239854111bf)) (q (w 0x228444e885305b2 0x1740078895114e 0x249e19a8e6488e7 0x146603b85190895) (w 0x2acc5f1817f1fa5 0x1fbc2398c7f1626 0x29fe73983c51e3e 0x23ec450892710c1)))) (q (q (q (w 0x1ddc53f89279166 0x1fbc2398f1f0e4a 0x36fc1e28e7300ba 0x3c7c6ff8bba878b) (w 0x2cec02e83c50fdf 0x3f1c1b58ff2878b 0x3c45388a11146 0x11ca1b5c05d0fde)) (q (w 0x3b8a239c00f1f8e 0x2364456885b05b2 0x1fbc2a08ef68fdf 0x2c4c3bb89271566) (w 0x17478f86390e4a 0x249e1e2836b08e6 0x1e3474d8cf51919 0x1c9452187770676))) (q (q (w 0x28b44878855158a 0x13e47e38fcd1226 0x11cc49384fd09ea 0xdae02e83c506d6) (w 0x27a21e2ca3b0015 0x11ce1c180f11476 0xcb4191490f86d6 0x3da4110875d1222)) (q (w 0x3b6c5148b411e82 0x3f8c404844f00d6 0x3c7c3928c7f0a2a 0x14560f5805d173a) (w 0x28f478f82c114ed 0x31e06381229227 0x243c28a89130015 0x1f9228ac8ef06d6)))))) (q (q (q (q (q (w 0x190c128863b0582 0x3dc270847911e2 0x13b42738de7119e 0x2d443fc87251012) (w 0x145478f88f51227 0x145659d836b121e 0x40a463584e71609 0x60c41c822d1236)) (q (w 0x228444e88a30cca 0x3c1c18895114e 0x199430d86c8921f 0x23b447483351d36) (w 0x323419889109237 0x12d43c1878d032a 0x116c22e891b1272 0x2c4c40c82d705a6))) (q (q (w 0x3c7c3928a7718fe 0x14544878b9d0bae 0x244248dc05d06d6 0x1a6436485c703ee) (w 0x2064169854b0a8e 0x1c9453b881b1012 0xcd447b876911ce 0x1da602e8b9d11f6)) (q (w 0x23de2a08bf7195d 0x175c48d8f1f0ed1 0x1741b58515121e 0xafc05b8c2c8baf) (w 0x289448988ec8ed3 0x138c1ce882b0fb6 0x139c2708769033e 0x3c7c27688cf01ee)))) (q (q (q (w 0x1742eb836b121e 0x303a2ebc8ef0a2a 0x243e0c18839045a 0x244e00788951142) (w 0x263a46fc7c111bd 0x1174114822519ea 0x3a6c3bb854b0a8e 0x237c3928b1318fe)) (q (w 0x18e478f88b11dee 0xdac28a85d71226 0x30c22ebc8ef00ba 0x67c3c682bd191a) (w 0x33d42df8a250676 0x1ddc3f687db11ca 0x13e427a87251056 0x3dc27384e3073a))) (q (q (w 0x22c447a84ed119e 0x14542eb85f71e3e 0xcee477805d06d6 0x1ae419483511ef9) (w 0x145602e88b086d7 0x1ae41958ba31b51 0x64473882168baf 0xcac1a9834d056a)) (q (w 0x279c0a480791d12 0x64246fc6b903d6 0x5ec1a9891380e6 0x9a407c8145064e) (w 0x11cc35c88df0016 0x36fc2398e7291bf 0xcec02e88de88e7 0x87c1198eae9237))))) (q (q (q (q (w 0xe7468e819f043a 0x115444b8d13172e 0x3fd459c8073089e 0x3c44e885305b2) (w 0x3c48d8895121e 0x8b4635490f80ba 0xe0c58281831072 0x3c2738fc70bfe)) (q (w 0x17448d8895121e 0x237c450490f801e 0xcec02e800f121e 0xdac0f48f7c91bf) (w 0xdae4fc832683d3 0x139c27684e1119d 0x246e07b885e921f 0xe742898d13117d))) (q (q (w 0x1ec422784d519a2 0x144e4a68c7f1fc6 0x1fbc26986b71751 0x2c4c28987b10a76) (w 0x233c78f86c3129a 0x256406b80f11ce6 0xcec02e807902f6 0x3fbc589451391be)) (q (w 0x3a7443a47ef9fc6 0x86c0cf8221144a 0x112c028839d043e 0x1fbc6ed807d0892) (w 0x113c589882b0fb6 0x7e431047ef98fe 0x1e34646871b1222 0x24e416b82d3096a)))) (q (q (q (w 0x7e639287ed1dc6 0xe041438e6d0961 0x18e4160869b06fa 0x28940cf8c2d057a) (w 0x1fbc45842d38b7e 0x285c45644b180ba 0xb4a310c89510da 0x20ac3bb88090fb6)) (q (w 0x42c2c542d38e4a 0x23640c18543126e 0xb4c44e890d10ea 0x138c23c839d0c42) (w 0x13b44678103121e 0x4dc0a584b109ce 0xb4e004805d0292 0x2c4c22d845d03f1))) (q (q (w 0x1b0c16941f998fe 0x3c7c28988df0676 0x22ac07e8c5085a7 0x1dc7b7445b89da) (w 0x3f8c4a788a91076 0x9a42eb81a908b6 0x116e39287c30016 0xdf40ce82c10bc9)) (q (w 0x39345d1832d06a2 0x2c42c826906d6 0x63c00544b18d72 0xdac196837d0582) (w 0x7e427684fd0962 0x174392877708b6 0x11742a4445b8d72 0x31fc5898777044a))))))))) (q (q (q (q (q (q (q (q (w 0x18ea258c7251222 0x13b448688cd05d6 0x67443a81bd0962 0x2e8c196835306a2) (w 0x22bc005826906d6 0x116e02e86b908b6 0x112c1ce83731449 0x113c454883b00ee)) (q (w 0x1f0c63f8fe3129e 0xdce41587db0e4a 0x243c27189970ed1 0x233c289c0fd1926) (w 0x2c1b984e709da 0x2a1b9c82b0fb6 0x139c27688cf0a26 0x20ac3ed837303f2))) (q (q (w 0x135406b89ec83f3 0x22fc03b844b073a 0x3f8c3d8844f126e 0xdce467894d18fe) (w 0x3f47f189ed117d 0x624421437386e6 0x3bbc1c08875045a 0x23643bb87bd0582)) (q (w 0x1264392894d150e 0x3dc4878479016e 0xdcc276890d119e 0x7e4457800b113a) (w 0x237c19d805d08b6 0x245430a418985a6 0xcee3e787c70f02 0x163430b86131655)))) (q (q (q (w 0x3c7c0c4433b8676 0xdce7cf88ac8313 0x116e0c482d31399 0x22fa0fcc60703f1) (w 0x3f8c22789370a32 0x2b44878f1f18fe 0x7e40c4800b016a 0x17446f82d308b6)) (q (w 0x3a7411484b08a27 0x4fc43a8a1f1e3e 0x2d4056890f0a26 0x227445781890016) (w 0x17446f82d303f2 0xcec30e422988b6 0x8a454382c10677 0x116c48781f9115e))) (q (q (w 0x2c05980ad016a 0x62416988df00ba 0x1ae41a9836a8313 0x6260c488ee83f3) (w 0x171a114ca030ae9 0x39941688a630662 0xb4e392877705b2 0x2bea0c4c18911e5)) (q (w 0x9f445d445b8d7a 0x1024495845d0952 0x3c44777837d1626 0xccc2a18e9d025a) (w 0x25343de87250eee 0x1e44ac427d801e 0x12a607c89ec8813 0x1ef45898bc90a39))))) (q (q (q (q (w 0x47c18344b1929a 0xafc05c81a90526 0x9b424d87751926 0x1ad4584411f81fa) (w 0x642289c6610cba 0x7ac4f38ddf01e2 0x2a8c719451980ba 0x7ac03c8e810282)) (q (w 0x1baa0a0c1890a32 0x14662528397096e 0xfbc21b8d071181 0x1ed4669851b073a) (w 0x12142c487c3135a 0x18e23180628a93 0x1f2a2e3c0511909 0x3e64589406b80d6))) (q (q (w 0x6441c183c48bcb 0xf1653d817b00e6 0x115c667460780ba 0x37f41d18ab91bde) (w 0x26f4032807306ee 0x1f140bd89ed1402 0x1bb42c48a7b0f86 0x3a2c03287a486ef)) (q (w 0x12a40bd8ccb1192 0x235c00580f902fe 0x181c0be83770a82 0xdde239805d1162) (w 0xddc02e81f90789 0x83c52b43778282 0x6742eb82910646 0x63c0d4838315c2)))) (q (q (q (w 0x2c07e8c5104d2 0x6240a0805d06ee 0x18fc2d188e486ef 0x1f0c4d687f719a6) (w 0x150433284850b12 0x179446788f511e2 0x399407343a3961e 0x4a400a836b065a)) (q (w 0x26b45a18cd30256 0x1f0c3d684850f02 0x233c47888770f9e 0x1ae4630829d0b12) (w 0x5041bb83a31162 0xddc1d181f900ba 0x383a00acb0f0282 0x39e47a88f10a82))) (q (q (w 0x7e61c082211455 0x15043328bc10b15 0x26f44bd88f511e2 0x22c40fc87790efe) (w 0x13e427084e30922 0x183407384e709ea 0x335c0c782c101fa 0x3f462881a91be2)) (q (w 0x1741bb80150016 0x236c59d81410312 0x39e0be8862802b 0x134c1d683c908f5) (w 0x50666888e909aa 0x27920fcc5191591 0x14fc0a0836b81ae 0x25345898c7f0f62)))))) (q (q (q (q (q (w 0x217a0a0c4ed006e 0x113c596837782fa 0x1e043e188090b1a 0x13b466887b3135a) (w 0x15242a1887706d6 0x13b40a088b111e2 0x542fb8409119e 0x48a0a0c05d0312)) (q (w 0x86c01882351ba2 0x5f443343a380d6 0x21da169cbe305a6 0x8ec0ce437786ee) (w 0xad410e8dbd075b 0x11e4331865d04c6 0x214c5b682d9085a 0x3c446785ff01ae))) (q (q (w 0x24204807913ca 0x78c05143c5912a 0x1b3467a82d703ee 0x1e0439189bd06fa) (w 0x1f3c3e289db066a 0x3c2a085891162 0xa7427688f50147 0x10b420488ce885b)) (q (w 0x18e401b805d113e 0x5060a080151a82 0x39a239c23b0c3d 0x39e45a887b165a) (w 0x111c1ca842115b5 0x334c1ce8c13105a 0x150c22780e7089e 0x24c43bb88090f62)))) (q (q (q (w 0x624392894d1626 0x5446784ed0bee 0x12a446040e780ba 0x504005847b8c16) (w 0xe02073c0e711ca 0x6a41608df1156a 0x2b2405b8769150e 0x145400780fd0952)) (q (w 0x1c944988777089e 0x624005889f001e 0x145600a814101ce 0x2c28a847b11c9) (w 0xcd452e447b8282 0x23d445885410cca 0x1456160805d001e 0x1de411a89bd193d))) (q (q (w 0xcd4170837d033a 0x23fc43189670a82 0x62402e8515116a 0x3f427384e309fa) (w 0x217a28ac00f0582 0x227c28a8c871ba2 0x1da454381a912ba 0x243c2718491016e)) (q (w 0x3f423d84e709fa 0x50400a80e70016 0xb6457340e78312 0x14f429f82d288f7) (w 0x1f0458988ed1172 0x12a445442d3801e 0x2d0a28ac8af0c16 0xcd409888f702b6))))) (q (q (q (q (w 0x165c47a842d1f32 0xb4c28a88cf0c72 0x50444f800b04da 0x1740738d41002a) (w 0x47e08f800a802b 0x47c46784ed0029 0x5602e814101ce 0x8ec073c1a90431)) (q (w 0x5600a88da823f 0x4c639287770fe1 0x30420a0c6971571 0x56e34c86c90b7a) (w 0x23d4169c66517f1 0x404c00a442d91e2 0x227430588968a2b 0x3aac2f68ec08a33))) (q (q (w 0xb5c2de83d10c5e 0x20643328b110d32 0x15263928809089e 0x3b244ae84470281) (w 0x18cc31a815b03de 0xdf411082d71ef6 0x152445183351d36 0x113c58988190eee)) (q (w 0x50639288091262 0x325c2de8de70d31 0x24c4404844f0282 0x123454c41418e4a) (w 0x2dba0adca850892 0x1f40ad42d7816e 0x2c472860b1182 0x152629982d702b7)))) (q (q (q (w 0x34cc105820902cd 0x27d406280eb033a 0x2394305885f1182 0xb6443b8f1d0a92) (w 0x335429d854f0582 0x227c4788335085a 0x14542fb88b10282 0x23d402e8189002a)) (q (w 0x2784204800a818b 0x31427688cf09ce 0xa3c68640c5802a 0x1f0c41088968283) (w 0x14ec29185891af2 0x48a105c479113a 0x3121f0c3dd07c2 0xe82062c01513de))) (q (q (w 0x279444b883901ae 0x2c028840100d6 0x22a21d0c00f113a 0x2794005442d9b92) (w 0x1ec426980d70a2b 0x172c46783a1129a 0x2ff46da43a18312 0x6743bb8263135a)) (q (w 0x23d411082351886 0x86c28c85971162 0x11cc02580510802 0xe8400588cf0d76) (w 0x125c2e588cf09da 0x14d429b8479093a 0x31435d818900ba 0x40c27043a1802a))))))) (q (q (q (q (q (q (w 0x139c27688cf092e 0x14ec00a80c51626 0x13144b045358742 0x15261368b990cb6) (w 0x152400585970789 0x172c007853b0d76 0x17fc10588ce878b 0x62400783c5092e)) (q (w 0x82e02e80150b96 0x22c447a82211885 0x144200821b0a32 0x9b469843c58096) (w 0x1f3c3c083c50016 0x17429d85cb0b12 0xf1600a86bb0a72 0x13f4487891b119d))) (q (q (w 0x56a1e2c3c509da 0x14d41e2849d0a46 0x3140c483a10416 0x5600a89ef002a) (w 0x52062ca99088d 0x56e00a8149139a 0x1bd2105c103119d 0x2d021d0c15b0d82)) (q (w 0x286c67643c5889e 0x227c45888770cca 0x2c09f88f111ea 0x266a223cf390296) (w 0x139c27688cf13c2 0x5402e83a1088e 0x20bc1108bb88743 0x22c446d889f10ee)))) (q (q (q (w 0x5402e8153009a 0x54e00a898b02b6 0x111e472860b1181 0x1ac25e83a30321) (w 0x4dc25281a91216 0x7e40278047009a 0x40c005890f185a 0x54c27688cf09ce)) (q (w 0x56c00a818900ba 0xe8e7b0884082a7 0x4840f687cb0321 0x2b242708c87010a) (w 0x2b40598009150e 0x21da28cc135016a 0x236c478889f1d62 0x62409a8519119e))) (q (q (w 0x2b405a890f0742 0x1740ad801502a6 0xe864cd801482a7 0x54c00a814702a6) (w 0x13c0238a8482a7 0x3f44223892e8a33 0x2c026806b0a32 0xe641ec406b9bd6)) (q (w 0xb044b08925072e 0x2d432e82bb0cc6 0x350403580b3015a 0x62446d88cf09da) (w 0x1ae2cb8153002a 0xf660ce82630831 0x236c47a80a3113d 0x3e0c7e64037806e))))) (q (q (q (q (w 0x150425840a3833a 0x22b474d889a8963 0x12c602e81030962 0x22c422383c50ea1) (w 0x28c25888db113e 0x36c411083d9006e 0x11c02684730436 0x54092829d0016)) (q (w 0x54c6a0806b0c72 0xde02e815b0312 0x324c051c513150d 0x1ac01b80b3016a) (w 0xde2cb8153002a 0x2d4330406b8742 0x1aec035815b8166 0x540a98597006e))) (q (q (w 0x1b201bc8f3002b 0x24ec186406b88d6 0x1b63bf877106fa 0x40420a9c1b31dc1) (w 0x7ac19543a18296 0xf6613183f2878b 0x2e1a1f9c0d102cd 0x353a258c00902a2)) (q (w 0xf7c1e0451381fa 0x10ac369883087bf 0x14d62478b8c8a47 0x2a9a2a4cb731975) (w 0x100425845a3824a 0x264420f88268963 0x44c060878c883f 0x60008df68b97)))) (q (q (q (w 0x29722ebc0fb1935 0x29722f2c33d0cca 0x1ac435482c10cc6 0x44405f802c8c0f) (w 0x3784447402d821e 0x30ea309c885106e 0x72c65046158baa 0x187e0f58d0a8c3b)) (q (w 0x220a310c0ab01a1 0x405c47146979582 0x1fbe30488ee8dd7 0x1fc600f801b09c5) (w 0x64a410cc431161 0x109421586330442 0x295473b84b90abe 0xcd45fd88c70c0e))) (q (q (w 0x14ec45e88a910ae 0x3c35a86f30c72 0x2fea0c9c5690c1a 0x22c4479885f066a) (w 0x1d42413c569001e 0x1d46458884508ae 0x8843a8880f1159 0x12e42af842b0c66)) (q (w 0x2e7c2ef844716d2 0x1bcc29d8b2f104e 0x64c57f817f001e 0x1ad42b1818102fa) (w 0x11d47f341938ad2 0x1ad42b1817f0326 0x1d420c9c6b511ea 0x22c44778845045a)))))) (q (q (q (q (q (w 0x158c460817f11b6 0x31020c9c6b50326 0x64c47a4751801e 0x6042b141938d6a) (w 0x227c0c9880f8d6a 0x1e0441041938d7a 0x139c29d85890f9e 0x88447a856915fe)) (q (w 0x12fc2af84250cee 0x2112410c6b50326 0x23bc4ed822d02fe 0x23d427388db1162) (w 0x1ad40c985631042 0x64e35e889f101e 0x3a6a2b1c2cf1a5d 0x64c69c480f8ad2))) (q (q (w 0x208633e8b7c8327 0x201a39ac2c10e69 0x178462e4807884a 0x20b63f788c0904f) (w 0x18ea3e9c0af0fa5 0x1f640ce484385de 0x22f422a88dc90b3 0x15a44068876916b)) (q (w 0x22fe120821c9177 0x322a237c24108dd 0x15a458948df872a 0x243e2598380921b) (w 0x162248dc12d16cd 0x15a448d45898ad2 0x24462b489109237 0x36a2493c1eb113d)))) (q (q (q (w 0x65c7fb492b84ce 0xca44958326925f 0x24de0db8cfe9257 0x16ea49dc1ad1eb5) (w 0x10f21dec3bd036e 0xc0a4c5c5691f26 0xcb46d6418b8316 0x21124cbc37d0442)) (q (w 0x265c1c0499b8306 0x1d4e3a987e6932f 0x5ea3f3c5691629 0x74c62649139226) (w 0x278658182ba93b7 0x37124f4cab9118d 0x15a42674a178ad2 0x16362b4858c899f))) (q (q (w 0x147a4a7c569129d 0x15a428e451f8ad2 0x146e2b4851a8a3b 0x161a2c5c5690b15) (w 0x15a426a45878ad2 0x135e2b484d689ab 0x1342269c56909a5 0x15a421e44d18ad2)) (q (w 0x28762b48a1c887b 0x2d7250fc5691671 0x15a45af4a258ad2 0x1c962b487249457) (w 0x1ca2496c5691259 0x15a441547298ad2 0x28b62b48b509057 0x1bc24a6c5691299))))) (q (q (q (q (w 0x15a45fa46f18ad2 0x20562b4881494bb 0x2fba53bc56916b5 0x15a44af4a7b8ad2) (w 0xeae2b483aa92bf 0x295253fc56917d1 0x15a46144a558ad2 0x2ace2b48c229527)) (q (w 0x3202085c5690215 0x15a41d74ab58ad2 0x2ae62b48e98875f 0x2ac2498c5691261) (w 0x15a44064ab18ad2 0x2b162b48c4e901b 0x2492573c5691709 0x15a474f49258ad2))) (q (q (w 0x2bfe2b48e5c95f7 0x1c824c4c5691311 0x15a449c47218ad2 0x20a62b488289273) (w 0x1e2a40dc5691035 0x15a45b0478b8ad2 0x2b462b48ad0960b 0x1052584c5691e21)) (q (w 0x15a466f44158ad2 0x2c462b48fc8961f 0x3f62589c5691fa9 0x15a474e4b158ad2) (w 0x2cbe2b48f869657 0x407a59cc5691dc5 0x15a421d4b478ad2 0x2d462b48d928877)))) (q (q (q (w 0x298a5adc5691ec5 0x15a45a94a638ad2 0x1762b4805c96a7 0x52169c56905a5) (w 0x15a447b40158ad2 0x6262b4818891ef 0xcea5aec5691fc5 0x15a413e433b8ad2)) (q (w 0x4c62b4813084fb 0xda5afc5691a35 0x15a43ce40378ad2 0x1e762f08ce68ad3) (w 0x1e72344c2f30d11 0x6642f082f719d6 0x1ec426a479d910e 0x27864f0865c96c3))) (q (q (w 0x6723fac0250fe9 0xa447ba48219042 0x2d8c0028d7e96cf 0x740dd4b6f9cae) (w 0x2e164c2880c803b 0x2e1e10c8f010435 0x232a5cecccf119d 0x2e765ce88d90aea)) (q (w 0x374a5cfc3fb1321 0xa543af4ba98d72 0x1e325ddcb7d198e 0x2dc25e4c4f709f6) (w 0xa5417e4be98b32 0x175430e8df297df 0xb0411087e88c3b 0x2fde1bf837d17eb)))))))) (q (q (q (q (q (q (q (w 0x2fe61718a330d59 0x8cc49b859907d9 0x2ff61308a8697f7 0x1ac435685df1689) (w 0x114429f858a968b 0x246048824e88a3 0x144a5ffcd630bcd 0x74c78e45138aee)) (q (w 0xb8c5198ee8981f 0x2cfe24c8b3e9467 0x2df2608c5fb1a4d 0x81c0eb4c138d0a) (w 0x15f47f64b8f971e 0x30a6733805c9847 0x28b2618c0791a05 0x244824c41937a))) (q (q (w 0x28f44f38126920b 0x163a51ec38301e2 0x115c2c5458f829a 0x1afc0a78d16989b) (w 0x11240318052829f 0xaec0d989f880c7 0x34ec10b4c4f857a 0x31864d684d498bb)) (q (w 0x3774635caa30339 0x26ec26a4c7f83d6 0x320637484ef16a2 0x115c2c58a030875) (w 0x16ea21dc6ed0dd2 0x6dc5f84a03836a 0x322e70b817a990b 0x307a64dc3bb1c89)))) (q (q (q (w 0x116c63982bb03fa 0x307e35e826b15ee 0x274264fc09708ed 0x1f9a2aacff10aaa) (w 0xb8415d47e7890a 0x333e38488b09977 0x337e2f0823b0c61 0x33ae2f08d950c69)) (q (w 0x1b7a676c7b119a5 0x35ac2514cf58522 0x8d44d28d0299ff 0x1403e879a934b) (w 0x49428e479b83da 0x29266e68a489a1b 0x2ed264ec5e11939 0x75c31a85f90bbe))) (q (q (w 0x2dbc3714bb58c66 0x175431486a30dba 0x1ac25b7cbb50bbe 0x1ad432b4bb5993a) (w 0x1b8c35089629a2f 0x215407088829a37 0x1a5e25986969a3b 0x127a693c6b51ee5)) (q (w 0x17ec62c4d2f9c9e 0x17845058be898b3 0x2a645c7819c97d3 0x304c5f486871182) (w 0x1c946064c1396fa 0x17ec64e8c5e981b 0x317e31786b10d52 0x327662f85e11981))))) (q (q (q (q (w 0x7a2660cf5718bd 0x8d431941e98292 0x327664e8cc11a63 0x1ae4660c5810de9) (w 0x26de4db8be49a77 0x34c5f2c0851515 0x17845b789410376 0x1ab414889b705c6)) (q (w 0x317c2ef8c9d0d0e 0x135a5b7c5811a76 0x1ec7724c5f890a 0x2dbe6098b6e993b) (w 0x3ad469dc0051495 0x1aa4316821d1a3e 0x1adc2c080851e32 0x396c0c84d4f9982))) (q (q (w 0xbbc1718827033a 0x2d5c233846b0d5a 0x304c5b78f191a9e 0x209e11a8dae88cf) (w 0x3b2a5b7c4671181 0x353e1768c138352 0x16ca6b1c2d910ad 0x1bc26b3cb7907b6)) (q (w 0x3e544544d799486 0x3b7c65e85b49aff 0x1ec426b49f793ee 0x356e6ad8a2c9b27) (w 0x1bcc14c828b0cb5 0x1f3617287cc9b2b 0x319615e8c650d61 0x1ca2639c6bd18e5)))) (q (q (q (w 0x52453e4bad975a 0x18b42d682189b4f 0x36d62a085889b63 0x18d26e2c6b90dc1) (w 0xa4416d4dc98bb2 0xd141188dac85b7 0xbcc7ce4dcb83ca 0xefe00f83be9b9b)) (q (w 0x2fbe3548bef0d61 0x1282413cf49104d 0x198440e80b50a52 0x1af41338fab064e) (w 0x86c00e82188a53 0x112c1fd83b2803b 0x9d21d9c4690892 0x11842c54275816e))) (q (q (w 0x37462a1851e903b 0x386414788591305 0x1a1c70c485983ca 0x207441f49838336) (w 0x18d422285b6903b 0x7142e7483f843a 0x374e1ed83be8b9f 0x6b46e4821d0b6e)) (q (w 0x305452845b78bb2 0x257410e4c158c62 0x8724aec0851c8a 0x1e8c4a64de7990a) (w 0x8842de89189bd7 0x112a48cc6330c5e 0x196a03ac0750b02 0x664133892b1c56)))))) (q (q (q (q (q (w 0x1282133c26f0d7a 0x9be25c8525016a 0x30525a8ca9b16a1 0x2c6c1df4c159e66) (w 0x67474b8a0f043a 0xbc617889f2877f 0x1b32309c6131105 0x13ac3c64c419882)) (q (w 0x20245964def89d2 0x26ec6684b2d8eee 0x1c826f8c4ef0b1a 0x37426fbc6fb0a9e) (w 0x2d844a64dd1825a 0x37fe30583a716c3 0x31025aec60916b9 0xd043894c41866a))) (q (q (w 0x6cc0c44e0f867e 0x285270ecd57057a 0x371c44f4e2b9aca 0x229416588949b8f) (w 0x18b4028821a9c9b 0x40c0698c6d159a 0x17ec5174e4f80f2 0x96453b4e57832e)) (q (w 0x7941a2832494ef 0xc9637983f90462 0x13541a2c9a91721 0x1d42732c0e11cbb) (w 0x39ba4d1cb911346 0x2142c08b41009a 0x37040f5879a9ccf 0xffc0028e6712b2)))) (q (q (q (w 0x664042858105c6 0x347c6804e678336 0x2142c080050b8e 0x7b407d8c8a9a03) (w 0x8743168d131b0a 0x16040428d1f0016 0x322c0f64d859a02 0x21468982dd1d6a)) (q (w 0x14bc2024e6d8b02 0x87475a8ac3089a 0x361473684630c5a 0x160437a80851a02) (w 0x39bc75a8d128a5f 0x1754733852f043e 0x14be0cd8199010a 0x214c45180e11be1))) (q (q (w 0xfa42f348a39136 0x3ff435581991a03 0x1b2425a86729b0b 0x1c9440c83351882) (w 0x31f60568c7c9cdb 0x254a046c08d0245 0x26b45db435386a6 0x3a2e1ce8a5e9cdf)) (q (w 0x2a3429c4e99889e 0x242433b45378a6e 0xe5c1f486908cef 0x97c1358b550bce) (w 0x47c71982188d23 0xc7410f411f84be 0x13bc4194a8d8dea 0x243455584d29d37))))) (q (q (q (q (w 0x334274ec82b1356 0x236a74fc8e31fae 0xe9c62f4ea3890a 0x3aae07f89f898bf) (w 0x2a5a08fc1eb023d 0xad408f4a978af6 0x1ec510411f9d56 0x7ac03c821e9443)) (q (w 0x3ac675582b51d5f 0x22f2751cea30c85 0x15ec8094ec1968e 0x3b3e2a187209d8b) (w 0x285410b81d50d21 0x97c1358b5500f2 0x7ac08f82b50562 0x17845aa411f9d56))) (q (q (w 0x2af4598421785da 0x6741768217057a 0x85e758825f04d6 0xc9412f8fb10339) (w 0x67411b80e68d23 0xc94348831304be 0x368a192cfdd01cf 0xb9407382df02da)) (q (w 0x3f1c6fe40e7864a 0x3c4e382c105ce 0x3f1c31d85fe864b 0x3c0738aa90ad2) (w 0x324475c89f3051e 0x1f340738325033a 0x1b8429d86dd0cc6 0x207446843258de6)))) (q (q (q (w 0x3cdc27687c30afa 0x3c7c582890d0e4a 0xa3c55489f3047a 0x1b743808c911d72) (w 0x18ee37986e10a76 0x1bcc5698b0d0325 0x20763808a168d23 0x39cc74282c10cc6)) (q (w 0x1a3474282e70d22 0x1b8429d83250c76 0xb9e37987cd0dba 0x205c32b85210721) (w 0xb9476543258de6 0x14860ce82370352 0xb9c1adc35b06ae 0x18ee3d688dc85cf))) (q (q (w 0x27cc7d4828f1fb9 0x1f34379819d05be 0x5cc10d435b86b6 0xb9c1ad82310402) (w 0x15ec47042e791e6 0x198c48d88fc86b7 0x33ec55c87c3090a 0x61446a8e731626)) (q (w 0x1504379857f0b02 0x21f419b8e5906b6 0x240407388a50302 0x21ea1adc18705ce) (w 0x1f3612882630fa2 0x243240bc2631975 0x365446948d19e3e 0x1f1423c82d30e82))))))) (q (q (q (q (q (q (w 0x21c42c48b43066e 0x15fc0c08e6b15fa 0xb9c28b835b1cb2 0x1f323a0c18505be) (w 0x6047ee82511e56 0x1f0c39187f705be 0x1d0427685890f9e 0x39641ad852111ea)) (q (w 0x6045f1474185ce 0x227c17385170e82 0x39c44f474181ce 0xe340b98aa08f9b) (w 0x35f446848718462 0x387c10d81b50402 0x39ac0c0817317c6 0xd6c72c857f030a))) (q (q (w 0x145c118819b05ce 0xb9e3a087cd001e 0xba443847419e8e 0x21c622a88fa8f9b) (w 0x234680184550ca5 0x23ba3a0c7cd0e81 0x3c7c3788a430806 0x226c2bb85fe8807)) (q (w 0x8f4201800f0ad2 0xd6c1738a370442 0xa3c145879f1d9a 0x39c15d8d571df6) (w 0x346444c42e785be 0x24c400788a1112e 0xb9e0b882e686b7 0x1482201c9fb1515)))) (q (q (q (w 0x39d2173c2e70e82 0x260a0e5c1cb13b6 0x142417e452186ae 0x11b433d89af1dd2) (w 0x10f2236c1970336 0xb8c7cd443d88b2 0x19f44f08c528ad3 0x143a3a0c2e304c6)) (q (w 0x3ba466384c1147e 0x22660708c808f9b 0x273c0f58a6913d9 0x2141db83b91a16) (w 0x234c5ac88ce91a7 0x3c44d818510b6 0xdc4458829d0dd2 0x2e5c2278af1073a))) (q (q (w 0x61c11f8d5291a7 0x51c0058025043a 0x2bc429c85310296 0x3882298c581010a) (w 0x233c0c28853200e 0x30f40a5800b0772 0xdc445886e9001e 0x27bc29b48fd873a)) (q (w 0x23f42c7814d084a 0x2bc42c085311ad6 0x22c40c08b97089e 0x17da298c08506e2) (w 0x1352298c5310d7e 0x163e277853781c2 0x8c0f58ea91ad9 0x12144d684d691fb))))) (q (q (q (q (w 0x1af42c58e7b0f86 0x297c80586f50a86 0x23f400580fb119e 0x160437480d70046) (w 0x6140c0839d010a 0x23f61b888b1053a 0x1f0c4d6858f10bd 0x354c3708be30b16)) (q (w 0xc5c190823f0c56 0x94467821f043a 0x279c0a2800b0772 0x21437488fd02f6) (w 0x113c578839d0b02 0x61c29888d3172e 0xdc445881850302 0x7945d9838c8a63))) (q (q (w 0x17da469c21b1a46 0x305c23b45318a62 0xff406986bd047e 0x41c7448e810802) (w 0x2a5a23bc5810016 0x24ac67f88590ace 0x8dc35f8a45064e 0x87c525841d047e)) (q (w 0x2b0c01182dd1c5e 0x160423b80050202 0x6140c08187010a 0x28a4490447782d2) (w 0x159c1c484768acf 0x216c44c88e288ef 0x226443d48fd90e6 0x23f472f886311fe)))) (q (q (q (w 0x1afc7228be3073a 0x6045678c7d0d72 0x35c1b888b1030a 0x3ec46781690012) (w 0x86c18c8cc090c7 0x21423b88630712 0xdc4458829d07de 0x20cc377886088ef)) (q (w 0x1ed44d587c30b1e 0x2f8c47e851f0f72 0x149c20284211742 0x94467821d047e) (w 0xdc4458839d0772 0x2c525812507de 0x5ec4f3814d028a 0x61c0c0818508ee))) (q (q (w 0x2142c083711162 0x223446085310bee 0xc8c550824e86e3 0x14c618d82be88ef) (w 0x11da431c9f11369 0x7ac5108aa3056a 0x16044f385670292 0x64223bc009010a)) (q (w 0x11dc11a8aa31e6a 0x29f40788e8103d6 0x251223bc08506e2 0x13063558d870982) (w 0x370415980370d62 0x1ba4028821f142a 0x29f408180ff0b02 0x3a645cb4567810a)))))) (q (q (q (w 0x401c2b386e915e2 0x40c0788477119e 0x11de1b8800f01ae 0x4dc16ac13505a9) (w 0x21ee00285188acf 0x27b41c18d5707fe 0x159c0c848998b02 0x159e04289ed1132)) (q (w 0x140428384631c39 0x1ed428e847909c2 0x644227858b0f86 0x4dc5a0889b1bb6) (w 0x644dc83ff133a 0x494374800f0ace 0x14062c0808513da 0x3d2c1c1831b1725))) (q (q (w 0x4e400581910366 0x27b428089e7028a 0x11de2c0837108ee 0xdbe1b78d571ccd) (w 0x21473384c11851 0x17417483ff000a 0x242c04344c18b02 0x1442e38bf91466)) (q (w 0x3c42608a15036a 0xffc12e836f0206 0x11dc51a805d05d2 0x2142c083710dd2) (w 0x6df 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,5679292589441038801361746496987143),(1,2139948428184489377798),(7,516155),(10,74961887318280646809354361),(11,127242025229758921382625287),(12,14429921343),(14,1035927981665894568),(22,46524764912514075155380629188968103953),(23,386607293668238145668766643469147292467217),(27,9150621010532305518720),(29,14942218493972044701702),(32,124824321182498850242396171),(42,15717511525130361974661126),(43,85837127803408787347546131),(46,1117014766332076160),(47,82209907568657337390530567),(49,328069091987626677916016112658617287688331),(53,8892330563055696093323),(54,8681324441756734285429564993134618),(58,114363102445713),(67,72543556027690973073178768),(68,36271648864101102483046444),(70,65288783350142316842197135),(72,72543260780689007853240461),(76,7674777876552794341512),(77,100616522317962),(79,316947410437921443199100575822),(80,9335178535360469106861),(81,5030639288877022623496438497558675),(98,8892330559207405863110),(99,65288783476244755810246792),(105,968388282986971275),(115,122608500039863),(117,828762948898070675),(122,100617260572807),(133,874024356756316928273650507805),(143,9298280512273448853655),(147,101167351873674),(152,42041906513831184774591384362989109304),(153,122607761047606),(160,1139548159443640499),(161,67103500542408132071235723),(167,67103463590360541689962634),(169,932347389729128583),(172,128105185640590),(173,1126033512673271955),(176,85837127663793350608363532),(196,74962256289212361784475776),(197,74960522092585459421347997),(199,968376736571383955),(201,1094496220117393614),(202,222104838832168),(211,1751956332824813574),(213,96768365805703),(220,1089998115900416135),(227,9224218816401206624403),(229,42041886280970012701146392644845707433),(235,1121528813870252208),(241,234211372765085706),(244,1139513522344231051),(248,234214121544155146),(250,47189460052425859839010432891090083866),(252,4908912643605202254936924618899590),(255,3357703778868505321498),(261,12282159190),(262,8707655931444491026493),(267,9298280512273448853676),(275,11806492703664235683857),(276,13023865234634687766542),(279,8929309626193575100599),(293,1121528812326428817),(294,1085495067505336465),(297,17833685210871661313736710),(299,1135043461982617789),(301,480520577804869152488502464714038332555327),(302,869293695404458123),(307,73753441109525380510212277),(311,121510397894811),(312,73753441132048326315131060),(314,1089987120515678387),(318,38689795687274783101640733),(322,134702188298408),(360,11806492703664504217625),(361,38690238458685343983665212),(362,6863013040473827819658),(363,116010826260627),(365,136904768463029),(366,999913480378310791),(371,14966857911),(376,1085473625686319257),(384,1116998273120780440),(386,1116994424628682904),(389,1414163272303001642),(390,1414163272303001626),(391,1414163272302936090),(392,1414162721943142426),(402,9003105606939493245142),(412,1842040971433844776),(413,38690090848689112069161016),(418,12654984380961251581974),(425,1139548157229023389),(428,106115221528733),(429,39881180819290173603635625494659596310),(435,1135012671898730652),(436,9187347846252058771629),(437,122056126586903),(439,113809117790271),(440,12214452287),(441,981890282352779328),(443,229400),(449,12416393279),(450,1139548710609158337),(455,133056410730662),(456,75566866831521262576779476),(457,186372858675272),(464,999919527692255371),(465,981897978128842833),(468,309519165997612324659009060904),(469,12322888955985366491143),(470,132503232192684),(471,846849518089030855946956030024),(473,69823657423518442399604878),(478,127008761372807),(479,4888632711392638828817628207120556),(482,1126002723126460555),(492,8966135550450710536373),(495,1049465170840576134),(496,7416487435122425118868),(499,8892123369431062618246),(502,8523413693231168536710),(505,4462655056206179551408873255616652),(508,106115422945453),(513,6863017558367844515975),(516,118209782169739),(518,9187577558970179969191),(522,4612082370932885618717),(524,118209782366271),(525,128452353245149422426865676),(527,8523391177432659263695),(529,120409141239978),(534,8486466157489234174016),(540,133602945056915),(541,3394556734619277991950),(542,100949475397421588864442382),(547,15436726383),(552,1585337443686146125),(557,1094477526070542490),(562,3357703783266551832602),(563,76473745654660274002067534),(564,116562259992721),(566,616567590700032046229385224337),(567,132506654941329),(569,132503433453707),(570,117112015798416),(573,113643749955257344492838937),(574,132504104665149),(577,37783396492987538130534425),(579,36573843321928873058443281),(580,14352084853336527945734),(581,130305953980587),(596,113811735658643),(597,569519521092125412628926414982),(600,619043167846117597221704130699),(601,1116992773347090489),(608,69521130766655963253874816),(613,73752592536779443454320793),(615,1540279456911474758),(616,12617969311018801217558),(617,1540279456911474710),(618,1540279456911376406),(619,1540278906820018198),(641,9187568539678377894089),(642,127005875372202),(645,136903761952921),(648,136354006220952),(649,69521315270132644193656966),(650,999883789739114630),(652,69521425946094034700296326),(653,1558296054712647754),(654,1558296054712647706),(655,1558296054712582170),(656,9335178538109181108405),(657,9261351022820090159312),(659,14832722075),(660,8966135555948537143477),(663,1121528814004461749),(664,6899906536318566621334),(666,8966158070098450620623),(667,12617969311017995788313),(676,8929264587446643253417),(678,6899906536868456636566),(682,76473745663672971351752855),(683,121510733349021),(685,139103053611165),(686,1139533315029967005),(689,38386042693122816755359914631501127702),(690,508966138500841551),(692,9187573055923462529205),(693,4612208496463409823804),(694,871585959134056323021737558103),(695,193522167308361),(696,34760233285634986286137366),(697,316947410474810426097557692478),(698,12322888959833724805134),(706,69521278372141444151459974),(707,193520221225040),(708,193522637176920),(709,193522637176912),(710,193522637144144),(711,1540278906014588953),(721,11585253399457786454071),(723,108211921663784335138676774),(731,72846304045474638944665769),(739,999913480378474635),(741,8275916391311053606835429172256776),(743,33853797224871843798065196),(745,7302553858654636839461814853500998),(747,1094496769738989715),(753,626472924476808980763803721880),(754,309521584070553915114519986205),(756,8523413690482456576143),(763,1523775),(766,1117024663345430617),(767,1117010367815032890),(771,616564265231213465769741893692),(777,911196412064140109638250856502),(778,75264524642109967430238414),(782,76171588022775454071480489),(783,8486344547101800751238),(784,954879131560116373),(789,15906513073),(797,4868318085423398810806024820940822),(802,7504798598752878630140239046606888),(806,134704335896755),(809,963883580156223566),(819,1117012562409136157),(822,1094478076094898346),(827,132505983983792),(833,9335178533709792370861),(836,1121515068766822581),(838,75567014414489848808702132),(840,133605629862103),(843,1116998272919207993),(876,134706416558269),(882,12987070838873948618832),(883,14430101639),(885,9298140883638609731611),(887,1585329197415915537),(888,233105055924286),(892,1585335795895197713),(901,213856219643910),(902,76473782579687914745594029),(903,216055242899462),(904,9335119977016817238189),(905,213308745809960),(906,220457719136328),(907,222652312666118),(908,224851335921670),(909,224853617901608),(910,3449143),(911,2596428236965589632700717736591408),(912,576521231617622078),(913,3547451),(914,227057741971518),(915,218256548134952),(916,237503102435390),(917,279798327856941718981478326286),(918,9150666051479267631272),(919,3547409),(921,1116992773280178230),(922,940909693458729988909940834361),(924,3514649),(925,3547417),(926,1121529912375025817),(928,9187573047676252905653),(929,3514653),(930,3547421),(931,3187043),(932,9335178507319298637978),(933,3187015),(934,127558852821175),(935,162181455118376),(936,11806492736650255753272),(937,2990435),(938,3350823),(939,1121523864993988761),(941,3350827),(942,842273747646120104),(943,1135041812513841332),(944,2892087),(945,37782916774043986778587184),(947,3547447),(948,8929174493463661822102),(949,3383611),(950,3416379),(953,1693419988129865753),(954,1094492919300546707),(958,9529810983),(960,3547457),(961,222656742391880),(962,136901614297260),(963,7464233779847732961745848897241160),(964,102815814008966),(965,544996032413884464),(966,224306009833544),(967,4169378540207890579470),(968,25390246441294180282368039),(969,869298644482187431),(970,3187019),(972,67103279131938002254094475),(973,69521425946094036780941483),(974,1121529364297031849),(975,9187577558970179969174),(976,3481935),(977,3514703),(978,3246982779830578323470),(979,1094475326778867880),(980,1080992019110232231),(982,38689869393186286190911510),(984,3514711),(986,3383643),(987,3416411),(989,7859263338288086687922),(990,3514715),(992,563010432668467262),(997,132502560841870),(998,75264524642103368145567896),(1000,11585118278274758623261),(1001,102266997989527),(1004,136902151209129),(1005,3449191),(1006,3481959),(1007,9150548930945954291766),(1010,113648177709826065356980280),(1011,316947410733069348378386087962),(1012,127005942538416),(1013,6899906541816393212058),(1015,16107036751),(1016,999917878961627271),(1017,96718788228421268221132829),(1018,109413756493959),(1019,3383667),(1020,3416435),(1021,3449203),(1027,132505983885488),(1029,37783396497499936803749944),(1030,12765561280206010277917),(1031,563010430923399216),(1034,38690090862199362336251929),(1035,1094475326912929942),(1037,37783396492997435882717244),(1038,544999332760977464),(1040,75264598474125007253766312),(1042,508957341333971006),(1043,9224493565668645888173),(1044,38690238436164598141517886),(1045,230906032668734),(1046,16107815023),(1047,3357703773920434716701),(1048,1135039612819472588),(1050,981870490338172944),(1055,72846340961487381637496998),(1057,1121514516997619865),(1068,5132068672892382700534644518314155),(1073,8523220006007840260230),(1074,6899911046515666509959),(1080,1135039055814860879),(1085,8486502190685306970251),(1091,139104932995265),(1105,4908882922161491667182341585322039),(1114,1080983771161509969),(1117,12765849511132521971771),(1119,132502292406414),(1122,1139544861982556347),(1128,8855401038960740999249),(1129,9187347846251588944014),(1135,121510666248348),(1147,4722929496600848564284),(1153,12322920481182758551622),(1154,11812429963),(1155,131956832059503),(1156,14832836817),(1157,999912930287362190),(1158,576521231617687614),(1159,792356585258758943291015151664),(1160,4722861914566945112112),(1161,8191219145627739029654),(1162,3449209),(1163,3088705),(1164,4888645085047460803103957625323576),(1165,8377254210081223103721064366563357),(1166,1117012018828288152),(1167,508963938672173104),(1169,76473708765686720051503284),(1170,544999332492476472),(1171,11476754490),(1172,3088695),(1173,9224466514930870583450),(1174,38690090862212007122681912),(1175,1135039612752101545),(1176,576521231349186622),(1177,1094495120403939478),(1178,2892091),(1179,127005405356167),(1180,4464634545523806371902),(1181,136904701427881),(1182,1117024664621293736),(1183,74962330121229603585056975),(1184,972895730972352647),(1185,67103057766503318954328198),(1187,309521584070549424160954171448),(1188,101167351931015),(1189,1080983767806247005),(1190,235304079179838),(1191,193521630511121),(1192,105565600006207),(1193,1126003273486450845),(1194,309521584070495362819591184401),(1195,1094477525801844870),(1196,118209782169742),(1197,11437526296992653131814),(1198,9150634519133775331466),(1199,38690238400125353480118301),(1200,1135043461982617785),(1201,132506722082992),(1202,999917328803635350),(1203,8892366588004559020166),(1204,75566866831521260429058230),(1205,1139548161054187691),(1206,2629947),(1207,9335178538109382574258),(1208,9224218816401340842118),(1209,3121505),(1210,9799065734),(1211,118210855911559),(1212,11806492703664571375664),(1213,3514721),(1214,2892097),(1215,114852675792881974466011165),(1216,102262299353139),(1217,9335178538109181067445),(1218,2842939),(1219,3121499),(1220,3394561233270834855965),(1221,12323505965626991099918),(1222,162183602864200),(1223,3099395317540793450536),(1224,1040449725382910154),(1225,11812520075),(1226,1751943141101494282),(1227,792357189906217256135990689848),(1228,113809252540550),(1229,1253392),(1230,14698111110),(1231,3383607),(1232,36574286084320138648584248),(1233,316950433231964210904212889622),(1234,132506721820814),(1235,6369280803736230665563365718851643),(1236,2810167),(1237,3449175),(1238,3383639),(1239,9187573055923462799573),(1240,1139516821147680944),(1241,1040455769877454919),(1242,127005875388566),(1243,1139544860841803964),(1245,2892119),(1246,3416445),(1247,1121530462063755417),(1248,9187573042176412975271),(1249,1121496924475826326),(1250,869298644482138284),(1251,139101174431917),(1252,13892976810),(1253,213310893555784),(1254,102814740201606),(1255,12550627462),(1256,1139547611231617208),(1257,12953485489),(1258,106115490054324),(1259,75262753556496865457176744),(1260,56826413423925238221193367),(1262,999919526350078094),(1263,1085464827445575824),(1265,75566055066686831400796298),(1266,122056126677131),(1267,122058341269643),(1268,9298276038911934242894),(1269,999901931680940166),(1270,13892796566),(1271,16980361435),(1273,132504104698040),(1274,986402131471908998),(1275,74962256293718162516066470),(1276,842273747645841542),(1277,101167351849095),(1278,8080624277619236593798),(1279,1121528811319820457),(1280,3383631),(1281,127008761233591),(1282,1121530461929537689),(1283,27808651550416138681237526),(1284,9298280537558256320614),(1285,1139547611231748312),(1286,869297544769233046),(1287,132506654916777),(1288,1117020814652858544),(1289,127558852591799),(1290,127005875323022),(1292,136903225057464),(1293,1134992872366907451),(1294,4612181450124687704093),(1295,4464621029225822355481),(1296,113812004192395),(1297,138548934615101),(1298,38689684790618316605898774),(1299,102816149545099),(1301,316949224121776236378945110041),(1302,228707009413182),(1303,9150670557827942449320),(1304,16107036775),(1305,9187564043223428407462),(1307,16644964481),(1308,1121524415823511724),(1309,102816686727315),(1310,999901933895622719),(1311,132505715417264),(1312,72543740508641409404895374),(1313,3481969),(1314,131955691233424),(1315,127007553347719),(1316,75566792796825545541599402),(1317,8191336267258549878922),(1318,3039553),(1319,138554371612844),(1320,1135039612819210412),(1321,9298244482376448442537),(1322,75264524642054433703206971),(1323,76171477306276163790143656),(1324,120410953179307),(1325,38688024552122086167093270),(1326,827043686681441294707860275270),(1327,4722762847470978908182),(1328,13892731023),(1329,38690090835187110823575608),(1330,1089977225179488425),(1331,118207634555014),(1333,599229174824033439647664390290),(1334,1126002723596443802),(1335,842274847224807566),(1336,3099395317538511470598),(1337,139100906021032),(1338,113643749955256794804297784),(1339,38689869474233485082574874),(1340,136352327213111),(1341,846853145309220565352855535686),(1342,12282159242),(1343,12322920488329584156742),(1344,13651153631026661179442),(1345,316949223900415307494430392345),(1346,69521425946094037854437510),(1347,968375087236792467),(1348,1040450824424702118),(1349,102265722617994),(1350,999901933627293838),(1351,1116976274834137143),(1352,623980117333645621126086623388),(1353,563009332418404381),(1354,76171218835662161023672476),(1356,132505379938511),(1357,13023977843318680387640),(1358,109411541598346),(1359,1117027414004408500),(1360,12684992654),(1361,11409891470),(1362,76473782579687914410311892),(1363,11585073225236054728730),(1364,127005942538418),(1365,9224371956378910826579),(1366,1103514961828012178),(1367,10268893322),(1368,4612181450124486393898),(1369,6774597181632231059923805372219462),(1370,4169459615996903292945),(1371,131955220422673),(1373,9799065738),(1375,9335178535359059861691),(1376,1116998270905163831),(1378,38689906390267671071047742),(1379,69521425950599287017750671),(1380,69521425950599287017750662),(1381,1040455773166624934),(1382,1040449725315760270),(1383,1094478076094660755),(1384,69291080484382313807314077835892064282),(1385,16309248215),(1386,122059751022794),(1387,1085485721589465289),(1388,8855301946026721869968),(1389,9150670557827942711496),(1390,7084401006900703273116),(1391,8966135555399117086874),(1392,1116998273120706712),(1393,134702590951592),(1394,9298280542513307254996),(1395,544999333566283856),(1396,9335178535360402260172),(1397,113647955844436297746546744),(1398,9335174029561080512725),(1399,75264487681049130479779979),(1400,13893189830),(1401,5679292589441038684265956960772106),(1402,136355885326525),(1403,1094477526070509718),(1404,136905573728361),(1405,495446542451744830),(1407,495431696830038041),(1408,977398780709625990),(1409,119861331779735),(1411,136905573990569),(1412,4722861928861804224541),(1413,1094498968359362743),(1414,16778977487),(1415,4722861911817964568602),(1416,106394622638973023098503260),(1417,871585959134056320822714302555),(1418,106394622792125097779920988),(1419,4612181464419681255486),(1420,27506161805062804009533446),(1421,127007620407462),(1422,316950432973831394361021521968),(1423,136901614207129),(1424,138554371711148),(1425,1126020315983863986),(1426,1004402780179947574),(1427,1121502422369714342),(1428,38689684907725102667874374),(1429,4058576464280700715037),(1430,1020135437826175646525613916185),(1431,38689869474234035106930714),(1432,623997044361407791257462661287),(1433,1040430481446068370),(1434,8892375597952793968813),(1435,1126034609567867050),(1436,38690090848697359949873208),(1437,16309272763),(1438,1139544862452711644),(1439,8523382168583599734931),(1440,999913480378343563),(1441,4722780864069048614938),(1442,9187564034978970435768),(1443,846820508149126327687409426454),(1444,1990875),(1445,1085494518957400233),(1446,851280946833744022),(1447,9224493566766748197045),(1448,38690238458679296401014813),(1449,4722929493302112141341),(1450,9298280542513306992820),(1451,9187577559523492823249),(1453,871585959134110393705593700480),(1454,576522880616620094),(1455,4722780864069048614986),(1456,38689684907728950354493462),(1457,69521425946094587946287304),(1458,9298280542513239957673),(1459,76473745663667472048791724),(1460,69521425955105635693084872),(1461,127008022921399),(1462,3394597274164025352214),(1463,9335174030109896605774),(1464,1121523315976634537),(1465,1040455771153162409),(1466,1121523315976364201),(1467,9224493566767821938869),(1468,8560329705974331457736),(1469,127008761307271),(1470,1121530463808970968),(1471,1139547611231781084),(1472,981886983818403975),(1473,76171551124784806201295058),(1474,11621863147636018077725),(1475,1049465169229775018),(1476,106114683740217),(1477,132506990280809),(1478,1040450275608510671),(1479,1121528813870252205),(1480,11437499272096421175318),(1482,1121530462130938039),(1483,13960339658),(1484,133603012305043),(1485,75264635322574957228515506),(1486,827013467521006111746291261454),(1487,8523382168583667310797),(1488,1139540462862344379),(1489,1139513522210095258),(1490,968374537145335946),(1491,1040449724778430602),(1492,76473487157030168680571050),(1493,8523395679382683443335),(1494,4722861914566945112120),(1495,8523368657784717525126),(1496,100617260548231),(1497,136902151184556),(1498,9187564043775399035049),(1499,1540278906819895321),(1500,96768433021074),(1501,76171514204273961841918163),(1502,102265722650762),(1503,6957492967278382196123699555844152),(1504,7707632599820903830486333428211784),(1505,37783101318056363772248104),(1506,76473782584190413452181704),(1507,75264524642109967228846280),(1508,224306345377817),(1509,102816619479187),(1510,103915929870504),(1511,127008760471591),(1512,118761685926041),(1513,132503232192657),(1514,73148203422957272563351750),(1515,1085494518957547718),(1516,1085494518957662409),(1517,1121523315976626377),(1518,132506990485703),(1519,132506990485680),(1520,12322888959833657188366),(1521,138553096110173),(1522,113811937083530),(1523,1040432130579177622),(1524,9335174030110903435433),(1525,100616656593046),(1526,1135039612752437449),(1527,75264192533143952200892568),(1528,6899834467178045816895),(1529,116008611299462),(1530,127005874397233),(1531,96722588789161492704903228),(1532,1121515066753458342),(1533,73148535446330700448710801),(1534,968375087236817043),(1535,72544146395566073649102998),(1536,127008761258150),(1537,1139516821147566234),(1538,981902930159935638),(1539,132506989699153),(1540,9224462010781151740043),(1541,9224214311701463752858),(1542,4722861914566945079344),(1543,1089973376687415465),(1544,1139543210836074669),(1545,101167352119465),(1546,9298285045563178574000),(1547,8929224050653896777929),(1548,73148535482366097423524041),(1549,1666466566462398514),(1550,5071201630995395356439648268337290),(1551,1094477526070411414),(1552,1139547611231748280),(1553,1040450275608486038),(1554,1121502422705299632),(1555,4612172455569883889693),(1557,9335178535360469369037),(1558,8929061901822569136274),(1559,136901546647641),(1560,132502762373259),(1561,136905574121529),(1562,9187564032779745624237),(1563,136903762043084),(1564,1121523315976560841),(1565,8560329705974532849870),(1566,9224358438986180673678),(1567,9298280542513911234761),(1568,316950433047690443093640200251),(1569,1441220604597854256),(1570,1139547610493149365),(1571,9335178535359059812533),(1572,1139547609687875765),(1573,1135044011537080521),(1574,1585337443753254929),(1575,842274297670189194),(1576,842273746773524627),(1577,1121529912375042229),(1578,8228090130622240235674),(1579,1135041812513849533),(1580,9335178533709792256157),(1581,2454451367623817491130021256298518),(1582,623979815212848658414684045454),(1583,103367400792108542871592982),(1584,1860035030454681622),(1585,132502963167313),(1586,616564265157791339876579729574),(1587,1845914700889494800027449255190534),(1588,9335178535360200933549),(1589,98967590617230),(1590,1044962122311327951),(1591,73450582456316567458594962),(1592,1121530462130856089),(1593,1094478076094898330),(1594,1121529911972421813),(1595,9335178535360133800145),(1596,7545972555182002948031948809470034),(1597,14631010397),(1598,1126003273486229651),(1599,9224214308951476519051),(1601,9261233907786281304210),(1602,8523238027003419541567),(1603,1139547061341700269),(1604,14020088512500852293692),(1605,999901932754747534),(1606,1842034374364004401),(1607,767558189680284468151704805398),(1608,1139548160517415093),(1609,8966117537701804040339),(1610,9224493566767822184658),(1611,1135039612819472587),(1612,9187564043225576104141),(1613,1040451374582677639),(1614,999919527759831179),(1615,1080978823225868465),(1616,1135044011469701289),(1617,851282596369686674),(1618,1094477525197996179),(1619,1130537113307701449),(1620,5071218968503064195191080536711318),(1621,941364485729419407),(1622,508966138500808783),(1623,1711436585662898236),(1624,9187564043226314367183),(1625,1044962121035858055),(1626,12885418039),(1627,16644243545),(1628,1040449725315375251),(1629,824258249557745814),(1630,15637749902),(1631,84628054112583101765001223),(1632,2048207),(1633,1121523315305160857),(1634,130306356682952),(1635,1121528813870317752),(1636,8486322025806873845894),(1637,1135026962529230864),(1638,8486322025807209447558),(1639,1572993),(1640,12618090910408166268950),(1641,12618090910408166268998),(1642,309521584070535900716010537016),(1643,16980361403),(1644,1139547609419415733),(1645,9335178538107838890165),(1646,34760011924705551545983001),(1647,136905372827817),(1648,8892375600151817486536),(1649,11811512359),(1650,1121528813870399686),(1651,1121523865061171369),(1652,1135041812513890484),(1653,1121530463808782505),(1654,15827824379233628250182),(1655,116009685147786),(1656,851283145454321821),(1657,103916399558813),(1658,9335178535359059796149),(1659,1126002723327918234),(1660,31133086873890827478229014),(1661,4722776358819750961181),(1662,1126033512673779925),(1664,1080992019110371496),(1665,132502762373262),(1666,120406792102030),(1667,999912930287337611),(1668,981904030141407378),(1669,1035927981263011974),(1670,1558330689396105298),(1671,127558852821161),(1672,11437801014920722300950),(1673,13960339654),(1674,1035945575462789271),(1675,1139544862452629714),(1677,5132066196709925222530981815615664),(1678,7084369463005371957271),(1679,1049465169229701254),(1680,127005405561001),(1681,106115557187752),(1682,1126003273486385299),(1683,76473745663672971553325268),(1684,9335052420824927109274),(1685,13651113095330338922551),(1686,8191327264457341853834),(1687,4908912643605202259443826875285704),(1688,132506990543021),(1689,1117025214578606253),(1690,8892375591904674709648),(1691,941365585442832528),(1692,2048215),(1693,8191336267258549878919),(1694,193521630543951),(1695,98416425255046),(1696,16980533470),(1697,76473782561660320150421660),(1698,75566829861463123251609746),(1699,111829918476942290041921591),(1700,130304208887976),(1701,1581072),(1702,102265722724494),(1703,136901480022185),(1704,1094498968963571890),(1705,72543740526655808182812814),(1706,11437499272096421175334),(1707,127005942538390),(1708,67103463608387038451679386),(1709,38689906390267669997142066),(1710,11437801044057981911078),(1711,1135009371148263485),(1712,1085473625619234989),(1713,7600743172037384085561),(1714,127008760782983),(1715,8560329705974331482318),(1716,1117005966950203473),(1717,120410684416142),(1718,963870386017198219),(1719,999899732926120074),(1720,1130522268155568263),(1721,837766299258249351),(1722,9298244502719494168718),(1723,1121528813870399654),(1724,202868486160446),(1725,130304812941480),(1726,9150670557824788332711),(1727,9150512907648506642489),(1728,1859699),(1729,127558851911719),(1730,41875732791404047301230847084618776759),(1731,1035947225669755014),(1732,1121528814205788361),(1733,1121523315305357481),(1734,9298280541963484004524),(1735,111225898279992691517685777),(1736,193521630511183),(1737,1932092074401251350),(1738,1094497319091937461),(1739,1121530461661241528),(1740,3357667750071486357530),(1741,6973707026161065902218),(1742,120409074057386),(1743,981886985562701887),(1744,127006546518185),(1746,1196175),(1747,102816619389079),(1748,102816418193576),(1749,9224218816399394619526),(1750,1126003273486434474),(1751,1126003273486434477),(1752,8892380109250009637034),(1753,64986625826348284874268807),(1754,1585337445967945816),(1755,1130507422869618854),(1756,999901931882307726),(1757,6936818044360979538062),(1758,132502762340498),(1759,118210050842687),(1760,576949579732933302138698842246),(1761,5111788739168145639693879095017626),(1762,1139540462862303419),(1763,11807051219845809373232),(1764,1085494517749383337),(1765,137451907014829),(1766,1121529913448865973),(1767,12483764393),(1768,1558295503815794717),(1769,963885233048445071),(1770,995415378779332754),(1771,824250001677009043),(1772,1116978479696125980),(1773,981886983817895994),(1774,1126002722790916238),(1775,16174629009),(1776,13577312602188029632529),(1777,101716235460750),(1778,138548934844507),(1779,8523238031951221866559),(1780,16912195675),(1781,184176788488254),(1782,1117012564556595289),(1783,224306345467980),(1784,38689869388680487002906646),(1785,1130531065322496166),(1786,1286208),(1787,563010431930056733),(1788,130307631538349),(1789,601708380518645410685210747014),(1791,38689426653311919024750614),(1792,12886392895),(1793,851283145991192733),(1794,98967926169768),(1795,122056126677127),(1796,122060220350599),(1797,14429667463),(1798,101716906614955),(1799,1747465378990456861),(1800,37783396492987539472703513),(1801,1139547611231781052),(1802,1121502422638207147),(1803,999901932754788494),(1804,9335178535360401997996),(1805,6936818044362321772691),(1807,106114953035918),(1809,981890284097585215),(1810,1135012671428460607),(1811,3210093795282921119769),(1812,9335151511560124850348),(1813,1040455771018838151),(1814,127008761053319),(1815,11812397191),(1816,9335178533710866120880),(1817,132503232192680),(1818,16174710961),(1819,9335178530960275210428),(1820,1080992019110371495),(1821,9187577558973266985127),(1822,75264487744112721684529319),(1823,623997044361407791257462669479),(1824,828762948696940715),(1825,15906218150),(1826,119860660584586),(1827,8523233528353071112358),(1828,1121528814205984944),(1829,9335174027362191507637),(1830,9150449853946866901047),(1831,72846304045475188767383691),(1832,9335178535359059763357),(1833,9187460452737296728210),(1834,136904701657257),(1835,9335169526511208628397),(1836,16913465473),(1837,9335151509361906786461),(1838,284752808613717738307371589654),(1840,9150548933144977547322),(1841,4612104892778641981480),(1842,284752808613717738307371589657),(1843,9187528013878264258741),(1844,136349643120727),(1846,506361432161887332811799800168463410356276),(1847,1860034480363200537),(1848,12081045649),(1849,136353804386393),(1850,8929061902373466046630),(1851,70428415494743934782554318),(1852,10201276503),(1854,14362542169),(1855,8191336267258751205514),(1856,12550799499),(1857,1139516821281865896),(1858,1139516820946321576),(1859,6899915549014574153870),(1861,7342380650473055715350),(1862,119311374590104),(1863,38689426653311919091998742),(1864,118209782366343),(1865,1044952773643403353),(1866,1441187619047702584),(1867,124806650757287),(1869,684626314170916880),(1870,41542878105474917272991737765595430934),(1871,6937208072123024176724667607474198),(1872,131957301805227),(1873,13651572463043227607090),(1874,8929061901821495361671),(1875,34759975017706604103704602),(1878,102266393952422),(1879,12550717579),(1880,102816619585687),(1881,74960522106096258035064984),(1882,128106460790951),(1883,1139516820946329776),(1884,1139516820879220912),(1885,9334921796642242134184),(1886,1135020365459718225),(1887,927827294809628700),(1888,6937153602761000305435512970862614),(1889,6863017558368784269427),(1890,1794235),(1891,130305752514731),(1892,130304611582118),(1894,869298094457921712),(1895,4722861928861804249117),(1896,108202919607636519172038694),(1897,1324114368224616471),(1898,1135039609061081193),(1899,65592121861922765657014416),(1900,9150666051479267491982),(1902,113811266027659),(1903,8523413693231168536719),(1904,932347388588277895),(1907,6899852490922941005887),(1908,1121530463808970936),(1909,76171514199765414411894955),(1910,16779010255),(1911,1558295504352665629),(1912,75566829861467523177136274),(1913,1040433780316537001),(1914,1121529912375124149),(1916,11806713414681264357435),(1917,132504104640691),(1918,9335178533706839466141),(1919,34155253821948813988233265),(1922,136904835883177),(1924,9187577559522083152025),(1925,1139547611231649980),(1926,11843327642267988451354),(1927,13023919262985399754778),(1929,626472924366146514227314466984),(1930,9664602193),(1931,26106183779),(1934,1089973376754573481),(1935,16108011631),(1936,76170370280889382871760958),(1937,9150404801458388541468),(1938,9298023808193999020188),(1940,16643727447),(1942,1135043460169924701),(1943,76171551124775457265172594),(1944,68461732470946769442532983246665793592),(1947,131955220938833),(1949,100063678832697),(1950,102816619585650),(1951,113811265994887),(1953,66497856824778177679360139),(1954,122606016217116),(1955,1826906),(1956,1121528813870096557),(1958,1085473625619234984),(1959,1135039612819177521),(1960,76171514199743971116671152),(1961,1049431081818857606),(1962,1035907085978181711),(1964,1049440979571277993),(1966,136343804387383),(1967,864774697312247872),(1970,9187577548526832779416),(1972,102815948218510),(1973,83567246254135),(1974,981863889644429391),(1975,100616656527502),(1976,139104933027954),(1979,9150404794861318774800),(1980,85766269542459),(1983,4612104892779514535976),(1984,9187564034979037544632),(1985,1094492919233421465),(1986,127008761127081),(1988,14966014030),(1989,1826894),(1990,12550627356),(1991,13872496536164938293303),(1992,9224466514930870689946),(1995,1135039612819316912),(1996,16913219677),(2000,9335174030110903369933),(2001,1826902),(2002,106111194562672),(2003,12953067632),(2005,1094498969231794357),(2006,16644751449),(2007,101167352037529),(2009,1085497266461581488),(2010,1966209),(2011,76473782557168813540286636),(2012,9335147007962846298293),(2013,1099011914909499443),(2014,837770148085891244),(2015,1139543209829400749),(2016,626473226929705878099173245080),(2017,8855473044873370263623),(2018,1117005967486820430),(2019,1116994972370542650),(2021,1139547609419407541),(2023,1135020366264770638),(2025,9298140877040802046033),(2027,1135024764043100249),(2029,1035911484024758359),(2031,8929075414271926919334),(2032,569519521387309359251695526038),(2034,1139543210835968173),(2037,1089998117846769830),(2044,1135039612752240809),(2045,119310837670039),(2046,5111783787408652625982233968566452),(2047,8929264569304701395113),(2048,9298086840444423741521),(2049,1080981568514555993),(2050,1558331239084736571),(2051,963872585039945786),(2053,963856092365529116),(2055,1094495120403906699),(2057,14899962043),(2058,85768014356507),(2060,138546586230899),(2061,67103500542411981100499098),(2062,1581080),(2064,100949475365900790123339790),(2065,8486484144393913065499)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2457762 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xffe0268a150a31 0x6d42e380970439 0x1ac401b4477942a 0x25c1598d131b0e) (w 0x1444e4821f1b82 0x40c53e8477150a 0x2142c086e901fe 0x241404b8b4088ef)) (q (w 0x7fc20c90068a03 0x2674435889b0166 0x3c0d98bf10016 0x375c00541ff824a) (w 0x87c298879a8a33 0x2144f683ef03fe 0x7fc28c83b90b02 0x146604289ed07de))) (q (q (w 0x344c28c8a4710c5 0x60c1198097172e 0x11dc4f6850102fe 0x106454245198b02) (w 0x2c0ff80b307de 0x146410e81b50366 0x27b40c1817f0a02 0x1604042836f08ee)) (q (w 0x1bd2059c8c106e2 0x136c6c341ff85ce 0xdc600d899886df 0x242c224862b1c6d) (w 0x2e842108ea08833 0xa3c19384190a4e 0x372c70c821d13a6 0x7fa20cc6b90692)))) (q (q (q (w 0x6744e38b310c8e 0x1e7c6ab81a9051e 0x17417482bd0576 0x14660fe89c888ef) (w 0x1aec2cb87411f7a 0xba41c687e903fe 0xa647fe452780ba 0x149c7ef840d0da2)) (q (w 0x17417487e9071a 0x40c26041ff83fe 0x17417481b51ffa 0x2c04385c68983) (w 0x87c5208023076e 0xfa4043c3710232 0x2fe414786ab1b0a 0x13045938e75015e))) (q (q (w 0x130611e805d05d2 0x31141f480870bcd 0x2c9c73a80af17f2 0x274a043c05d05d2) (w 0x1304043840d0d0e 0x8dc11e805d05d2 0x103433e89d2810f 0x8c404387a7164e)) (q (w 0x11dc46081ff046e 0x112a043c05d05d2 0x21a0ffc44d083a 0x2c9a043c8ef0e0a) (w 0x98c77a8dcd1c72 0x107672c805c881b 0x6d42cc85e90439 0x39646a08e571fca))))) (q (q (q (q (w 0xba4172805d033a 0x3aea16fc23f05be 0x399c16d42e5938e 0x8fc16f87e913e6) (w 0x14640ce4477883a 0xb7c4f982e508ee 0x65c7de42df847e 0x230411f82df0332)) (q (w 0x335a043c2e7010e 0xb9604382df81ce 0x3b3410781690645 0xae40d4819d0686) (w 0xba41fc8a0d042e 0x21c07382e5083a 0x85e75882bc810f 0x1392172c2e9164e))) (q (q (w 0x3f61db849b01fa 0x162220ec19b1751 0x90431a447789da 0x85e10b82b88983) (w 0x34a228cc08102f5 0x18d2293c397091a 0x3fc0bd45318bc2 0x85a2b3c14d00fe)) (q (w 0x119a0d7c1af05da 0x5ea233c431186e 0xb9c66745e798fa 0x1ae2bc806a8bd3) (w 0x2afa2ebc57f0bad 0x19e468b46d18d72 0x22664438b6e90c7 0xc921a9c6b906a5)))) (q (q (q (w 0x1afc59143258d22 0x3ae17080ea8d23 0x144a1d0c5790741 0x1bf43a84513800e) (w 0x23f60f38c308ea3 0x36d247fc5791939 0x182421e49018df6 0x14662c08518887b)) (q (w 0x2ca3d2c7a50165 0x1c0400a4487890e 0x23de37d88f6802b 0x24aa258c5790961) (w 0x1ae430e49218d7a 0x53e004814e8c3b 0x1fca21dc43b0165 0x1cac05947f3801e))) (q (q (w 0x24ae67c80b28e57 0x2caa4a2cc5b0165 0x1fbc4c54999801e 0x262e0078c408fdf) (w 0xffa4d1c6fd1345 0x2142c24047808e 0x26e637d8b5287ff 0x1c7a169c6f705a5)) (q (w 0x17e468d46f78e0e 0x1c1e3838bf68e3f 0x2d424edc14918fd 0x8ec2db49e18e02) (w 0xcee384833a8b6f 0x1b24f8cccf1219 0x1c0c48c406d801e 0x4c638181309233)))))) (q (q (q (q (q (w 0xdfe1ba8ccf06fd 0x521b7c02306dd 0x1afc25840158d2a 0x149e2bb85268963) (w 0x2ce2381c19713fd 0x1bf44c546ff8dfe 0x11e00280468dfb 0x1f924c5c2e31e25)) (q (w 0x1c145ae47e5946e 0x276e03c89da93ff 0x9f242cc6b910b1 0x11b4527427d8e12) (w 0x23ba236ce4903ae 0x20c0d547099942 0x285e0778e06941b 0x23044728e7d1d1d))) (q (q (w 0x28d611089c89453 0x196a523cbbf09a5 0xd2419386d104de 0x293e276881c84df) (w 0x384a0a8c1510789 0x29cc1cd86df0856 0xf1633c85dd0bb6 0x343a215ca730dbd)) (q (w 0x2e9a534c19d197a 0x403c49984e5028e 0x11222bbc4970aee 0x137a54bc90b198a) (w 0x1c0402e4ab98c92 0xb9c02e45e98bd2 0x72a02ec8f30bd2 0x72e0cc805d05d2)))) (q (q (q (w 0xba42ee8c211ffd 0x72e0e585e980ba 0x143a55ecffb071d 0xaf408c83e90aaa) (w 0x1ad44e88c2119fa 0x17a453281a90b2e 0x17417489c7033a 0x17a64ff88788aab)) (q (w 0x33644c582631579 0x2c9c04384310332 0x2afe02e82e9057a 0xda602e836913ad) (w 0xba40e5898b1d09 0x2afc0ce49d780ba 0x155255fc9c7036a 0x1741748eb91362))) (q (q (w 0x1741748abe8aab 0xb7c2aa89d70396 0xb942018d3e8397 0xba40da8aa91aae) (w 0x340435542df80ba 0x3ff4532828f17f2 0x2c9c16f81cb05d2 0x3092201c05d05ca)) (q (w 0xba44fd89d31b36 0xb7c201840d05ca 0xaf4057800b00ba 0xb9602e82e9164e) (w 0x38fc323816f0575 0x84c37a8c250532 0xba41728e3b0396 0x100e02e82e705be))))) (q (q (q (q (w 0x6741188aa11849 0xb940d4805d081a 0x233a201c40305be 0x3ac2188f371452) (w 0x35c11e800b150e 0x2cc414c82bb071a 0x72c7da84031c7e 0xb7c1748e3b010e)) (q (w 0x3ae17281b300ba 0xaf4564864d1c75 0x21c21881030576 0x3ac002805d05d2) (w 0x3cdc2fb872085bf 0x72c7da818117c6 0xb960438431120e 0x241c44e900706b5))) (q (q (w 0x3f5c6fb900a86b7 0xd6c00784039262 0x3cdc4f2818501ae 0x10c448381cb1f6a) (w 0xb7c075814b010e 0xb7e0c082e50af6 0xda2172cdeb2041 0x47c0d483230712)) (q (w 0x85c0e589e703d6 0x524073805d05d2 0x39e0c382df01d6 0x274c3d38abd17f1) (w 0xaf43f48da10462 0xba40438431164e 0x39c0da80e700ba 0x39c3c989f281cf)))) (q (q (q (w 0x3ae02e82e9042e 0x370a08fcf491b19 0x72e00582d704da 0xe6423a86050c65) (w 0x177c5ca81030a1e 0x3bec16d82990576 0x21c2188aa1033a 0x2a540c2818713e6)) (q (w 0x221c075823f0302 0xb7e073805d05d2 0x34dc23888070395 0x674104863317be) (w 0x5ac03c82bb1df6 0x2a5416f89fb02de 0x1bd44f981870302 0x10c417380eb047e))) (q (q (w 0x39c44382e9010e 0x1c943e1405d80ba 0x24c4800890c810f 0x3ae3fc8ea281cf) (w 0x216a0e5c7d30cb5 0x162c2778fd70a82 0x67216fc4cd0b1a 0x2a6c48042e78282)) (q (w 0x21e0438b1485d3 0xd6e68781d51a41 0xda61a887111b89 0x22c21c4cc690db5) (w 0x1c2a206c89f1436 0x35ec5bf45558022 0x393444046479e16 0x1e4e16c8a1e8e23))))))) (q (q (q (q (q (q (w 0x6723d3c9ff11f1 0x8245bf436986d2 0xb2c3a847d39e16 0x201e11689108ff3) (w 0x22f44648fc50f81 0x275e2a088c89363 0x65c2cb8e971c8d 0x1a0472849fb846e)) (q (w 0x275e4eb88bc9437 0x23aa50fcb1f0d59 0x133a514c8c70c16 0x1af45864a65874e) (w 0x2a6e19a8b1c950f 0x230a55ec11913d9 0xbcc75b4abf9f86 0x24246704ac3847a))) (q (q (w 0x38442e4afd897e 0x2c1653284d31116 0x2c3645984551151 0x14c258ac4551141) (w 0xfac09145318476 0x240c2058ab287d7 0x36444dd8a648817 0xc2c01e81f094cb)) (q (w 0xf3c0fa41f1861a 0xf3e11d8c1283eb 0x1972291c5230c5d 0x324c13687750d4a) (w 0x165c33080a30de6 0x324c136849b01fa 0x261455340a38afe 0x1a9624288148937)))) (q (q (q (w 0x24623bace1311e1 0xd347dc49858596 0x19e633c8b069567 0x18d258ec5b70339) (w 0x1764687823b077e 0xefe0cb8199088e 0x3722591c4f31659 0xefc41642498492)) (q (w 0x216c16488ac877f 0x238423d885a964f 0x11ee66788cb115a 0x21e443e893910e9) (w 0x112c0258bae9273 0x21b2025c9411322 0xb3c16c886900ba 0x1bcc14a8cf49283))) (q (q (w 0x1e9e3d388c69323 0x2cae003857f1bf5 0x24c475f85430745 0x2fac2a643a3921a) (w 0x6040c38ebe965b 0x25064a0884e9663 0x30fa59cc23f03ad 0x644f94b418c72)) (q (w 0x267c64784d296a3 0x109c0eb4b53935a 0x2d9c4e84b599c92 0x25a435649d19e16) (w 0x20a637d882892d3 0x34ea5aec4ed1261 0x21410f8d0b004a 0x1f4c4e84b678b02))))) (q (q (q (q (w 0x2dbe1a18f9093a3 0x8720edc1db1ea5 0x115c4984b7f9afa 0x2e5602e88b09727) (w 0x14660a680ff0a31 0xafa075c0eb1459 0x6cc5258023151a 0x160428c80050106)) (q (w 0x1d7417082b68a33 0x146477042b79c0a 0x3a923aec0050366 0x140a94a8d800e) (w 0xdf4110820c82a7 0x253c459420d8702 0xe241b1437d9076 0x2c460f43638dbe))) (q (q (w 0x9ac5858ef1016a 0x2c2e7d38cce84d7 0x187e002807d0c3d 0x2d1425d83fd0189) (w 0x264a062c57d09be 0x7b452880051a3e 0x8fc650801d03fa 0x8d410c4ba793e6)) (q (w 0x1bf25d4c1b303ca 0x1bf640787210c36 0x2b625d7c76b0615 0x6dc76c4ad98332) (w 0x1e047984bbf9aca 0x24925efc7b3135a 0x25cc2c54bf79662 0x1bec30886170d9a)))) (q (q (q (w 0x185e3318cae8c23 0x1d42609c57f1a81 0x393c49e4c2592fa 0x30a663680d3197a) (w 0x30c6422822d1161 0xe6c1ed8ab917b1 0x2df4505857f1062 0x17545ac8c37135e)) (q (w 0x2ae60ff839a87b7 0x14d220fc41f0325 0x64c20f8a991212 0x14d62f08bb4883f) (w 0x2ae2549ca9310ed 0x2e342478ab9876e 0x72c3574bb58afe 0x30b418e82be8397))) (q (q (w 0xe3c1f680070046 0x322c0dc4c3f8b32 0x280c1f6801f0046 0x249c50a4c41836a) (w 0x3c07f800b00f2 0x249e0da85990872 0x16644938af7113d 0x249e70081b5001e)) (q (w 0x381262dc01916d5 0x2dcc10e89b50512 0x1fd4715801f0046 0x6d45018c5b07da) (w 0x10c47008927003f 0x10c400f47f58166 0x7e31c85990166 0x8c0f58a6707d9)))))) (q (q (q (q (q (w 0xa493c5bb043e 0x2d0c06d80df07ea 0xe24287ad16be 0x150422b82290b15) (w 0x2fc206dc0b30dd2 0x1bcc195821f056a 0x37e0f58079000a 0x3ac4191834f18d5)) (q (w 0x7ac3f580df13ca 0xa114c13900f2 0x2124419800389de 0x2cc374800f01b6) (w 0x36fc0aa88cf0a82 0x5ec032817f02fa 0x29f42fb8139183e 0x49a06dc5f70452))) (q (q (w 0x1c0d9807f14de 0x3144773832a8fd7 0x29f43f5800b04d2 0x8a406d86f318aa) (w 0x23a206dc5f70272 0x29f42a08003183e 0x233405986e9001e 0x36c0be885d0fea)) (q (w 0x4e47008dbf0452 0xe3fa81550bee 0x16a206dc7f511c9 0x198c479815595f2) (w 0x1b2c644819f0566 0x7ac3ee89bd043e 0x2c3d787ab00f2 0x35c07c80ff09ae)))) (q (q (q (w 0x2cc1d386ed0dd2 0x1eae6df88ce8453 0x28f424282291225 0x36c35e86f311e2) (w 0x145c00186c317c6 0x21dc458833d0f56 0x29f45d840db8006 0x273a114c149139e)) (q (w 0x8a23d5c2bf0366 0x317206dc0db063e 0x5244b8832b056a 0x29f407f807903d6) (w 0xe06d80030d86 0x27e41958b4d064d 0x36e00180db139a 0x6cc3f5825f057d))) (q (q (w 0x279206dc00301b6 0x36c06fc14901be 0x3bc2001ce010006 0x19c40ca40db84c6) (w 0x8a62e085c30f1a 0xc7e0c18c4d1071 0x2db2001c0030bed 0x2e022e0c4ef01c2)) (q (w 0x15fc080817b0302 0x76e0ed86b28ce3 0x1ebe0fe8f49170d 0xb3401585cd0b95) (w 0x1d643ad87271792 0x3640608a708b97 0x22c088811300ce 0xae000802b0b9a))))) (q (q (q (q (w 0xb439580d90075 0x17bc00080b31786 0x102016c5f1032a 0x1541fa812b00ce) (w 0x30408780d90e2e 0x40158195005a 0x172c0f0872f0f86 0x8dc118819d04f6)) (q (w 0x21dc422818510be 0x1f3c39d85ef111a 0x1bb431185f1123e 0x162c3e48a43001e) (w 0x1ba428b818117c6 0x61c3068f370442 0x1b0c02e80b30862 0x11fc1d4402d8006))) (q (q (w 0x198c32086430b26 0x1d1c6e688f10d56 0xb34167871311e6 0x247c2de838b053e) (w 0x188c2f887c30fee 0x61442f888d0dda 0x1f24521819d04f6 0x145c0c08be30b16)) (q (w 0x183479b82210dd2 0x1740598431030e 0xc11b82310d86 0x10635888f28077) (w 0xec01684e709fa 0xe2c48f85bd10be 0x6045f181850442 0xc36180b30a2e)))) (q (q (q (w 0x13f400c8040805b 0x16f401dc4e71cfa 0x1ab2020c003030a 0x2f0c4de833f0c2e) (w 0x8ac00c87c511e6 0x13f427b84fb0aca 0x211473e86ef123e 0x6140c380b310ee)) (q (w 0xc361818117c6 0x10602084e70a2e 0x32fa02ad01d0005 0x1552033c70b01ba) (w 0x1e3c5af80a50256 0x1bb43748d991652 0x1a4244408b8166 0xf342e487ef0ce6))) (q (q (w 0x201430684ad0f1a 0x4a40ab8066814b 0xfc41fa80a508ca 0x714389871b0116) (w 0x2ad43638341067e 0x3cdc37686e9184e 0x10405984310c1a 0x1f3c39d888d00aa)) (q (w 0x1f144de87c31402 0x61c42288770dde 0x1b0c02e818117c6 0x17a033c5170006) (w 0xf5c2e8405f8052 0x23dc08982290cde 0x1c4c70782c5017e 0x1c2c38b87190fc2)))))))) (q (q (q (q (q (q (q (w 0xf5c5e1408b8e1e 0x147419f810d0902 0x4a402b80bd01b2 0x1cec44680550082) (w 0x1f0c3da87cf0e8a 0x61c42288770dde 0x1b0c02e818117c6 0x29603385170006)) (q (w 0x2cc1fa812b1b31 0x104052808a817b 0x17bc2f8873b111a 0x1cbc033861900be) (w 0x145c5f186ef0f9e 0x21dc05e8055108a 0x61c3068f370302 0x17436180b30862))) (q (q (w 0xb34015405f8006 0x19c2f7861900be 0x1bbc3e7872f0e76 0x2f8c4468877108a) (w 0x183479b85170302 0x1740598431030e 0x15402080030d86 0x383c05f802e8057)) (q (w 0x2bcc06c870b0e26 0xe7449d40018002 0x1a41d5801711ca 0x67402b870b0052) (w 0xe341fc832d0686 0xb14167871311e6 0x416082a3054a 0x8ac39d87451402)))) (q (q (q (w 0x1f0c3e385f10bde 0x32b405e891f0f9e 0x223443b88450dde 0xb402a80410056) (w 0x2cc218860d1e6e 0x17dc0c08be3030e 0x145c00186c300ba 0x27cc7a888f28003)) (q (w 0x5e11f82c1059e 0x32844678d2316a1 0x121c57988f301c2 0x2114477823f002e) (w 0x3e8c0bd4029830e 0xa2015c0d701c2 0x1cec00086c3017a 0xc2fb89010f9e))) (q (q (w 0xbe6a58002805b 0xbc22b802d1119 0xb6001805d0166 0x23bc47985e11e99) (w 0x13bc46780190076 0x58201dc18509fa 0x17cc38587131c1e 0x10ec20d81290022)) (q (w 0xfc402c8d991652 0x1f2405e86ed005a 0x1ba42c587cf0e8a 0x2cc01784570076) (w 0x145c0c08be30002 0x4636180030bee 0x23cc21d806511a5 0xa411f848707e2))))) (q (q (q (q (w 0x6f444688ef002e 0x1f3c39d8877017a 0x2f8c05984570b16 0x17437485170302) (w 0x21dc01780110076 0xc36185f70302 0xc0c2885f0002 0x198c1f18b568023)) (q (w 0xfe436384710606 0x17b4213819b032e 0x1b0c318863514a2 0x4477401780ba) (w 0x411f80168003 0x115c2c587c5137a 0x2cc21886e9005e 0x6045f18185030e))) (q (q (w 0x145c00186c30bee 0x11c2000c0110b7a 0x16646258ce5088a 0x7468188270d7a) (w 0xc12001c19703ca 0x340c0478003030a 0x294421381e507f2 0xe02e86310c6a)) (q (w 0x4669182f10339 0x23ca00bc4fd05d1 0x2c4c3e3891515d6 0x5b449040298d86) (w 0xb0401486bd0dea 0x1b0c7fc8d2313e6 0xa422387248053 0x43618b130f86)))) (q (q (q (w 0x16f472c8e8112ba 0x61436185170006 0x7470a89f28053 0xa465085d51a46) (w 0x61c361800300ba 0x295c0e889928007 0xa65c381fd03da 0x33ec3e884791f75)) (q (w 0x1c8c48a869f1282 0x162c47987cf0f8e 0x22045418852805b 0x233c739802d11e6) (w 0x247434986c109c6 0x5bc0b984750dea 0x36c42de818512ba 0x2f8c04788fd033e))) (q (q (w 0x113c10c8eb50a2e 0x2a840fe82090c66 0x174014819b06b2 0x1b0c4f98f971cb2) (w 0x2842016c0010006 0x162c5ad802f889e 0x10632e88f08077 0x77c23c863d1b62)) (q (w 0x4054186830f0a3a 0x1b2c36685ed0c66 0x1f1439187b5137a 0x396401d87cf0f86) (w 0xee28b86c317c6 0x214c02ac2cf13c1 0x2204452886b1f8e 0xa640c381850076)))))) (q (q (q (q (q (w 0xb40ce8efb06aa 0xc02e80291ff2 0x27cc7cb85bd065a 0x1466440298d86) (w 0x17543d7801d03da 0x27cc7cb80291942 0xa6001805d0d86 0x436186fb0805)) (q (w 0x39143388447005b 0x1c8201dc5170302 0xea02bc6fb0a82 0x373c75a81bb042a) (w 0x113c0f382f90006 0x17545c382010c66 0xee0148bb300ba 0x111c1ef84e30059))) (q (q (w 0x604042816f02e6 0x113c01d8a8b00fe 0x2e1c0f382010c66 0x175417c8bb30d4e) (w 0xa6014800300ba 0x3c64688051cd9 0xee35c8748805b 0x1e3202cc0e11255)) (q (w 0x2434498853d08a6 0x25344bd84511792 0x87445f89de80bf 0x6b411d883e80cf) (w 0x8fc00140698bb2 0x22e1078a508007 0x37da052c2cf0555 0x14da05ec60908aa)))) (q (q (q (w 0xbd414d40bf89e6 0x3660cb8f588183 0x3760ce82e71975 0x359a086c6f319b5) (w 0x26d2089cb8f0baa 0x3c46ab41298512 0x11340288a4a8257 0x2a140288e7e82af)) (q (w 0x175477541618786 0x6f60da8c50832b 0x7860d981b50029 0x8a610e8eb50895) (w 0x11142d9422b8c6a 0x4c214fc1d70baa 0x38d2151c2d909e6 0xa9655487e904c6))) (q (q (w 0x216a162c12d10d9 0x269a166c8670002 0x3be2173c8f1092e 0x17b43df86330f02) (w 0x15144af812d0a3e 0x36431a42e9866a 0x3e5c7598a5085f3 0x12a19fc05d047e)) (q (w 0x23f40ce404b876e 0x331c5be8b71052a 0xcd439a87508683 0xea60da821686b3) (w 0xeae2738bef1cd1 0x272a1e6cb190a35 0x1d21ebc53d0a7e 0x1d6234839b0762))))) (q (q (q (q (w 0xea1d8cd5111e1 0xfd60b5807f12ae 0xc6c0ce868104dd 0x9be35c8c0b039a) (w 0x7ac13783f50439 0x1ae46e58dad1826 0x672137c349071a 0x8fc11b82311f6e)) (q (w 0x8c61a486b904de 0x9be11f83491c51 0x2c01380e11d15 0x237c013c035111a) (w 0x5a40a2885f1ce6 0x233c0b18185029a 0x39cc013403580ba 0x6140b4814510be))) (q (q (w 0xe5451b805d119e 0x28dc01a8ba10c06 0x7ac343823d1e6e 0xc9c59b820f0422) (w 0x8fc35c8349051e 0x9e11b819d04de 0x83c01385810831 0x6741378b370422)) (q (w 0x9e35c823f046e 0x1ae401ac16d14d9 0x9be0b9821c82c7 0x1bd40b1819d039a) (w 0xd2435c8027071a 0x9c0f2841c804f 0x2232013c05d0462 0x3844474163859e)))) (q (q (q (w 0x1c042c6423190c2 0x216c27988e087eb 0xfe626a84d7090a 0x252c4a788350b11) (w 0x18ea20cc97b0b12 0x2c2a20dc2311296 0x267c39b443b8e0a 0x119635e88f088a3)) (q (w 0x5ea240cb3b11e1 0x1382243c57f158e 0x198447844898c9a 0x65c0c58fbe895b) (w 0x62e443805d0336 0xc2a279cd4111e1 0x25bc478425384a6 0x13ee1798cd889ef))) (q (q (w 0x16cc225862d1279 0x15162bd89e28a6f 0x15ec4f180b71b39 0x329447845558d7e) (w 0x172659588f08acb 0x15322e5cb8f1041 0x81c6d7454d9ed2 0x1bcc0ce8a730dba)) (q (w 0x16662cc8bc68b9b 0x25322e8cd790c49 0x18242e845d98876 0xb0c0f845d18876) (w 0xf3a0f8c1c304b2 0x155c0a145ef85d6 0x28922abc4010af2 0x20722f8c43b01ae))))))) (q (q (q (q (q (q (w 0x23c22f9c9e913ae 0x18e413b4497892e 0x180e35d88f084ef 0x23c2131c26311e1) (w 0x1a0447846178cfa 0x18ee32c88f08c47 0x23c231ec65711e1 0x197c47846438cb6)) (q (w 0x196631c868a8caf 0x23c232dc6390d1d 0x192c478465d92ae 0x195632a88f08c97) (w 0x23c2327c64f11e1 0x192447846518ca2 0xe0621d83808c93 0x12921bdc43b06f5))) (q (q (w 0x10ec2c644a58c72 0x162621d85888b1b 0x23c232fc6b511e1 0x10ec34e46618cfe) (w 0x19ce21d869e8cdf 0x1a6a33ec43b0d31 0x123c478467f8876 0x124e24988f0891f)) (q (w 0x127a24ac49511e1 0x18e4251449f8c72 0x129e31c84a68947 0x1b1a24ec49d11e1) (w 0x10ec36646818876 0x1a3e21d86c88d17 0x1b2a2c5c43b0b15 0x18e436046938876)))) (q (q (q (w 0x9e631c82788d33 0x23c2139c63904e5 0x9b4478467b8cf6 0x189621d862484db) (w 0x23c234dc43b12f1 0x18e454f469d9382 0x1ad621d8a748d3f 0x2b9235dc43b14bd)) (q (w 0x10ec48646bd8c72 0x1b1e56f88f08d83 0x2892364cb8311e1 0x2cf447846cb8876) (w 0x1ba657b88f08d9b 0x23c2377c43b1455 0x18e455246fb969e 0x1c1631c8bd48e03))) (q (q (w 0x1c92385c9af11e1 0x10ec496470f8876 0x1c5e21d87288e27 0x28b238cc43b1055) (w 0x10ec37847258876 0x1c9e5cc88f08de3 0x3062394c43b1029 0x18e40dc472b8c72)) (q (w 0x1cbe4d388f08373 0x305a39ac6391895 0xe4447847378c72 0x1d1662988f08723) (w 0x42a2b9c43b0ae5 0x33f4478410b8876 0x140e31c85028e93 0x23c2168c43b05a1))))) (q (q (q (q (w 0x10ec04f4759994e 0x1d6e63788f0813f 0x24c23c7c6391859 0x10ec52d47af8876) (w 0x1f2631c8a6a8f7f 0x315a3f0c6391811 0x18e436c47e98c72 0x1fd665488f08db3)) (q (w 0x23c2346c6390d19 0x10ec5624805959e 0x207621d8d8e902b 0x1c82410cb4911e1) (w 0x18e438647218876 0x19b633688f08e1b 0x248a117c639045d 0x18e45b2482b8c72))) (q (q (w 0x20fe61088f0906b 0x23c2424cc7511e1 0x2b4c47848cd9a8a 0x23de49988f091d3) (w 0x2442486c63919d1 0x3c2c47849118876 0x248e5bb88f0923b 0x23c2495cef111e1)) (q (w 0x2c22496c43b15a2 0x3e0c47849318876 0x24f621d8bc09267 0x89a4a0c43b161d) (w 0x10ec3d642278876 0x15b621d856c8f5b 0x96a4a6c43b1621 0x9c4478425b8c72)))) (q (q (q (w 0x255e7d588f084e3 0x23c24aec43b165d 0x18e47fe495f9f72 0x24fe31c893e92df) (w 0x2d6a4b8c43b19f5 0x178c47849798876 0x269e21d8a628bc7 0x3c724bfc43b12fd)) (q (w 0x10ec0c449af8c72 0x1b621d806c8313 0x7e23b4c6390ed1 0x10ec5af41f98c72) (w 0xde21d80369383 0x23c22a4c6390a91 0x18e425843d987b2 0x56e0ad88f08963))) (q (q (w 0x243a0c9c19311e1 0x246c478490f8876 0x265e21d89969237 0x158a490c92111e1) (w 0x175c47845638876 0x1e7631c879c8baf 0x1f9a4efc6391775 0x116c47847e78876)) (q (w 0x278631c8c0e88b7 0x29224f4c6391839 0x10ec6064a018c72 0x289631c8d2e9423) (w 0x23c2515cd2711e1 0x282c478486390c6 0x28b677a88f09417 0x2ab251bc63917f5)))))) (q (q (q (q (q (w 0x18e43af4a3d8c72 0x14a629488f08ebf 0x228a524c43b14ed 0x1fca451c43b0c72) (w 0x10ec6f847f38876 0x297e21d8dfe94b7 0x23c2531cdcd11e1 0x31cc478426784ce)) (q (w 0x29be6ca88f094d7 0x11da42cc63910b1 0x10ec74e44778876 0x29d621d8b6094e3) (w 0x23c216fc43b05bd 0x11b447845698ad2 0xc9619288f088db 0x100a53bc63916a9))) (q (q (w 0xf1447844038876 0x15de2bb88f0878b 0x356a073c43b01cd 0x10ec1724a838876) (w 0x2a7e31c8fea85cb 0x23c23a0c74111e1 0x18e420e40fd81fa 0x2a9664a88f0883b)) (q (w 0x23c23e9c7d311e1 0x2acc4784a87950e 0xe8e21d83a2955b 0x23c2043c43b010d) (w 0x191c4784a1b9436 0x201e21d88068c8f 0x2a6a559c43b1759 0x19e44784a9b8876)))) (q (q (q (w 0x1a9621d86a48cf3 0x23c2051c0a311e1 0x107c4784ab59826 0xc7e21d831e883f) (w 0x23c2562cb6f11e1 0x10ec37e40db81b6 0x3ae21d80ea8dfb 0x5a02fc43b00bd)) (q (w 0x18e454640178876 0x72e0e588f0951b 0x23c2563c6391881 0x27444784acf976a) (w 0x83621d820c93a3 0x23c213ac63904e9 0x25a447843db87b6 0x2b4621d8b9292d3))) (q (q (w 0x2f7a016c43b0059 0x9ac4784ad38876 0x2b7e31c8c3e84d7 0x3b3a21cc43911e1) (w 0xa944784ae58876 0x2bae21d8b5c854b 0xd62174c43b05d1 0x18e41c743598876)) (q (w 0x106621d8418871f 0x23c220dc43b0835 0x1cf4478443b8b96 0x1cf640b88f08b97) (w 0x17ca2ccc6390b31 0x3ddc41d45f38c72 0x35243198e3c8c73 0x9860da82af04c2))))) (q (q (q (q (w 0x6d413087cb1c79 0xc40498095011a 0x2a40918007039e 0x1222018c0af055e) (w 0x26fc42180f70a0e 0xfaa046c6f305de 0x1ac413b80310152 0x138a018c2ef1f96)) (q (w 0x314454540938afe 0x27ca04ac0f90012 0x2a6443823f023e 0x320a08fc07f0ce1) (w 0x15fc37a8c8b004a 0x38920e7c101000e 0x23d2130ce230002 0x1fc0e742778002))) (q (q (w 0x12943dd819c839f 0x7446db86f487d7 0x8fc2bf8d231f2e 0x12960cb8a528913) (w 0x109c46987351955 0x61c31a8631067e 0x12244f984a5030a 0x7945c344e3847e)) (q (w 0x8fc02e85d51766 0x236c00188f48ce3 0x29b440bc6bf0f97 0x248427186710606) (w 0x61424489f3094a 0x15fc66b823f00ba 0x7ac42c865c8913 0x73c60183490076)))) (q (q (q (w 0x20146d5403b8912 0x4449434988ca 0x15fc24044e39112 0x21e78f8086900b) (w 0x73c4f6861f14cd 0x1f243f0855490b3 0x1f2602e8a590d7e 0xb344798e1111e9)) (q (w 0x2f8c04388f189c6 0x17442c8f370f92 0x61c0c0803b0912 0x23c2043c805030a) (w 0x61c79b805d030a 0x21c49f87c917c6 0x60440284891b02 0x1f245f187210076))) (q (q (w 0x21c49f882d1e6e 0x6040c388051b02 0x1c82043c03b0912 0x294e5f188f1905a) (w 0x294c13bc27711b5 0x61c79b81810f92 0x1f2640284890076 0x2ae4520868904b9)) (q (w 0x2f6c41a83b70016 0x216407d8d81030e 0x1f2404289ed150e 0x15fc244803b010e) (w 0x73c4e7805d039e 0x21e0e789ce8077 0x35212ec1cf0015 0x4742618165052e))))))))) (q (q (q (q (q (q (q (q (w 0x335206ac4e10172 0x64428388f30596 0x4764588cb509ce 0x18c4479882d1035) (w 0x4746968eb50c0e 0x67410182090432 0x1cc4f68cb5053a 0x21c2bf80fb02f6)) (q (w 0x23d401d88b108ca 0x236c6f28319065a 0x179208ec6b90d7e 0x26fc0c841658596) (w 0x474148816511e6 0x1cc65a8de510ee 0x22c435f88db02f6 0x12443f488f50076))) (q (q (w 0x21c07d831501aa 0x36041ad86b90afe 0xd6c679831908ca 0x35618c84651b02) (w 0x30c447987090039 0x2acc48882cb0442 0xcb418c80d5088e 0x1cc4f68cb5053a)) (q (w 0x15fc12e80fb02f6 0x34e445886b9010e 0x139c6c840d58076 0x4766508b0711de) (w 0x19943f28ed50cfd 0x82647a88f30596 0x4760cc875f0239 0x30c440e859d0879)))) (q (q (q (w 0x1a843824315908a 0xc544778a5107be 0x23944608663102a 0x17643d1870f0fda) (w 0xce402f4315888e 0x304160885f1566 0x4740ce83150536 0x89c0f282110412)) (q (w 0x1ddc3e188090646 0x11e424880ab016e 0x73c22384870e1e 0x22c446d8065196a) (w 0x5ec03988450076 0x3ec4f688c10afe 0x19fa08ec8f5010e 0x35dc47982cb0cca))) (q (q (w 0x37cc2de8de111de 0x11946c08073108a 0x20243f686b911ea 0x243435588f28413) (w 0x13841608eb512b6 0x99405b82a709ca 0x67c10a832304a2 0x1c3c38c871d0412)) (q (w 0x15fc0bd8cb5053a 0x27b4460803b1162 0x1ae408e808701f6 0x34d2104c6bf08ca) (w 0x1cc4f68df30426 0x21c2bf80fb02f6 0xc562328d8117b2 0x3a54511817d12f1))))) (q (q (q (q (w 0x204c408878112f6 0x23cc16586650cfe 0xec4588073196a 0xc542de85d511ea) (w 0x35408e8209105a 0x34e435f84650d72 0x3ec4f6857f02f6 0x111a06ac08704ba)) (q (w 0x2aca08ec82d0baa 0xcb455942098592 0xb0422382150646 0x36fc0de826918a2) (w 0x27b4446818f172a 0x35400580fb02f6 0x35604381cf0afe 0xdf20c7c9111161))) (q (q (w 0x73e38789110f86 0x120a12ec7bf10bd 0x9a642a88b70d2e 0x3cc06b825d1161) (w 0x88401d857f13ce 0x7ac10f819f1d02 0x102444680d500f2 0x1f42043c0d5010e)) (q (w 0x4dc4f24315970a 0x158c672887c8673 0x2ad433b8d8102ce 0x2c021882d11ea) (w 0x139c26d810f0176 0x86c2bf817b1c12 0x339418083ea86b7 0x33c43b437d89be)))) (q (q (q (w 0xc04367839b0536 0x3ad41a0863112c6 0x360469c8b3306fa 0x23d455a82790e56) (w 0xd6c00581e7105a 0x3a543a887f3065a 0x88439c87770436 0xaac3df8765133e)) (q (w 0x42404389510056 0x67c2bf8e090592 0x15fc7048975035a 0x15fc70485148057) (w 0x2c02889c88683 0x1c621adc085159a 0x1c74110835b0056 0xd0406b82ab0f7e))) (q (q (w 0xb240438951033e 0x2462015c57f1c12 0x18a44d188a50cca 0x20b447a811d0c5a) (w 0x264c2da82211422 0x214c332877286fb 0x23d40ca8751114a 0xe04110821b105a)) (q (w 0x1d9c3bb88090e2e 0xdf40cf82ab133e 0x88412e437d80f2 0xdf4565835b033e) (w 0x15fc4f280d701e6 0x32d40048005010e 0x267c6aa889e84bb 0x3a540cf837d8eee)))))) (q (q (q (q (q (w 0x4dc0268d5f043e 0x32d403c808704ba 0xdf61be838084bb 0x27bc44f802b10bd) (w 0x88448289e501e6 0x24043857f06fa 0x67c12e8cb5053a 0x1ddc4cf8b908057)) (q (w 0x279406b8381113e 0x264c10f8221009a 0x1e4043857f0056 0x3cc7b5402b996a) (w 0xdf6599821a84bb 0xef412e802b0015 0x3d0a015c37501f6 0x6d456f425d809a))) (q (q (w 0xf7e27688e086eb 0x8fc4c98d1f14a1 0x2da21f5c00500ba 0x1f04273843d944a) (w 0x23d446d84470de6 0x1bcc21e448384ee 0xe5435f8482887b 0x80435c86050732)) (q (w 0x23cc3318a1e8907 0x39f47cc84ed1052 0x120c467857309ce 0x1afc13b88f511b6) (w 0x230422382010d72 0x317a241c8e50bda 0x128a243c8db06d6 0x2c8430285330732)))) (q (q (q (w 0x2410086f30d6e 0x233c2438489809a 0x8040f6804d0de6 0x227c00785d90f62) (w 0x964204888c890f 0x23d41f588b11562 0x7b402686b70c02 0x120c243889f0402)) (q (w 0x111c0ef88c111ca 0x37d443b44e58916 0x29245c8812d0592 0x1024079888d10be) (w 0x139446d81f901ae 0x3c38b8767090e 0x227c0028009009a 0x2304472848303da))) (q (q (w 0x8040ef86f3088e 0xac44644838916 0x121e6c089e50812 0x35243148bf90e59) (w 0x152410e878f09b6 0x36040da874d1406 0x121a26dc0490012 0x139602684830de6)) (q (w 0x35b408a81170535 0xfb413c8b3313ca 0x360437984e506ea 0x13400480050906) (w 0x45635c86cf0daa 0xc44272c9350b15 0x2114096854308ae 0x236c0c0818710ee))))) (q (q (q (q (w 0x2e54458888d04b2 0x77c35c889f022a 0x7ac34c41159182 0x2e941ba4115822a) (w 0x3240b34375836a 0x38b406a83ec8193 0x18046c085b50c52 0x45410081ed0d72)) (q (w 0x27cc45840d58906 0x19fc16082cb0a2b 0x3794340881f122a 0x23cc2de86650192) (w 0x2c0ca8a511a92 0x35410781ad036e 0x23d42178375111a 0xc7459086050c02))) (q (q (w 0x7b435c83210632 0x8042f688db022a 0xb0423e40d58906 0x1d9c3918d550616) (w 0x67c4798a810ffe 0x77c11f8993032a 0x22c208ac25911ea 0x11e44468115090e)) (q (w 0x134244853309b6 0x7b444f8b210c02 0x1bcc06a86bf0d6e 0x356241848b0402) (w 0x4566bb820f0329 0x16d2045c08b0b69 0x59a18ecec90c52 0x8541f640cf819e)))) (q (q (q (w 0x208c3c08e948643 0x22c46af8de50d16 0xa44590829304ba 0x197c2fb8dcf1a92) (w 0x354232820103da 0x25fc43b43758bda 0x11e445d87b51032 0x37944c985ad0082)) (q (w 0xfac11f82f1067e 0x18042f6889f06ea 0xa24302839912c2 0x197c590829304ba) (w 0x373c6a4829103da 0x23d406a84650402 0x180c46d80d50cbe 0x98c720425d81aa))) (q (q (w 0x11cc1528d4914ae 0x197c300846503da 0x180c46d42938402 0xcd428a42f181aa) (w 0x23d42a0868b065a 0x119430085ed113e 0x35412e82010cbe 0x1d8a1bac81905e2)) (q (w 0x88411f88b10a82 0x227c10086010bda 0x35432f88f508ca 0x67c1b582aa885f) (w 0x267c446842f1326 0x7b402686f306ea 0xa4c23285f70402 0x97617880d504ba))))))) (q (q (q (q (q (q (w 0x11e434589871175 0x23d41aa80411bca 0x264c6a485ad113e 0x92431a8ca304ae) (w 0x27cc19683eb047e 0x17b444682cb1162 0xe640f680090c02 0x197c1008605084e)) (q (w 0x974160829308ca 0x35430188db01aa 0x165c3a0424991e6 0xb0421742578ad2) (w 0x352430b81951dd2 0x92430284270a62 0x35432f82010c02 0x18a46198dc684bb))) (q (q (w 0x1c5c76487810442 0x97422383eb0376 0x185c2fb81ed000a 0x11942988d4904ae) (w 0x18041248605084e 0x35430182010cbe 0x35606a860311b6 0x1814231842115a9)) (q (w 0x92606a82010de6 0x1c74060895b11c1 0xc2c42d876f019a 0x222419982591c4e) (w 0x30644d8873115a 0x150c4b8810b0b15 0x33645288b710fa 0x11dc085c9bb19a5)))) (q (q (q (w 0x334a12ec54309da 0x964276895b1352 0x974435886910da 0x3552149c485019a) (w 0x22343d988a30ece 0x139c28582c119a6 0x30414988991dd2 0x2ccc4678279019e)) (q (w 0x10c40ef8acd036a 0x1b4c36a86b70cbe 0x13400485f90d9e 0xe742278a970086) (w 0xe147638049089a 0x18ac4c9819f0c4e 0x7b406a86f30b8e 0x30610082490d72))) (q (q (w 0xccc2a184e5061d 0x22c443b889f025a 0x13f4228810e8527 0x23cc446885f0556) (w 0x32c270869701ae 0x3ef405d84c3097a 0x2ee37980cf02ce 0x119c05d829311b5)) (q (w 0x264c0cf80c1150a 0x113c313862b070a 0x10c02485c7152e 0x7b47638005009a) (w 0x1adc36a86d30bf2 0x77c37982490d72 0x35421880b30402 0x1ae42e381ec8093))))) (q (q (q (q (w 0x1247508601084e 0x126379820101aa 0x21f205dc6b711b5 0x6644c540c19dde) (w 0x14f422e8efe8197 0x2bec57f87af05a2 0x1b02067c7170f02 0x376c360410f8a76)) (q (w 0x213c06788688493 0x21da067c5431296 0x27fc44b42938302 0x4b43f342f19142) (w 0x6740f2841c86ab 0xdd611f8b5886d7 0xe1666889ab0e31 0x6b411c80730439))) (q (q (w 0x109e3e1858c8473 0x2de21b2c20306c9 0x1754309442f9b02 0x261447944518b7a) (w 0x38c454c82431162 0x2bd433086630cbe 0x90e21880b31ee2 0x2b9c6bf84570c71)) (q (w 0x18bc2de84ed149e 0x20ec160820c88fb 0x91470282050d62 0x1c8422784570c6e) (w 0x1e042ef81970336 0x1a8444c420d8e2e 0x120e22386310862 0x121e35b857b0de9)))) (q (q (q (w 0x1a0a244c6630cfd 0x148c371448b8d72 0xd841f483e30e1a 0x66c34f85fb1cb6) (w 0x66c1a8882a87d3 0x1a8411a8b348987 0x136e2fd86e30d0a 0x10f637987370879)) (q (w 0x10f4467898101d5 0x392221ec431088e 0x10f469844e5846a 0x1a1426d889909ca) (w 0x122c3718c590cc6 0x17ec3ba8887196a 0x83221ec48706c2 0x156c44c88870bf6))) (q (q (w 0x221c65a8b8f088e 0x2264218843d0a76 0x14ec2238720841b 0x113c27288990862) (w 0x221c65a85fb041a 0x111c360420d887a 0x24245c7855b1b12 0x10f429d820d09ce)) (q (w 0x8362fd8887196a 0x2f745eb43e987d2 0x10f62fd8d810ab6 0x13846c0802b1161) (w 0x113c2ff892489b7 0x145644a87111232 0x13b41fa8c070cf9 0x1fdc40487fd12f6)))))) (q (q (q (q (q (w 0x130c14e85151a8e 0x834331818b196a 0x17ec1b0843d0dc6 0x145624388db099a) (w 0x1bcc28a84db119d 0x12ec1f4870d0316 0x1b8c106819b0cb6 0x23cc2fd8361087a)) (q (w 0x62e1068c87041a 0x62c32f82351df9 0x8360c283028317 0x66c14e88871f7e) (w 0x19cc4794361832e 0x30447043e99026 0x2bac333887c8183 0xccc559443d8e42))) (q (q (w 0x136e454886f112e 0x4b43f983331e19 0x236c43b88b1113e 0x148e0f38edc8a2b) (w 0x62c2438a790a29 0x15a632f86b906c2 0x142c33b81fd0e3d 0x182c44c8235003a)) (q (w 0xccc164895d10be 0x227c28a88e5025a 0x65c46d88771162 0x1ae41b0818b090e) (w 0x17ec32f856909ca 0x79400e4569853a 0x8d4718459d832e 0x227c1a885690bf6)))) (q (q (q (w 0x18cc63b88988bcb 0x182c11a8d330906 0xb2c32244838bf6 0x1ddc3f982c3058e) (w 0x2a9c3b7876b0ff6 0x408c43a88af0666 0x62c0f786c30906 0x964243856906c2)) (q (w 0x4b446d41ef8bca 0x1c5c3918333154e 0xd842f281ef196a 0x21dc1b088b1090e) (w 0xb1445641ef8316 0x120e2fd84e4858b 0x198c36d853b0b15 0x1dfc48a897b0cfe))) (q (q (w 0x1c4444a8e950ef6 0x139631885bd114a 0x17963bf897b0b15 0x21b42c5812d1e1d) (w 0x179465a8e95115a 0xb2c09688e08c03 0x1c8c55382c51e46 0xa74300858b0f9e)) (q (w 0x304422784e50a76 0x130c386832d0406 0x7bc243818b0906 0x17ec1b08cb50ad2) (w 0x245c74a44c3853a 0x231c45484e58cfe 0x377c23a46019afe 0x1c3460881fd0862))))) (q (q (q (q (w 0x7bc24185fb0e02 0x1802302c5690986 0xe2433186051392 0x7f431885bd0986) (w 0x120c386832d0406 0x32d42fd829d03de 0x13920f7c56906c2 0x182c39044838596)) (q (w 0x18cc33b844f1132 0x130e2fd87d30a76 0x32d447984831161 0x17ec31885bd06c2) (w 0x17ec608877489cb 0x24242cb89688c03 0x39243e98f710c02 0x15a42fd829d09ca))) (q (q (w 0x23ca184c30903de 0xd84122824308fa 0x2b6c20f88cf0a76 0x7bc46f8775084a) (w 0x121c36e84c50ac2 0x17ec18482030dc2 0x90e14e818b0ad2 0x22941018b8b0905)) (q (w 0x32d42fd848b0dc2 0x23ca184c56906c2 0x109431785bd0906 0xd4446284c50ac2) (w 0x62c24385fb113e 0x90c1848361196a 0x2272184c3611162 0x3d241a882030986)))) (q (q (q (w 0x90c184877508fb 0x7bc1b08cb50bf6 0x3a5422785e48487 0x225423e87110c66) (w 0xc2610183510bf6 0x24541868f8f0589 0x1f3c3e388f30e46 0x32d429d83090b16)) (q (w 0x190c128844f06c2 0x233c31885bd0972 0x10942b08e57083e 0x284101818b0c66) (w 0x198c24385fb0d9a 0xa742b481ef0486 0x113c3e1858a858b 0x21d446c8c111236))) (q (q (w 0xc241628f490986 0x1b34050853b0406 0x17ec14e82430cc6 0xd8465a818b090e) (w 0x34c2050c1ef0ad2 0x1b742628561084a 0x15a4050832d0dc2 0x2862fd84870316)) (q (w 0xb2406189950e61 0xe4141809d08fe 0x203428f87f3081e 0x1ef43bb815f02ba) (w 0xc343b8876b0e86 0xe612c812d0666 0x227401dc03b004d 0x3b4c153409d801e)))))))) (q (q (q (q (q (q (q (w 0x17e47d940c38552 0x57e2ed8a0a82bb 0x2a220c5c4ed0dfd 0x96444d41ef87ba) (w 0x23da121c6cb070a 0x1d6c1d8815b015e 0x12141d740af8c06 0x127a0adc3d70e96)) (q (w 0x36041f64283896e 0x3cdc1308720858b 0x400c20d430997c6 0x234c0c28221123e) (w 0x133439080b30bee 0x27c45e436197c6 0x194a1d8c41b0c12 0x1c841d890030c12))) (q (q (w 0x1742cd840f919e 0x6045f181850afe 0x16040c38f370af6 0x1aac2de8360883f) (w 0xd0c1938dbb147a 0x3cdc20f86ed0bee 0x233c2c0857b0de6 0x5cc0c3818100ba)) (q (w 0x6642bf817102da 0x2a617980a905e6 0x2a434383571f81 0x6142bf86f305e6) (w 0x1aac1c48a388153 0x352410d42f39eca 0xe1c17b86dd06c3 0x10ba1c4c2f30716)))) (q (q (q (w 0xd84370441f91be 0xe1c35182f7083e 0x27521b0c3890716 0x3a0c37043878dae) (w 0x34aa1c3c6f3070e 0x106445185910ffa 0x1774273888d1876 0x3cdc02e88cf1b16)) (q (w 0xe1c36c89d48717 0xe2433183610716 0x160437980a9110e 0x15ec0b98185030e) (w 0xd862bf80270302 0x2e470f89d306f9 0x5cc32d84bb0992 0x9cc1b0817102da))) (q (q (w 0x9ce02e857f004e 0x86c0d6896b0339 0x9cc3798e1f13a6 0x1d8423b427382e6) (w 0x23cc44f8c7b1aaa 0x27cc03382c1033e 0x22f4242897086fb 0x106c178860910de)) (q (w 0xe1c1be888c870f 0x17446785810746 0x6042bd8173030e 0x6142bf8e73004e) (w 0x214c24285c086fb 0x3c6cf8ddb1102 0xd84139835706fa 0x174467857b004e))))) (q (q (q (q (w 0x9ce0c281810afe 0x225c41c895510a5 0xd5e45288a710d6 0xc2a1b0c97b0ad9) (w 0x1d943b88d551712 0x233c1ab825906c2 0x2c944b8886886af 0xd5c1b0c8810266)) (q (w 0x19c10d819f03be 0x17dc1d18387047e 0x17446785810af6 0x6140c381810afe) (w 0x1f2c1d8435782e6 0x27da1becbe300ba 0x15fc6428d8100ce 0xe1e0b881730b02))) (q (q (w 0xd5c1c3837d0745 0x233c2c0857b0b36 0x6140c381810afe 0x20b41d1435784e6) (w 0x86c10085f71c92 0x20d44e9819d11a6 0x16042bd83570152 0x9cc0b981870302)) (q (w 0x392479b840e86af 0x377410d85f71a92 0x362c054819d13a6 0x166c1ab84e71ce6) (w 0x15fc02e85810de6 0x5b40b98185030e 0x15ec0c0827317c6 0x9ce33287288153)))) (q (q (q (w 0x103c46883b10d81 0x150c1aa4357919e 0xdf6427885b10a6 0xe2644680e10485) (w 0x161a1c5cd811f09 0x26ac3e18cd3086a 0x1b921d8c7b90f6a 0x146c21984370216)) (q (w 0x42e36084850762 0xbd41d8c00f1e52 0x6e40da82c4881f 0x2c620dcc5810afe) (w 0x4bc33580e509d6 0x2c5c2b586cb104a 0xcd441688ef0fce 0x674458811304b2))) (q (q (w 0x2a42c08d81111a 0x15fc4678485001e 0x103c0dc83b105f6 0xec62bf88cf0582) (w 0x1edc09780e50799 0x1f9c36584eb09d2 0x3c30488250e4a 0xec2097c259090a)) (q (w 0x15ec46d88f50a82 0xf360be886e8763 0x275c2428259062a 0xec445e88851192) (w 0x233c2c0857b0372 0x6e644f885f0afe 0x75c18acd811acd 0x360476f43b18baa)))))) (q (q (q (q (q (w 0x21a220cc21d081f 0x35540998b251dde 0x1edc0be8419033e 0x20b438c87250e3a) (w 0x4ce007857f0b02 0x3c38c871d1ab9 0x1a8c6c18581105a 0xbbc09982070dba)) (q (w 0x674379832d0582 0x22ca099c2fb05ea 0xdec44188ad025e 0x4be007870f0eee) (w 0x223c1bd8a4d1a8d 0x4bc30488b311ba 0x1b7437086630a76 0x8840ce82070406))) (q (q (w 0x3c054857b0de6 0x3554671830a825f 0x1c743b6888d04b2 0x4bc41687190e4a) (w 0x233c16085810266 0xbd4177800f0afe 0x38cc1d8412f85f6 0x217c17a82fb025e)) (q (w 0x6e444f85810afe 0x2de40be88de825f 0x264464886291b02 0x15fc3798235033a) (w 0x4ce0e9857b0b02 0x1b72103c18315b1 0x6746fc82030d1a 0x74c099820705fe)))) (q (q (q (w 0x1062099c0a90de6 0x373c17f41d3836a 0x2a42c0857f03a6 0x5f428a888c8763) (w 0xec417080a90af6 0x4bc42f82c10266 0x13b404f412f8372 0x22f42cd853b013f)) (q (w 0xf32099c5810af6 0x26441d88221105e 0x233c46384ed0266 0x22a42bd88bd0afe) (w 0xe2099c5810152 0x22140be886f0a86 0x22a442b813305de 0x227c0dc812f117a))) (q (q (w 0xe6054857b0b02 0x285201ac6f30069 0x2802097c9b50636 0x4ce6d4821b1e4a) (w 0x5dc0bc812f06d6 0xe2c05486f30272 0x3cdc478412f806a 0xdb4039882702ef)) (q (w 0x15ec5398be30266 0xbfc19483830b02 0x1bcc05480350716 0xd41c58e03025e) (w 0x4ce379812f0652 0xca40998bcd0a09 0x4bc01a838b0de6 0xd61c580351b52))))) (q (q (q (q (w 0x16042bf8d810225 0xe401a885e8227 0xe62a0810a806b 0x334c21b8e010e1d) (w 0x16244e087c3135a 0x200463c410b890a 0xe7c1eb87150e8e 0x166c4d687f719a6)) (q (w 0x150446784850d2a 0x23ea097c53f0a7a 0x113c75e8a090982 0x67411c8f368267) (w 0x1604358850b1f42 0x4cc6248a39089e 0x4bc3e18d910b1a 0x166c085853b0a82))) (q (q (w 0x4ac46780a90b02 0xe447d412f8afe 0x44c20e826113fe 0x2a42bd812f03ca) (w 0x44e2bf812b119e 0x15fc6638d810c29 0x44c46e412f8b02 0x27fa0bcc12f0af6)) (q (w 0x15ec0bc81131c46 0x1742089c12b0152 0x22b446e8841045a 0xd4c45c41799c46) (w 0x2a0c116825106e6 0x182402b85d10e42 0xbfe343836a8373 0x20b402b436b84c2)))) (q (q (q (w 0xe2e17f8a0906e7 0x14ec128868706d1 0x6e43908a831996 0x1214331838b0c12) (w 0x16f42c08f3702f2 0x15ec1b5857f119e 0x1ab43588cc30306 0x2a42cd811309ce)) (q (w 0x3952089c12f0256 0xbfc46441799b02 0x6e655b80b306e6 0x1ab4273882d0f5d) (w 0x22f40598ab70372 0x6e40c1883c8373 0x15ec097811302f2 0x16da089c12b0b02))) (q (q (w 0x5b45d1412f9b02 0x350a0bcc19b050a 0x15ec1a9829b098e 0x6e61a686f30dbe) (w 0x18a47408e2d0015 0xf8406b84d485ff 0xbfc2d98b79073a 0x16042c487c3135a)) (q (w 0x233c794857f119e 0xa346c081130afe 0x231429d81b904ca 0x1bcc1a681790dbe) (w 0x5e62bf8581025e 0x23ca0dcc1490fc1 0x21dc458888d02ca 0x9840be8be311ea))))))) (w 0x44c09580a90af6 0x16582f2 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,8389353535),(1,1085473625618751579),(7,516155),(8,8892199941071967682713),(10,1035949972367917177),(11,4612231011163011743769),(12,14429921343),(14,1035927981665894568),(15,127005874872383),(19,139102583791803),(20,75264524651099021990928475),(21,69823804979423092287217719),(22,20771621605576233884813795652165599281),(23,1117020814585495633),(24,42041886221535592520729387290466631795),(26,1040454121885163544),(27,1117019166324744326),(28,37783175023970065347895358),(29,16980123835),(32,1099002567986659442),(35,8191318252859033870475),(36,16846266539),(37,8523395679932775006415),(42,37783396443445742870437913),(43,563010432668401726),(44,31133086873890826404421657),(46,1581239),(47,15053038610139086045209),(49,328069091987626677916016112658617287688331),(51,1085458780131623054),(52,1085494518957596841),(53,1085487920612253835),(54,129361814882671981649944602),(58,968390482010407057),(67,1761467),(68,36271648864101102483046444),(69,76171219011327288321343659),(70,9261387039519393898649),(72,72543260780689007853240461),(73,118761685827734),(74,100616455217294),(76,7674777876552794341512),(77,100616522317962),(78,1139537162514776127),(79,36574249253897231366021198),(80,139104395567159),(81,968387731620257906),(82,93696215411453014768295958),(84,127008559865971),(87,8338914727845095194738),(89,639039),(93,16980598874),(94,563012081130389533),(95,12618117929805699014681),(96,104581233963596472277155899),(97,767611684168092490685460398120),(98,5050926654774266365506549070626955),(99,65288783476244755810246792),(100,66497856869814173953056908),(101,9335174029561080242357),(102,614076294787781541488979755088),(103,2676386180290731171696452858822509805756203067),(105,968388282986971275),(106,138004615774379),(108,128105588326569),(109,619038331995242651073016643698),(110,626473225859519979155663036566),(111,842273745699692607),(115,76169927396920720431448126),(117,65890737331596826763575346),(122,100617260572807),(126,69823657405501293500457074),(133,475423985453544009341313146959),(134,9335174020214560358581),(135,121503417565246),(137,75264155671178253528408179),(138,9298280541963484414123),(142,136904835711087),(143,981902929220288647),(147,101167351873674),(148,1040433231030558870),(149,127005942538393),(151,8892371092703496446067),(152,5132068666238899993710888342765624),(153,76171514042080045839466577),(160,1139548159443640499),(161,67103500542408132071235723),(167,8191340770307683311763),(168,1126020315916681355),(169,113811937222791),(170,886440332763443118275648077862),(171,8191336267258550116494),(172,128105185640590),(173,6936868841488946826899891111444552),(174,1139543210769096880),(175,9335174024612338540658),(176,4665503920111680214165296465952902),(177,100063678767129),(178,596756922629726168508213174387),(187,1080977169931010110),(196,9150666050929243381894),(197,4464621029226292166712),(199,864751605755904048),(201,995415378846400626),(202,9298280541963484004523),(211,1751956332824813574),(213,96768365805703),(215,1121499123834757255),(220,1126002723394773107),(222,1040434330541932691),(227,9224218816401206624403),(229,5071218968805516983999274190823538),(231,594269252609481771722000007216),(233,8523359645636050157683),(235,1121528813870252208),(237,75264635254997320633229446),(240,122058072973433),(241,234211372765085706),(244,1139513522344231051),(247,127008157278374),(248,777461103686879711224725430321),(250,5760432135305891039584357900853274),(252,4665503920111717103122904545017971),(255,999912930488664206),(259,1080969475833340057),(260,4058576464280767881241),(261,12282159190),(262,9150454357005060964520),(267,102816686727334),(275,1441187618577784849),(276,70428120283783410629345422),(277,72845971923012668978757774),(279,8892371092702154383475),(280,8855256894083166822423),(284,15503532177),(289,36225235698084694490023266339562905622),(292,65893320060414730890100794),(293,1121528812326428817),(294,1085495067505336465),(297,6368825186185023938097789209231366),(299,9187564036076602826866),(301,480520577804864194076965734399753568583743),(302,4464630029828477206557),(304,1135026965751185471),(305,100617462112370),(307,73752629421246646180028530),(308,5030513005692433016841696249905212),(309,75566202636138019198263410),(310,100617327632498),(311,14966718630),(312,73752813929218680074698866),(313,37783396492984790827851801),(314,950359589014364275),(315,16913219647),(316,837769598262722675),(318,4169459606649511043101),(321,981904030141407347),(322,134702188298408),(329,1581084),(335,75264524642109966758838415),(337,5132068666238899993710338586951705),(338,1085494516138827890),(347,3793263735438554786575352534868118),(354,8523359645634908962931),(358,1135026963065856024),(360,1441187618846318617),(361,4612231017210393067580),(362,6863013040473827819658),(363,116010826260627),(365,136904768463029),(366,999913480378310791),(367,12987642854854590390352),(370,279807698138956480216125546510),(371,6369280797389296321104462620360763),(372,596749967690269139898234003485),(376,8855364999164310569018),(377,5132068675008150629963914540384408),(380,1085481871889268905),(384,1116998273120780440),(386,1116994424628682904),(388,5111761497233136021713511743881326),(389,1414163272303001642),(390,1414163272303001626),(391,1414163272302936090),(392,1414162721943142426),(394,8560329699376926146675),(398,8892398123648451821734),(399,12987345581541029437498),(400,69823804974949732988346502),(402,1099002568859426930),(412,122056328003723),(413,4464621020978478563384),(415,9298276038363923882136),(416,118207835979922),(418,12654984380961251581974),(420,846779544618713202),(426,284759457890287650490668245021),(427,326707298047931805371900160501857290780734),(428,940931153109909574209830920251),(429,8523364149784963334278),(432,67404477452051898249707574),(433,626473226745130338876258680988),(434,9298023808194401697969),(435,1135012671898730652),(439,126458401448087),(440,113809588109455),(442,1121528813870227649),(443,229400),(445,11806208975238779568176),(446,4422025854444393607026144897908760),(447,1441187619047702576),(448,1441187619047669808),(449,12416393279),(450,34760676007492755315474454),(451,614088083179721476961691656255),(452,36225235863970171723199998049659584537),(455,127006881923187),(456,75566866754955670596518002),(457,186372858675272),(464,120410416005259),(465,65894057930196372446445630),(468,127006143873207),(469,70124781907120297960218711),(470,132503232192684),(471,846849518089030855946956030024),(473,69823657423518442399604878),(478,127008761372807),(479,117661569982575),(482,626473226929656347850731642994),(486,113259965956124),(487,132503500677289),(491,213311497658440),(492,8338887703498350567538),(493,9187564043225575850098),(495,1117012560395837527),(499,8892123369431062618246),(500,1945691385445941304),(501,9298244507116600918155),(502,8523413693231168536710),(505,4462655056206179551408873255616652),(506,193522167382096),(508,846825948315481241548315213846),(511,8486484176286797348998),(513,76170222544830297830719550),(516,118209782169739),(517,6774597182539146803578610234490950),(518,1135012671697158205),(519,8523359645634909036659),(522,4612082370932885618717),(524,8523359645635580313715),(526,9334894774494520754291),(529,120409141239978),(531,27649572944),(533,9335178535359059812520),(534,8486466157489234174016),(540,100616455217266),(541,75264524642104469267742834),(542,74961444299145167044739134),(547,15436726383),(552,7464543298711831151550780046180406),(557,842273747041992818),(562,16845856882),(563,76473745654659724246352064),(564,116562259992721),(566,5111783787106088958546264502444146),(567,132506654941329),(569,132503433453707),(570,117112015798416),(571,193522167414871),(573,931005870987166365753912754266),(576,14899699826),(579,2072795),(580,1693488158186733624),(583,118211795902578),(585,120410819158130),(586,117112149532786),(587,120410953375858),(589,12802558334100885135386),(590,120410684416114),(591,981902380739747955),(593,963886882650996851),(594,1135039609665093801),(595,981902380672106611),(596,113811735658643),(597,569519521092125412628926414982),(598,1126024165750882418),(600,8080637788417044865139),(601,1116992773347090489),(613,73752592536779443454320793),(615,1540279456911474758),(616,12617969311018801217558),(617,1540279456911474710),(618,1540279456911376406),(619,1540278906820018198),(621,510089331487809592899022602296),(625,1135026965079121974),(633,16980361330),(635,9335178538107167719538),(637,1139547609419489461),(640,999912927132786827),(641,9187460451637516640371),(642,127005875372202),(645,136903761952921),(648,136354006220952),(649,8486488680436113793171),(650,65893541556476894805164087),(652,113812004331655),(653,1558296054712647754),(654,1558296054712647706),(656,9335178538109181108405),(657,113811266052235),(659,1139531116678127770),(660,8338932741693915963506),(663,1121528814004461749),(664,136905372598441),(666,1121528812863619241),(667,5030609578316264205775183522627726),(674,9224358440635716550794),(676,8523413677836462268531),(678,56524034332003751718690958),(682,66196289524725914793042058),(683,8080619774019407945867),(685,139103053611165),(686,1139533315029967005),(689,4685796227187585439156907070922774),(690,842266599142613106),(691,999919526350348423),(694,106394770402106484743864407),(695,193522167308361),(696,34760233285634986286137366),(697,34760417753075723381891134),(698,12322888959833724805134),(699,1040451924875460722),(706,69521278372141444151459974),(708,23623073880),(709,23623073872),(710,23623041104),(711,1540278906014588953),(716,75264524642103369622159475),(718,1035930730847666349),(721,11585253399457786454071),(723,108211921663784335138676774),(731,8892371099301103386793),(739,999913480378474635),(740,8486470661086043594866),(741,1121515066619011186),(742,9335151502214208848040),(743,33853797224871843798065196),(745,7302553858654636839461814853500998),(747,118761685409906),(748,28723494974),(753,626472923849565622568469332082),(754,21542699088),(755,75566054927062595078873230),(756,8855139765306268303388),(759,132503433453721),(760,5571412140307914350642),(761,5111781304273764268005498383089720),(763,1523775),(766,1117024663345430617),(767,1117010367815032890),(769,16846119026),(776,4612194986214350618673),(778,75264524642109967430238414),(779,136905640812658),(782,9261387053816064991401),(783,1035941726299537547),(784,954879131560116373),(785,139104664068210),(786,13577312605488242360368),(797,1126034062429274226),(798,1126034062429536370),(801,1126034061355532402),(803,9335174018562608398450),(804,134705409843314),(805,134705409581170),(806,134704335896755),(807,138003944726642),(808,138003944464498),(809,963883580156223566),(810,124808731189362),(811,9224471039422762467442),(812,1135043461982617715),(814,842271545871089778),(815,16980598898),(819,1117012562409136157),(822,846779546565165170),(823,1693419988130136120),(824,9187564044323611173049),(825,1693419987324829752),(828,1139547609419292786),(829,136905641074802),(830,1693419988130267224),(831,1693419988130267192),(832,1711436585663037532),(837,1711436585126035516),(839,1711436585663037500),(840,120409141239986),(841,1711436585662906428),(843,1116998272919207993),(844,1135045109437907059),(845,1441187618913476656),(846,9187451427393482580082),(850,36574286205931623916429337),(858,13872496542212319518776),(861,396364601333694486),(862,9298280537014675341427),(864,60479314264126),(867,8338928240844812271730),(868,76171551124775459412918386),(869,4058562950183015301142),(872,1139544860908855483),(883,14430101639),(884,842273746773524594),(885,9298140883638609731611),(887,36574064718886004769308697),(888,28455059518),(891,279807698175818435469571981360),(892,1585335795895197713),(893,9224493548622994382962),(894,37783101322564360976449595),(895,4464621029226359275576),(897,136905372475561),(898,67103426741923787801411699),(899,96722588789153246367694908),(901,9187564043225643262066),(903,27716862014),(905,4464634543873532084280),(907,28991930430),(908,28186624062),(909,224853617901608),(910,3449143),(912,60479314198590),(913,3547451),(914,27918188606),(915,101167351881842),(918,9150666051479267631272),(919,6369280797389296321101713841291323),(921,1116992773280178230),(922,1135044009322422387),(925,3547417),(926,824258247879999602),(928,9187496482082192269426),(929,3514653),(930,1121515066753458290),(932,1126024166220931186),(933,3187015),(934,127558852821175),(935,162181455118376),(936,1441220604597854264),(937,2990435),(938,3350823),(939,1121523864993988761),(940,1130536011514323058),(942,13893034119),(943,1135041810433212531),(944,2892087),(947,3547447),(948,7785363769252576936051),(949,3383611),(950,3416379),(958,9529810983),(960,3547457),(961,222656742391880),(962,136901614297260),(963,7464233779847732961745848897241160),(964,102815814008966),(965,544996032413884464),(966,224306009833544),(967,6863013045421294633075),(968,25390246441294180282368039),(969,4464621029225822429209),(970,3187019),(972,67103279131938002254094475),(973,69521425946094036780941483),(974,1121528811319795827),(975,9187577558970179969174),(976,3481935),(977,3514703),(978,396355254343573518),(979,9150666037728257966142),(980,1080992019110232231),(981,842273747578871958),(982,4243165518152600313878),(983,60479045763134),(984,3514711),(986,3383643),(987,3416411),(989,7859263338288086687922),(990,3514715),(991,2398324453952576495638),(992,563010432668467262),(997,1135039611879825595),(998,75264524642103368145567896),(1001,1139547609687761010),(1004,136902151209129),(1005,3449191),(1006,3481959),(1007,9150548930945954291766),(1008,9224214310050988122227),(1011,34760676011998004210286618),(1013,842273747712950407),(1015,1504334222239252494),(1016,999917878961627271),(1017,1441187618846343197),(1018,5071218963364981856348369019125874),(1019,3383667),(1020,11806479223652350386231),(1021,3449203),(1027,4169459592355658563601),(1029,37783396497499936803749944),(1031,563010430923399216),(1035,1135045110981468347),(1037,37783396492997435882717244),(1040,1794162),(1043,9224493565668645888173),(1046,16107815023),(1048,1135039612819472588),(1050,9298280536463375671411),(1055,1139547610493157490),(1057,1121514516997619865),(1060,1121511768487010418),(1073,1139547610090717298),(1074,6899911046515666509959),(1080,1135039055814860879),(1085,8486502190685306970251),(1091,139104932995265),(1100,1139547611097399374),(1105,539798077787366040311618289719),(1114,1080983771161509969),(1119,132502292406414),(1126,75566202600093828680663154),(1129,9187347846251588944014),(1135,121510666248348),(1140,14698602610),(1150,16174653579),(1151,120410483581067),(1152,193522435842136),(1153,12322920481182758551622),(1154,11812429963),(1155,131956832059503),(1156,14832836817),(1157,999912930287362190),(1159,96723215973969593341820976),(1160,495431697299898416),(1161,8191219145627739029654),(1162,3449209),(1166,1139547609687883890),(1168,846779545558401138),(1169,9224493557419087405170),(1170,544999332492476472),(1171,69823804938910490273439886),(1172,3088695),(1173,75566202636138018593980530),(1174,8458383828544200429253820173221914),(1175,1135039612752101545),(1176,495445992159010845),(1177,968374537346556018),(1178,2892091),(1179,127005405356167),(1180,614090803520930393326292025372),(1181,136904701427881),(1182,940872213068901044927098134600),(1183,74962256293718162583183475),(1184,495428948319354906),(1185,67103057766503318954328198),(1186,299615645461891783584133873686),(1187,309521584070549424160954171448),(1188,101167351931015),(1190,12987624833859011608668),(1191,193521630511121),(1192,105565600006207),(1193,1126003273486450845),(1195,1017936124017287282),(1196,118209782169742),(1197,11437526296992653131814),(1198,4243246565901516333082),(1199,9335133487815766483058),(1201,132506722082992),(1202,999917328803635350),(1203,8892366588004559020166),(1205,1139548161054187691),(1206,2629947),(1207,5111783786803820583133962007117939),(1208,409875950105747485),(1209,3121505),(1210,9799065734),(1211,118210855911559),(1212,106394770402113085169139856),(1213,3514721),(1214,2892097),(1217,9335178538109181067445),(1220,3394561233270834855965),(1222,162183602864200),(1223,3099395317540793450536),(1224,1139533316036698293),(1225,11812520075),(1227,96723289783473781921529912),(1228,495431697098473501),(1229,1253392),(1230,14698111110),(1231,3383607),(1232,36574286084320138648584248),(1233,37783174906860530037088278),(1234,132506721820814),(1235,4464607518977232977976),(1236,2810167),(1237,3449175),(1238,3383639),(1239,837770698042974323),(1240,623996741244356006788859543614),(1241,1040455769877454919),(1242,127005875388566),(1243,1139544860841803964),(1244,563010432466927645),(1245,2892119),(1246,3416445),(1247,1121530462063755417),(1248,414381199403401290),(1249,1121496924475826326),(1250,869298644482138284),(1251,139101174431917),(1252,13892976810),(1253,213310893555784),(1254,102814740201606),(1255,12550627462),(1256,1139547609688113266),(1257,12953485489),(1259,1135026966689980494),(1260,56826413423925238221193367),(1261,137451504304267),(1262,999919526350078094),(1263,76171514199764863649734771),(1264,837770147884507251),(1265,75566055066686831400796298),(1266,122056126677131),(1267,122058341269643),(1268,5071152112486945073019558468599923),(1269,999901931680940166),(1270,13892796566),(1271,16980361435),(1272,864751607769399358),(1273,132504104698040),(1274,986402131471908998),(1275,74962256293718162516066470),(1276,842273747645841542),(1277,1022423230768906409),(1278,8080624277619236593798),(1279,62128313196606),(1282,1121530461929537689),(1283,27808651550416138681237526),(1285,1139547610493419634),(1286,113811266019463),(1287,132506654916777),(1288,495431697299865648),(1289,127558852591799),(1290,127005875323022),(1291,122056126701703),(1292,136903225057464),(1293,9335178522162302787698),(1294,4612181450124687704093),(1296,113812004192395),(1297,138548934615101),(1299,102816149545099),(1300,1117019165250486383),(1301,76473745587107379573063794),(1302,1121515067424546930),(1303,9150670557827942449320),(1304,16107036775),(1305,9187564043223428407462),(1306,13892927537),(1307,69823362217045024662757491),(1309,102816686727315),(1311,132505715417264),(1312,72543740508641409404895374),(1313,3481969),(1314,131955691233424),(1315,344407298161287724538416036308079100755990),(1316,4243246565351491977242),(1317,8191336267258549878922),(1319,544999332760969272),(1320,1135039612819210412),(1322,75264524642054433703206971),(1323,76171477306276163790143656),(1325,4243161012353412309014),(1326,827043686681441294707860275270),(1327,3800425643785434152982),(1328,13892731023),(1329,1121523863517569138),(1330,4169428079804328591439),(1332,1040455770817527950),(1333,846779546565034098),(1335,1004418178309595250),(1336,5071152112484731031348861251076118),(1337,139100906021032),(1338,4058680060816763895830),(1339,9298280537012527595635),(1340,136352327213111),(1341,846853145309220565352855535686),(1342,12282159242),(1343,12322920488329584156742),(1345,4280162599536406544434),(1346,69521425946094037854437510),(1349,102265722617994),(1350,837770146072289395),(1351,1116976274834137143),(1352,623980117333645621126086623388),(1353,702630268594946107),(1354,76171218835662161023672476),(1356,132505379938511),(1357,4612172457769041354800),(1358,109411541598346),(1359,1040449725315465331),(1360,12684992654),(1361,11409891470),(1362,9224493557421100908658),(1363,11585073225236054728730),(1364,127005942538418),(1365,9224371956378910826579),(1366,9335133487815699374194),(1367,10268893322),(1369,495431697299898424),(1370,16980303986),(1372,69823657405504043890573454),(1373,9799065738),(1374,119310904410265),(1375,8855473096552094556231),(1376,1116998270905163831),(1377,1139547607875887249),(1378,9224241334399343476850),(1379,69823805010982930402959475),(1380,69521425950599287017750662),(1381,1040455773166624934),(1382,1040449725315760270),(1383,69823436044572410126647410),(1384,495444342824484881),(1385,849264650346164774728439939128),(1387,1085485721589465289),(1388,1080969475833340048),(1390,7084401006900703273116),(1392,1116998273120706712),(1393,134702590951592),(1394,495445992159035421),(1396,9335178535360402260172),(1397,544996033890484286),(1398,9335174029561080512725),(1399,75264487681049130479779979),(1400,13893189830),(1406,1085495068377948360),(1407,495431696830038041),(1408,977398780709625990),(1409,119861331779735),(1410,846820506821127387566534443087),(1411,136905573990569),(1414,1080977173152145472),(1418,1080966170586767418),(1420,27506161805062804009533446),(1421,127007620407462),(1422,72846304045474638944698540),(1423,136901614207129),(1425,1020135437826175645975858102297),(1427,8043645190834743615543),(1430,842273747176202390),(1432,113262650335260),(1436,1121528813870252225),(1439,8523382168583599734931),(1440,9298280541962477576307),(1442,9187564034978970435768),(1443,846820508149126327687409426454),(1445,1085494518957400233),(1449,8376924879037196996799359030321174),(1452,1121528813870227632),(1457,69521425946094587946287304),(1459,1035947774955667626),(1461,127008022921399),(1466,1121523315976364201),(1468,8560329705974331457736),(1469,127008761307271),(1470,1121530463808970968),(1471,9150670557824788332686),(1472,981886983818403975),(1475,1049465169229775018),(1478,1040450275608510671),(1479,1121528813870252205),(1480,11437499272096421175318),(1482,1499200),(1483,13960339658),(1485,75264635322574957228515506),(1486,827013467521006111746291261454),(1487,8523382168583667310797),(1489,1139513522210095258),(1491,623997044324469246772938997942),(1492,1085470326815826055),(1493,8523395679382683443335),(1495,1860019635412680746),(1497,136902151184556),(1499,1540278906819895321),(1500,96768433021074),(1502,102265722650762),(1503,1117024664487215239),(1505,37783101318056363772248104),(1506,76473782584190413452181704),(1507,75264524642109967228846280),(1508,224306345377817),(1509,102816619479187),(1511,127008760471591),(1512,118761685926041),(1513,132503232192657),(1516,1085494518957662409),(1517,1121523315976626377),(1520,12322888959833657188366),(1521,138553096110173),(1522,113811937083530),(1523,1040432130579177622),(1524,9335174030110903435433),(1525,100616656593046),(1526,1135039612752437449),(1527,75264192533143952200892568),(1528,6899834467178045816895),(1529,116008611299462),(1530,127005874397233),(1531,62266800698365186876571676),(1532,1121515066753458342),(1534,968375087236817043),(1535,72544146395566073649102998),(1536,127008761258150),(1538,981902930159935638),(1546,9298285045563178574000),(1549,1666466566462398514),(1553,1040450275608486038),(1554,1589839392301080632),(1556,5030609578316005951349353750839435),(1557,9335178535360469369037),(1559,136901546647641),(1560,105562780868657),(1562,9187564032779745624237),(1563,136903762043084),(1564,1121523315976560841),(1566,9224358438986180673678),(1569,1441220604597854256),(1570,1139547610493149365),(1571,9335178535359059812533),(1575,842274297670189194),(1583,103367400792108542871592982),(1584,1860035030454681622),(1585,132502963167313),(1586,616564265157791339876579729574),(1587,1845914700889494800027449255190534),(1589,98967590617230),(1590,1044962122311327951),(1592,1121530462130856089),(1597,14631010397),(1603,1139547061341700269),(1604,14020088512500852293692),(1605,999901932754747534),(1606,1842034374364004401),(1611,1135039612819472587),(1612,9187564043225576104141),(1613,1040451374582677639),(1615,1080978823225868465),(1616,1135044011469701289),(1624,9187564043226314367183),(1625,1044962121035858055),(1626,12885418039),(1627,16644243545),(1628,1040449725315375251),(1630,15637749902),(1632,2048207),(1635,1121528813870317752),(1637,1135026962529230864),(1638,8486322025807209447558),(1640,12618090910408166268950),(1641,12618090910408166268998),(1643,16980361403),(1646,34760011924705551545983001),(1647,136905372827817),(1651,1121523865061171369),(1653,1121530463808782505),(1654,15827824379233628250182),(1655,116009685147786),(1656,851283145454321821),(1657,103916399558813),(1659,1126002723327918234),(1665,132502762373262),(1666,120406792102030),(1667,999912930287337611),(1668,981904030141407378),(1669,1035927981263011974),(1670,1558330689396105298),(1671,127558852821161),(1672,11437801014920722300950),(1673,13960339654),(1674,1035945575462789271),(1678,7084369463005371957271),(1679,1049465169229701254),(1681,106115557187752),(1682,1126003273486385299),(1689,1117025214578606253),(1691,941365585442832528),(1694,193521630543951),(1695,98416425255046),(1699,111829918476942290041921591),(1700,130304208887976),(1702,102265722724494),(1703,136901480022185),(1705,72543740526655808182812814),(1706,11437499272096421175334),(1707,127005942538390),(1708,67103463608387038451679386),(1712,1085473625619234989),(1713,7600743172037384085561),(1716,1117005966950203473),(1717,120410684416142),(1718,963870386017198219),(1719,999899732926120074),(1720,1130522268155568263),(1721,837766299258249351),(1722,9298244502719494168718),(1723,1121528813870399654),(1728,1859699),(1736,193521630511183),(1737,1932092074401251350),(1739,1121530461661241528),(1742,120409074057386),(1746,1196175),(1747,102816619389079),(1753,64986625826348284874268807),(1756,999901931882307726),(1757,6936818044360979538062),(1758,132502762340498),(1760,576949579732933302138698842246),(1764,1085494517749383337),(1768,1558295503815794717),(1769,963885233048445071),(1770,995415378779332754),(1772,1116978479696125980),(1774,1126002722790916238),(1775,16174629009),(1776,13577312602188029632529),(1777,101716235460750),(1778,138548934844507),(1779,8523238031951221866559),(1780,16912195675),(1782,1117012564556595289),(1783,224306345467980),(1787,563010431930056733),(1792,12886392895),(1794,98967926169768),(1797,14429667463),(1798,101716906614955),(1803,999901932754788494),(1805,6936818044362321772691),(1815,11812397191),(1818,16174710961),(1825,15906218150),(1826,119860660584586),(1828,1121528814205984944),(1829,9335174027362191507637),(1833,9187460452737296728210),(1834,136904701657257),(1837,9335151509361906786461),(1838,284752808613717738307371589654),(1840,9150548933144977547322),(1841,4612104892778641981480),(1842,284752808613717738307371589657),(1844,136349643120727),(1847,1860034480363200537),(1848,12081045649),(1849,136353804386393),(1851,70428415494743934782554318),(1852,10201276503),(1854,14362542169),(1856,12550799499),(1859,6899915549014574153870),(1862,119311374590104),(1864,118209782366343),(1865,1044952773643403353),(1866,1441187619047702584),(1869,684626314170916880),(1871,6937208072123024176724667607474198),(1875,34759975017706604103704602),(1878,102266393952422),(1879,12550717579),(1880,102816619585687),(1882,128106460790951),(1886,1135020365459718225),(1887,927827294809628700),(1888,6937153602761000305435512970862614),(1889,6863017558368784269427),(1890,1794235),(1896,108202919607636519172038694),(1899,65592121861922765657014416),(1900,9150666051479267491982),(1902,113811266027659),(1903,8523413693231168536719),(1908,1121530463808970936),(1910,16779010255),(1913,1040433780316537001),(1917,132504104640691),(1922,136904835883177),(1924,9187577559522083152025),(1930,9664602193),(1931,26106183779),(1935,16108011631),(1936,76170370280889382871760958),(1940,16643727447),(1942,1135043460169924701),(1943,76171551124775457265172594),(1947,131955220938833),(1949,100063678832697),(1950,102816619585650),(1951,113811265994887),(1954,122606016217116),(1955,1826906),(1956,1121528813870096557),(1959,1135039612819177521),(1962,1035907085978181711),(1966,136343804387383),(1967,864774697312247872),(1970,9187577548526832779416),(1972,102815948218510),(1973,83567246254135),(1974,981863889644429391),(1975,100616656527502),(1976,139104933027954),(1980,85766269542459),(1983,4612104892779514535976),(1984,9187564034979037544632),(1988,14966014030),(1989,1826894),(1990,12550627356),(1991,13872496536164938293303),(1995,1135039612819316912),(1996,16913219677),(2001,1826902),(2002,106111194562672),(2006,16644751449),(2007,101167352037529),(2014,837770148085891244),(2016,626473226929705878099173245080),(2023,1135020366264770638),(2025,9298140877040802046033),(2027,1135024764043100249),(2029,1035911484024758359),(2032,569519521387309359251695526038),(2044,1135039612752240809),(2049,1080981568514555993),(2050,1558331239084736571),(2051,963872585039945786),(2053,963856092365529116),(2057,14899962043),(2060,138546586230899),(2061,67103500542411981100499098)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2457762 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7940bcc1731a05 0x4bc0b2828d833a 0x2efa097c57f0b02 0xd346dd41659b02) (w 0x2fc40bb819d17c6 0x5cc0be8ddd0306 0x6b4005814501d2 0x4bc0b28d8113ee)) (q (w 0x15fc2c0857b0226 0x217c379812b0372 0x331c4164113806a 0x270421b8896825f) (w 0x121412e84ed12e2 0x35a406641658a86 0x25c40858896819b 0x594066812f09ce))) (q (q (w 0x225a066c543090a 0x1c3c1aa87c3063e 0x160443b8543019a 0x2a401a812b12a2) (w 0x15fc0848113119e 0xd60c1817d1e8e 0x33603f81b7043d 0x25444b885e910dd)) (q (w 0x14345ac839a8213 0x402c2a183568217 0x233c24289510212 0x44e80382f08213) (w 0x38430484ef0485 0x3e2442d8b2711ba 0x233c08981091112 0x2fa435e410992a2)))) (q (q (q (w 0x17540eb83ab08ea 0x236a089c8cf1ce6 0xb04749412f94b6 0x8b46f08a110b7a) (w 0x596304870f0fda 0x5de2c0857f03a5 0x25440b981711bcd 0x3cdc08e87ae83a7)) (q (w 0x10640d68bef0baa 0x74c2bf80350b02 0x2152121c0a902ee 0x3a6c277900302ca) (w 0x44e46781130ca6 0x26b42428bb71119 0x97622b858d0f86 0x222423d80e116a5))) (q (q (w 0x24543e18697119e 0x115c2c6825d0f8e 0x14ec523425d919e 0x38442687ad05e3) (w 0x20dc41d84850072 0x217c12e88411096 0x97634b88cf0de6 0x38404f82f10be5)) (q (w 0x215c44288c7090a 0x1a5c12e88bd1152 0x1bcc2cd81130486 0x233c01a857b0b02) (w 0x2a40bb81d30afe 0x113c0eb8f36813f 0x4be070812e8227 0x15ec467888d10be))))) (q (q (q (q (w 0x15fc04f85110226 0x27e0bb8581006a 0x8d46638ae316f9 0x5947af41138476) (w 0x44c80188cf1d36 0x2a42738e730ca6 0x27c01a857f0b02 0x355c160838082cb)) (q (w 0x35c11881778f02 0x22cc2c68a5b0f9e 0x2212118c8dd10c2 0x4bc3e780d702ee) (w 0x22a442b858d14b6 0x3e8c11889ff117a 0xd42c0857b1e6e 0x59404f82210152))) (q (q (w 0x10d46698840825f 0x26b44bd858d08ae 0xe0450887770efe 0xb2401c886682ef) (w 0x2234593819d0d0e 0x5dc16086971dd2 0x347422b8a5a8073 0xe445688551076)) (q (w 0x67412f822e8073 0x5da117c57f1552 0xe45ca822f0582 0x2a401a857b1f16) (w 0x8d411d81650442 0x15fc467809f025e 0x32d4446801f0073 0xe1a00fc0a90072)))) (q (q (q (w 0x39c41208a731306 0x254413081d302fe 0xd4054857b0de6 0x2a01cc01f0472) (w 0x36ec6c08983177e 0x39c437981b9069a 0x27e00f824100e6 0x67c38e8d5510a5)) (q (w 0x20b44fb87190712 0x233c739888d1b02 0xd400f82410d2e 0x15ec2bf85810152) (w 0x27c084835f1306 0x2a42bd86f30b36 0x16047388039006a 0x27e00f82410afe))) (q (q (w 0xd5a097c17f003d 0x27c097816597c6 0x16042bd859b0482 0xe42bf801f006a) (w 0xd346dd800a813f 0x289c7b4819d02ca 0x16042bf857b0212 0x25ec2c4410980e6)) (q (w 0x227c6aa876518f6 0x1662097ce730d2e 0x4bc1b0417788de 0x8740cf857b1ce6) (w 0x7c04f817f00e6 0x4be054857f006a 0x2f8c74a82691171 0x9946dd8ba3065a)))))) (q (q (q (q (q (w 0xfa43c0800b0d2e 0x36040b68b790b7a 0x4bc5138f69033a 0x11bc0bb8e730d2e) (w 0x27c49b817f0212 0x2a42bd859b0072 0x1cc2bf80350b02 0xd60b8801f0472)) (q (w 0xe6463810f0545 0xb1204fc2450f99 0x2543c28127000a 0x6d42bf8581146e) (w 0x25600f8073006a 0x22fc04a8d810e59 0x7c0da80730472 0x2141f6401f806a))) (q (q (w 0x7c66b40359db2 0x349410a85e6812b 0xeb441640a9828a 0x43e1658e948213) (w 0x4be0a68c9b139d 0x36e43d98781121d 0xeec242878909ae 0x35c72288e1073a)) (q (w 0x4be00f812f02f6 0x215445c848504e5 0x1ecc3c0810f115a 0x2cc722839d07f2) (w 0x39f426a41778862 0x74e1bf8777135a 0x93c0bf88b11446 0x8be11084310166)))) (q (q (q (w 0x22dc37a86bf025d 0x5ec06b822f0baa 0x7541ce81451b72 0x16d42dd800b0442) (w 0x7c510821f043a 0x2dec21880b3010a 0x1afc776412f9b02 0x1d9c7b582aa845f)) (q (w 0x139c44684d50f66 0x22c40d6819f17de 0x5146dc817b01ae 0x10c40598085003e) (w 0x1ac2118c5af073a 0x5246b68abd022e 0x23cc118800b13ce 0x36045bd801f0b5e))) (q (q (w 0x25c56c412f825e 0x8c66898e810c5a 0x564118822f1495 0x7c6c0812f0b66) (w 0x6f43c4412f810a 0x146450a8a2114fa 0x19620dec085036a 0xc64202829b0732)) (q (w 0x5645cb86f50d7e 0x87476c85b50c5a 0x8be6c08085003e 0xfe43d987671a21) (w 0x1bd435f8e45073a 0x8bc0cf84310166 0x1a546dc86970602 0x240038d3f01ae))))) (q (q (q (q (w 0x7c0a2817b014e 0x1f7c4a3422f810a 0xe740bb88891126 0xc8c6ce8537065a) (w 0x36041178aa30436 0x5ec34b80d71a7e 0x1c00481451b72 0x4bc34a8085003e)) (q (w 0x2dea0bbc1bd119e 0x16bc418422f9b02 0x18c29b83fd087e 0x60c0be8d81049e) (w 0x279c0a48aa31ada 0x2c3c48a211d02 0x4bc34a8177045e 0x6f44678085003e))) (q (q (w 0x279c0c28d6c825f 0x39f43d688da82ef 0x5ec06b8db9119e 0x1bd435f8be3028a) (w 0x5dc117800b0302 0x214097801f037a 0x6dc4938c8a825f 0x27aa0dec01f1b02)) (q (w 0x386c083422f803e 0x674107822f02d2 0x61411b805d07da 0x4bc4e281bd1b02) (w 0x13bc12d41bd812a 0x138c16688d319ba 0x60416f8be30806 0x6b40838f37029e)))) (q (q (q (w 0x233c10e81b7045e 0x61c416801f00ba 0x1f2a118c12f030a 0x8c40088107029e) (w 0x8740d681b7045e 0x7c04a812f037a 0xc84191401180ba 0x3604497819d1df6)) (q (w 0x8fc03f812f02d6 0x6f47fc8d22837b 0x6b46c08034837b 0x6f40ce807f106a) (w 0xd604a80110686 0x5ac19182890719 0x6b410a8213033a 0xd403f8d8107da))) (q (q (w 0x4604a812f0022 0xb1201ac17d0611 0x5ae03f8095025e 0x6f633285bd0cfd) (w 0x273c19182651b49 0x2c9a118c21500fe 0x35c07482ab070a 0x139c141800b0172)) (q (w 0x290c16d86ad08a2 0x20b438c86f10e3a 0xa5c467819f139e 0x3ba41458d9d04c2) (w 0x206a121c2910532 0x43c449424597c6 0x98438b8781048a 0x245479d867e848b))))))) (q (q (q (q (q (q (w 0x16f46f28c89103e 0x23d446d8f970cca 0x96e19688b1105a 0x90c47988b1048a) (w 0xcb4679828b1b3a 0x854109819d0462 0x1cc0b581ad036a 0x254097807f00f2)) (q (w 0x36e4005416b8022 0x96c55942318d2e 0x23cc130832d1162 0xc5c67789e30462) (w 0x86c0db822f0632 0xd2c00f821d1d02 0x916066800a8487 0x96e0a28149062e))) (q (q (w 0x1afc0a8814f13d1 0x26f46448de511b6 0x23cc47a837f0ef2 0xa2c12182211162) (w 0x96c0bd832d0696 0x54600f812f1c02 0x16dc1108109039d 0x39cc0d68d81043a)) (q (w 0xdb40bf817d033a 0x3804097832d02a2 0x884084818e82a3 0x380409781ad043a) (w 0x8c4559418f833a 0x88410e8e81036e 0x3804458801f1222 0x121434888da839f)))) (q (q (q (w 0x90e320863f04a2 0x16f43c08f4f06f5 0x23cc347880b1046 0x19ba12dc8f5105a) (w 0x97647986651e52 0x7dc2c987530be9 0x1e043fb837b0486 0x105c12e88131012)) (q (w 0x23cc332882d0c1a 0x7dc27885ce8487 0x24541bd866f0cfe 0x3224411881f0f02) (w 0x223453c825b0486 0x23d4458860d0cca 0x166c0e788f3105a 0x4bc0c7827b1c02))) (q (q (w 0x22420c7c151119e 0x245438e867f0556 0x73c3e382de839f 0x16f42f58633089e) (w 0x198c32c839716f2 0xc8c14d820f0092 0x9940a780a70602 0x35c0058db90152)) (q (w 0x233c1178231139e 0x66400f8d811c02 0x1eb2053c1b7033e 0x5f45f188db1e52) (w 0x279c6b6842301ae 0x7c46780a703d6 0x135c4d9867e814f 0x1ddc3bd89ad122a))))) (q (q (q (q (w 0x2abc34b40a98702 0x73e35f8544829f 0x2a423c848511b6 0x53c06b8d8102d2) (w 0x1994511813902f6 0x88447988f51162 0x29c10f821d03d6 0x29e00f8e01119e)) (q (w 0x29a2054cb1d1059 0x5446c0818f014e 0x254008816b025e 0x5ec0a68164814f) (w 0x93c011818302fe 0x8746bb83ed0b76 0x7c700812f0b36 0x8ba0a7cd811caa))) (q (q (w 0x2c9c1554151836e 0x39e41c241659112 0x233c38c871d02ca 0xd20b2c0d7033e) (w 0x331a01ac1650306 0x59401a82f50232 0x273c0a88cef039e 0x93a01ac1b71c02)) (q (w 0xbd40c18119198e 0x2d0208cce811ada 0xd20b2cbc70c2a 0x6740a781510232) (w 0xd60978d811caa 0x360401a81651059 0x4404a812f014e 0x3604563401182d6)))) (q (q (q (w 0x25400f812f0022 0x23cc59c882c8023 0x43c4be8476806b 0x4662bd89dc812b) (w 0x4be16584ed0675 0x129a082c1051519 0x2b3a0a7c4810962 0xe6a0a8ca9f1636)) (q (w 0x7fc6c08b1b0926 0x6c2dd857905ba 0x5a66c985d88037 0x162a0c7c5490e59) (w 0x55c10f41f79996 0x8c654c82dc845f 0x87429181b50f35 0x90e04285811392))) (q (q (w 0x128c20086031879 0x327c3cc425b8942 0x90c12d83970732 0x214005814f008e) (w 0x40c07f85810162 0x97e4d6842684bb 0x9a62c689bb09a1 0x9ce5f1817f1995)) (q (w 0x165c01b84a70e81 0x9ee2268a130802 0xf0c1348b7d1ce5 0x113c316827b073a) (w 0xe5c25b84bb0f32 0x23f4121819d04b6 0x11e406b8473008e 0x97410580ff01e2)))))) (q (q (q (q (q (w 0x160453e814f00f6 0x97a023c0b10206 0x53e16e84d3089e 0x35c46781071ce6) (w 0x11c2c080b108f2 0x150c0b38dd88417 0x16342c5832d1bda 0x90e3bb87c31d2a)) (q (w 0x267c155819f043d 0x13c02280510486 0x12f425c848d080a 0x113c54c84630882) (w 0x35c4a184310166 0x137408085810162 0x16044a1420b8416 0x2c1c29782fc8487))) (q (q (w 0x118c25d8b450d52 0x136426e82431532 0x82c02380b10202 0x101429586f48417) (w 0x35b4040802303fe 0x1604058820b020e 0x2264449420b808e 0x146c2c685410e66)) (q (w 0xe02121c7bd12f6 0x113c121877f146a 0x1004028844b1112 0x136426e800b00f6) (w 0x11e421880b30202 0xfbc02385810162 0x41c277814e8487 0x82c4288243119e)))) (q (q (q (w 0x1604058847901ae 0x18b479f414f808e 0xb7425b84bb0d66 0x2c408380210462) (w 0x2a105c0470b02 0x136426e86ad018a 0xb0434b820b0202 0x22c402380b1029e)) (q (w 0x53e0808bf2818b 0x1ec08080471a15 0x327c1ad420b829e 0x162a121cc6d07ca) (w 0x2b0429d82ab0ec2 0x18845508d9702ce 0x93c0c8888d05fa 0x2cc1ad8aa315b2))) (q (q (w 0x123c227807b0862 0x19242478acf00ea 0x5440cf82431b02 0x2c406b820b0096) (w 0x136408080470b02 0x114028814f00f6 0x3140a7804f07fa 0x7fc00d840480eb)) (q (w 0x8c04080210b02 0x2c402381071ada 0x39e4538401b80ea 0x10c40598f1f119e) (w 0x31400d858101ae 0x35b4202852d0a56 0x128200dc04700ea 0x6c062c39907f6))))) (q (q (q (q (w 0x19a00dc0b100ea 0x11c08380810042 0x291468940218162 0x11c08380230042) (w 0x97c5db40218162 0x223442f8f1509de 0x8411888cf11de 0x11e40838181030e)) (q (w 0x6c02385810162 0x1d608089fc8043 0x1c82040c0c11149 0x113c54c82431e3e) (w 0x2cc0b781ff0896 0x4042c080b10862 0x193c0c08be309ba 0x13743828cc10cbe))) (q (q (w 0x8403a858109b2 0x1754121401b8036 0x2c40258c6d1852 0x136408080470b02) (w 0x1ec0288d0b00f6 0xe6424784051b02 0x40402380750036 0x1ec685401b8042)) (q (w 0x236a010c40500a2 0x193c29b839d140e 0x13cc37a86ad17c6 0x2a8c1f7858108f2) (w 0x101402889c900f6 0x5f408b80210976 0x11c46780ef01ae 0x31425084a71606)))) (q (q (q (w 0x27d4058801b01e6 0x6e058801b01de 0x860588a61187a 0x1eec47e80690339) (w 0x60c08b8367148a 0x41c005817d030a 0x6c2518b7b172e 0x180c13c8d810d6e)) (q (w 0x2c402380210d7e 0x8426e8af08043 0x137468a40218036 0x1604042844d1216) (w 0x137426b88ce808f 0x12e23c80d7073a 0x11a034c3710899 0x1132010c01b0042))) (q (q (w 0x840ba801b0b02 0x2c4010814b153a 0x162c2798f988043 0x6c2c08b97089e) (w 0x13740588021094e 0x8602589ad0f86 0x842c080b100d1 0x165c020401b8036)) (q (w 0x11e07080a48043 0x221c65081950375 0x129452b404b80ba 0x197c1e2859680d3) (w 0x134c23c84f680eb 0x176436587b104a2 0x85a052c65f01c2 0x2c60cd82e310ca)))))))) (q (q (q (q (q (q (q (w 0x3065c6801b1845 0x3be64c80c5986e 0x1222080c335021d 0x8ec10e41078b7a) (w 0x53e3a48390822f 0x270a0a8c4e706b1 0x6bc0ce416f850a 0x1a4c47a40b18162)) (q (w 0x6561a581c682eb 0x248208bc1ad022d 0x150443841af99e2 0x1ebc36088b513ae) (w 0x19bc33485ce838f 0x1bc0bd420b8ce6 0x14ec73986c080df 0x342424a839a8463))) (q (q (w 0xb6c53786ad0bbe 0x9aa121c6170522 0x1a74137425d8b2e 0x3eba12fc2fb032e) (w 0x1d406c42698352 0x20fc284839103aa 0x15fc37986791ee2 0x9840e3407585f6)) (q (w 0x139c2c08ca1105a 0xbec134818504be 0x16040e3425f80ea 0x42435884e704c2) (w 0x97c11d823703aa 0x6642c0826900ea 0x23ea03ac2fb032e 0x16343e086c11fa6)))) (q (q (q (w 0x16e20e3c70f0f86 0x177417681b118ca 0x97e29889068363 0x6ac7498bf10d81) (w 0x5cc4168cbd043a 0xd1c5f1858102e2 0x1c0c17b82370fb2 0x71a0d5c57f00ea)) (q (w 0x36472a8e931e3e 0xbdc0cc823713f6 0x2a420e3c5f70e06 0x6ac0e38247031a) (w 0x236c0cb81990afe 0x2ba20d5c2f700ea 0x19e47b88e8d1eca 0x1bcc17b87030356))) (q (q (w 0x20fa0d5c0750afe 0x11c20e3c5e31e0a 0x2f1467584430472 0x16e40f7850f097e) (w 0x1bcc7b886791d1a 0x1d40e381cd03b2 0x1d2451541d98afe 0x165a0f7c57f0de6)) (q (w 0x76633c81ef03b2 0x53e2bf86f3029d 0x15fc3878581077d 0x7be0d581d904c2) (w 0x7bc3e18f990b11 0x3c7a0f7c1d909ce 0xf3c47d42479276 0x139c2c088c913fe))))) (q (q (q (q (w 0x9a60ec81ef05da 0x1bcc134825d0bed 0x6c2134c1ef0afe 0x15fc13481b18b02) (w 0x15fc0d8426983de 0x15fc379825c8363 0x600087c084bb 0x16041f1825f09ce)) (q (w 0x1d40d8867b0a1e 0x236c0f782690afe 0x6c60f782ed0d56 0x6c40e881710579) (w 0x353a0b8c1ef05da 0x5c417686b103aa 0x7464b986808363 0x91a0eac1d911e9))) (q (q (w 0x22342c786c1073a 0x13bc48087c3135a 0x217c2a0857f119e 0xb7c2f681d083df) (w 0x7bc29a844f19be 0x233c58386630a82 0x5c40d882610afe 0x75403a81ab03b2)) (q (w 0x150c45a407591b6 0x22820b8c6c10f5e 0x22cc44788f90202 0x5c449c410191f6) (w 0x7c2b988e68357 0x1604461857b11ba 0xec11f8ca08363 0x5cc37a41d18bee)))) (q (q (q (w 0xcfc5c38cbd0632 0x21c11f805d0022 0x195a0eac1970076 0x19f4582866308f2) (w 0xc4c47989ad122a 0x2e1c2cb87c30f8e 0xcfc497856d0b7a 0x74473981d508ca)) (q (w 0x8fc059843113e6 0x6040c3803b030a 0x1742fb8087119e 0x17dc01d823f094a) (w 0x24840b6848083a3 0x21c1828069014e 0x120439a847080d3 0x16740b9863516b2))) (q (q (w 0x1a45d988d30ce2 0x61c0e88d2313e6 0x8fc0c285f70076 0x1a602e80b30862) (w 0x162053c0870bed 0x2744298f3709de 0x10c472a8185030e 0x220446780690166)) (q (w 0x16602e800f004e 0xe0c22c84871145 0x6740c389c71072 0x228446780b300b2) (w 0x174007888100d2 0x16605380271b02 0x65c4e383830605 0x3bcc04e41d180ba)))))) (q (q (q (q (q (w 0x398416780e1128a 0x7440ce818510a6 0x233c4e98059114a 0x9c44080691142) (w 0x16602e800f014e 0x61c79b89ef1145 0x233c03480b30862 0x17400780271102)) (q (w 0x251404e80a7003e 0x220442982cf01c2 0x17473088cf114a 0x3c05380271142) (w 0x1164451409d80d2 0x2b0c29088390d6e 0x220402c8185013a 0x2cc00780271142))) (q (q (w 0x17405388cf00d2 0x39f453288e4801f 0x2afc3d240598166 0x2cc21888472006) (w 0x794032816b00b2 0x27a423c85551ad6 0x1a40598431039e 0x5340c28187119e)) (q (w 0x1742fb81770d7e 0x3c13b80a70af6 0x17dc01d82771042 0x1f4c2cb8324801f) (w 0x37c62740599ee2 0x27653e80698bee 0x7ac0f48d9d04ed 0xad40d485f7013a)))) (q (q (q (w 0x3abc04e406980d2 0x17da034c5f700d2 0x6473e409d9b4e 0x21dc75380690706) (w 0x236c2fb8139024a 0x1eaa053c5f7029a 0x17dc04e80a71e7a 0x29e00f8ac6813b)) (q (w 0x1a400c809d119d 0x1fc74387ea8033 0x1a42fb800501fe 0x2f2c2fb409d8032) (w 0x17dc0f5809d0016 0x1e45e5800a8167 0x17dc059809d043e 0xcac35c82768167))) (q (q (w 0x2745f882151b3a 0x1a405982b3055e 0x380200cc0190bee 0x2482007c019001e) (w 0x7c472401994e6 0x146c2c1890280d3 0x1edc3d08b19013b 0x1c9437880e301ca)) (q (w 0x1a41d3860b02d2 0x233c24284e909d6 0x1a6446800f0afe 0x170c0098c670349) (w 0x16542d285ab0ba6 0x1e0c3aa87d50fc6 0xfc430583a70f1a 0x1edc3ed87a1013a))))) (q (q (q (q (w 0x1c9438c86f102d2 0xe9c27484eb09da 0x15fc467800f0c16 0x113c61a401380d2) (w 0x1942ba87ef013b 0x233400381bb1516 0xe9c0f281e71c0a 0x12b4142828f154a)) (q (w 0x1bcc2cd85970c7a 0x3cdc02b88f48167 0x2cc00e8e350466 0x12b431e828f050a) (w 0x1bcc03a859710c6 0x1e842cd857b0b02 0x15fc467860b0de2 0x4c23c88f3001e))) (q (q (w 0x1a42bf88cf09da 0x2ce2bf8fac8027 0x113c22a843b11dd 0x305452a889e81bf) (w 0x282c08988f51f32 0x1604379811d105a 0x27447cc40e38af6 0x1f0c06f858b0a76)) (q (w 0x1d427380e30e1e 0x2cc458800f0af6 0x3e2c00988e500d2 0xcf47c640139e8e) (w 0x15043798125125a 0xb0455440698f8a 0x1a4535832d1d2a 0x2e543e787811e7a)))) (q (q (q (w 0x2fd46214069801e 0x2e54034889f0ea2 0x1622034c7cf0f02 0x15042bf80691cfa) (w 0x39c22b8e9a80d3 0xfd206fc00f0806 0x3c2ec40e389da 0x5a6007871681cb)) (q (w 0x5ae0eb84750d79 0x115c0bbc4ef0b19 0x153c19b82d2834b 0x304283893e839f) (w 0x756007820883a3 0x1d420ecc1b50871 0x1fca0f4c5410bca 0x3c1c041ef8592))) (q (q (w 0x91e007837e8413 0xaaa12fc00f0551 0x3c74a4261801e 0x9be00782a684d3) (w 0x287213bc00f0559 0x3c3604279801e 0xa0e00789a084f7 0x1c3a147c00f0ddd)) (q (w 0x3c3894291801e 0xa660078718852f 0x1bc214dc00f0e49 0x3c2b942a7801e) (w 0xaae00787ae8553 0x2442156c00f0e41 0x3c20a42af801e 0xb3600786fe858b))))))) (q (q (q (q (q (q (w 0x26e2169c00f134d 0x3c37b42dd801e 0xbde00789fe85e3 0x4c217dc00f0675) (w 0x3c7904131801e 0xc0600789f085ff 0x265a181c00f121d 0x3c2b14305801e)) (q (w 0xc4e00787e68613 0x284218bc00f0e0d 0x3c52f4319801e 0xc860078df6863f) (w 0x29d219dc00f14e1 0x3c2014343801e 0x39e00780e6868f 0xb921a5c00f1505))) (q (q (w 0x3c1d142e5801e 0xd5600787a686a7 0x2aca1abc00f100d 0x3c4d84359801e) (w 0xd8600786fc86b7 0x17a075c00f01d5 0x3c568405f801e 0xda60078ad286cf)) (q (w 0xa8a05ec00f0179 0x3c57242a3801e 0xdb600785f086d7 0x2c8a1b8c00f15d5) (w 0x3c21e4373801e 0xdfe00784da86f7 0x4ba04ac00f0129 0x3c087412f801e)))) (q (q (q (w 0x62e007818a821f 0x9221c0c00f0709 0x3c02b4249801e 0xdf6007837c80af) (w 0x74a067c00f019d 0x3c06141d3801e 0xe600780388187 0x292023c00f008d)) (q (w 0x3c11840a5801e 0x5c600781708463 0x6aa080c00f0201 0x3c0d841ab801e) (w 0x6c6128825e801f 0x2b121c1c57f0a51 0x15f407e438588ca 0xe1e32f8a1a81fb))) (q (q (w 0x47a135c46504d5 0x1194256411f810e 0xb9630582e48713 0x10aa1c5c88708cd) (w 0x15fc3fa43918d72 0xe8e0438db2872f 0x111a1d5cd731d59 0x1745d340a98152)) (q (w 0xe8400d8538875b 0xec620085790296 0x18b422443bb8c06 0x6d403e874d1326) (w 0x15e420083bb1b02 0x133403d8a848787 0xf1620080050af2 0x25621e7c2af1161))))) (q (q (q (q (w 0x153c4c48221120a 0x227c45888f510ee 0x113c54c848d0aae 0x2b5c02e85790892) (w 0x10041e183c5119e 0xf0e2bc901300f6 0x264a1e2c221079d 0x3b645ba81e7049e)) (q (w 0xf8602e8a15036a 0xf8e02e89e1049d 0x142bc83e10955 0xf0c1dd8d810802) (w 0x2a121f0c14b00f6 0x256420080050af2 0x88455e81d287cb 0x1e3c4c98bf901ae))) (q (q (w 0x1cb40f3819d119e 0x28545668b95036a 0x341c7b7839d07ca 0x52c03d8d8107c2) (w 0x10040048579081a 0x1ee1e183bb00ba 0x242c2ab801b0741 0x1ec200857900fa)) (q (w 0x1ec35f83b080f7 0x1ec35b83b080f7 0x74e0cb81ba80f7 0x2b3403d804d1a15) (w 0x13603e80050802 0x227c458898910ed 0x12342ab85330a76 0x113c4858a9907d6)))) (q (q (q (w 0x1adc30f85790892 0x13461e8d0b03ce 0x142008acd00f6 0x354a1d0c22100fa) (w 0x10042bc8449012e 0x6c4f643b180fa 0xec41e1c5330777 0x100402685790742)) (q (w 0x14cc29d82ac8743 0x3c7c224844f091a 0x341c4c98eb514a2 0x342c0f386b70af2) (w 0x1341d08c3d000a 0x1ec03e8401159a 0xe6c21283c28743 0x1124485804d0742))) (q (q (w 0x13603e84010af2 0x29146a9825b0a65 0x1f42bc84490012 0x96e0a5804d0802) (w 0x3ad452843a1830e 0x8fc4c985230763 0x15e4683807b0742 0x10040a58c3d0d6e)) (q (w 0xec44c943a180fa 0x18c1dd85568763 0x341c1d8862d0116 0x180c6c086b700f6) (w 0x242c0268a850892 0x30f40358579000a 0x18e03e84010296 0x18e03182350a45)))))) (q (q (q (q (q (w 0x1ae0f3820500a5 0x1ac0298aa30121 0x242480d405380fa 0x177404b824e8117) (w 0x14c10785b51db2 0x14542844900d6 0x180c6c0804d0af2 0x1f40a58401187a)) (q (w 0x2eba026c0630742 0x227c446877704b2 0x60c259405384d2 0x22c402982c10d62) (w 0x11a4045817f081a 0x180c35f86b70892 0x341c03d8eb50742 0x86c0ef85791326))) (q (q (w 0x10040a58c3d009a 0x136031825b00fa 0x22c444f87f911e5 0x1e04029c8f5111a) (w 0x1ae2528a9480c7 0x15fc2cb86551755 0xb8c16b8d0880f7 0x28ca048c7450df6)) (q (w 0xcb41ac414b836a 0x52409b840c840b 0x4c17b88c8826f 0x44c0b5420f8b02) (w 0x28c2e441138baa 0x1c445f40f981f2 0xc2c01e830c80e3 0x134c5558588807b)))) (q (q (q (w 0x1ddc3bf89ad12f6 0x1cc042883c82d7 0x7b40e98a8a849f 0x11c5e7867283a7) (w 0x1ecc4d687671012 0x3604184839d09aa 0x227a12dc2cf01c2 0x19ba184cb912026)) (q (w 0xc244cf88092032 0x2fda184c9ef059e 0x21c332889f039e 0x2cfc00541cf91ea) (w 0xc2406b81cf009a 0x27bc1678d81077a 0x2220e7c25b119e 0x8246c8828107aa))) (q (q (w 0x2263bb87c3048e 0xa065ac8c3716f9 0x1bcc0fd82030651 0x4a60948d5683f7) (w 0x80e4ad877d0621 0x864160819f04dd 0xc4419681df071a 0x9643b28771154e)) (q (w 0x14141a88adc8433 0x1bcc4b58e5b0dba 0x9be0da8e4300ba 0x190a098c53b0261) (w 0x9da14ac2950512 0x383410f4309833e 0x4fc2994311843a 0x8209fc57f0932))))) (q (q (q (q (w 0x1722194c48f0cf6 0xdac46d40ed81da 0x1bd466b881686a3 0xec617b88c08743) (w 0x13821ddc049145d 0x2a2a07dc49901f6 0xf0e0028d710fe2 0x1ac08981bb00cd)) (q (w 0x61c05e88ef047e 0x60403c88c110ee 0xf0c07d800b009a 0x180c35b86bf11ea) (w 0x39f427e88f30dea 0x61442f805d09ce 0x221c089882080cf 0xbdc15588ef088e))) (q (q (w 0x19c0c3884508ae 0x180a035c04d1182 0x1bd42ea8b39062a 0xbdc18f88ef11ca) (w 0x2f646788c100ce 0x239437a825b0c05 0x223446780e1063e 0x2304033818510be)) (q (w 0x3ee02e88f3009a 0x264c19f81cf1a3d 0x17411f89ef11d2 0xbdc4774113800a) (w 0x61442f888d0226 0x23cc02688c100ce 0x1ac07dc0fb00ba 0xdd466683ea80d7)))) (q (q (q (w 0xbdc4778887047e 0x14033805d186e 0x1ac02688c10012 0x13405e406b81f6) (w 0x1ac46780e101f6 0x174446818510be 0x3ee30186f480d7 0xaac1ce844f1a25)) (q (w 0x25ec0bb41138686 0x97c3198765089e 0xeb400e82c10092 0x17478f823f0f3a) (w 0xa7c10d425b81c2 0x8a218ac23f022a 0x16cc0bb8215089e 0x1d941ce897b071e))) (q (q (w 0xe34160825f1cba 0x19c4e481ed03fa 0x217c46780e100d6 0x227c12c8d81030a) (w 0x17444686f50d7e 0x1d9c184838e83fb 0x253c35d87cf073a 0x7f411e884508c2)) (q (w 0x44c12d831511de 0x27bc35f889f04b2 0x38403380bd0dea 0x22340c2885f119e) (w 0x2f607d8d8100ba 0x3c7c42284610555 0x44e11f823d11de 0x7f643b818d1089))))))))) (q (q (q (q (q (q (q (q (w 0x8a615582dd08c2 0xfec24c8cb91ab1 0x2dec062800b173e 0xbdc46082291e3e) (w 0x180c6c0806b11de 0x2f437a86b711ea 0x111426f422980ce 0x2a641e1848d03a6)) (q (w 0x12431886330d4e 0x17465883ad003a 0x8fc6c086bf0d6e 0x86a12dc6030f3a) (w 0xdd408a8471011e 0x1a54223803517b2 0xb740fe408f847e 0x96c460808f06ce))) (q (q (w 0x1adc6c088f50452 0x1ac03386f50c06 0x318c169406b817a 0x86444f408f8556) (w 0x25ec33181250da2 0xfd449285510a4e 0xcfc31a844f1532 0x23bc047844711d2)) (q (w 0xb3c08988e5059a 0x174446818510be 0x2f6033806b11e6 0x20444bd802f0b19) (w 0x111c05e85bd0ce6 0x44c16688ef011e 0x217c47982cf11ca 0x1ac02e888d030a)))) (q (q (q (w 0x19c47481cf00ce 0x61442f806b11e6 0x190a017c05d111a 0x1f3c33187670362) (w 0x3ea05ec589149e 0x19c03588f3039e 0x174446818510be 0x2e1c06c83ba81f7)) (q (w 0x1bd44f783a1067e 0x44c0c588ef00ba 0xbc46780fb11ca 0x1ac47982cf00ce) (w 0x174446818510be 0xb3c047402f8af6 0x17444680011f4a 0x23bc46d818510be))) (q (q (w 0x16243b0804680cf 0x6047568c7b033e 0x1ae11f80270142 0x23d419f85bd002d) (w 0x236c34a82cf00d6 0x233c01782f711de 0x174446818510be 0x227c0c08a92802f)) (q (w 0x3924001844f0bda 0x5c4798fa5006a 0x2394477823f00ce 0x236c218831f05ee) (w 0x217c46780e1005e 0xe02e888d030a 0x298c3188d491391 0x3e947cc80290f5a))))) (q (q (q (q (w 0x183411f88871942 0x217c070802f11b6 0x23cc02e888d030a 0x35b402789e4802f) (w 0xe74722858115e2 0x26b4027c58f006b 0x17444689010f86 0xbc46d818510be)) (q (w 0xf5a047c8cf1182 0x1eb422e85711e2e 0x330432f8a5b04b2 0x23c47a8027113e) (w 0x236c00b88ef1462 0x217c46780e1005e 0x230402e888d030a 0xf5c2d081a6802f))) (q (q (w 0x19cc1e9800d0392 0x2024088804708ee 0x26b439d87670f86 0x38405f86bb0f66) (w 0x236c00b8035059e 0x61442f88cf005e 0xc460805d111a 0x3943d8804e801b)) (q (w 0x233c00188c1001a 0x61442f805d111a 0x8fc0334003805e 0x634422846111de) (w 0x9ec155854310ee 0x27ca006c02f11b6 0x6ec19f81cd06ba 0xee41db8eb50096)))) (q (q (q (w 0x8fc10e821b02ae 0x290200bc57f00ba 0x3c7c06083b7031a 0xbc0c28085002e) (w 0x230400680030afe 0x86455a833e802f 0x342c10e804b1a3e 0xfbc56681131e3e)) (q (w 0x21c44f812d1ba2 0x25ec3da8085023e 0x21dc2a185890f86 0x2234460800d002e) (w 0xbc46d818500ba 0x16f402a40178006 0xf6c47a833f11e6 0x16244bd8219156a))) (q (q (w 0x223443b8c7b025a 0x236c0c2885f00ba 0x111c1d0889f047e 0xc2bf8431001a) (w 0xbc00b82f711de 0x352400e40038302 0xa41ed8a2d0c62 0x1bd41d08fa50d32)) (q (w 0x183411f88871942 0x23cc2bf88db00ba 0x11541a88292801b 0x3447788c1105a) (w 0x61473e885f09fa 0x5e017800309ce 0x35c468f8ce70375 0x1be447a402980ba)))))) (q (q (q (q (q (w 0x8f44e9884509f6 0x1f0c0428029043a 0x30437a8f1f0522 0x23cc00688ef002e) (w 0x139c73e84fd0afe 0x236c0c2885f0006 0x1ae46234003805e 0x5e73c8fa2801b)) (q (w 0xa61718d490cd9 0x82a017c33503a9 0xbec104826903e6 0xe7c21688eb05b2) (w 0xd62188cd30552 0x235a01cc03906b5 0x413d82d90262 0x1bcc46a88cb1156))) (q (q (w 0x2d1c7c440478afe 0x13e00b8cd10097 0x1ddc07287b10069 0x10b401c82911012) (w 0x1ec42c086f319a6 0x174023801f01ca 0x238a01ac0170afe 0x22b433282310546)) (q (w 0x11c01a847b11c2 0x202400b86f300ba 0x222a01ac57f0522 0xe644288890552) (w 0x7c01c80e1009d 0x5c01a88cf0b02 0xd62bf80e50f62 0x1bcc023c13104f5)))) (q (q (q (w 0xd62bd8034809f 0xd42c0801f088d 0x1562278372806b 0x1a6a033c34519a1) (w 0x3094480408f8662 0x23cc16c8b94817f 0x3640278b9481b3 0x263a06cc01711e6)) (q (w 0x104425a8453038a 0xb4c14b81f3050e 0xc641ac827b0556 0x36417f835b05b2) (w 0x160402e801711e6 0xa546ea899081b3 0x111c0ec82a5060e 0x15fc37983bf105a))) (q (q (w 0x23d207dc58100ba 0x1a446d411180d2 0x160407d88f5088e 0x152034c03501b2) (w 0xd6202ac3710522 0xb6413d82970d8a 0x1a62bd806881b3 0x13c02a82fb11f5)) (q (w 0x1604598405581b2 0x22dc13d82ab0cce 0xa3c44640d9802e 0x93445a40fb84fe) (w 0x1b0c00082ff12f2 0x200c2c080fb0cea 0x16f41e884b50f06 0x25ec0b182d3052e))))) (q (q (q (q (w 0xaac0728411089e 0x233c01a801704f6 0x36606c857f00d2 0x98416883c90f21) (w 0x229429e80e10b1e 0x1540f988e11122 0x1d9c259831906b2 0x36420887b10eee)) (q (w 0xaac072829102d2 0x1a4467801704f6 0x11e473740d98afe 0x1bcc2c480bd0f86) (w 0x14ec1c38c7a817b 0x3ec07080bc81f7 0x23d444680a1033a 0xefc416889f017e))) (q (q (w 0x12cc479858111b6 0x1a44678035002e 0x37a207dc0d90afe 0x38416780bd00d6) (w 0x23cc416888d1162 0x36407d858111b6 0x1a44678035002e 0x154479406b8afe)) (q (w 0x12cc2bf88cf002e 0x6447a405580d2 0x2f463d85410272 0x23cc1df888d01c2) (w 0x12cc02a858111b6 0x1a44678035002e 0x23d200cc06b0afe 0x2f42a088b1004e)))) (q (q (q (w 0x223407088f3059e 0x1a44678035002e 0x236c00c806b0afe 0x6bc1a789208033) (w 0x217c2bd8018804f 0x3a3416b8e528033 0x1bcc3a286fb05c6 0x2e6a01ac0190afe)) (q (w 0x67430b892304c6 0x3b5a02ac6f30f0a 0x2e3c04f8cc71432 0x242034c0190afe) (w 0x97a035c57f0de6 0x190c128888d0592 0x1c744d584d308f2 0x6430b80170de6))) (q (q (w 0x334c1e4815a8123 0x39413d82ab0f62 0xd9c139827a813f 0xaec142828b1f82) (w 0x6643798b4701ae 0xb8c07287b10336 0x5c2bf8fa30032 0x14ec0a082ba817b)) (q (w 0x413d80d71192 0x2f43798f890702 0x7c00c82e31f46 0xe0402540bd802e) (w 0x2f4467803901c2 0x7c00b80e50f62 0x2392025c57b0afe 0x17ec7cc40bd8552))))))) (q (q (q (q (q (q (w 0x2f4c1258633033a 0xaac420844f116a 0x5c05e836704f6 0x7c4608fa30032) (w 0x7c223857b0096 0xe1c43b404b8b02 0x5c13d853b0a86 0x29616480a4817b)) (q (w 0x4ca05ec04b0179 0x5c17b82ab0002 0x2f62cd80bd0032 0x22a444280a513ad) (w 0x3e8c00b827b017a 0x29600c804b006a 0x2f6227822103ad 0xbdc1558aff11ba))) (q (q (w 0x2947c488ad1112 0x12c00c8017006a 0x8241108504806b 0x162416087cf0f02) (w 0x1f4c4b5853b1eca 0x5c2bf86f31ee2 0x3dc417940a58032 0x36600c857f0de6)) (q (w 0x45ca80a511e9 0x6403a819d002e 0x410788fa81f7 0x3ec17e806901b2) (w 0x1d401a819d002e 0x392206cc0190096 0x1d44110889b0052 0x5dc3e787810412)))) (q (q (q (w 0x1a47a4844f0582 0x3e8c00c8075171e 0x226c79e89528053 0xcb419e83351e8a) (w 0x36443e78781062e 0x294471802911ba 0xa67c480170de6 0xbf403482f711b9)) (q (w 0x3647c488ad0052 0x5c03a8035033a 0xd62bd804b0032 0x44450589091239) (w 0x20b42ea8b8f1e92 0x1d45ca80550052 0x28fa014c0190af6 0x1dec28782090442))) (q (q (w 0xb2414a8091096e 0x22345f786ab01c2 0x185c08e88b1105a 0x1d47d1857f0de6) (w 0xd401480190af6 0x1a441640558096 0xa402a819d05fa 0x6401a857b00ea)) (q (w 0x16400c40298096 0x5c00088f4806b 0x1a61c98a7a80ab 0x1e8453f854708a6) (w 0xa9c13d82ab1356 0x238c048c3a70532 0x1544658f8911b2 0xa401a80170afe))))) (q (q (q (q (w 0x6403a806b033a 0x90a02ac57b0096 0x1bcc30b857f1856 0x33c45a406b821a) (w 0x340358b0d0492 0x9ec155853b070e 0x3600c8617002e 0x224c46480e1063d)) (q (w 0x1ae2bf88cf11da 0x47c4809111b1 0x5c006806b80d6 0xa402a857f119e) (w 0xd4035400d8096 0xa402a88cf002e 0x1d42bf800d033a 0x111c2bd804b0032))) (q (q (w 0x3600185810052 0x26ac00bc3811d81 0x6601c829901c2 0x7c2006c00d10bd) (w 0x36040c7402986f2 0xe609e8194806b 0x16f433989291aa9 0x15617783a88097)) (q (w 0x1ae00682eb135d 0xaa429d80dd13ad 0x24600686f304f6 0x139c059816f18e1) (w 0x3c403588cf0122 0x1ae46d800d0afe 0x246699820102f1 0x3ac1d3866302a9)))) (q (q (q (w 0x3b0c128819f1182 0x66c04882ef1386 0x233c47280f100d6 0x111c14c87db001a) (w 0x160400f857b0afe 0x340788b2c814b 0x33e1778c4e8167 0x86c04880f100f2)) (q (w 0x3405981e5046a 0x3db2048c01f014a 0xaac46080a58552 0x3447280130306) (w 0x15fc04888cf003e 0x2ce11d82f88123 0x2462c0857b0121 0x7c0488581088d))) (q (q (w 0x36611a859c8123 0x270c761803112dd 0x342738f2905de 0x3cda06ec57f119e) (w 0x66c06e82ab0306 0x239400680f100d6 0xc12035cf1f0af6 0x1bcc4558c4f0582)) (q (w 0x3459681e50afe 0x340678f2881bb 0x3cdc127854c819f 0x33c15582f7129e) (w 0x2cb40cd89db01ba 0x3c45f5806b11de 0x1f0c3bb800d0de6 0x7c0488f1f0522)))))) (q (q (q (q (q (w 0xec4007401f8b02 0x7c46780910026 0x1d42007c5810afe 0xa443bb880f0052) (w 0x3200fc29b0eda 0xab2007c00f030a 0xae2035cf3717c6 0x340da82e104c6)) (q (w 0x185c7744091801e 0x33e007800d05ea 0x53a06ec5ef0019 0x3ee2e586170b2e) (w 0x257a086c3111aad 0x32088c00f06be 0x142c0af40fb81f6 0x343e9855d0ab6))) (q (q (w 0x36f40ce4113801e 0x6d404880dd03b2 0x60c1a9411d801e 0x4c62c0811f801a) (w 0x23cc63d8f790129 0x233c458888d113e 0x32099c11d0afe 0x5f4099413d82fa)) (q (w 0x4bc43c4133801a 0x22340b8835510da 0x188c19286de8283 0x55600789570de6) (w 0x160441680130281 0x4020a0c57f119e 0x223417f8355025e 0x20b4080c1690f02)))) (q (q (q (w 0x24400981410222 0x4cc2c0857f119e 0x7646d283108223 0x3c00681b50256) (w 0x2c34165804e8283 0x20b41aa82ab0202 0x16042bf88cf111a 0x4cc08881410026)) (q (w 0x34078873c809f 0x4c0984101801e 0x13c2c084470202 0x9b404d4101827a) (w 0x321c6998f2f1c86 0x1bcc06e819d11fa 0x113c1bd409b801e 0x233c643819d0166))) (q (q (w 0x13c2c084470afe 0x10340ba40b38202 0x198c05980dd97c6 0xa4440c809b04e2) (w 0x16040078597088e 0x340be8101009e 0x22dc13e887c8137 0x17fc1ef84ed0bfa)) (q (w 0x198c0d540b3919e 0x2cc180853b06c6 0x26c483857f0de6 0x4060808581009e) (w 0x4045f180b30601 0x13c04d89070afe 0x1c9c005404f8b02 0x5f4027409b9292))))) (q (q (q (q (w 0x13e0068185001a 0x53c2d682071d59 0x185c17a80cf0d56 0x34007819b0b96) (w 0x5cc4d240b3809e 0x1d4059819d0baa 0xc02080c00f009e 0x237c13781118026)) (q (w 0x1f4c416853b0226 0x2cc0ce85811ee2 0x404007804f00ea 0x44e177812a8167) (w 0x20b40098be30601 0x13c00681130257 0x4f405985810202 0x2cc2cb81548167))) (q (q (w 0x40402c819c8203 0x2cc007804f00ea 0x3c07d804e80b3 0xbbc04d40fb8166) (w 0x27204dc00f001a 0x4c13882ab0cf6 0x8d42cb84470136 0x674059858111fa)) (q (w 0x3c027807501f6 0x79c1e2821a813b 0x3ec0ce809b00f2 0x241c007804f00ea) (w 0x10342c080b3013a 0x1645f1811100b2 0x1604059809d120e 0x340c2800d02fa)))) (q (q (q (w 0x188c1338390809f 0x166007857f069a 0x23cc4468a230129 0x66402c8be31162) (w 0x4742bf88cf009e 0x276146804e8137 0x8ec5078dd31b91 0x26c04ec09d022e)) (q (w 0x4aa04dc5810afe 0x13c0cc809100b2 0x159202cc09b0b02 0x794066800b028a) (w 0x1bcc4ed800f033a 0x340788be68123 0x3cdc416837a8167 0x16404882391f46))) (q (q (w 0x1662c0804f0136 0x9e0078199004d 0x26e2c0857f0139 0x3cdc009882d0555) (w 0x26c04882390166 0x160402c8139004e 0x3dc42e64027809e 0x9ea02cc00f00ea)) (q (w 0x33c556882d17c6 0x2460278581001e 0x209c5f1882d0601 0x4c048819d00b2) (w 0x3c03a86f30b02 0x34027802700aa 0xe468485ca80ab 0x342bf86f31092)))))))) (q (q (q (q (q (q (w 0x4e44904039801e 0x15401c819d069e 0x13c007802700ea 0x3c2cb8382804f) (w 0x156007825c8073 0x3cf407a89cd08b5 0x7ea007c00f001a 0x794007801d02da)) (q (w 0x1bcc01c89db033a 0x154009811e801f 0x65c2c085970152 0x9c01c857f001e) (w 0x614006817d009e 0x18c0b4400d801a 0x34f423b88c6801f 0x9e3a780c28027))) (q (q (w 0x432006c57b0019 0x13ca01cc1b50252 0x6fc013404f801a 0x1f40ab8a14804f) (w 0x3f400681530016 0x67c0254055876e 0x3045658c6d09ce 0x13b406088ce8097)) (q (w 0x189202cc2fb09ce 0x18243f684550112 0x23e2031c777011e 0x1da2009c4770026) (w 0x144545407589ba 0xb2c025407d942a 0x1dc1d9404b911a 0x401446d4089801a)))) (q (q (q (w 0xde0068036811f 0x2464cf876b0405 0x26e00681050311 0x34f42b784f50f0d) (w 0x8ba04ec45505ee 0x13e449e40a9801a 0x150402b800109ea 0xaf2059c2911032)) (q (w 0xbc2066c00d03c2 0xc42067c461045a 0x33600680cd03c2 0x7840668263057d) (w 0x14d421d40cd801a 0x185c17a86aa81eb 0x3f66c0874c81f7 0x1bd2080cb15112d))) (q (q (w 0xf2c52e410d801a 0x4761718bfc8223 0xbb40d484d90579 0x47e4e8864710c6) (w 0x1382095c0490c65 0x2d641408c370ebe 0x1d42dd4131801a 0x4f66f7827a8267)) (q (w 0x218a0a0c2ed135d 0x7c47a414f8b2e 0x55633189be803f 0x56e2c689011169) (w 0x3406084ff1571 0x58e33d8a0482bf 0x3423580770455 0x2ce33280b282db))))) (q (q (q (q (w 0x115469e83a70815 0x23ea0b7c4eb09d2 0x3cb4276815b05ee 0x2a009c01313ae) (w 0x30bc349415b96f6 0x20642a7833705ba 0x344b241718522 0x5d6006844882e7)) (q (w 0x13820bcc00d02f5 0x343cc417b801a 0x62e00686c68303 0x2d8a0c6c00d0901) (w 0x3466b4195801a 0x69e006872e8333 0x2b220d5c00d1add 0x3473b41af801a))) (q (q (w 0x6fe0068e168363 0x37020e2c00d1ae9 0x3454241c9801a 0x73e0068d52839b) (w 0x520f0c00d1fc1 0x340c44015801a 0x7c600681f88313 0x279a0f9c00d0b8d)) (q (w 0x3448941f9801a 0x50e006814283f7 0xcea0fec00d17fd 0x342804201801a) (w 0x81e00685668407 0x21ea0ffc00d03fd 0x3450b420b801a 0x5860068160841f)))) (q (q (q (w 0x8aa0abc00d02ad 0x341734219801a 0x8ae00683388453 0x22a037c00d00dd) (w 0x340b5408b801a 0x225c22b8320801b 0x5ae453883910d6 0x24406b812513d9)) (q (w 0x77c51a40919722 0x12d44d68068845f 0x43c04a82830eee 0x117c73140698596) (w 0x203c155827b0446 0x1ab460d81b08463 0x2bb41cd41b18d62 0x27b211cc503186e))) (q (q (w 0x1ddc06b876b0b46 0x8f619a87511346 0x1ddc2a081510001 0x3e02000c2911032) (w 0x5b20a8c50b02c6 0x60c0b541638482 0x68438d416b82fa 0x7541688d550662)) (q (w 0xa443bb805f0592 0x8aa02fc1690ece 0xcbc013416d9ada 0xd6418c8d550662) (w 0x9e12c81690ece 0x26242c589350051 0x7564d482608343 0x29520a3c14713d9)))))) (q (q (q (w 0x277c0bd423f8a82 0x1e32121c50701e6 0x22c2088c7970222 0x7c45842498006) (w 0x7e00f82488497 0x49409d8f7912b9 0x67c13b80d713da 0xc458804d1516)) (q (w 0x96478f81690ece 0x25c577424d810a 0x3cc06989930d2e 0x9dc0b081d3033e) (w 0x35c1b780231722 0x55c524812513da 0x2141268b6703be 0x5a43b3829d0006))) (w 0x2392126c2591e3e 0x23bc47988c1013a 0x3c7c14887ed0f86 0x27644f824d0d86)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,9187041559140024983611),(1,193),(6,97025521382483832741748758),(7,9298276011422801903726),(8,1040449174217523315),(9,106394770402125180602794071),(10,126456119214201),(11,6937153602761000305446508087140374),(12,4665494012963407466278392781529113),(13,14161666199),(14,1035927981665894568),(15,1134970335398420535),(16,1099004767009914994),(19,34760676057019704953733175),(20,94904919883651758609063985),(21,69823804979423092287217719),(22,20771621605576233884813795652165599281),(23,4612181450124486434841),(24,42041886221535592520729387290466631795),(26,9150666051476583276659),(27,136354878382214),(28,127005875159182),(29,16980123835),(30,1414163272303001611),(32,1099002567986659442),(35,76473782007658184033443896),(36,16846266539),(37,4685796232328693435870563699007547),(38,14698537099),(39,2072690),(41,11807051250632538669238),(42,69823509831548704025665650),(43,68726859456592),(44,8523328073704715853880),(46,1581239),(47,2332749482361782400732636742344729),(49,1020098864315165356647541858352),(51,284753715345052498620337020950),(52,164715608914308919439967560346268512780343),(53,76171182054774997525856366),(54,129361814882671981649944602),(55,84672462856327),(56,132502292406407),(58,64987548226604016281632883),(61,8375790184001348624498),(62,8523310095045032722574),(64,104581233963612967367802962),(67,1761467),(68,1040451924674601105),(69,8080651302515938771098),(70,9261387039519393898649),(71,1558365328307273787),(72,562197981937037406632871787001920178544690),(73,118761685827734),(74,4464526444836547952695),(76,7674777876552794341512),(77,74962256289208513695506547),(78,76473708756676222127071287),(79,34760676057034000551305294),(80,139104395567159),(81,968387731620257906),(82,539785382701146982605474373711),(83,8523413693231168675955),(84,981898531509158030),(87,8338914727845095194738),(88,1121499123834781831),(89,4612231017211735425115),(93,16980598874),(94,1121528813869211697),(95,4612095894376352800824),(96,127008090284239),(97,93702598165047054264844328),(98,1121523315238363340),(99,65288783476244755810246792),(100,66497856869814173953056908),(101,9335174029561080242357),(102,824241204711334002),(103,4169459613796336599057),(105,968388282986971275),(106,138004615774379),(108,1085493966584332461),(109,619038331995242651073016643698),(110,114857251004293205577662580),(111,5111697120722470868523079606919247),(113,193522167373904),(114,3506286),(115,9298086840444423880792),(117,8043302896923440767026),(118,8486470661086244921458),(119,1121528813870309583),(122,9187564043225643221106),(124,1035946124077326450),(125,1121523862712033394),(126,127558852468851),(128,1080977172749492282),(130,968376186748067955),(131,1693488165703065656),(132,927840491164500079),(133,72846304004942242701181104),(134,250),(135,1441218405574606903),(136,8276050095484905021196232857083980),(137,136904701304985),(138,9298280541963484414123),(139,132506654679182),(140,120409073827982),(142,1121514516997644435),(143,626472923849592661209603539058),(147,101167351873674),(148,127005875413142),(149,1130536011581227179),(151,544997683157803063),(152,5111783787106089062127956420378739),(153,571996610391704227035112325235),(155,1135012669616644157),(158,1837529127281418316),(159,8117553798961654112403),(160,1121498574078943347),(161,8117553796212875042955),(163,120410416005267),(165,1121528813870047413),(167,1139547610359152754),(168,9187564028380088311922),(169,113811937222791),(170,1121514517064523893),(171,981898531509198990),(172,128105185640590),(173,1040455772629254282),(174,1139543210769096880),(175,9187518998432672448654),(176,569518312424582741827056156806),(177,132505044172945),(178,623997044324473768516387455091),(180,3539054),(181,9298086856937702277178),(182,963870386352750731),(183,7140235158587843774982800970276943),(184,9187307279765652070429),(185,118211527385238),(186,114363102478478),(187,193519885615129),(188,10335993998),(189,118761685926038),(192,7896143326083057901707),(196,1117024664419754118),(197,1017933926604423282),(198,1532018),(199,74962256293718160636829811),(201,995415378846400626),(202,8486466158589753508040),(204,2072763),(208,284754017281260417906542829597),(210,1585314902892027921),(211,777500097263769101223275757627),(213,100615649869962),(215,8486470663288824971398),(216,7505108117011886765905584742883378),(220,1126002723394773107),(222,13873000950870357991480),(223,102815478538382),(226,1135039611141693582),(227,76473745533045489326555250),(228,70428415458710186940809350),(229,5071218968805516983999274190823538),(230,8486466158039661658246),(231,8855432564711244300430),(232,72544072590571531473723507),(233,69520097636385747455000710),(234,1544765462204956694),(235,1121528813870252208),(236,127005875134578),(237,75264635254997320633229446),(240,69521167673662056447795350),(241,234211372765085706),(244,4612095889978306289720),(247,11806208973589176360985),(248,569518312461471699435135221875),(249,114363102224523),(250,5760432135305891039584357900853274),(251,12987642854854053462032),(252,12550586507),(253,864776900698112150),(254,8855486620552029077654),(255,113813212414094),(256,75565944093433429863620630),(257,113809856536715),(258,103911231332408),(259,120409074098311),(260,175926222979120),(261,1035945575932190859),(262,9150454357005060964520),(263,10336018567),(267,102816686727334),(268,8892267506062165672078),(275,1441187618577784849),(276,777500097263769103972054827067),(277,10537320587),(279,13891936299),(280,309518258528304194414828650513),(284,5132066196407472397690141375299699),(286,62566523369025182414340151),(287,75264524642054433636098107),(289,76171514199764863582150771),(290,127005002711178),(291,175926223011888),(292,64),(293,9298023767507370205239),(294,72544035611499042041192503),(295,9597206544),(297,6368825186185023938097789209231366),(299,9187564036076602826866),(305,100617462112370),(308,175926223011896),(309,8338910223695779127410),(314,950359589014364275),(316,563010430923309085),(317,7382728792),(318,4169459606649511043101),(321,4464634531777360658488),(328,3383406),(332,3440750),(335,75264524642109966758838415),(338,1085494516138827890),(339,3473518),(341,7382696016),(342,7382728784),(343,60477502095408),(347,3793263735438554786575352534868118),(354,562998336295469085),(360,1441187618846318617),(362,6863013040473827819658),(363,116010826260627),(365,136904768463029),(367,12987642854854590390352),(370,4169428079254035374094),(372,596749967690269139898234003485),(379,7584022607),(381,544997683224911928),(383,9298140903428879745088),(385,11807033199947460124720),(389,1414163272303001642),(390,1414163272303001626),(391,1414163272302936090),(392,101716906524814),(393,4243246583495850123290),(396,60477502062640),(398,8892398123648451821734),(400,68726859366429),(404,9187514494833447551090),(416,118207835979922),(419,9298122869241979715664),(420,846779544618713202),(421,522480786076221490),(425,8043708243432174370904),(426,1117024662808625240),(427,508967235394961425),(428,60477502095416),(432,4612194985664594845755),(434,9298023808194401697969),(435,60479045754897),(436,103670001262959567227592760),(437,60479247089693),(438,680104020631019570),(440,66527836168272),(443,229400),(445,9150566931047994024016),(446,539798077935106641482683703320),(447,62266764097633006945681464),(448,4243246582945892982806),(450,869297544567668850),(452,1017928977057464434),(453,9335174030109829619916),(459,619045283613857858813426843762),(465,7932933218241887805575),(469,102266393952391),(471,846849518089030855946956030024),(478,127008761372807),(486,113259965956124),(487,105560498733104),(492,8338887703498350567538),(493,9187564043225575850098),(497,72542412189929220567335027),(499,8892123369431062618246),(500,1945691385445941304),(502,8523413693231168536710),(505,4462655056206179551408873255616652),(511,8486484176286797348998),(516,118209782169739),(518,1135012671697158205),(519,8523359645634909036659),(526,9334894774494520754291),(534,8486466157489234174016),(547,15436726383),(562,16845856882),(564,116562259992721),(566,5111783787106088958546264502444146),(569,132503433453707),(571,193522167414871),(579,2072795),(585,120410819158130),(587,120410953375858),(589,12802558334100885135386),(590,120410684416114),(591,981902380739747955),(596,113811735658643),(613,73752592536779443454320793),(615,1540279456911474758),(617,1540279456911474710),(618,1540279456911376406),(641,9187460451637516640371),(645,136903761952921),(649,8486488680436113793171),(650,65893541556476894805164087),(653,1558296054712647754),(654,1558296054712647706),(657,113811266052235),(663,1121528814004461749),(664,136905372598441),(674,9224358440635716550794),(685,139103053611165),(690,842266599142613106),(694,106394770402106484743864407),(699,1040451924875460722),(706,69521278372141444151459974),(708,23623073880),(710,23623041104),(711,1540278906014588953),(723,108211921663784335138676774),(747,118761685409906),(769,16846119026),(776,4612194986214350618673),(779,136905640812658),(782,9261387053816064991401),(783,1035941726299537547),(797,1126034062429274226),(803,9335174018562608398450),(805,134705409581170),(806,134704335896755),(808,138003944464498),(809,963883580156223566),(810,124808731189362),(814,842271545871089778),(815,16980598898),(829,136905641074802),(832,1711436585663037532),(837,1711436585126035516),(839,1711436585663037500),(843,1116998272919207993),(844,1135045109437907059),(850,36574286205931623916429337),(858,13872496542212319518776),(868,76171551124775459412918386),(883,14430101639),(884,842273746773524594),(885,9298140883638609731611),(901,9187564043225643262066),(909,224853617901608),(913,3547451),(915,101167351881842),(922,1135044009322422387),(928,9187496482082192269426),(929,3514653),(933,3187015),(934,127558852821175),(936,1441220604597854264),(939,1121523864993988761),(940,1130536011514323058),(942,13893034119),(947,3547447),(948,7785363769252576936051),(949,3383611),(960,3547457),(962,136901614297260),(964,102815814008966),(965,544996032413884464),(966,224306009833544),(967,6863013045421294633075),(969,4464621029225822429209),(970,3187019),(975,9187577558970179969174),(976,3481935),(977,3514703),(980,1080992019110232231),(984,3514711),(986,3383643),(990,3514715),(991,2398324453952576495638),(1005,3449191),(1006,3481959),(1008,9224214310050988122227),(1017,1441187618846343197),(1020,11806479223652350386231),(1021,3449203),(1031,563010430923399216),(1040,1794162),(1046,16107815023),(1048,1135039612819472588),(1057,1121514516997619865),(1100,1139547611097399374),(1150,16174653579),(1151,120410483581067),(1152,193522435842136),(1155,131956832059503),(1162,3449209),(1173,75566202636138018593980530),(1176,495445992159010845),(1177,968374537346556018),(1181,136904701427881),(1183,74962256293718162583183475),(1184,495428948319354906),(1190,12987624833859011608668),(1191,193521630511121),(1196,118209782169742),(1197,11437526296992653131814),(1201,132506722082992),(1203,8892366588004559020166),(1206,2629947),(1210,9799065734),(1211,118210855911559),(1212,106394770402113085169139856),(1213,3514721),(1220,3394561233270834855965),(1222,162183602864200),(1225,11812520075),(1228,495431697098473501),(1229,1253392),(1230,14698111110),(1231,3383607),(1242,127005875388566),(1243,1139544860841803964),(1246,3416445),(1249,1121496924475826326),(1252,13892976810),(1253,213310893555784),(1256,1139547609688113266),(1259,1135026966689980494),(1260,56826413423925238221193367),(1270,13892796566),(1276,842273747645841542),(1286,113811266019463),(1289,127558852591799),(1290,127005875323022),(1296,113812004192395),(1300,1117019165250486383),(1309,102816686727315),(1314,131955691233424),(1320,1135039612819210412),(1322,75264524642054433703206971),(1339,9298280537012527595635),(1340,136352327213111),(1342,12282159242),(1343,12322920488329584156742),(1349,102265722617994),(1351,1116976274834137143),(1356,132505379938511),(1357,4612172457769041354800),(1360,12684992654),(1364,127005942538418),(1373,9799065738),(1381,1040455773166624934),(1388,1080969475833340048),(1392,1116998273120706712),(1406,1085495068377948360),(1408,977398780709625990),(1423,136901614207129),(1445,1085494518957400233),(1452,1121528813870227632),(1459,1035947774955667626),(1461,127008022921399),(1470,1121530463808970968),(1471,9150670557824788332686),(1472,981886983818403975),(1475,1049465169229775018),(1479,1121528813870252205),(1480,11437499272096421175318),(1482,1499200),(1483,13960339658),(1486,827013467521006111746291261454),(1489,1139513522210095258),(1492,1085470326815826055),(1500,96768433021074),(1502,102265722650762),(1505,37783101318056363772248104),(1507,75264524642109967228846280),(1508,224306345377817),(1512,118761685926041),(1516,1085494518957662409),(1517,1121523315976626377),(1520,12322888959833657188366),(1521,138553096110173),(1522,113811937083530),(1526,1135039612752437449),(1527,75264192533143952200892568),(1536,127008761258150),(1538,981902930159935638),(1560,105562780868657),(1562,9187564032779745624237),(1563,136903762043084),(1564,1121523315976560841),(1569,1441220604597854256),(1570,1139547610493149365),(1583,103367400792108542871592982),(1584,1860035030454681622),(1585,132502963167313),(1589,98967590617230),(1592,1121530462130856089),(1597,14631010397),(1606,1842034374364004401),(1611,1135039612819472587),(1616,1135044011469701289),(1625,1044962121035858055),(1627,16644243545),(1635,1121528813870317752),(1654,15827824379233628250182),(1659,1126002723327918234),(1665,132502762373262),(1666,120406792102030),(1668,981904030141407378),(1669,1035927981263011974),(1670,1558330689396105298),(1671,127558852821161),(1673,13960339654),(1679,1049465169229701254),(1691,941365585442832528),(1694,193521630543951),(1695,98416425255046),(1699,111829918476942290041921591),(1702,102265722724494),(1706,11437499272096421175334),(1712,1085473625619234989),(1713,7600743172037384085561),(1723,1121528813870399654),(1728,1859699),(1736,193521630511183),(1742,120409074057386),(1746,1196175),(1758,132502762340498),(1770,995415378779332754),(1774,1126002722790916238),(1775,16174629009),(1777,101716235460750),(1778,138548934844507),(1794,98967926169768),(1797,14429667463),(1815,11812397191),(1818,16174710961),(1826,119860660584586),(1828,1121528814205984944),(1829,9335174027362191507637),(1834,136904701657257),(1842,284752808613717738307371589657),(1844,136349643120727),(1848,12081045649),(1849,136353804386393),(1854,14362542169),(1856,12550799499),(1862,119311374590104),(1864,118209782366343),(1865,1044952773643403353),(1871,6937208072123024176724667607474198),(1878,102266393952422),(1880,102816619585687),(1882,128106460790951),(1886,1135020365459718225),(1887,927827294809628700),(1889,6863017558368784269427),(1890,1794235),(1896,108202919607636519172038694),(1902,113811266027659),(1903,8523413693231168536719),(1908,1121530463808970936),(1924,9187577559522083152025),(1935,16108011631),(1940,16643727447),(1947,131955220938833),(1956,1121528813870096557),(1962,1035907085978181711),(1966,136343804387383),(1970,9187577548526832779416),(1972,102815948218510),(1976,139104933027954),(1983,4612104892779514535976),(1991,13872496536164938293303),(1996,16913219677),(2014,837770148085891244),(2023,1135020366264770638),(2027,1135024764043100249),(2029,1035911484024758359)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2457762 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x1fcc618817f10ed 0x233c0d882c10632 0x23946c884e702de 0x1f0c3bb88ef1182) (w 0x1fec07287a30522 0x27428b8f1f0532 0x93412c80031162 0x5f443b409d913e)) (q (w 0x17c13e83768363 0x23bc46088e511b6 0x93404e88b11e3e 0x3c7c00f889f0006) (w 0x7bc43b405f913e 0x43c479409d90be 0x21120f7c2910eee 0x23bc46088e505ca))) (q (q (w 0xccc0be887c849b 0x9c16581ef151e 0x253c41941ef8b36 0x57c273886100ee) (w 0x1de5ed80c103a2 0x198c35684e7013d 0x10c403b88cf1a8e 0x1fec14887c31b02)) (q (w 0x9c16482c10532 0x9f41e640778b36 0xa4031409f90ae 0x1c8c148809f0596) (w 0x23bc01382c902d2 0x43405d80770b36 0x17c124889f03de 0x18e0be816c804f)))) (q (q (q (w 0x233c479812f11dd 0x17c4168d81127e 0x57a03bc0270492 0x36044168c39010a) (w 0xccc096849a813f 0x19a047c877011e 0x217c73e82c901c2 0x233c242808f02fa)) (q (w 0x27c08680bb0d6e 0x924013889f00ee 0x7c44f402780be 0x183c54d401f804e) (w 0x21dc2a786110342 0xb2419a885f02fa 0x23d4477882d047a 0x227c00188b1004e))) (q (q (w 0x7fc062401f803e 0xbea013c085076e 0x5f40bf883309fa 0x19e00f804e80bf) (w 0x19c14e8f1f001d 0x164479400f8006 0x3c1248f5d11de 0x8b402f840c801f)) (q (w 0x3d74479831906b2 0x3c41688ef1162 0x132a007c00300ce 0x19ec2a985090926) (w 0x19c47a40598112 0x68c1d285a880bf 0x94c5e1861911ca 0x894016854703c6))))) (q (q (q (q (w 0x1f6c0b4872306c2 0xb0c19a880f0532 0xa443bb8751058e 0x239415085a680ef) (w 0x323401e86190fae 0x5a43918077005a 0xcd440782990fb6 0xa443bb87510586)) (q (w 0x7c78f805f11de 0x9240078695113e 0x16408888c0807b 0x21dc42f88450556) (w 0x15042a5861b1f32 0xb4646854f0a8e 0x203c34a836106ae 0x23bc19a80e50f46))) (q (q (w 0x7c01783590586 0xcd401e800f00ce 0x7e124889f00be 0x2622013c0271059) (w 0x153c3088a9b0c1e 0x30c43df402d866a 0x2a2c070819f02fe 0x21dc0be806310be)) (q (w 0x9c4678085005a 0x3c44f829d0006 0x20b402f803d0492 0x27b2007c8ef003e) (w 0x56a00fc0851a9a 0x9e042804d1a0a 0xb60cf82211d59 0x284479895b0f16)))) (q (q (q (w 0x9640b487670492 0x43201ec00f113e 0x347c31880498092 0xa744e48ead0756) (w 0x24202cc00f0142 0x2141658259133e 0x824110805880bf 0x111c165805f0eee)) (q (w 0xf444f824911e6 0x86422780e280b3 0x1ddc3e182090442 0x12c042805f119e) (w 0xb2c6c0800f053a 0x1adc0be85148097 0x17e1658003021a 0x25ec1f48c6301c5))) (q (q (w 0x67c6aa87650ece 0x227c00780a11d5a 0x30a031c2490596 0x7041e88411131a) (w 0x256c35a858901c6 0x267c48a897b07d2 0x1ddc3bd877f0f02 0x3ca403182210412)) (q (w 0x164165859b04b2 0x18ca031c249113e 0x32403085f90852 0x5fc2ad800b026a) (w 0x9a4196809d0456 0x35540ce899f0eee 0x284756819f035a 0xac0078bd9077a)))))) (q (q (q (q (q (w 0x41c37140619b02 0x31ec18e85b506be 0x256c4a6819f0a76 0x1dfc4cf891512f6) (w 0x42418187770ef6 0x1adc03082210482 0x18c467810d00be 0x28414e82cb0096)) (q (w 0x9646c08249001e 0x23cc02c803d113e 0x13b4023403d809e 0xaac05e8318808f) (w 0x355401683188097 0x3c0b487670142 0x217c4cc81b0805b 0xb240b487230052))) (q (q (w 0x13c44f8249005a 0x35541608ee88053 0x16d40ce819f0d0e 0x17540508d811caa) (w 0x67c06b801e805b 0x86202ccd551722 0x1634104844f0442 0x1d944cf897b0eee)) (q (w 0xc458808500b2 0x22642738447113e 0xf4472804f0c16 0x67202cc29d001e) (w 0x118c11d862f0a5e 0x217c28585f902ba 0x182c44c80590592 0xc45888e5088e)))) (q (q (q (w 0xa401e800f0142 0x3840ea858e8053 0x33b442d405990a6 0x1640168e650eca) (w 0x392c2fc8c37119e 0xb0417a89b715fa 0x2df477484e707ba 0xe740ce868705b6)) (q (w 0x16d42d98d0f033e 0xf42ea80a11b02 0xa6014804f001e 0x1ddc14e800300a5) (w 0x227a016c0290522 0xf600180290496 0xa447a823d088d 0x14e44f80031162))) (q (q (w 0xba454588ff11b5 0x344c1f78c971d6a 0x153c0d0844f172e 0xb2442f817d10ee) (w 0x3c14e8053010a 0x23d400188b1113e 0x14e01e84470052 0x7202cc2351869)) (q (w 0x65202fc5310256 0x17b4210868f02aa 0x5441ca84630c66 0x1c6c113884c80c3) (w 0xaac29f8bc902fe 0x17c433844f055a 0x1034197822102fa 0xc13483190662))))) (q (q (q (q (w 0x227c1488777053a 0x2084471810d0492 0xa40078053005a 0x24c40fa827a80c7) (w 0x21fc6f286eb055e 0xb24433817d081a 0x1cfc00188e300c6 0x92444f80290522)) (q (w 0x4f2031c0531042 0x3b45ce88cf13ae 0x87438d8dbd00ca 0x101c0dd82231d5a) (w 0x544030820f03ee 0x3943d187c30306 0xb0c16088191042 0xa443bb8751058e))) (q (q (w 0x14c086805f089e 0x740ef8941024a 0x884007802d1942 0xcd4014829d101e) (w 0x76124889f00c6 0xbc00e800110b5 0x924016882100c6 0x23d2000c89f00a6)) (q (w 0x18442f401d8052 0x167c2e28068805f 0x2547c784ed0a96 0x165c28b80af119e) (w 0x1fe43bd891500a6 0x227c19a88f3053a 0x447a80031162 0x1b9c005405f8052)))) (q (q (q (w 0x113c46785d701a6 0x24040f4847709ce 0x239402f88db1f32 0x1dfc4bd82cb00a6) (w 0x23d414e84470ff2 0x227c00188b10052 0x34a02fc00111e6 0x5840e983291532)) (q (w 0x49412889ed0046 0x23d419a830f0616 0xc458889f0052 0xa745b3815703be) (w 0x44108447010a 0x186029805f001e 0xb041648221005d 0x1ddc40c87511886))) (q (q (w 0x14c00780610ed6 0xa447a8335088e 0xc00088b1113e 0x13bc17f400180be) (w 0x89c7bf402f90aa 0x20e42f6868109d6 0x11b47248663119e 0x139c1108b7d07b6)) (q (w 0xc02583590632 0xb4000800f053a 0xa4440c87770492 0x42a029c029114e) (w 0x19ec30b87571c6a 0x331c774885317da 0xa402982c10592 0x3c000802d0baa))))))) (q (q (q (q (q (q (w 0x3f5a029c03d0492 0x88402583db02fa 0xd643a88319081a 0xb4000800f0006) (w 0xa443bb803d0492 0x2d62025c0530052 0x19ec30b839b1c6a 0xb046638ee917da)) (q (w 0x3c01680290096 0x16d2016c03d0002 0x35540cf88f3037a 0x1ddc3bd899f122a) (w 0x3d746c080010ea2 0x227c124802911ea 0xfc21983f6807b 0x11e43ca851d0a36))) (q (q (w 0x13e42098bd11396 0x7a434584e709ea 0x15dc46d85411202 0x8a201fc33501e6) (w 0x162446d86630a76 0xfc65b80bf0506 0x1dac3da89bd12f6 0x1fe43bb87790efe)) (q (w 0xfe19a88f30596 0x272c21a874b075d 0x38c23c83d1099e 0x1dac4bd83e9034e) (w 0x151c2a588db0cc6 0x1dfc3c0853b06d2 0x25405f82830eee 0x23cc79482cb0ff2)))) (q (q (q (w 0x7419a803f119e 0xb42cd8249113e 0x32ca00ec001007a 0x84c0ba402d836e) (w 0xf62ea81d7192e 0x20c40ce80fb1d19 0x17545c780f50a62 0x143c21f808a807f)) (q (w 0x9c4ce803d17de 0x360434c8d770b66 0x3bc086829d0006 0x408b85d5005a) (w 0x3c00e8085038a 0x16c454540278052 0xb604280011c8a 0x104016816d0321))) (q (q (w 0x12dc77482fd0512 0x2a64385867b0a12 0x45c0138603007e 0xc077808502c6) (w 0x3c0868029053a 0x325a013c001003a 0x7ec1a0813f1a6e 0xed401582431bbe)) (q (w 0x59408a81b7133a 0x20846c08d770b66 0x8fc52a88db0a76 0x9c47a88b1113e) (w 0x742ea80290006 0xb52000c00f0002 0x2232007c9ed010a 0x54c0c4401d8002))))) (q (q (q (q (w 0x8ac0074027803a 0x36040c7888c801f 0x1632014c0270002 0xcb4123877f12f6) (w 0x2b6452280d102ce 0x113c04b8191039e 0x10c0f982211ce6 0x1f410e810301e2)) (q (w 0xe450a8a8b1a9a 0x740da8b9503b2 0xc0138029010a 0x11a402d8098804f) (w 0xe6401981910466 0x8e40468503001e 0x6743ae80030206 0x43435b81410196))) (q (q (w 0xacc74983808053 0x87c0e480d701e2 0x734105805113da 0x1adc01488cf07fe) (w 0x1d7478f810d0176 0x8bc4a04029810a 0x3c092840d055e 0xc08189590492)) (q (w 0x2a015c0851e3e 0xb60268a7d028e 0x35c078880f1d3d 0x14476e89ed0442) (w 0x73445883ff0416 0x227c3d8802b119e 0x21478f800301ca 0x9c3ae802d0052)))) (q (q (q (w 0x148c7de4029803a 0x1ea432686ae8057 0x3dc28382bd02f6 0x80c0c8884305de) (w 0x2564005800f180a 0x21400180a30206 0xfca007c75d005a 0x840c8867b0abe)) (q (w 0x87c00d80f1056a 0xff44f683651ce2 0x82c0158051008a 0x3c0e683ff0012) (w 0x13c01685970e82 0xa4042801d0eba 0xf8a007c0270006 0x2a2c0f381f3012e))) (q (q (w 0x740da8a15043a 0x59a010c00f010a 0x73c0c880d106ca 0x10c04b8a4515b2) (w 0x874545807d03e6 0x44c0ec8d4d043e 0x740da804f010a 0xc013800f0042)) (q (w 0x2a2c02680a8801f 0x9e051800a8043 0x340c0e48c450339 0x54c0e6858500a2) (w 0x2a014c00f090e 0x5d40ce83fd023a 0xe2c27f846300b2 0xa60a9800f0052)))))) (q (q (q (q (q (w 0xce00e8153006d 0xb434c80291131 0xcc3ae810d0282 0x740078431010a) (w 0x67411a802a8053 0x1612015c00f08e6 0x80c0c84027804e 0x40c4ac89330456)) (q (w 0xf641cd4033810a 0x27b41fe87590036 0xcc10581cd01b6 0xb401380090056) (w 0x3c00181530b2e 0x2600e8029010a 0x2400e81b517c9 0x264c3168180804f))) (q (q (w 0x1d345658c01004e 0x240da800f1b02 0x31843bb4027803a 0x8841ce8e730412) (w 0x87401080d701e2 0x1544678085003e 0xb040da8b951042 0x3c0048027054a)) (q (w 0x11145c7401f803a 0x52c3c28a130622 0x9c152801f0baa 0x3c00e8009036a) (w 0x1bc0bf8b808013 0x7d42c4400f81fe 0x1fcc2a1812d06d6 0x25ec3a183331332)))) (q (q (q (w 0x7e148877701ca 0x2742010c04f11e9 0xb7a013cd091baa 0xd404d402982fa) (w 0x6cc07f878e8057 0x29c0c4802d800e 0x7401580091b02 0x194c0be8fce8057)) (q (w 0x21d40be8fda8067 0x23d402b832102de 0x1f0c15582ad0066 0xce07287a30522) (w 0x23241b0817f1f9d 0x2422a81011e6e 0x5fc53f883c806b 0x8b464688770f1a))) (q (q (w 0x227c1e382550666 0xf041a583590632 0x24c33182c1073a 0x139c25786a90d62) (w 0x39415582ad0f46 0x40c00481af08f2 0x144c4ce8340807b 0x3cdc01e403f8206)) (q (w 0x7c405a895900e6 0x9240d781fd007e 0x24416802b0282 0xf600e8103020a) (w 0x1d3409986a702f5 0x40c01e81b516d6 0xf66c0802b003a 0x3c44e180311d85))))) (q (q (q (q (w 0x24460404185de 0x32c0208e7c8087 0x139c0048d81014e 0x10c22a82f70066) (w 0x360401e88cf014e 0x740158009105a 0x6d401f81f08057 0x2408281030f1e)) (q (w 0xae01588ee807b 0x2b8418381ed1bc5 0x3a4409382630746 0x624002807f1c16) (w 0x2ef201fc00301f2 0x6d40ec803900f2 0x47a01fc103007e 0x3a42020c0cb0b2e))) (q (q (w 0x7840d7839700f6 0x1022021c603092e 0x6bc00584791a1a 0x34f445e40458206) (w 0x1b43de897b008a 0x8ac09b812517c6 0x24001800b0812 0x25b413440458206)) (q (w 0x94419a82c1061a 0x3a4447a8127024a 0x227c02280051c16 0x3e402181930082) (w 0xfc08182490012 0xe201fc02b003a 0xfc0ec80419b4a 0xfe015801d0206)))) (q (q (q (w 0x16fc42f80cf1335 0x239447984550f26 0x49c16080091182 0x241c0c48005000e) (w 0x1600e82490012 0xc641aa82f71ac5 0x26d43288ede8087 0x10a01cc1b50072)) (q (w 0x2c73489930442 0x43401c80ff01e2 0x140da81d9105a 0xfc46782490012) (w 0x7ea002c02b003a 0xbb432385590a4a 0xe67b8879f05de 0xac40e38f650c8d))) (q (q (w 0x2dc013803901e2 0x32c0a785970c76 0xca013c65f1ee2 0x241c4678249006a) (w 0x7400280270012 0x9e001802b007e 0x5640e58b011275 0x195432586511c0a)) (q (w 0x79c3c28aa904c6 0x2ef403c8993142a 0x76402080ff07da 0x740028027036a) (w 0x160158009007e 0x9e07f807f0199 0xf2002c00511dd 0x2272015c0090a26)))))))) (q (q (q (q (q (q (q (w 0xce00488971da2 0x175400080fd1119 0x1245bf4001800a 0x377c0398241000a) (w 0xda01ac01d000a 0x1f0c4bc4039820a 0x115c1b8403f8012 0x10e47988c1108a)) (q (w 0x242238039119e 0xda01ac035003a 0x2947aa4039801e 0x4a40908306808b) (w 0x40c5b5807502f6 0x36045a585bb014e 0x24001801d036a 0x20ea01ac005006a))) (q (q (w 0xc4548855034a 0x2f8442e40498012 0x8c2025c8571066 0xb4440787510386) (w 0x1ddc0048897049e 0xd9c42240538522 0x13bc0bb8ebd00a6 0x29f40bc80650096)) (q (w 0xa9c3d080010012 0xd414887c30092 0x67c407803280a7 0x86c10f85bd0442) (w 0x11e40a18051192e 0x134c2278ebd0a76 0x24277817704f6 0x1f7414887c3000a)))) (q (q (q (w 0x1e407287b1054e 0x14c42f822b01ae 0x233c14887c30092 0x409d84870056) (w 0x5fc01a801d02fa 0x24c35389628057 0x1644b3817308e2 0x1da40ce81ab0426)) (q (w 0x47409a82d70922 0x40c01e822b035e 0xb40a080010012 0x5fc01a8005003a) (w 0x5dc02288c08067 0x5e4032804b09de 0x2453e800b026a 0x74016817d02fe))) (q (q (w 0x1e8414887c3119e 0xd4000802b054e 0x317c42e40458066 0x5a024c85710b6) (w 0x12427780e50f62 0x1ec4022822b01ae 0xac01988cf01ca 0xd4000800902fa)) (q (w 0xd40048001088e 0x232424388bc802f 0x22a444b8171003e 0x21da00fc0030012) (w 0x121c0b588f502e2 0x5c00e82ef0012 0x198c06e402b806a 0xd4c2738c710062))))) (q (q (q (q (w 0xc14888190056 0x270c15e81830012 0x5c00e82ef01e2 0x44c0048447006a) (w 0x7ea015c035003a 0x40c01e81af016a 0xb601680090006 0xc1bf82c1003d)) (q (w 0x24223800910de 0x90406a86328007 0xd4c00fc44f1bbe 0x241be84ef02ee) (w 0xc614887c3000a 0x121c1a3801f01bd 0x1408680090062 0xb40018447119e))) (q (q (w 0xd400b801d0012 0x601a80010056 0xe51480270029 0x13a00bc0011041) (w 0x5f401f401f8002 0x5c00f817f0522 0x7400480010006 0x545c08976803f)) (q (w 0x5ec04984790102 0x2401c835309ce 0x7c08180e50f7a 0x400e8003002e) (w 0x3c021401f8012 0x244678003002a 0x7c000801d002e 0x32dc05f400391e6)))) (q (q (q (w 0x236c47a889f01e2 0x7645ca80410582 0xc000804f054a 0xe00b801d000a) (w 0x3ef439388fd024d 0x203c3a882210582 0x400b82570492 0xa443bb8005003a)) (q (w 0x2422380210006 0x1e12004c89f0002 0xa940ec81b51b7a 0xc00080050012) (w 0xe0cc8001803a 0xcac3f082750a89 0x1600086bf19ee 0x2004c2650001))) (q (q (w 0x534000400f8cba 0x5e0a48000802b 0x200ec31b0001 0x514000401f8272) (w 0x9e19380008043 0x2015c6b90001 0xc8c000402d8656 0xce23280008063)) (q (w 0x201ac1e50001 0x634000403983d6 0xfe3748000807b 0x2020c5650001) (w 0x27640004043837e 0x13e6ee8000808b 0x2028ce810001 0x3da400040539746)))))) (q (q (q (q (q (w 0x15e6b0800080ab 0x202cc1f90001 0x3b14000405b9476 0x18630e800080bf) (w 0x2031c2070001 0x85c00040679442 0x1b6758800080d3 0x2037c3890001)) (q (w 0xe140004075883a 0x1e630f800080ef 0x203dc2b70001 0x2ea4000407d84d6) (w 0x22667b80008103 0x2045cd9d0001 0x364000408d8f12 0x2461a48000811f))) (q (q (w 0x2043c0870001 0x4400040938372 0xee01d80008023 0x204ac9f90001) (w 0x46400040978162 0x13e0278c6a8003 0x234007849d00dd 0x1dc0ce8237141a)) (q (w 0x1a203bc039006a 0xda04cc2ed0352 0x20c027409b8eba 0xcc02080890016) (w 0x23c5c38a508083 0x6741718068809f 0x1a604c8035042a 0x20e01a80970119)))) (q (q (q (w 0x27b204bc5430625 0x391401280230086 0x17c03c80850b0a 0x61c4bc4025810e) (w 0x2cc47a4043830a 0x4c30688db11e6 0xa443e188cf0006 0x17c0128087088e)) (q (w 0x39cc00683028027 0x3c717820f0442 0x35c00d88b100de 0x13402089ed00ee) (w 0x165c0198087119e 0x11a006c013002a 0x3e47988b114f2 0x35c00080591575))) (q (q (w 0x1b2424e8f290402 0x62c22380330006 0x165c04388cf001a 0x24aa006c013002a) (w 0x27b40038597003a 0x21c04285850046 0x3403c8b671c8a 0x9a003c0130066)) (q (w 0x1354128842d040a 0x39cc34b80d706da 0x233c03f820f02f2 0x5604380e50f62) (w 0x111c019800f119d 0x1c0098087111a 0x43c17f400f8076 0x3a4046401b89da))))) (q (q (q (q (w 0xcb400d88f2803b 0x4c01980150122 0x1f0c46780430eee 0x21c223800f0522) (w 0x9ea009c00d000e 0x15b45f181831ce6 0x233c4468013003e 0x3400782910f86)) (q (w 0x1e0438007088e 0x3607f807f02f1 0x25c437400f806e 0x8ec03d4013917a) (w 0x1c410f821d0322 0x4c22a88ef0102 0xfc22388cf06f6 0x2c07f807f0366))) (q (q (w 0x49400f80170042 0x26c02e8087001e 0x1612003c00700be 0x1e44f68e450046) (w 0x48a005c087010a 0x2ac24f84bb03b6 0x7742f0824c801f 0x14c0ce80b90236)) (q (w 0x5658f817900ca 0x2e743318f091e6d 0x6e46080eb033a 0x3c00a82510012) (w 0x23410a8211163e 0x1c2238087006a 0x260bc807300ca 0x22403a82510035)))) (q (q (q (w 0xd4c2738009005a 0x1e8c467800702fa 0x17c005844701ca 0x1cc032802b010e) (w 0x13bc00c400982f2 0x194039804a801f 0x3943d181790012 0x17c0058447001e)) (q (w 0xb2004c087119e 0x35c69f8049003a 0x1ec401580930012 0x2c223800f01ca) (w 0x2604388cf00be 0x2c7c0ce83e7018d 0x22c200ac08d0422 0x54027822104f2))) (q (q (w 0x3cdc75f808f0a62 0x2f8c27382ad089e 0x12c0c2817d01ce 0x5e4032807311ea) (w 0x3c07287a3000e 0x233c02f800b088e 0x342a004c009010e 0x124074808d12ea)) (q (w 0x233c007800901ae 0x111c04380e50f62 0x2601e805f0016 0x35c01e800f0091) (w 0x1ec403f820f02f2 0x2c22380e50012 0x2602f8087119e 0x115c42d81831081))))))) (q (q (q (q (w 0xc5f182ad0626 0x17c4678013001e 0x111c004801f024a 0x2601e8087004a) (w 0xe40348a7d0001 0x1b402c80948003 0x603180010116 0xc415982db14ed)) (q (w 0x20c03680670392 0x12a44f6800314fa 0x165c03e80850eba 0x21c00480070002) (w 0xe403481aa8017 0x4e02d8126801f 0xbbc1ac802f1155 0xc419680130582))) (q (q (w 0x402e8087012a 0xcb41e74015801e 0x14403682210062 0x66223805d00b2) (w 0x3c00c800d0029 0x2400584470006 0x1d741ff400b800e 0x2aec10d400d810e)) (q (w 0x111c45883190442 0x8400b805d001a 0x8400980830582 0x24000800b002e) (w 0xb2c1624001800e 0x23cc45888f51e52 0x2b45dc4007911a 0xa7c5e38131008a)))) (q (q (q (w 0x3d2411a8d030e6a 0x454030819d171e 0x434001803d1b02 0x2a8402240098002) (w 0x912005c08513da 0x8400b8001006a 0x5fc79b8028801b 0x233c41680e512f6)) (q (w 0x152007c005010e 0x3c035401380e6 0x2c001882d000a 0x4c0cd8035001a) (w 0xf400080870022 0x65c10680568007 0x3e001819b0012 0x1a9442f80070361))) (q (q (w 0x223447a88db0cca 0x2c03a88cf000a 0x4401a88f30336 0x34004800f010e) (w 0x21c00080110336 0x103a001c03d0006 0x4401a8a15010a 0x400181b5010e)) (w 0x7a 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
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
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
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
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1856 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2071 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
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
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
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
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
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
  intro h53 h59 h61 h79 h80 h87 h95 h112 h117 h119 h123 h128
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u23 := (R u87 Z1129 87)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z4007 u53 53) u117 117)
  have u81 := (R (R Z4008 u53 53) u117 117)
  have u33 := (R (R Z4093 u53 53) u117 117)
  have u97 := (R (R Z4094 u53 53) u117 117)
  have u48 := (R (R (R Z4136 u53 53) u112 112) u117 117)
  have u50 := (R (R Z4143 u53 53) u117 117)
  have u114 := (R (R Z4144 u53 53) u117 117)
  have good : Claims4 f s2457762 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3847,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u82 Z1109 82),Z1893,(R (R Z2801 u114 114) u117 117)⟩,⟨⟨(R u79 Z344 79),Z4034,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u18 Z1299 18),Z2071,Z2998⟩,⟨⟨(R u79 Z556 79),Z4167,(R u79 Z556 79),(R u79 Z556 79)⟩,Z1443,Z2253,(R u63 (R u48 Z3270 48) 63)⟩,⟨(R u80 (R u79 Z806 79) 80),(R Z1631 u16 16),(R u127 (R u79 Z2428 79) 127),Z3619⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3878,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1182,(R u98 Z1937 98),Z2881⟩,⟨⟨(R u1 Z421 1),Z4061,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1343,(R Z2112 u97 97),Z3111⟩,⟨(R u80 Z610 80),Z1493,Z2303,Z3337⟩,⟨Z926,Z1752,Z2601,Z3684⟩⟩,⟨⟨⟨Z218,Z3908,Z218,Z218⟩,(R u87 Z1218 87),Z1988,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z472,(R (R Z4109 u53 53) u117 117),Z472,Z472⟩,Z1394,(R u98 Z2157 98),(R Z3175 u117 117)⟩,⟨Z652,Z1520,(R u48 Z2332 48),Z3452⟩,⟨(R u18 Z974 18),(R Z1795 u97 97),Z2653,Z3756⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3936,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1264,(R u48 Z2031 48),(R Z2964 u123 123)⟩,⟨⟨Z522,Z4131,Z522,Z522⟩,Z1423,(R Z2219 u123 123),(R Z3227 u128 128)⟩,⟨(R Z697 u16 16),Z1546,(R Z2377 u112 112),Z3572⟩,⟨(R (R (R Z1045 u17 17) u23 23) u53 53),(R u98 Z1829 98),Z2691,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3858,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1120 82),(R u34 Z1906 34),(R u63 Z2814 63)⟩,⟨⟨Z365,Z4040,Z365,Z365⟩,(R u82 Z1316 82),Z2083,Z3007⟩,⟨Z565,Z1447,Z2265,(R u63 (R u48 Z3274 48) 63)⟩,⟨(R u80 Z814 80),(R u80 Z1646 80),(R u48 (R Z2458 u16 16) 48),Z3637⟩⟩,⟨⟨⟨Z146,Z3882,Z146,Z146⟩,Z1200,(R u98 Z1944 98),Z2898⟩,⟨⟨(R u65 Z440 65),Z4067,(R u65 Z440 65),(R u65 Z440 65)⟩,(R Z1364 u59 59),(R u34 Z2119 34),(R (R Z3118 u123 123) u128 128)⟩,⟨Z625,(R Z1497 u95 95),Z2315,Z3361⟩,⟨(R u87 Z948 87),Z1764,(R Z2619 u59 59),Z3716⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3915,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1226,(R Z2008 u119 119),Z2946⟩,⟨⟨Z491,Z4113,Z491,Z491⟩,Z1400,(R u98 Z2163 98),(R Z3199 u61 61)⟩,⟨(R u79 Z658 79),Z1530,(R u48 Z2342 48),Z3489⟩,⟨(R u18 Z986 18),(R u34 Z1800 34),Z2664,Z3761⟩⟩,⟨⟨⟨Z307,Z3944,Z307,Z307⟩,Z1273,Z2044,Z2969⟩,⟨⟨(R u79 Z539 79),Z4155,(R u79 Z539 79),(R u79 Z539 79)⟩,Z1427,(R u48 Z2224 48),(R u63 Z3236 63)⟩,⟨(R u80 (R u79 Z751 79) 80),Z1550,Z2382,Z3582⟩,⟨Z1057,(R u98 Z1839 98),(R Z2697 u114 114),Z3816⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3863,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u87 Z1158 87),(R u34 Z1916 34),Z2863⟩,⟨⟨Z395,Z4048,Z395,Z395⟩,(R u82 Z1325 82),Z2094,(R Z3016 u114 114)⟩,⟨(R Z590 u16 16),(R Z1473 u61 61),(R Z2272 u112 112),Z3320⟩,⟨(R (R u80 Z829 80) u112 112),(R u34 Z1723 34),Z2488,Z3651⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3886,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u87 Z1210 87),Z1958,(R (R Z2907 u119 119) u128 128)⟩,⟨⟨(R u65 Z447 65),(R (R Z4074 u53 53) u117 117),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1370,(R u34 Z2131 34),(R (R Z3122 u123 123) u128 128)⟩,⟨Z638,Z1502,Z2323,Z3412⟩,⟨Z952,Z1777,Z2636,Z3722⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3923,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1235,(R u48 Z2013 48),Z2956⟩,⟨⟨(R Z509 u66 66),Z4120,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1406,Z2192,Z3210⟩,⟨Z664,Z1535,Z2361,Z3496⟩,⟨(R u82 Z1000 82),(R u34 Z1811 34),(R Z2671 u50 50),Z3765⟩⟩,⟨⟨⟨(R u87 Z332 87),Z3950,(R u87 Z332 87),(R u87 Z332 87)⟩,(R Z1282 u81 81),(R Z2059 u112 112),Z2984⟩,⟨⟨(R u79 Z544 79),(R (R Z4159 u53 53) u117 117),(R u79 Z544 79),(R u79 Z544 79)⟩,Z1432,Z2231,(R u63 (R (R Z3247 u59 59) u61 61) 63)⟩,⟨(R u80 (R u79 Z757 79) 80),(R u63 Z1560 63),(R u63 Z2394 63),Z3595⟩,⟨(R u18 Z1077 18),Z1854,Z2768,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3873,(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R (R u87 Z1177 87) u95 95) u119 119),(R u34 Z1924 34),Z2872⟩,⟨⟨Z402,Z4054,Z402,Z402⟩,(R u82 Z1332 82),Z2103,(R Z3092 u59 59)⟩,⟨(R u80 Z598 80),Z1482,Z2281,Z3327⟩,⟨(R u82 Z907 82),(R u98 Z1739 98),(R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117),Z3675⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3902,(R u1 Z201 1),(R u1 Z201 1)⟩,(R u87 Z1214 87),Z1979,Z2912⟩,⟨⟨Z455,Z4078,Z455,Z455⟩,(R (R Z1389 u95 95) u123 123),(R u98 Z2148 98),(R u127 Z3154 127)⟩,⟨(R u79 Z647 79),Z1513,Z2328,Z3437⟩,⟨Z963,Z1790,(R (R Z2645 u119 119) u123 123),Z3737⟩⟩,⟨⟨⟨Z262,Z3929,Z262,Z262⟩,Z1248,Z2021,(R Z2960 u123 123)⟩,⟨⟨Z515,Z4127,Z515,Z515⟩,Z1413,Z2200,Z3222⟩,⟨(R Z692 u16 16),Z1540,Z2365,Z3521⟩,⟨(R u82 Z1011 82),Z1824,Z2680,Z3784⟩⟩,⟨⟨⟨(R u87 (R u79 Z340 79) 87),Z3957,(R u87 (R u79 Z340 79) 87),(R u87 (R u79 Z340 79) 87)⟩,(R Z1287 u81 81),Z2064,Z2992⟩,⟨⟨(R u79 Z550 79),Z4163,(R u79 Z550 79),(R u79 Z550 79)⟩,Z1439,(R u48 Z2240 48),(R u63 Z3266 63)⟩,⟨(R u79 Z765 79),Z1617,(R u127 Z2422 127),Z3615⟩,⟨(R u18 Z1094 18),(R (R Z1877 u33 33) u53 53),Z2793,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3848,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R u82 Z1113 82),(R (R Z1901 u97 97) u117 117),(R (R Z2802 u114 114) u117 117)⟩,⟨⟨(R u87 Z345 87),Z4035,(R u87 Z345 87),(R u87 Z345 87)⟩,(R u18 Z1302 18),Z2074,Z3001⟩,⟨(R u79 Z557 79),Z1444,Z2257,(R u63 Z3271 63)⟩,⟨(R u80 (R u79 Z808 79) 80),(R Z1632 u16 16),(R u48 Z2446 48),Z3620⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3879,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1196,(R u98 Z1938 98),Z2883⟩,⟨⟨(R u1 Z423 1),Z4062,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1346,(R Z2114 u97 97),Z3112⟩,⟨Z615,(R Z1494 u95 95),Z2307,Z3339⟩,⟨Z937,Z1754,Z2606,Z3686⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3912,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1223,Z1989,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R Z483 u2 2),Z4110,(R Z483 u2 2),(R Z483 u2 2)⟩,Z1395,(R u98 Z2158 98),Z3177⟩,⟨Z653,Z1527,(R u48 Z2333 48),Z3456⟩,⟨(R u18 Z981 18),(R Z1796 u97 97),Z2654,Z3758⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3937,(R Z299 u66 66),(R Z299 u66 66)⟩,Z1265,Z2040,Z2965⟩,⟨⟨Z528,Z4132,Z528,Z528⟩,Z1424,(R Z2221 u123 123),(R Z3229 u128 128)⟩,⟨(R u80 Z701 80),Z1547,(R Z2378 u112 112),Z3575⟩,⟨(R (R (R Z1046 u17 17) u23 23) u53 53),(R u98 Z1836 98),Z2693,Z3799⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3859,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R u82 Z1121 82),(R u34 Z1910 34),(R u63 Z2823 63)⟩,⟨⟨(R Z378 u16 16),Z4044,(R Z378 u16 16),(R Z378 u16 16)⟩,(R u82 Z1319 82),(R Z2089 u33 33),(R Z3012 u114 114)⟩,⟨Z581,(R Z1469 u61 61),Z2269,Z3317⟩,⟨(R u80 Z815 80),(R u80 Z1649 80),(R u48 (R Z2459 u16 16) 48),Z3639⟩⟩,⟨⟨⟨Z158,Z3883,Z158,Z158⟩,Z1201,(R u98 Z1948 98),Z2901⟩,⟨⟨(R u65 Z441 65),Z4068,(R u65 Z441 65),(R u65 Z441 65)⟩,(R Z1366 u59 59),(R u34 Z2122 34),(R (R Z3119 u123 123) u128 128)⟩,⟨Z627,(R Z1499 u95 95),Z2319,Z3392⟩,⟨(R u87 Z949 87),Z1765,(R Z2620 u59 59),Z3718⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3916,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1227,(R Z2009 u119 119),Z2947⟩,⟨⟨Z498,Z4114,Z498,Z498⟩,Z1401,Z2166,(R Z3200 u61 61)⟩,⟨(R u79 Z659 79),Z1532,(R u48 Z2343 48),Z3491⟩,⟨(R u82 Z997 82),(R u34 Z1801 34),Z2665,Z3762⟩⟩,⟨⟨⟨(R u87 Z329 87),Z3945,(R u87 Z329 87),(R u87 Z329 87)⟩,Z1274,Z2047,Z2971⟩,⟨⟨Z541,Z4156,Z541,Z541⟩,Z1428,(R u48 Z2228 48),(R u63 Z3244 63)⟩,⟨(R u80 (R u79 Z752 79) 80),Z1551,(R u63 (R u48 Z2385 48) 63),Z3589⟩,⟨(R u87 Z1063 87),(R u98 Z1841 98),(R Z2699 u114 114),Z3817⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3864,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u87 Z1161 87),(R u34 Z1917 34),Z2865⟩,⟨⟨(R u80 Z396 80),Z4049,(R u80 Z396 80),(R u80 Z396 80)⟩,(R u82 Z1328 82),Z2096,(R Z3017 u114 114)⟩,⟨(R Z591 u16 16),Z1478,(R Z2274 u112 112),Z3321⟩,⟨(R u18 Z894 18),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z3654⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3895,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u87 Z1211 87),Z1961,(R (R Z2909 u119 119) u128 128)⟩,⟨⟨(R u65 Z449 65),Z4075,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1375,(R u34 Z2132 34),(R Z3123 u128 128)⟩,⟨(R Z639 u15 15),Z1503,Z2324,Z3417⟩,⟨(R u87 Z960 87),Z1778,(R (R Z2641 u119 119) u123 123),Z3724⟩⟩,⟨⟨⟨Z244,Z3924,Z244,Z244⟩,Z1236,(R u48 Z2016 48),Z2957⟩,⟨⟨(R Z510 u66 66),Z4121,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1407,(R Z2193 u59 59),Z3211⟩,⟨Z669,Z1536,Z2362,Z3498⟩,⟨(R u82 Z1007 82),(R u34 Z1812 34),(R Z2673 u50 50),Z3769⟩⟩,⟨⟨⟨(R u87 (R u79 Z334 79) 87),Z3951,(R u87 (R u79 Z334 79) 87),(R u87 (R u79 Z334 79) 87)⟩,(R Z1283 u81 81),(R Z2061 u112 112),(R Z2989 u50 50)⟩,⟨⟨(R u79 Z545 79),(R (R Z4160 u53 53) u117 117),(R u79 Z545 79),(R u79 Z545 79)⟩,Z1433,Z2233,(R u127 Z3255 127)⟩,⟨(R u80 (R u79 Z759 79) 80),(R u63 Z1566 63),(R u63 Z2396 63),Z3596⟩,⟨(R u18 Z1087 18),Z1856,Z2773,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z3874,(R u65 Z125 65),(R u65 Z125 65)⟩,(R (R (R u87 Z1179 87) u95 95) u119 119),Z1929,Z2875⟩,⟨⟨Z406,Z4055,Z406,Z406⟩,Z1337,Z2106,(R Z3093 u59 59)⟩,⟨(R u80 Z602 80),Z1490,(R Z2297 u61 61),Z3328⟩,⟨(R u82 Z910 82),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2594,Z3680⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3903,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u87 Z1215 87),Z1982,Z2920⟩,⟨⟨Z459,Z4103,Z459,Z459⟩,(R (R Z1390 u95 95) u123 123),(R u98 Z2151 98),(R u127 Z3162 127)⟩,⟨(R u79 Z648 79),Z1515,Z2329,Z3439⟩,⟨(R Z967 u81 81),Z1791,(R (R Z2646 u119 119) u123 123),Z3738⟩⟩,⟨⟨⟨Z289,Z3930,Z289,Z289⟩,(R Z1256 u17 17),(R u48 Z2025 48),(R Z2961 u123 123)⟩,⟨⟨Z516,(R (R Z4128 u53 53) u117 117),Z516,Z516⟩,Z1414,Z2205,(R Z3224 u128 128)⟩,⟨(R Z693 u16 16),Z1541,Z2374,Z3525⟩,⟨(R u82 Z1012 82),(R u98 Z1826 98),Z2681,Z3787⟩⟩,⟨⟨⟨(R u79 Z341 79),Z3958,(R u79 Z341 79),(R u79 Z341 79)⟩,Z1288,Z2065,Z2994⟩,⟨⟨(R u79 Z551 79),Z4164,(R u79 Z551 79),(R u79 Z551 79)⟩,Z1440,(R u48 Z2241 48),(R u63 (R u48 Z3267 48) 63)⟩,⟨(R (R u79 Z776 79) u95 95),Z1628,(R u127 (R u79 Z2424 79) 127),Z3616⟩,⟨(R u82 Z1103 82),Z1880,Z2794,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3849,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1114 82),(R (R Z1903 u97 97) u117 117),(R (R Z2804 u114 114) u117 117)⟩,⟨⟨(R u87 (R u79 Z346 79) 87),Z4038,(R u87 (R u79 Z346 79) 87),(R u87 (R u79 Z346 79) 87)⟩,(R u18 Z1303 18),Z2076,Z3003⟩,⟨Z558,Z1445,Z2258,(R u63 (R u48 Z3272 48) 63)⟩,⟨(R u80 (R u79 Z809 79) 80),Z1643,(R u48 Z2456 48),Z3632⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3880,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1197,(R u98 Z1942 98),Z2884⟩,⟨⟨(R u1 Z424 1),Z4063,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1347,(R Z2115 u97 97),Z3113⟩,⟨Z618,(R Z1495 u95 95),Z2309,Z3341⟩,⟨(R (R Z938 u17 17) u23 23),Z1756,(R Z2615 u59 59),Z3697⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z3913 u53 53) u117 117),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1224,Z1991,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z486,Z4111,Z486,Z486⟩,Z1397,(R u98 Z2160 98),Z3196⟩,⟨(R u79 Z656 79),Z1528,Z2339,Z3458⟩,⟨(R u18 Z983 18),(R Z1798 u97 97),Z2655,Z3759⟩⟩,⟨⟨⟨Z300,Z3938,Z300,Z300⟩,Z1267,Z2041,Z2966⟩,⟨⟨Z532,(R (R Z4153 u53 53) u117 117),Z532,Z532⟩,Z1425,(R Z2222 u123 123),(R u63 Z3234 63)⟩,⟨(R u80 Z709 80),Z1548,(R Z2379 u112 112),Z3578⟩,⟨(R u87 Z1051 87),(R u98 Z1837 98),(R Z2695 u114 114),Z3800⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3860,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1126,(R u34 Z1911 34),Z2859⟩,⟨⟨(R u80 Z384 80),(R (R Z4045 u53 53) u117 117),(R u80 Z384 80),(R u80 Z384 80)⟩,(R u82 Z1322 82),Z2091,(R Z3013 u114 114)⟩,⟨(R Z587 u16 16),(R Z1470 u61 61),(R Z2270 u112 112),Z3318⟩,⟨(R u80 Z817 80),(R (R Z1654 u95 95) u128 128),(R u48 (R Z2460 u16 16) 48),Z3641⟩⟩,⟨⟨⟨Z159,Z3884,Z159,Z159⟩,Z1202,(R u98 Z1949 98),Z2904⟩,⟨⟨(R u65 Z443 65),Z4069,(R u65 Z443 65),(R u65 Z443 65)⟩,(R Z1367 u59 59),(R u34 Z2125 34),(R (R Z3120 u123 123) u128 128)⟩,⟨Z628,Z1500,Z2320,Z3397⟩,⟨(R u87 Z950 87),Z1766,Z2624,Z3719⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3917,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1228,(R Z2010 u119 119),Z2948⟩,⟨⟨Z501,Z4118,Z501,Z501⟩,Z1402,Z2170,(R Z3201 u61 61)⟩,⟨(R u79 Z660 79),Z1533,(R u48 Z2344 48),Z3493⟩,⟨(R u82 Z998 82),(R u34 Z1802 34),Z2666,Z3763⟩⟩,⟨⟨⟨Z330,Z3946,Z330,Z330⟩,Z1277,Z2053,Z2977⟩,⟨⟨Z542,Z4157,Z542,Z542⟩,Z1429,(R u48 Z2229 48),(R u63 Z3245 63)⟩,⟨(R u80 (R u79 Z754 79) 80),Z1552,(R u63 (R u48 Z2388 48) 63),Z3591⟩,⟨(R (R Z1074 u81 81) u117 117),Z1850,Z2753,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3866,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u87 Z1167 87),(R u34 Z1918 34),Z2866⟩,⟨⟨(R u80 Z397 80),Z4050,(R u80 Z397 80),(R u80 Z397 80)⟩,(R u82 Z1329 82),Z2100,Z3071⟩,⟨(R u80 Z592 80),Z1480,(R Z2275 u112 112),Z3324⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z1735 98),(R (R (R (R Z2513 u17 17) u33 33) u50 50) u53 53),Z3661⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3896,(R Z193 u66 66),(R Z193 u66 66)⟩,(R u87 Z1212 87),Z1964,(R (R Z2910 u119 119) u128 128)⟩,⟨⟨(R u65 Z450 65),Z4076,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1381,(R u34 Z2134 34),(R u127 Z3151 127)⟩,⟨(R u79 Z645 79),Z1504,Z2325,Z3424⟩,⟨(R u87 Z961 87),Z1780,(R (R Z2642 u119 119) u123 123),Z3733⟩⟩,⟨⟨⟨Z249,Z3925,Z249,Z249⟩,Z1242,(R u48 Z2019 48),Z2958⟩,⟨⟨(R Z511 u66 66),Z4122,(R Z511 u66 66),(R Z511 u66 66)⟩,Z1410,(R Z2195 u59 59),Z3212⟩,⟨Z671,Z1538,Z2363,Z3506⟩,⟨(R u82 Z1009 82),(R u34 Z1813 34),Z2678,Z3773⟩⟩,⟨⟨⟨(R u79 Z335 79),Z3955,(R u79 Z335 79),(R u79 Z335 79)⟩,(R Z1285 u81 81),(R Z2062 u112 112),(R Z2990 u50 50)⟩,⟨⟨Z546,(R (R Z4161 u53 53) u117 117),Z546,Z546⟩,Z1436,(R u48 Z2235 48),(R (R u127 (R (R (R Z3263 u95 95) u119 119) u123 123) 127) u128 128)⟩,⟨(R u79 Z761 79),Z1606,(R u63 Z2399 63),Z3613⟩,⟨(R u18 Z1088 18),Z1867,(R (R Z2776 u50 50) u53 53),Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z3875,(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R (R u87 Z1180 87) u95 95) u119 119),(R u98 Z1932 98),Z2878⟩,⟨⟨(R u1 Z415 1),Z4059,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1341,Z2109,(R Z3094 u59 59)⟩,⟨(R u80 Z604 80),Z1491,(R Z2299 u61 61),Z3333⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1746,Z2597,Z3682⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3906,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u87 Z1216 87),Z1983,Z2922⟩,⟨⟨Z460,Z4104,Z460,Z460⟩,(R (R Z1392 u95 95) u123 123),(R u98 Z2152 98),(R u127 Z3163 127)⟩,⟨Z650,Z1516,(R u48 Z2330 48),Z3445⟩,⟨Z970,Z1792,Z2647,Z3739⟩⟩,⟨⟨⟨Z293,Z3934,Z293,Z293⟩,(R Z1259 u17 17),(R u48 Z2028 48),(R Z2962 u123 123)⟩,⟨⟨Z520,Z4129,Z520,Z520⟩,Z1415,Z2211,(R Z3225 u128 128)⟩,⟨(R Z694 u16 16),Z1542,Z2375,Z3546⟩,⟨Z1021,(R u98 Z1827 98),Z2682,Z3789⟩⟩,⟨⟨⟨(R u87 Z342 87),Z3959,(R u87 Z342 87),(R u87 Z342 87)⟩,(R u18 Z1290 18),Z2068,Z2995⟩,⟨⟨Z554,Z4165,Z554,Z554⟩,Z1441,(R u48 Z2242 48),(R u63 Z3268 63)⟩,⟨(R u80 (R u79 Z804 79) 80),(R Z1629 u16 16),(R u127 Z2425 127),Z3617⟩,⟨(R u82 Z1107 82),Z1882,Z2795,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3854,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1115 82),Z1905,(R u63 Z2811 63)⟩,⟨⟨Z353,Z4039,Z353,Z353⟩,(R u18 Z1306 18),Z2077,Z3004⟩,⟨Z562,Z1446,Z2259,(R u63 Z3273 63)⟩,⟨(R u80 (R u79 Z811 79) 80),(R u80 Z1644 80),(R u48 (R Z2457 u16 16) 48),Z3635⟩⟩,⟨⟨⟨Z139,Z3881,Z139,Z139⟩,Z1199,(R u98 Z1943 98),Z2897⟩,⟨⟨(R u65 Z434 65),Z4064,(R u65 Z434 65),(R u65 Z434 65)⟩,(R Z1363 u59 59),(R Z2116 u97 97),Z3117⟩,⟨Z624,(R Z1496 u95 95),Z2311,Z3343⟩,⟨(R (R Z940 u17 17) u23 23),Z1763,(R Z2616 u59 59),Z3706⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3914,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1225,(R Z2005 u119 119),Z2945⟩,⟨⟨Z488,Z4112,Z488,Z488⟩,Z1399,(R u98 Z2161 98),(R Z3198 u61 61)⟩,⟨(R u79 Z657 79),Z1529,(R u48 Z2341 48),Z3488⟩,⟨(R u18 Z985 18),Z1799,Z2656,Z3760⟩⟩,⟨⟨⟨Z304,Z3939,Z304,Z304⟩,Z1268,Z2043,Z2968⟩,⟨⟨(R Z533 u15 15),Z4154,(R Z533 u15 15),(R Z533 u15 15)⟩,Z1426,Z2223,(R u63 Z3235 63)⟩,⟨Z722,Z1549,(R Z2381 u112 112),Z3579⟩,⟨(R u87 Z1052 87),(R u98 Z1838 98),(R Z2696 u114 114),Z3813⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3861,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u87 Z1156 87),(R u34 Z1912 34),Z2862⟩,⟨⟨(R u80 Z388 80),Z4046,(R u80 Z388 80),(R u80 Z388 80)⟩,(R u82 Z1323 82),Z2093,(R Z3015 u114 114)⟩,⟨(R Z588 u16 16),(R Z1471 u61 61),(R Z2271 u112 112),Z3319⟩,⟨(R u80 Z820 80),(R u34 Z1719 34),(R u48 (R Z2461 u16 16) 48),Z3642⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3885,(R Z188 u66 66),(R Z188 u66 66)⟩,(R Z1203 u23 23),(R u98 Z1950 98),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨(R u65 Z446 65),Z4073,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1369,(R u34 Z2128 34),(R Z3121 u123 123)⟩,⟨Z637,Z1501,Z2322,Z3399⟩,⟨Z951,(R Z1769 u33 33),Z2630,Z3721⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3918,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1234,Z2011,Z2955⟩,⟨⟨Z504,(R (R Z4119 u53 53) u117 117),Z504,Z504⟩,Z1404,(R Z2191 u59 59),Z3208⟩,⟨Z663,Z1534,(R u48 Z2345 48),Z3495⟩,⟨(R u82 Z999 82),(R u34 Z1810 34),(R Z2670 u50 50),Z3764⟩⟩,⟨⟨⟨(R u79 Z331 79),Z3949,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1280,Z2056,Z2978⟩,⟨⟨(R u79 Z543 79),(R (R Z4158 u53 53) u117 117),(R u79 Z543 79),(R u79 Z543 79)⟩,Z1430,(R u48 Z2230 48),(R u63 Z3246 63)⟩,⟨(R u80 (R u79 Z755 79) 80),(R u63 Z1557 63),(R u63 (R u48 Z2390 48) 63),Z3593⟩,⟨Z1076,Z1852,Z2767,Z3828⟩⟩⟩,⟨⟨⟨⟨Z113,Z3868,Z113,Z113⟩,(R (R u87 Z1176 87) u95 95),(R u34 Z1922 34),Z2869⟩,⟨⟨(R u80 Z399 80),Z4053,(R u80 Z399 80),(R u80 Z399 80)⟩,(R u82 Z1331 82),Z2102,Z3087⟩,⟨(R u80 Z597 80),Z1481,Z2276,Z3325⟩,⟨(R u82 Z906 82),(R u98 Z1736 98),(R (R (R (R Z2537 u81 81) u97 97) u114 114) u117 117),Z3670⟩⟩,⟨⟨⟨Z194,Z3901,Z194,Z194⟩,(R u87 Z1213 87),Z1970,(R Z2911 u128 128)⟩,⟨⟨(R u65 Z452 65),Z4077,(R u65 Z452 65),(R u65 Z452 65)⟩,(R Z1388 u95 95),(R u98 Z2145 98),(R u127 Z3153 127)⟩,⟨(R u79 Z646 79),Z1510,Z2326,Z3432⟩,⟨(R u87 Z962 87),Z1789,(R Z2643 u119 119),Z3735⟩⟩,⟨⟨⟨Z261,Z3928,Z261,Z261⟩,Z1247,(R u48 Z2020 48),(R Z2959 u123 123)⟩,⟨⟨Z512,Z4123,Z512,Z512⟩,Z1412,(R Z2196 u59 59),Z3221⟩,⟨Z677,Z1539,Z2364,Z3517⟩,⟨(R u82 Z1010 82),(R u34 Z1815 34),Z2679,Z3774⟩⟩,⟨⟨⟨(R u87 Z336 87),(R (R Z3956 u53 53) u117 117),(R u87 Z336 87),(R u87 Z336 87)⟩,(R Z1286 u81 81),(R Z2063 u112 112),(R Z2991 u50 50)⟩,⟨⟨Z548,Z4162,Z548,Z548⟩,Z1438,(R u48 Z2236 48),(R u63 Z3265 63)⟩,⟨(R u79 Z763 79),Z1607,(R u127 Z2420 127),Z3614⟩,⟨(R u18 Z1089 18),(R (R Z1875 u33 33) u53 53),(R (R Z2778 u50 50) u53 53),Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z3876,(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R (R u87 Z1181 87) u95 95) u119 119),(R u98 Z1936 98),Z2880⟩,⟨⟨(R u1 Z417 1),(R (R Z4060 u53 53) u117 117),(R u1 Z417 1),(R u1 Z417 1)⟩,Z1342,(R Z2111 u97 97),(R Z3096 u59 59)⟩,⟨Z607,Z1492,(R Z2300 u61 61),Z3335⟩,⟨Z917,Z1751,Z2600,Z3683⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3907,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u87 Z1217 87),Z1985,(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z471,Z4108,Z471,Z471⟩,(R (R Z1393 u95 95) u123 123),(R u98 Z2154 98),(R u127 Z3166 127)⟩,⟨Z651,Z1519,(R u48 Z2331 48),Z3451⟩,⟨(R u18 Z971 18),(R Z1794 u97 97),Z2652,Z3741⟩⟩,⟨⟨⟨(R Z295 u66 66),(R (R Z3935 u53 53) u117 117),(R Z295 u66 66),(R Z295 u66 66)⟩,Z1262,(R u48 Z2029 48),Z2963⟩,⟨⟨Z521,Z4130,Z521,Z521⟩,Z1421,(R Z2217 u123 123),(R Z3226 u128 128)⟩,⟨(R Z695 u16 16),Z1545,(R Z2376 u112 112),Z3553⟩,⟨Z1023,(R u98 Z1828 98),Z2690,Z3791⟩⟩,⟨⟨⟨(R u87 (R u79 Z343 79) 87),Z3960,(R u87 (R u79 Z343 79) 87),(R u87 (R u79 Z343 79) 87)⟩,(R u18 Z1297 18),Z2070,Z2997⟩,⟨⟨(R u79 Z555 79),Z4166,(R u79 Z555 79),(R u79 Z555 79)⟩,Z1442,Z2252,(R u63 Z3269 63)⟩,⟨(R u80 (R u79 Z805 79) 80),(R Z1630 u16 16),(R u127 (R u79 Z2427 79) 127),Z3618⟩,⟨(R u82 Z1108 82),Z1887,Z2799,Z3841⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
