import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s2574520 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 123158187999296) (lf 90119) (lf 90119)) (lf 96218744414351) (lf 53331750412365) (lf 66528305946681)) (node (lf 113811198713999) (lf 12685058227) (lf 12617996333166321254422) (lf 3424537)) (node (lf 12416393367) (lf 103366643826842) (lf 139103053717661) (lf 3490139)) (node (lf 10847144912192706764806) (lf 12027736546106405347334) (lf 1639378441399271468) (lf 133050571571216))) (node (node (node (lf 13355835527) (lf 126458467762266) (lf 13355835527) (lf 13355835527)) (lf 62126769446953) (lf 132505178595529) (lf 68727329366077)) (node (lf 5570207763) (lf 101717107957911) (lf 136904298930389) (lf 3359023)) (node (lf 120409073885339) (lf 106115557187757) (lf 12987084341976450695256) (lf 3506535)) (node (lf 7046897705) (lf 99135754527527676485877768) (lf 132507057856689) (lf 138548666662936))) (node (node (node (lf 1138699) (lf 138553901154406) (lf 1138699) (lf 1138699)) (lf 132503030800529) (lf 50033483997203) (lf 210015311609918)) (node (lf 46731190542357) (lf 35737953542169) (lf 121510733439131) (lf 3522875)) (node (lf 14832345243) (lf 9298023808193998979228) (lf 1612345848116068390) (lf 3342709)) (node (lf 96218878664843) (lf 120410416439435) (lf 16443662515) (lf 105564793733166))) (node (node (lf 918828891648401546) (lf 102816485367955) (lf 7852466261) (lf 3293443)) (node (lf 100615582834835) (lf 106115288604825) (lf 68725987057749) (lf 3162443)) (node (lf 1843345) (lf 11806492703664571351088) (lf 13282196222757367775272) (lf 3441023)) (node (lf 15906218155) (lf 15906513101) (lf 139104933028053) (lf 1490998)))) (node (node (node (node (lf 1204363) (lf 133053792796736) (lf 1204363) (lf 1204363)) (lf 96768768688270) (lf 44535523123217) (lf 13872528070710125068344)) (node (lf 11745222791) (lf 12685058197) (lf 1777753) (lf 3490077)) (node (lf 7969822186296669536392) (lf 1548349) (lf 9298167940976811278492) (lf 3375457)) (node (lf 100616656707719) (lf 126457663258823) (lf 139104127393965) (lf 95667712540696))) (node (node (node (lf 7305658333200028598407) (lf 136354072559706) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 97318524526737) (lf 132505178595473) (lf 14020102025498287898684)) (node (lf 10403094675) (lf 12282388647) (lf 123709622395033) (lf 3522863)) (node (lf 14698111115) (lf 139100906021045) (lf 15101305041) (lf 3244397)) (node (lf 12416589993) (lf 13490512009) (lf 132506990739632) (lf 105563585773596))) (node (node (node (lf 80396297311661228071944203) (lf 2064508) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 8855301943827497320592) (lf 63228026183699) (lf 8658034801)) (node (lf 954848893111279762) (lf 66524816023577) (lf 990912328639266970) (lf 3408193)) (node (lf 1269903) (lf 4228341815) (lf 15503777959) (lf 3424633)) (node (lf 95669055742090) (lf 6241755211) (lf 66528306159701) (lf 126455514972206))) (node (node (lf 43431850270727) (lf 133603213598867) (lf 14832804051) (lf 3449251)) (node (lf 12282159251) (lf 9150449853405299277976) (lf 68725987057693) (lf 3457359)) (node (lf 15100780689) (lf 12953526449) (lf 136905372803273) (lf 83572547584016)) (node (lf 1433647) (lf 12322848423588720623630) (lf 1117027414004367540) (lf 105565599039546)))) (node (node (node (node (lf 1543626759) (lf 123159127523406) (lf 1543626759) (lf 1543626759)) (lf 35737416622125) (lf 62128917192781) (lf 16712114361)) (node (lf 7600842263877932630150) (lf 1499191) (lf 8120967257) (lf 3227941)) (node (lf 50031738724379) (lf 68723839311931) (lf 6510338127) (lf 3490145)) (node (lf 819750800968704134) (lf 1646665) (lf 62129722695729) (lf 113259898847256))) (node (node (node (lf 40133852274697) (lf 131956428636256) (lf 40133852274697) (lf 40133852274697)) (lf 132503030849705) (lf 132505178546321) (lf 139104127525053)) (node (lf 14161207443) (lf 1515577) (lf 1117012018828214424) (lf 3408183)) (node (lf 8043618171440365453450) (lf 106115557138589) (lf 23757471843) (lf 3457393)) (node (lf 15637749897) (lf 15638143177) (lf 1990771) (lf 126454307012636))) (node (node (node (lf 11476787339) (lf 136355683172466) (lf 11476787339) (lf 11476787339)) (lf 63225610018867) (lf 133055538430163) (lf 8657969217)) (node (lf 1677910035) (lf 106115288719529) (lf 120410617757850) (lf 3522881)) (node (lf 1286297) (lf 1581121) (lf 62129454243913) (lf 3187075)) (node (lf 3020251149) (lf 5436448781) (lf 68727597867061) (lf 136351119769646))) (node (node (lf 9731956875) (lf 1482805) (lf 16443449557) (lf 3383707)) (node (lf 31337759301653) (lf 11584834534455804051482) (lf 123709890977997) (lf 3408215)) (node (lf 160532187676712) (lf 1745097) (lf 1117024664621465768) (lf 102264245534736)) (node (lf 34637770711055) (lf 114912858267791) (lf 2040039) (lf 126456320278586)))) (node (node (node (node (lf 11208302727) (lf 133054732320846) (lf 11208302727) (lf 11208302727)) (lf 62125695688721) (lf 123709085573325) (lf 136905641238745)) (node (lf 10035389090457605750792) (lf 11437260579666835947542) (lf 53332287332377) (lf 3162407)) (node (lf 12550643867) (lf 68723839311901) (lf 1843297) (lf 3342691)) (node (lf 1384489) (lf 7047094345) (lf 13577380161132188991536) (lf 1245208))) (node (node (node (lf 756688309946753158) (lf 1884262) (lf 756688309946753158) (lf 756688309946753158)) (lf 106114751766673) (lf 8855446076609772716176) (lf 139104060407996)) (node (lf 7748434236364146507923) (lf 35737953558553) (lf 12765570287955625000986) (lf 3211577)) (node (lf 51131384569877) (lf 139101174472861) (lf 1892455) (lf 3391859)) (node (lf 1342104577880981547) (lf 50033081294923) (lf 1666395641519816754) (lf 136349911810076))) (node (node (lf 13624500363) (lf 11289668611578937106450) (lf 1744981) (lf 3195139)) (node (lf 3691175955) (lf 136901614297241) (lf 68725987057755) (lf 3293509)) (node (lf 1253521) (lf 96718788228421268288241712) (lf 66528037642313) (lf 3416479)) (node (lf 7315267629) (lf 14832738507) (lf 13724936103172250435636) (lf 113261912113206))) (node (node (lf 96216999387271) (lf 4094107701) (lf 6376071251) (lf 3490065)) (node (lf 10330573011789929414664) (lf 103916399583387) (lf 139103053766813) (lf 3539287)) (node (lf 12081004712) (lf 6912811079) (lf 1941613) (lf 123154966773776)) (node (lf 11142112669538808283150) (lf 114363102478478) (lf 1892535) (lf 136351925076026))))) (node (node (node (node (node (lf 141838208024582) (lf 126456722931776) (lf 141838208024582) (lf 141838208024582)) (lf 792729753094504590) (lf 62127843434573) (lf 66527500640313)) (node (lf 11745222795) (lf 16443154611) (lf 1540282755513466902) (lf 3490073)) (node (lf 14563877015) (lf 103366643761306) (lf 139103053652125) (lf 3539291)) (node (lf 100617059377319) (lf 127007486189767) (lf 139104396091597) (lf 136349106503696))) (node (node (node (lf 11208417415) (lf 1785946) (lf 11208417415) (lf 11208417415)) (lf 62125695639569) (lf 114912858284177) (lf 14020102025498824900700)) (node (lf 3422740499) (lf 12416639155) (lf 123709622493337) (lf 3440943)) (node (lf 12550627475) (lf 106115557187741) (lf 12987084341976450695248) (lf 3211625)) (node (lf 11879653543) (lf 14027399367) (lf 132507057660081) (lf 95667980976156))) (node (node (node (lf 2885804043) (lf 1966192) (lf 2885804043) (lf 2885804043)) (lf 132504104607889) (lf 63227623530515) (lf 8658067577)) (node (lf 10182981059645284720658) (lf 66524816023605) (lf 121510733373595) (lf 3162431)) (node (lf 14832607389) (lf 4362592315) (lf 1612345298024710182) (lf 3252619)) (node (lf 102815948431499) (lf 113263389532298) (lf 1099011914909499570) (lf 113261375242286))) (node (node (lf 918828892453707914) (lf 133603213615283) (lf 5973385237) (lf 3326211)) (node (lf 10268893319) (lf 136902151184553) (lf 53332555767837) (lf 3457357)) (node (lf 1843393) (lf 106115557171377) (lf 136905372803303) (lf 3473791)) (node (lf 12685025453) (lf 15906611405) (lf 139104933028021) (lf 131953610063926)))) (node (node (node (node (lf 9799024774) (lf 136352327729216) (lf 9799024774) (lf 9799024774)) (lf 96768768655502) (lf 62128917192783) (lf 13872528070709319761976)) (node (lf 13892706439) (lf 16443220149) (lf 6510288981) (lf 3522845)) (node (lf 1269787) (lf 35738222026805) (lf 9298167940976408625308) (lf 3408225)) (node (lf 100617059360903) (lf 113263121064070) (lf 131957301805228) (lf 100065759117336))) (node (node (node (lf 1122313) (lf 138553095848026) (lf 1122313) (lf 1122313)) (lf 132503030849709) (lf 132506252353741) (lf 139104664527069)) (node (lf 14161191059) (lf 12282388631) (lf 136903761928345) (lf 3162419)) (node (lf 14698373275) (lf 103916399599773) (lf 15101272273) (lf 3342701)) (node (lf 15637815465) (lf 14564335817) (lf 132506990543024) (lf 113260167282716))) (node (node (node (lf 11476770955) (lf 133057014022256) (lf 11476770955) (lf 11476770955)) (lf 8855301943827497287824) (lf 133605361361107) (lf 8658034785)) (node (lf 954862087519248530) (lf 94300641405253634983526424) (lf 120960977617050) (lf 3440961)) (node (lf 1237135) (lf 4228341807) (lf 1044962122311188646) (lf 3449251)) (node (lf 102266125508746) (lf 7315497035) (lf 66528306159669) (lf 1425454))) (node (node (lf 43433863553039) (lf 1089971177462849682) (lf 16443416787) (lf 3482023)) (node (lf 12282159239) (lf 1531963) (lf 68725718556701) (lf 3490127)) (node (lf 15100747921) (lf 106115490054320) (lf 136905372803241) (lf 85771570872336)) (node (lf 26941189349415) (lf 12322848423588720590862) (lf 1135041812513849524) (lf 113262180548666)))) (node (node (node (node (lf 2617368583) (lf 126457662455886) (lf 2617368583) (lf 2617368583)) (lf 35737416622121) (lf 62128917192777) (lf 16712016089)) (node (lf 1187857) (lf 34638441930803) (lf 6510288921) (lf 3260709)) (node (lf 10404224881745549475850) (lf 68723570860061) (lf 778331) (lf 3514795)) (node (lf 1035923583082487942) (lf 5436416071) (lf 62129722499121) (lf 119856968712216))) (node (node (node (lf 9740205152083657170950) (lf 133055940280416) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 106114751783057) (lf 8265082710607389065360) (lf 139104597410012)) (node (lf 12013756563) (lf 35737953558581) (lf 1117015867454455960) (lf 3424567)) (node (lf 1286173) (lf 139101174472885) (lf 1884387) (lf 3482023)) (node (lf 8560118009301034123400) (lf 15638012041) (lf 64329148555347) (lf 1277980))) (node (node (node (lf 13624270987) (lf 138554706460786) (lf 13624270987) (lf 13624270987)) (lf 32439284424723) (lf 119860996235410) (lf 8657838145)) (node (lf 30238247673863) (lf 106115288719513) (lf 1810525) (lf 3547567)) (node (lf 1286289) (lf 35738356260921) (lf 62129454243881) (lf 3219847)) (node (lf 7315234859) (lf 7315628109) (lf 68727329169461) (lf 138550143057966))) (node (node (lf 96216999387275) (lf 3825639475) (lf 16443482325) (lf 3293449)) (node (lf 31337759301641) (lf 11584834533905444192282) (lf 139103322218715) (lf 3424599)) (node (lf 1417385) (lf 1745101) (lf 1080992019110232232) (lf 105562780467216)) (node (lf 11142112670088899674150) (lf 113813078204559) (lf 2039991) (lf 1523770)))) (node (node (node (node (lf 13355786375) (lf 136353267253326) (lf 13355786375) (lf 13355786375)) (lf 62126769446957) (lf 132505178595533) (lf 136905641238713)) (node (lf 14027202705) (lf 11437260579666835849238) (lf 66526963769417) (lf 3162411)) (node (lf 14698127515) (lf 68723570810909) (lf 53332555800657) (lf 3359079)) (node (lf 3825541159) (lf 7047159881) (lf 13577380161132188794928) (lf 131951596797976))) (node (node (node (lf 900803498022609030) (lf 131956831289446) (lf 900803498022609030) (lf 900803498022609030)) (lf 132504104607917) (lf 1728595) (lf 1056863)) (node (lf 1220629) (lf 66524816023607) (lf 12765570287955624935450) (lf 3326265)) (node (lf 10478164998020038606868) (lf 139100905906333) (lf 57731273252903) (lf 3424627)) (node (lf 1342097980676988938) (lf 50033081278475) (lf 1666395641519685682) (lf 138548935098396))) (node (node (lf 15944059559947) (lf 11289920815357093109778) (lf 5973385299) (lf 3219847)) (node (lf 3691175943) (lf 106115288703129) (lf 53332555816989) (lf 3342661)) (node (lf 1581209) (lf 11806492703664705601592) (lf 66528037642281) (lf 3359103)) (node (lf 7315365933) (lf 15906480331) (lf 139104933028083) (lf 119858981978166))) (node (node (lf 113809185431687) (lf 3825639445) (lf 6376071191) (lf 3522833)) (node (lf 10330573028832560988180) (lf 102816351084699) (lf 139103322218709) (lf 3359067)) (node (lf 1368103) (lf 6912860231) (lf 68727060930637) (lf 126453501706256)) (node (lf 97318524510375) (lf 114363102445710) (lf 136355684073654) (lf 138550948364346))))) (node (node (node (node (node (lf 1138823) (lf 1572928) (lf 1138823) (lf 1138823)) (lf 96768768688294) (lf 44535523155985) (lf 13872528070710125199448)) (node (lf 13892706443) (lf 12685090997) (lf 1540282755513368598) (lf 3522841)) (node (lf 10268876937) (lf 846779546229620890) (lf 8265136760400524181660) (lf 3244381)) (node (lf 96218610196615) (lf 113812943986823) (lf 139104396091565) (lf 138548129792016))) (node (node (node (lf 13355901063) (lf 131956025983066) (lf 13355901063) (lf 13355901063)) (lf 62126769446929) (lf 132506252353743) (lf 14020102025498824900668)) (node (lf 5570256915) (lf 12416639143) (lf 136903762026649) (lf 3457327)) (node (lf 14698111123) (lf 139101174472891) (lf 12987084341976450662480) (lf 3309929)) (node (lf 12416524455) (lf 14564270279) (lf 132506789224625) (lf 100066027552796))) (node (node (node (lf 5033287691) (lf 1982578) (lf 5033287691) (lf 5033287691)) (lf 7084346957107568115856) (lf 7718264915) (lf 8658067553)) (node (lf 99516071190675) (lf 66524279119897) (lf 120410684874907) (lf 3350935)) (node (lf 8117414155484147122316) (lf 4362592311) (lf 15638257831) (lf 3375481)) (node (lf 102816082649227) (lf 119860459298954) (lf 2007157) (lf 119858445107246))) (node (node (lf 1171471) (lf 102816619585683) (lf 7852499029) (lf 3350935)) (node (lf 12282175639) (lf 136901614182553) (lf 68725987057741) (lf 3359055)) (node (lf 12953297049) (lf 12953559225) (lf 132506789404873) (lf 3506559)) (node (lf 15906250925) (lf 1695823) (lf 139104664330421) (lf 136351656640566)))) (node (node (node (node (lf 1105927) (lf 138551351017536) (lf 1105927) (lf 1105927)) (lf 96218677297294) (lf 53331750412305) (lf 16712114409)) (node (lf 113811198697607) (lf 16443154581) (lf 5973385241) (lf 3178789)) (node (lf 50029725442067) (lf 35738222026797) (lf 6510338139) (lf 3440993)) (node (lf 127005875364007) (lf 126457260597382) (lf 138554371571884) (lf 102264782405656))) (node (node (node (lf 13745036271623) (lf 126458870415456) (lf 13745036271623) (lf 13745036271623)) (lf 106114751783081) (lf 132505178579089) (lf 139104664527037)) (node (lf 10403111059) (lf 12282290327) (lf 1008925627771322520) (lf 3277107)) (node (lf 120409073868947) (lf 139100906021037) (lf 123709823844560) (lf 3375473)) (node (lf 12416524425) (lf 15638077641) (lf 132506722107568) (lf 119857237147676))) (node (node (node (lf 13624254603) (lf 136355548954736) (lf 13624254603) (lf 13624254603)) (lf 8855301943827363070096) (lf 120410819158163) (lf 8658034753)) (node (lf 1237015) (lf 106115288719541) (lf 120960977551514) (lf 3473729)) (node (lf 10403111055) (lf 4228309039) (lf 1908841) (lf 3506553)) (node (lf 3288703019) (lf 6241787981) (lf 68727329415253) (lf 131953073193006))) (node (node (lf 43433863536651) (lf 1089973376486105234) (lf 14295916693) (lf 3514795)) (node (lf 819738705199775878) (lf 33539064487979) (lf 105181121517887267174711324) (lf 3244369)) (node (lf 15101075609) (lf 178126521466952) (lf 132506789159081) (lf 95667175669776)) (node (lf 26941189349391) (lf 114912858300615) (lf 1135043461982617780) (lf 119859250413626)))) (node (node (node (node (lf 4764852231) (lf 1687630) (lf 4764852231) (lf 4764852231)) (lf 35737416622097) (lf 62128917192721) (lf 16712016057)) (node (lf 26939175837705) (lf 31339772796951) (lf 5973286937) (lf 3309861)) (node (lf 10537361555) (lf 68723839311925) (lf 6376087631) (lf 3539297)) (node (lf 1035927981128999046) (lf 7047028807) (lf 62129454063665) (lf 123155503644696))) (node (node (node (lf 92918464454791) (lf 136354475212896) (lf 92918464454791) (lf 92918464454791)) (lf 132504104607919) (lf 8855446076609906966672) (lf 139104597409980)) (node (lf 14161240211) (lf 31339772813337) (lf 1794139) (lf 3506487)) (node (lf 33537051025429) (lf 106115557073053) (lf 16242229475) (lf 3506545)) (node (lf 1400875) (lf 8560262142083443769480) (lf 64329148424243) (lf 131951865233436))) (node (node (node (lf 11476885643) (lf 138555109113976) (lf 11476885643) (lf 11476885643)) (lf 63225878470707) (lf 133055135768722) (lf 3162371)) (node (lf 1677910023) (lf 136902151184567) (lf 53332555817045) (lf 3178821)) (node (lf 1581213) (lf 35738222010417) (lf 66527500755017) (lf 3375485)) (node (lf 4094042157) (lf 100344827939109294114947084) (lf 13724918087124272185396) (lf 102266795671606))) (node (node (lf 113809185431691) (lf 4094074931) (lf 16443416725) (lf 3358987)) (node (lf 48932092846103) (lf 103916399648939) (lf 139103053766869) (lf 3473751)) (node (lf 1482921) (lf 14228750536) (lf 1117020816129196200) (lf 113259361976336)) (node (lf 11142112670088899674126) (lf 114363102478534) (lf 1990887) (lf 131953878499386)))) (node (node (node (node (lf 10134610055) (lf 138552290541646) (lf 10134610055) (lf 10134610055)) (lf 62125695672337) (lf 114912858316945) (lf 1121530463204868280)) (node (lf 7674638247921714299016) (lf 11437260579116744491030) (lf 53332287234073) (lf 3244331)) (node (lf 102814874558611) (lf 68723570745373) (lf 106390194929471084095537232) (lf 3424615)) (node (lf 3825606697) (lf 5973286921) (lf 13577380161131920359472) (lf 133051108442136))) (node (node (node (lf 900812294115631238) (lf 133056342933606) (lf 900812294115631238) (lf 900812294115631238)) (lf 132503030833297) (lf 7718215763) (lf 1056831)) (node (lf 15944596496403) (lf 31339772715033) (lf 12765570287405265141786) (lf 3359035)) (node (lf 10478164998020038606860) (lf 7084401006900703232156) (lf 1612345848116297798) (lf 3506547)) (node (lf 1342104577746755594) (lf 1486237360156401674) (lf 1666395090623021106) (lf 100067235512366))) (node (node (lf 24740957921293) (lf 102816619602099) (lf 7852433491) (lf 3227907)) (node (lf 10256632912558071889926) (lf 136902151184565) (lf 51133398294557) (lf 3162439)) (node (lf 1843353) (lf 11806492703664705601584) (lf 62129453998121) (lf 3383707)) (node (lf 11879686315) (lf 13758980237) (lf 139104664576213) (lf 123157516910646))) (node (node (lf 11745239183) (lf 7852204085) (lf 6376022039) (lf 3277077)) (node (lf 10330573028832560988168) (lf 846779546229620890) (lf 139103322218701) (lf 3391835)) (node (lf 56628540153895) (lf 56630151012359) (lf 68727060930605) (lf 1179664)) (node (lf 97318524510351) (lf 113813011087502) (lf 2039929) (lf 113262583201856))))) (node (node (node (node (node (lf 1204359) (lf 131954281152576) (lf 1204359) (lf 1204359)) (lf 792729753094504590) (lf 53331750412361) (lf 13872528070710125199416)) (node (lf 113811198697611) (lf 16443187381) (lf 1540282755110715414) (lf 3244315)) (node (lf 12416393365) (lf 102816283967642) (lf 9298167940976811344028) (lf 3318163)) (node (lf 127005338443943) (lf 127007486173319) (lf 132507057627309) (lf 85772107743256))) (node (node (node (lf 13356032135) (lf 133055537627226) (lf 13356032135) (lf 13356032135)) (lf 106114751783085) (lf 123709085573265) (lf 14020102025498824769596)) (node (lf 5570453523) (lf 100617327796375) (lf 136904298930377) (lf 3506479)) (node (lf 12550627467) (lf 103916399665309) (lf 15101305049) (lf 3342697)) (node (lf 15637749927) (lf 15638012103) (lf 132506990739664) (lf 102265050841116))) (node (node (node (lf 2885902347) (lf 2031736) (lf 2885902347) (lf 2885902347)) (lf 8855234388183685070992) (lf 6107586579) (lf 8658067521)) (node (lf 810733705035423890) (lf 66524816023593) (lf 120960977617098) (lf 3375425)) (node (lf 1269911) (lf 4362592303) (lf 128108608413863) (lf 3408249)) (node (lf 102266259734699) (lf 5436448843) (lf 68727597867123) (lf 123156980039726))) (node (node (lf 43431850270731) (lf 133603213631667) (lf 14564368595) (lf 3416479)) (node (lf 100615582834823) (lf 9150418326558640242840) (lf 53332555702301) (lf 3440975)) (node (lf 15100780697) (lf 12953559217) (lf 132506789404841) (lf 3539327)) (node (lf 15906349229) (lf 12322848423588720623686) (lf 1135043461982863540) (lf 138550679928886)))) (node (node (node (node (lf 2617319431) (lf 119860592590926) (lf 2617319431) (lf 2617319431)) (lf 1450033) (lf 62127843434513) (lf 16712114393)) (node (lf 13892968591) (lf 9002857885867424759956) (lf 6510288969) (lf 3195173)) (node (lf 50029725442059) (lf 35738222026781) (lf 794719) (lf 3473761)) (node (lf 127005338427527) (lf 126457663250566) (lf 1974385) (lf 105563317338136))) (node (node (node (lf 22541666230281) (lf 1835104) (lf 22541666230281) (lf 22541666230281)) (lf 97318524493969) (lf 132506252353737) (lf 139104664395965)) (node (lf 12013723795) (lf 828762948696850582) (lf 1117015867454554264) (lf 3359031)) (node (lf 120409073868939) (lf 139100906021021) (lf 23757373539) (lf 3441009)) (node (lf 15637881001) (lf 14027399305) (lf 1085497268139327664) (lf 123155772080156))) (node (node (node (lf 10403045515) (lf 138554572243056) (lf 10403045515) (lf 10403045515)) (lf 1466419) (lf 133605361344659) (lf 8657969249)) (node (lf 30238247673875) (lf 101717107974297) (lf 990912328639266970) (lf 3506497)) (node (lf 10335993998) (lf 11732417495893935570990) (lf 66528037642343) (lf 3539321)) (node (lf 4094009387) (lf 7315529805) (lf 68727597867093) (lf 133052584837166))) (node (node (lf 43433863536647) (lf 1089973376620322962) (lf 14832836821) (lf 3547567)) (node (lf 1253401) (lf 11584834534455804051498) (lf 123709890978005) (lf 3359063)) (node (lf 1008911880117485712) (lf 1679561) (lf 1117024664621465800) (lf 100065222246416)) (node (lf 26941189316623) (lf 114912858300559) (lf 2040051) (lf 123157785346106)))) (node (node (node (node (lf 4764917767) (lf 131955220676686) (lf 4764917767) (lf 4764917767)) (lf 62126769446959) (lf 101553901283135817486237712) (lf 16711884985)) (node (lf 10035389090457605750796) (lf 11437260579666835947558) (lf 8120901657) (lf 3326245)) (node (lf 10537361547) (lf 68723839311917) (lf 778319) (lf 3162467)) (node (lf 1035927981531652230) (lf 5973352521) (lf 13577380161132188991568) (lf 126454038577176))) (node (node (node (lf 92919001325703) (lf 138553498501216) (lf 92919001325703) (lf 92919001325703)) (lf 132503030849681) (lf 8855446076609906933904) (lf 139104597278908)) (node (lf 14161436819) (lf 35737953558569) (lf 12765570287955625001034) (lf 3522871)) (node (lf 51129237069845) (lf 139101174472877) (lf 1982691) (lf 3359091)) (node (lf 32438747504683) (lf 1663051) (lf 1666395641519816786) (lf 133051376877596))) (node (node (lf 13624369291) (lf 63225610002451) (lf 133055538421906) (lf 3187075)) (node (lf 3691192343) (lf 101717107875993) (lf 53332555817037) (lf 3227973)) (node (lf 1843357) (lf 11806208975238779568176) (lf 66527500754985) (lf 3391869)) (node (lf 3288702989) (lf 14027432139) (lf 13724936101522781667380) (lf 105565330604086))) (node (node (lf 9731956871) (lf 7852171315) (lf 9003002018649834406036) (lf 3375377)) (node (lf 48932092846101) (lf 103916399648923) (lf 139103053766861) (lf 3490135)) (node (lf 1482925) (lf 1630279) (lf 1117024664621220008) (lf 119856431841296)) (node (lf 11142112670088899641358) (lf 936862535504150670) (lf 1990839) (lf 133053390143546)))) (node (node (node (node (lf 11208351879) (lf 123159932829786) (lf 11208351879) (lf 11208351879)) (lf 35737416572945) (lf 123709085573321) (lf 2072701)) (node (lf 1204243) (lf 101717107957927) (lf 66526963769369) (lf 3326251)) (node (lf 102814874558603) (lf 106115557187765) (lf 12986944728738600517712) (lf 3457383)) (node (lf 7046832169) (lf 7047028745) (lf 132507057856721) (lf 136349643374616))) (node (node (node (lf 900812294652559497) (lf 136354877866086) (lf 900812294652559497) (lf 900812294652559497)) (lf 132504104607913) (lf 63228026200147) (lf 778303)) (node (lf 29139004497941) (lf 66524279136281) (lf 121510733439179) (lf 3391803)) (node (lf 10478164998020038557708) (lf 9298010295745849426076) (lf 1612345848116297766) (lf 3309941)) (node (lf 102816082665643) (lf 120410416455883) (lf 16443662547) (lf 102266258800686))) (node (node (lf 42333143965709) (lf 100617462112403) (lf 6241853525) (lf 3285391)) (node (lf 10268893331) (lf 136901614280857) (lf 68725718605853) (lf 3490121)) (node (lf 1581201) (lf 11806492703664705568816) (lf 13282160193960348811304) (lf 3408255)) (node (lf 12684992683) (lf 14832771277) (lf 139104664576181) (lf 126456051843126))) (node (node (lf 13892722831) (lf 12416622771) (lf 1540282755513466950) (lf 3211543)) (node (lf 10330573028832560971784) (lf 103366643826858) (lf 139103322218653) (lf 3440987)) (node (lf 56628540203047) (lf 6912794631) (lf 68726792233005) (lf 131951059927056)) (node (lf 97318524477583) (lf 1712209) (lf 66528306077753) (lf 119859653066816))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x215e10c82250f81 0x215c3b682170ee5 0x21661d5837490af 0xfe242dc3ff07f1) (w 0x1e0a42ec3fd0746 0x1d7438d485f844a 0x1a8e3a586a28e37 0x2186416854f1069)) (q (w 0x1b1a431c49f0f2d 0x127c3cd48658eba 0x1b42433c84d1062 0x218c41646d18cde) (w 0x1d2c3a44863907e 0x181c435c6cb10d3 0x1d2c397486d86be 0x21c62ce886f8e92))) (q (q (w 0x1a82439c22506bd 0xd143de46a18eba 0x1d2c3864875868e 0x14943a4c74910ef) (w 0x181243dc60910f3 0x1d6c320487d8a9e 0x1d743a2487f8ce2 0x220e3ae875a9103)) (q (w 0x1494442c6410e12 0x222638d8744910f 0x1dea35ec75d0d79 0x1c7a445c83b082a) (w 0x220c3a2471f8cd6 0x1aba446c6411107 0xeb42bb48819102 0xfec1eb88588aef)))) (q (q (q (w 0x22463ae872c911f 0x108c1ba48938eb6 0x1c24292441d883a 0x1a443a18728912b) (w 0x1c4c33c47298b02 0x225e0bf81f28cf3 0x21f244cc1b50605 0x85c1af487190e2)) (q (w 0x209426d87b49137 0x227e3b28640913b 0x1492450c30f0f69 0xd2c3e048a3882a) (w 0xd0c1a287d4914b 0x223e44783fc914f 0x1efe1a383430f7d 0x1672454c4910a49))) (q (q (w 0x9a400546038c06 0x1aae3a886aa9157 0x15d2456c2bb052d 0xd622a3c3a70a8e) (w 0x78431a48af8622 0x1af436348b183be 0x197c34981709167 0x13cc406467d8cfa)) (q (w 0x1b5a45ac7ff1002 0x1a6c0dd48b78e86 0xb6c0bc41bb8cae 0x22ee0e2800a9173) (w 0x22f6180830304ca 0x22fe3ab87590e15 0x23063de808f0fb1 0x1c42461c34306b9))))) (q (q (q (q (w 0x231e36788c58e26 0x1baa374c7330dd1 0x1a9e35386eb8e26 0x1aca464c33302f1) (w 0x1d6436446698cd2 0x47c00548cb8eae 0x1d7437d48cd823a 0x1afa467c7090df7)) (q (w 0x45c00546bf8eb2 0x30e33e80c2822f 0x6ee0b881bb0d19 0x1a5c1b686650db5) (w 0x234620f83748cfb 0x1d8432048d389e2 0x13f427d83748ec3 0xb8617088b891ab))) (q (q (w 0x22e627b83bf0999 0x7dc46bc66b0d49 0x21400548d98d9a 0x204404787c691b7) (w 0x237e20c837491bb 0x494470c1290015 0x23963ae86ae91c7 0x1b1a473c86b0c11)) (q (w 0x23ae14d88e991ca 0x1bba476c74b0de5 0x23be3a286ef8eba 0xdd42f483e10c65) (w 0x1a94399876291e3 0x1aa2352c1f70c82 0x23b437346a98cde 0x23d627b837491e7)))) (q (q (q (w 0x23de3ee84910fc9 0x1d5a47cc6ef0e11 0xaec41a48fb8eb2 0x1a3a47ec7dd1002) (w 0x1ae60b886b90ea6 0x19b633687110a45 0xc7c47fc22d02f1 0x240e11381789203)) (q (w 0x1ab2482c08f0411 0x96e349825b0cbe 0x83232fc6d506d9 0x199434b4693855a) (w 0x9ec36d866582e2 0x48c005469786da 0x1332483c1270d5b 0x2c426549098782))) (q (q (w 0x240e11689029217 0x5c2486c31f02f1 0xc0232dc65b0d1e 0x4ac0a7468f864a) (w 0x24461ec83c2921f 0x49c489c083029d 0x1f0248bc00b122b 0x1f5c0478919869a)) (q (w 0xd14460491b8ffa 0x53a460c91b068e 0x23c0a7491b920e 0x1ae635c82ca923b) (w 0x5c248fc23506d5 0x1afc35847298e52 0x2a490c29d05e2 0x98400549238782)))))) (q (q (q (q (q (w 0x249e132800a924b 0x148a494c1250015 0x1d74372492b8a1e 0xfac497c709125b) (w 0x1bf63ac86fc9263 0x24d625c89338de2 0x23541ba842b0a59 0x202a49bc5e10ad2)) (q (w 0x20d249cc6490ca2 0x20d249dc6450c86 0x202a49ec6490c9e 0x20d249fc8010c96) (w 0x24fe49f86530c9a 0x25062a0871f0de9 0x1a8c3594943890a 0x69c2a346a383ee))) (q (q (w 0x1ace1e084c68a8f 0x1644a2c18d0419 0x21c1fd83f9071a 0x20f42228820928f) (w 0xc4418787ba9293 0xd74432875a9297 0x219618c875b8c82 0x25363f8830f0f61)) (q (w 0x253e3db830f0fed 0x1f4a4a8c1c50419 0x21224a9c7a30632 0x15024aac7b30632) (w 0x71410449578a9e 0x15d24adc08712b3 0x25762d585a9075a 0x257e0c1822d0415)))) (q (q (q (w 0x21323b2c7130ec9 0x24f649e88310c96 0x258618f825d05fd 0x258e1d583b10b59) (w 0x1f424b2c66b0e61 0x137c40f49678922 0x10e24b4c7af106e 0x182a4b5c37106e6)) (q (w 0xe1c1fd486f90de 0x5cc0bb82e692db 0x25c610a835e92df 0x18ec10a88d906bd) (w 0x143c41748d98c7e 0xc0c059826a92e7 0x1d2c39d497585fe 0x25de1eb83c48e77))) (q (q (w 0x1d7439b497987fa 0x16a41f0858c92f7 0x25fe0d7897d8b5a 0xf844c0c5750b59) (w 0x260e4ae858d06de 0x2446265891109a1 0x9124c2c2650601 0x232c1ad49878352)) (q (w 0x1f6c0bf88209197 0x23660bf88d89313 0x182a4c5c08b11b5 0xdbc2c6498d8e8a) (w 0x9fc1428300931f 0xd6c45982f09323 0x264e0d481789167 0x265618381df0391))))) (q (q (q (q (w 0x22c48389978602 0x1d4432a4999810a 0x5c4001868d1337 0x267e24f8608933b) (w 0x1f2a4d0c7590e71 0x11ec14c49a3811e 0x199c3a286b10c12 0x18ec39b87390ce2)) (q (w 0x220430446678c7e 0x16ec23e84790532 0x11e631f863b0cce 0x1e5223ec2651331) (w 0x20d447e815b057e 0xaec40246678522 0xaba39cc8470e6f 0x19540014999849e))) (q (q (w 0xe8c1c646558cae 0xff41fc85f90caf 0x1400483c101da 0x269e074800a934b) (w 0x26940a749a981d6 0x26ae01283fa934b 0x242e092890b029d 0x16ea4d2c1291349)) (q (w 0x220430549ad8b8e 0x195c1fc48818536 0x72a4d7c3fd0caf 0x26c6106820b03ba) (w 0x1e7a4d9c4690a15 0xdaa4dac2b90576 0x5cc0ba823f067e 0x26e609584ca936f)))) (q (q (q (w 0x1b024ddc42106e9 0xafc4cf466f8cde 0x267e066814e8d83 0x16a42d583ad0865) (w 0x11e62e38478937b 0x182a4dfc2bb06bd 0x224437249c18a9e 0x19ae33586cc8dcb)) (q (w 0x18fc31d830f1165 0x19ae33587309123 0xc2431b473186be 0x21bc2ce48b38b8a) (w 0x224612a889090df 0x270e3ee85f31069 0x14d62fb85f90a69 0x131c47ac4f511e9))) (q (q (w 0x271e012800a938b 0xa624e4c4710bd1 0x18da4e5c35b11d2 0x4b426549cd8506) (w 0x18e41458632939f 0x77c0f1820893a3 0x27560d1820893a7 0x8340d180230329)) (q (w 0x15410649d78412 0xa2c2f449d99362 0xbc24edc6390c66 0x8243e549dd84aa) (w 0x2786235845493bf 0xfea4f1c2d106d5 0x168c2c549e58842 0x38c06f800a93cf))))))) (q (q (q (q (q (q (w 0x27ae2b285a693d3 0x210a4f6c12b060d 0x11cc31c49ef8b5a 0x1b863a886e093e3) (w 0x20a24f9c5c71039 0x13bc46949299252 0x27d6212852c91a7 0x152a4fbc0890015)) (q (w 0x18ec43949f98a9a 0xc9431b48738c7e 0xea41d381b293f7 0x1f3410a877e93fb) (w 0x280624b860a93ff 0x280e0f4821713fd 0x27024ffc85713fd 0xafc4054a058c76))) (q (q (w 0x22c011814e940f 0x282e262814e9413 0x1c72506c1730681 0x13c41ba471d8e96) (w 0x28462378374941f 0x932509c08f07f1 0x6ac2ba4a1582ee 0xdd250bc5a70b56)) (q (w 0xe941ba4a19894e 0x283e2778a0e9437 0x162a50ec4970c11 0x18cc50fc63703ce) (w 0x92c0b982489443 0x92e20f88de8493 0x1b5246fc08f07f9 0x1b561b680031336)))) (q (q (q (w 0x30405e8031005a 0x17b24cdc0fb01fa 0xdd22f6c62f0516 0x144c411442f885e) (w 0x289628b88149447 0x18ca33ec67d02e1 0x5fc3e74a2788e2 0xa6414d8255107a)) (q (w 0xd7c36386710d5e 0xe32338c63f0c76 0x5fc3cb46af93fa 0x141c1b9850893fb) (w 0x142638987348a0f 0xd7a514c4f30c6d 0x5c2474c29911d2 0xb34481425b84b6))) (q (q (w 0x190444186089457 0x1482516c5c71107 0x1bf43af4885910a 0xee41dd86d4945f) (w 0x28ce0f386329463 0x132c26380570785 0x191c18c835a946b 0x1934473835a946f)) (q (w 0x28e61f1858c91cf 0x16a251dc12b0601 0x24bc28e4a3d847e 0x16b251fc40b07d2) (w 0x23e42924a418ac6 0x22dc3764a43890a 0x128c1ba46ed86da 0x15342d644a38952))))) (q (q (q (q (w 0xb241af860b041e 0x22de2508a188953 0x28e2217c42b085d 0x28662d685a703ca) (w 0x2916141828b05fd 0x21e624f88790c15 0x136425d4a478a9e 0x27564ea820c9493)) (q (w 0x292e02b804f07f1 0x293625c88cf0a41 0xf9a284c5090e21 0x1482388c525125e) (w 0x1492379c6f310ee 0x127c2904877880e 0x29460d18192949f 0x1d9632087650ded))) (q (q (w 0x2212529c75f0c81 0x13644424a5589d2 0x1d5c3ac875e94af 0x1b6c1b647578c82) (w 0x1bde38986f68db7 0x1d9a3acc15d01d9 0x1904179875f8cde 0x1ade36986b685e7)) (q (w 0x296632082990ece 0xfd252dc0d7057e 0xff252ec3f90042 0x297252fc14f004a) (w 0x1bcc2424a61884a 0xfd452e838c94c7 0x299e467852294cb 0x120a449c8930c81)))) (q (q (q (w 0xdb2534c70d11da 0x176c31946d78dae 0x121447c851c94d7 0xdb636c836c94db) (w 0x149236cc7490c09 0x1c4c38049319262 0x29be09784d08e03 0x18ca3afc75f0c81)) (q (w 0x1d7c1784a7189ea 0x29ce27d86328ebf 0x28be3208a2f0971 0x169a53ac8d50c65) (w 0xae41af4a778ac6 0x27fe1a889fe94f3 0x21f22f6c4730bd9 0x192c360487d8c92))) (q (q (w 0x29262868a488d83 0x22ba451c64f1145 0xd1445648af8686 0x269604289a4915b) (w 0x22a251fc64f147d 0xd244904a7b8a1e 0x290e2878a429243 0x295a388c5110e21)) (q (w 0x143c5364a578a1a 0x29362868a4c94db 0x291a432c64710c9 0x19840014a478c96) (w 0x198e33180028cc3 0xa32cc6590005 0x19d402440038cba 0x197634681708093)))))) (q (q (q (q (q (w 0x5c233ac69102e1 0x1b0c1a741718d2a 0xe8636f83a0869f 0x19021eac6e307a9) (w 0x1d8c320468d8ece 0x1a063a586808c83 0x1221eac73307a9 0x1c4c34140498eba)) (q (w 0x1a2638986888d07 0x19ea1d0c7130741 0x1b4c342467b8da6 0x1a2e369868a8d0b) (w 0x1b72348c7510e2d 0x1d4434c46958ea2 0x1a6e3a8869a8d33 0x19621a7c751069d))) (q (q (w 0x1d0c00146598ea6 0x19d63a186748007 0x19ca361c7430dad 0x1c1c33046738e0e) (w 0xdb6383836c8cc3 0x1aea34fc6c50d3d 0x1b1433146bb8d8a 0x1b161f089e68cc7)) (q (w 0x28fa369c647115d 0x192c53d46d78a22 0x1b7e00289468dbb 0x11f2371c64514ad) (w 0xa3c0bc447d811e 0x7940b989808e0f 0x1c5e50b87138b1a 0x19f2399c30f06b5)))) (q (q (q (w 0x7222abc5550aae 0x2d44cb474380aa 0x21fc363474b8012 0x182447784828ea3) (w 0x1d761df8a648ea7 0x12f23b1c583142d 0x14c1e247679266 0x1632457c3fb07ea)) (q (w 0x23be2d385ad03ca 0xc024a3ca1f14e5 0xc5c33249818232 0x287e02881c893cf) (w 0x22aa51fc75106bd 0x182a52bc3031496 0x4c2539c35f10d6 0xc9431c4a7b800e))) (q (q (w 0x29fe21d848294fb 0x18e42b381e30489 0x2a062c185a70b56 0x262a541c43b0995) (w 0xdf41f54a85889e 0x1124518437d80d2 0x2a26368835a950f 0x5e23a9c0d70ea5)) (q (w 0xfea545c2dd05c6 0x2a360298005071a 0x2a465328a8f878a 0x18da549c0e91315) (w 0xcbc31b4a9588d6 0x2a6606b8482952f 0x1d4a54dc01f0015 0x8fc0bc4753857e))))) (q (q (q (q (w 0x2a7e479847e953b 0x196e32d87230abd 0x2a862be857b0cf9 0x18ca551c5e11441) (w 0x19ac2ce4aa58bc2 0xd72553c35f0cd7 0x15342d3466b8cd6 0x157e0d0855e9553)) (q (w 0x1406280850306e9 0x276c281c46f144d 0xe9c1d185a6944f 0x16ac1d685a89557) (w 0x2abe12185ac955b 0xf9c02280110cc5 0x1594477401187d6 0x11ac4ed4ab186de))) (q (q (w 0x157c3044ab38c66 0x2c4005455f8c0a 0x1b0c38284ec956b 0xf9c02283bc89db) (w 0x1994393404587d6 0x1b0e45f8520877b 0xcb40e447058c4e 0xc941814727860e)) (q (w 0x29a65348520956f 0xc1c181828104d5 0x2aee0d281789573 0x115255ec6c706bd) (w 0x230a55fc4cd016a 0x11fa560c3110ea2 0x18043134ac386f6 0x1d2e05b874a958b)))) (q (q (q (w 0x2d4563c3c30999 0x2b2651a84550012 0xd6a565c32d02f1 0x197a459c8831166) (w 0x227a022c0450dc2 0xb541b5466d8cda 0x22fe45f86288dc3 0xdd2566c5830c65)) (q (w 0x12941ba4acf8ad2 0xf7c42c44a58956 0x2afc263485988de 0x2b461428178957f) (w 0x230a569c31106b5 0xca431b4ad58622 0xa2c2f54ad78bc6 0x2b6619d86388bd7))) (q (q (w 0x1ef256dc5e302f1 0x2a1a3dec78901ae 0x233c25d443f887e 0xffc2d64a878a42) (w 0x2b0e2228ac295bb 0x232c31347658eca 0x2b7e1ef83749197 0x18d2570c2670601)) (q (w 0x160c5354ae38b0a 0x29ae22588f506ea 0x2992572c32106d5 0x2afa573c3f5074a) (w 0x17841ba4ae9877e 0x2a662498a9895d7 0x2ba2551caa306e9 0x2a941ba4ae986e6)))))))) (q (q (q (q (q (q (q (w 0x10542914aa591ea 0x2bbe057830095db 0xe02578c5090b35 0xe06241847f002e) (w 0x189a579c05107f1 0x1d242904af58b8e 0x232619b88c88e93 0x199257bc3710a09)) (q (w 0xa6257cc21b0442 0xf645084afb8b6a 0x29fe0668a7e9423 0x26ea57ec3db0b4d) (w 0x15a447749bb8836 0x1c4a57fc3750842 0x285c1fc871387b6 0x2c0e57e88ee9603))) (q (q (w 0xc1a389c713142d 0x14242924b0584d2 0x11342654b078b2e 0x2c2e12a89ca9613) (w 0x3e236cc6d90a49 0x160c4ed4b0d805a 0x68c0c849db86e6 0x68e1b9858a8323)) (q (w 0x1494305859506bd 0x21fc46288690d8e 0x16722cac89f0ec2 0x105445185098a12) (w 0x2c462228482961f 0x1672589c44508fd 0xe944574b158a9e 0x171c4734b1786de)))) (q (q (q (w 0xdd41f185a69633 0x2c762c28a8a9637 0x27d258fc0b708a9 0x18642d34b2189e6) (w 0x1482591c5830c66 0x228a45fc4e9117e 0x1c12578c41515e2 0x153c4384b2589d2)) (q (w 0x110c149825890e3 0x1aac29785b70b72 0x2a84332865d0e32 0x1861ee806084b3) (w 0xc4c2ad855904b1 0x181443e831d0636 0x171c31386230c12 0x23ec384897b0c7a))) (q (q (w 0x96638688690e16 0x2ad2149c1110971 0x1a6c0de44438046 0x28406145b78cba) (w 0x75c07b846304f6 0x4f409d84b9033a 0x1a2c37d835b1186 0xc3c38a87090da2)) (q (w 0xf4423186968143 0x4f409d819d03ae 0x3de0da81f48187 0x2a8209ec2c90fc9) (w 0xd6a0ebc5590ab6 0x197213dc2c3062a 0xd6a1e8c2110426 0x5c2160c30b0582))))) (q (q (q (q (w 0x1342231c2110426 0xa04183455b8256 0x7fc0c846978606 0x136c5264191803e) (w 0x15162a282048d57 0x53a461c22b0411 0x114a4bdc12501be 0x15241054b2788ce)) (q (w 0x27540ca820c9653 0x2cb614086369657 0x24d658984451269 0x2cbe26680b5098d) (w 0x1812598c1cb0409 0x119c2654b3390d2 0x23c1fd4b3588de 0x23c04183c2966f))) (q (q (w 0x2c44884b39829e 0x14cc2e185fa9677 0x2cfe377898c967b 0x12da4bcc979166d) (w 0x2b0a467c521119e 0x11fa3b3c4450ece 0xbfa499c4bd1266 0x24bc1f44b4184c6)) (q (w 0x12bc1b884b29687 0x9a61348300895f 0xfe41fd83d91435 0x85c2a78a728967) (w 0x15262a481949437 0x222630588890a81 0x18e2539c2c90a9e 0x3b25a2c1e303ca)))) (q (q (q (w 0x69c0ca4b47804a 0x2d2e0c382049693 0xbfa486c3211219 0x16aa059c3030166) (w 0xf2c2cb4b4d83c6 0x1c84375840307ce 0xfa1e5c71b0e5a 0x23d426541ad835a)) (q (w 0x2d3e21083f48807 0x2d460b9822b12b9 0x272a5a9c6a903e9 0x272e31f863b0572) (w 0x2d560f182810681 0xc1a5abc30f1395 0xae44744b59854e 0x2d6e475835e91d3))) (q (q (w 0x2b7a5aec0af0015 0x2b7e26884cd08d2 0x2cac0ca81730395 0x25dc1fd4b5f9362) (w 0x2d860f0817892ef 0x2672475c8eb06b5 0x71455c4b63839e 0x18fc31d88e896cb)) (q (w 0x2d9e0c589b091d3 0x18fc31d89b511d5 0x2da64a587f291d7 0x1de25b5c23502dd) (w 0x85c10a88310852 0x272e12a89ca96db 0x2b7a351c6a30539 0x2b7e1fe83f90746)))))) (q (q (q (q (q (w 0x1df234dc69b0cb9 0xf7c21c4b6f82be 0x2dc64d085ba8873 0xa5a5b9c6a903e5) (w 0x85c53c4b7584aa 0x2dde11d8ae494f3 0x20122f5c62f0bd5 0x171c3034b7986b6)) (q (w 0x2df622a84d096f7 0x2dfe09280b1029d 0x2e0608d84f90999 0xc1a393c7270601) (w 0x1b1c12786a101ee 0x18fc31d8a7911d2 0x11a426640f7842e 0xf04350ca6f08aa))) (q (q (w 0x1400480ec94df 0x11e612a84789707 0xdac31a81e50b15 0x2e1e2348454970b) (w 0x27925c4c17f1059 0xe9c1fd49e5870a 0x100a5c5c42111de 0x2a561b884f5152a)) (q (w 0x25b25c6c17b03e5 0x162431c4b8f8116 0x2e461ed83c48b13 0x2d5a5c9c3c507f9) (w 0xf641e24b5784aa 0x2e5e2d88536972b 0xe32500c63b1401 0xe941c64b99874e)))) (q (q (q (w 0x2e762fa8b3c9737 0x125c1af886b1409 0x281631f863b0592 0x16e02d805d1339) (w 0x17608680bd0275 0xfaa4cec5690b4d 0x102c3ba4b9f86f6 0x2e8e207859c9743)) (q (w 0x21d643a89190fad 0x2466327840b160d 0x1492583cb890fb9 0x2d0e327840b1686) (w 0x14825c4c3190f5d 0x7c443f4ba589d2 0x24b438d83eb0a82 0x299c25d41f186f6))) (q (q (w 0x18fc31e84db14cf 0x2ea60ef81ca974f 0x824102804f1535 0x29325d5c1bf1537) (w 0x2cc5d54bad888a 0x2eae0df8303037e 0x1f825d7c08313ed 0x2ece3e58bb1869a)) (q (w 0xc0a5dac1bf02f1 0x2cc54d4bb79176 0x56c4024bb98606 0x37c091814e9777) (w 0x82c0e089f6977b 0x18224fbc22b040a 0x23c0c947498e92 0x2dc2684bbf803e))))) (q (q (q (q (w 0x229645287e89783 0xbfa5e1c37b1005 0xcb44ba4bc5850a 0x2f262348452978f) (w 0xfaa4f8c9f10bd1 0x12441bd840d153e 0x1fc43b887ef0fd6 0xc1a54fc63f0ff2)) (q (w 0x17e40478a9f176a 0xc1a54fc14f00ca 0x1efc0bc898503be 0x41c05c843b153e) (w 0xd0c151815902ba 0xb5c16c82cf1776 0xb662c28b50820f 0x2c54fc089029d))) (q (q (w 0x274c18149139226 0x41c4894bcb837e 0x41e5dd83470f96 0x244e5dd83450fc1) (w 0xb940bc4107820e 0x41e0808106979b 0x80a5e2c27f1789 0x179a5e7c1a9034a)) (q (w 0x105440b49f193e2 0x136c3dd4bd1881a 0x62c1064bd389b2 0x49c3f94bd59226) (w 0x2f6609187f297af 0x1fba5ebcbd70016 0x2f545eb4bdb920e 0x2f560838bbb0686)))) (q (q (q (w 0x2eec1a18bd9020d 0x2f5404480830016 0x2f561a387ca820f 0x1f2a083c1071776) (w 0x5e41a38bd9837e 0x244c16782d7020e 0x2eec1a187f31776 0x228c5d08524820f)) (q (w 0x1f2a489c63f0c7a 0x18f43554ba18696 0x1ee424f87869777 0x20a424f879297bb) (w 0x1efe3df88a497bf 0x24c2452c42f0b59 0x24c631f863d081a 0x1f345f0c415148d))) (q (q (w 0x1e243b687c90f8e 0xd243eb4be38fa2 0x1f82453c8a70fd2 0x34c4cd4be58692) (w 0x2fa602a81ca97cf 0x1f845f5c3451009 0x2fbe0a4830297db 0x20125f8cbd51009)) (q (w 0x5140b74bf3868e 0x2fde095830297eb 0xc025fcc34d0f95 0x2440a74bfb84d6) (w 0x26445fd4bfd96ba 0x2ffe166817897f7 0x30063e3834d0fb9 0x2f4c3d684e91055))))))) (q (q (q (q (q (q (w 0x27ce4f9881897a7 0x1e02601c5c71089 0x1d22602c7850b8e 0xc1a603c63f0c7a) (w 0xd343e64c0984d6 0x7740bc4c0b8fc6 0x303e2ed8634981b 0x29a2379c6f31621)) (q (w 0x1672608c63f0c7a 0x24b439a83eb072a 0xc404c86770cf2 0x19de207863f0c7a) (w 0x304e3b6834d0edd 0x162a60ac1bf1515 0x305e31b863507c6 0xca417f4c19850e))) (q (q (w 0x30760d2820a9837 0x24c255dc9911575 0x17d44224c1f86f6 0x14dc2a585fa9843) (w 0x309606b8a429847 0x309e3ed83450ffd 0x30a640683450fcd 0x14ca4b4cbd312d1)) (q (w 0x75c3054c2b8bea 0x18a647d88690c52 0x13062e184c11791 0x82a616c18f0415) (w 0x5e2617c01d0046 0x30ce1188c318456 0xf7c46a88f50a09 0xca61ac4730a02)))) (q (q (q (w 0x5c2007c39d001e 0x2640e8800f0ce6 0xdbc21b400f812e 0x6a42d44033886a) (w 0x7462058522812f 0xe7610580510395 0x85c21ac54f0b31 0x19ce192836a886f)) (q (w 0x2ac61b8842f1561 0x18e261bc5690b5d 0x16a261ac635186a 0xca431a4c398ac6) (w 0xd144424c3b8bc6 0x30f628c89730ca6 0x18ca61fc42f0a59 0x10c41ba4c418b3e))) (q (q (w 0x310e09084ca8863 0x1d4a353c6a703ed 0xbc33e4753892e 0x192c42a40318062) (w 0x1f1a49dc93b106e 0x125c3c6496792ce 0x125c3c54c458ff2 0x58c4054c478fca)) (q (w 0xd0c2498497106a 0x12440b187949893 0xd0c624878f0f3e 0x312e22282929893) (w 0x1e2c24981630fb9 0xd0c62485f30fae 0x62c0144c498692 0x1e52626c08901d6))))) (q (q (q (q (w 0x20d2627c491092e 0x3146627879f0926 0x1e42629c3431009 0x124c3cc4c558926) (w 0xcdc1b54c57905e 0x1441024c59844e 0x17cc248880a98b7 0x56c453880118bb)) (q (w 0x574624834305d6 0x316c1054c499892 0x6ac0d3820a98b7 0x2e2e1b78b8a98bf) (w 0x31861b783c510b9 0x1e6462b80d714c5 0x299a531c82f12e6 0x237c1fd83b707fe))) (q (q (w 0x25f2533c513011e 0x58c5f64c638ad6 0x216450883f498cb 0x286427c88ae98cf) (w 0x7da634c3b106de 0xd3453188390a76 0x17c420a82190b3a 0x17cc3be87cb0fc2)) (q (w 0x1aa44b2815f011e 0x193c29087150e1e 0x19441789731086 0x35c12a86a28a77) (w 0x21143f9817f069a 0x17bc55b88390fc2 0x7243e585f10be6 0x16b4107823b046a)))) (q (q (q (w 0x134c0aa850b0a76 0xf041d884890f32 0x130c237888f00ca 0xfd4633836f115e) (w 0x14ee29384af10b2 0x1fca351c07f02dd 0xd1c56a81f51132 0x23c03f87cb13fe)) (q (w 0x13e44248aff00ca 0x1b4435486a30286 0x201432985210e2a 0x122426984af0a76) (w 0x11bc447882f12e6 0x319c1b788af0986 0x14ee42c83f50a4e 0x2abc28f840d0ef9))) (q (q (w 0x30f437788050e12 0x20e442287e11586 0x12242f885ef0be6 0x80418346a38762) (w 0x22660748265029e 0x290a4acc08312b1 0x61c0bc4a6386f6 0xc0c0e28b5c955f)) (q (w 0x223443e4c3d8602 0x319e0268062911b 0x12b2635c5e506e9 0x2e0c1e2836f06e6) (w 0x1b160f286c498db 0x1822f5c4730bd5 0x9c2a44061809a 0x29c62ee8a708a93)))))) (q (q (q (q (q (w 0x267256ac64715a9 0x190c57a4c6f8842 0x2c462898b1095eb 0x2c5a561c5151585) (w 0x190c13d43ab8756 0xb061a182c084f7 0x74248cc5111231 0x192421b41d18c9e)) (q (w 0x2c5e329835a886f 0x12ca3b2c5150ec9 0xd1453c44b388de 0x318e0b98c6294f3) (w 0x28b2446c6491119 0xdbc3ae4a2d8c86 0x232e32388ca8ebb 0x24ca3b3c5150ecd))) (q (q (w 0x193c57849338a26 0x31c63228b2495e3 0x29ca560c3431581 0x25cc5f14a738c9a) (w 0x1b6632586d897c7 0x12a250dc3471435 0x312405044a98c9a 0x2a662878a988143)) (q (w 0x742589c5131625 0x14445a141d18a22 0x12ce42c84b29687 0x29e25b2c00916c9) (w 0x144c49a4a798ca2 0x25e60478978926b 0x286a560c6471581 0x145c0f84a1b8ca2)))) (q (q (q (w 0x28608880a083e3 0x162a639c30f0eb5 0x1ac1f54c7583c2 0x31de287837b081a) (w 0x31e602b84c30789 0x267a63dc4451775 0x18f44988a4300ca 0x31f626984ca933f)) (q (w 0xcfa33ec1db0cf9 0x5d41b983df11e2 0x2d444de8aad0b56 0x1640e548f192ba) (w 0x32060888bac98ff 0x18f46404c8389b6 0x1453d4c819892 0x32164b7836a94f7))) (q (q (w 0x58c3b784150fb9 0x18f445f4c8782be 0x20c59848bf8c7e 0xdaa598c95f0306) (w 0x2cc40bc82cd0666 0x1e12644c5851663 0x1eaa645c81d081a 0x72a646c76b081a)) (q (w 0x323e1028c5b03c2 0x5e4648c2cd06d5 0x15d40f3898e9927 0x263e15285f306d6) (w 0x14c264ac37b0a81 0x4456185430e32 0x1c2449686ef0e36 0x18fc31e851d14da))))) (q (q (q (q (w 0x14c6471814e8a3b 0x53c5f282ad0415 0x274c370895c8a87 0x6344af820903c2) (w 0x150c5d046e18416 0x1b841758be88a87 0x150c6298be50412 0x263c4be45439742)) (q (w 0xabc2fc85f312ba 0xdac0a583330502 0x150c5f28177059a 0x17cc2ba46e198a6) (w 0x16a4556818d131f 0x2f940ef81e7040a 0x2d425f4c6e102f2 0xdec4204b518bf2))) (q (q (w 0xa946474c97903a 0x2fa41b582d516a2 0x2f9417586e102f2 0x17cc47842a598a6) (w 0xcfc64485f90bee 0xb441b5816302aa 0x1f4152817502e6 0x150c5f282eb011e)) (q (w 0x64a152cba118a6 0x81219fc1750bf2 0x18f45924543873a 0xdec4cf46e18c7e) (w 0x2c96630838c91e3 0x1644d74b5192f2 0x32262f98be497d3 0x1dfa640c4db1901)))) (q (q (q (w 0x18f4292891317a2 0x250456149138c7e 0x15454d494186f6 0x250e31f8942991f) (w 0x14f264cc5f917c9 0x1c7443e847f0b66 0xfac373886911da 0x20d4419840f06f6)) (q (w 0x18fc430877911ba 0x1b9e0328c490696 0x205c41d8c1f1061 0x2ea41b54c9b8efe) (w 0x316c175820518a6 0x206c60f87829753 0x244c38688691382 0x312431e81630dce))) (q (q (w 0x1946298c89054a 0x133447a88409227 0xedc41085c7183f 0x10545a18c8110f6) (w 0x20f4409882d0f62 0x18f4489883f0ef6 0x1946448c490c7e 0x524629815502c6)) (q (w 0xcc25783b51936 0x23c01c838f02c6 0xb442b8807d0112 0x17dc5d482b1020e) (w 0x2f94624820b00ca 0x32646298c89054a 0x31240a388f09227 0x2cfc2424b43881a))))))))) (q (q (q (q (q (q (q (q (w 0x18fc31e837b0a9e 0x298e31e8a62967f 0x153c42a4ba98816 0x2e7c40b4c999082) (w 0x18f44444c9b8c7e 0x494589881e9113 0x3a437b8833123a 0x150400587210bee)) (q (w 0x284c104837700b2 0x103c40888dd166e 0xd2c430882d0ef2 0x62c0bd8c891892) (w 0x58c5f28913031a 0x23761ff8c5302be 0x49464ec4db0eed 0x3a4462891d0a42))) (q (q (w 0x1642a0800b0e42 0x2cdc509820906ee 0x1dd43b5854f011e 0x222c20584150f06) (w 0x312431f863d11ba 0x62c0bd8c89054a 0x5545f28913031a 0x23761ff8c5302be)) (q (w 0x3a448e81251649 0x82402c8c9f8016 0x2f440478b371426 0xffc46e88310efe) (w 0x244c0c6818b054a 0x314c0af816317ca 0x299c1db865691bb 0x49441284db174e)))) (q (q (q (w 0x18f4047891d0216 0xdec28e465781d2 0x20ec0bd8c4909b6 0x326a28ecbe5031a) (w 0x2094092814f00ca 0x3a432b88170a3a 0x63441d818b013e 0x5543da8be51226)) (q (w 0x20c42928709125a 0x31241528c5302c6 0x195e46e863f0c7a 0x299e4718b43029d) (w 0x4445dd84470a39 0x312440b8a67104a 0x2f940c6883b0316 0x822223c77f1062))) (q (q (w 0x2c041844717d2 0x62c15287b50cae 0x58c5f28913031a 0x2374629815f02aa) (w 0x8245f48c9e888f 0x244c0c5818d011e 0x53c092897917ca 0x8245f4800b01d2)) (q (w 0x244c0c6818b011e 0x10f436d451d97ca 0xe84419801108fe 0x3cc2fb86eb0dee) (w 0x15044a187210796 0x1e54408837b1112 0x18f441a8861105a 0x27c5f28c490c7e))))) (q (q (q (q (w 0x4944cf88128023 0x11fc4ab877b1292 0x1494384871b0dde 0x31c2079c63f0c7a) (w 0x312431f83130b8e 0xfa41db8c1f0743 0x2084092814f00ca 0x3a4409883d1902)) (q (w 0x1494384892d17ca 0xf2e31f863d1892 0xf2c21ec37b1029 0x267a079cc4901e6) (w 0x21441bd8ac31252 0x3cc41f881b0f06 0xcc1c783b50012 0x57c01c82a50ae2))) (q (q (w 0x1c2437784af0306 0x14740c580110a4a 0x314c0b1815b088e 0x244c0bd8be5031a) (w 0x18fc31e8c491912 0x465f285f711ba 0x320406685311051 0x20d4428808314c6)) (q (w 0x312441f800b1036 0x3ce5f2818d0316 0x10433080d10905 0x206400581710b66) (w 0x7640ce827d0f22 0x165c305837b06fe 0x255c43e853f0b3a 0x1bbc31f863d0a9e)))) (q (q (q (w 0x1c3c4b287090e36 0x100a020c70d10d2 0x2104471814f14fe 0x20c64083a11042) (w 0x1bbc020800b107a 0x18fc31e85250e12 0x6340c5817b1892 0x334298404197ca)) (q (w 0xdec4a08943103e 0x20b440888330dce 0xed4079804110c2 0x5ec624838f095e) (w 0xe4644818d0ae2 0x244c0c1815b0316 0xcc22388dd17ca 0x58c152815f0a3a))) (q (q (w 0x2f942fb801118a6 0x1c6c1bd89568023 0x1eac3d785250e12 0x147400887b90f62) (w 0x58c0aa88dd088e 0x3224624863f0c7a 0x244c0c6817b18a6 0x461a587cb17ca)) (q (w 0x10607f8095027d 0x26204ac0670cc1 0xd8c31a40f380d2 0xd2e1de8560854b) (w 0xaba1b1c08b13c9 0x62c005425f84be 0xef626d8a8686ff 0x130c485837f13b1)))))) (q (q (q (q (q (w 0x1ea464087ff06ff 0x1f4175891d02a6 0x2f942fb88091742 0xf2e5f289a90686) (w 0x292c02c86931239 0x1f450983cb088f 0x2f941a187730ffa 0x23c22343cb9742)) (q (w 0xdfc3bb44479426 0x24740aa876b1902 0x17dc3c084471352 0x284c0478be505d6) (w 0x1dd45d080110466 0x105420583cb0466 0xdfe1ff8ba10022 0x202a1e5cb670015))) (q (q (w 0x5ec4a1854f0be6 0x251410680cd1006 0x292c1bb8059123a 0x103c3fe8b371426) (w 0x312440081610ee6 0xdfc1ff8be50686 0x204228ecba10106 0x58c298c779081e)) (q (w 0x2f94223851d0466 0xdfc1ff8ba10022 0x14762228932888f 0x207c471818b13b1) (w 0xedc48e810b0a3a 0x2cdc50989a906ee 0x20b441986e70a62 0x3124175823302c6)))) (q (q (q (w 0xdfc1ff8ba10022 0x2f942f985f70bf2 0x2ebc1e5453f888e 0x49428e87fe8797) (w 0x24741bb83b70216 0x103c3fe8b371426 0xf2c07481610ee6 0x111c29f88011012)) (q (w 0xd0c62482eb0bee 0xdfc1ff8ba117ca 0xf2e04689aa86ff 0x171c223cb330e5d) (w 0x270c41988370b3a 0xd24624863d10c2 0x17e41bf8011041e 0xd265f285f30bee))) (q (q (w 0x153c41e83a10f61 0xe865f285f70bf2 0xc4c55085cd0dc1 0x21443dc85530aa2) (w 0x18d464c83a1107e 0x25942ce859b0af2 0x18fc31e85250e1e 0xdfc008820f1892)) (q (w 0x2f942f985f70bf2 0x18d41f18b848a7f 0xd9c29f83490c6e 0x55413880110b1e) (w 0x20f42a788508693 0x20e42a788468a7f 0xd260b183488a83 0x23140b085251001))))) (q (q (q (q (w 0x9342a7859d0e6a 0x5dc1a488031016 0x312431f863d02ea 0x163c008820f0686) (w 0x2f942f985f906fe 0x134c62588b48693 0x2d1419e86368b2f 0x55c40687a90b2e)) (q (w 0x149443e88010b8e 0x1cbc37d88c510d2 0x153c2ce872d0e6a 0x18f440188091016) (w 0xd0c62482eb0c7e 0x17e41bf8011041e 0x165e5f285f30bee 0x165a2e6c2c517c1))) (q (q (w 0xd245d080111206 0x200c438880a8693 0x83c1a18c490c7a 0x17cc2fc837f0022) (w 0x18f4438459797ca 0xdfc008820f1892 0x18f4223859c8caf 0xdfc008820f1892)) (q (w 0x62c07582ae888f 0xe3c01983b48dc3 0x53a019c9a511ea 0x3a409282af03fe) (w 0x1b8401c80330016 0x15e442088210c72 0x2bc425783a11902 0x1ec40b1815b105a)))) (q (q (q (w 0x240c141828b02aa 0x195c3bd883d088e 0x17dc1078c490c7e 0x165c11685710466) (w 0x445d083490b8a 0x2f942f985f90b1e 0x20d464089288067 0x1ee40ff8163029e)) (q (w 0x5e41418155055e 0x89c003800901d2 0x21440088ba1045a 0x7fe5f285f30bee) (w 0xa2e48182830dc1 0x269409488f11035 0x56c41a8c811052 0x2c0aa87b902c6))) (q (q (w 0x20fc42881ff0516 0x165c11980330f06 0x4462483490b8a 0x17dc2fc837f1742) (w 0x21ba019cbe50be6 0x441078c490c7a 0x28ac40141ff86fe 0xac42a781fe8517)) (q (w 0x2e842fc80330516 0x7fe1a18be50022 0x7fc405822717fd 0xd0c2f980330352) (w 0xce5d0801117ca 0x207a0ffc0e9029d 0xd0e419828b9622 0xd262ce854f1071))))))) (q (q (q (q (q (q (w 0xdfe31f863d0779 0x2e8462982351085 0x21e2008c0330022 0xce31f863d081a) (w 0xc021d0c0110fe5 0xc7c0bb89610e86 0x111e0c982ae877b 0x18e22b8c23f13c5)) (q (w 0x27c457145978b0a 0x171c42346578b0a 0x9740bc46e7908a 0x1c861138ae48e37) (w 0x1cbe42785c71095 0xc7c4b081fb06d5 0x21be2e387e48eeb 0xb8e171822d06d5))) (q (q (w 0xc02438c54f0c0d 0x2bb243cc12d1782 0x372444c63f0c7a 0xaba06ec6590cfe) (w 0x8dc104467f8312 0xc0c195871a916b 0x97417e48dd860e 0x96429048f1864e)) (q (w 0x99e13382fe9227 0x2a494caf90db5 0x5dc60c4933985e 0x250e4f886349283) (w 0x293a224c4490ca9 0x2c424abc63f0c7a 0x68c2f44961892e 0x21ea0d1cc171286)))) (q (q (q (w 0x18fc31e849f082a 0x270e1bb89f8933f 0x2b2a478c11f11e1 0x99417f49e38652) (w 0x68c0f2894293e3 0x28ae00481c893f3 0x2bd2527c43b18f9 0x2d2a3abc6430eae)) (q (w 0x149c30e4a67845a 0x35c44045278bd6 0xa622f5c2bf092e 0xca4180488184aa) (w 0x18fc31d8b5a94ff 0xc64112866a950f 0x18da335c63f0c76 0x6fc0594a339466))) (q (q (w 0x16b42c184329597 0x5fc3ec44338b52 0x8fc1b54ae59026 0x2cce61a85aa95db) (w 0x32613780c90e0d 0xa3c055853b1221 0x2ff2137c1250012 0x5e4092826f0a76)) (q (w 0x11bc06480070012 0x2402c8b7c8193 0x3245fb812b0392 0x11bc1ba83a50a0a) (w 0x208c35188148193 0x13e46348973105e 0x11bc1ba83a50192 0x129445b863709a6))))) (q (q (q (q (w 0x168430e85ef0be6 0x247c31a85830d8a 0xdac11d824315da 0xdac11d8aed15b6) (w 0x2d7a121c8c90193 0xec0d98197011e 0x57c00480070866 0x18744b1852b094a)) (q (w 0x16a42d6862d0b06 0x15ac19285f30be2 0xee121823f0192 0x18720cbc62d1479) (w 0x2d1c1fe426f894a 0x2c098808b029e 0x1404289ae851f 0x31b40a7428f851e))) (q (q (w 0xa3c1e2805707de 0x5fc06b8920851f 0x20e43f0879904aa 0x2a6c3e587f3108a) (w 0x1acc26581cb0216 0x17cc2568467051e 0x18b431885f10c3a 0x16b420d84210b52)) (q (w 0xce419b83250612 0x15ac0ad85ef0076 0xee121823f0192 0xa3e30e89630865) (w 0xce6008834d0fa9 0x32401d8197051d 0x57c121856b047e 0x18b4295861c8077)))) (q (q (q (w 0x15ac01d85a90b5a 0xee0648243047e 0xa942d440c9963a 0xec30a86110192) (w 0x2c4447c851e8077 0x1fca064c0d70926 0x136c3d9419784aa 0xa3e32588868487)) (q (w 0x822152c01116e9 0x10ce002801f0396 0x20fa256cb730d19 0x2d8a282c7e502fe) (w 0x14ae0fb81f30086 0x10da29dc0110ebd 0xd7230ac2170e62 0x94c14e46a3842e))) (q (q (w 0x66c13e817084a7 0xfac1bd88388337 0x280c42b880684fb 0x1f840bf88388d67) (w 0x1934426470783ee 0xaec51f47318ca2 0x232616f8bcc8ebf 0x1c3245ac07d1169)) (q (w 0x27543e546818d02 0x280e0c2820a9243 0xdb251ec1d90c49 0xb2458b4a3f89c2) (w 0x279e18a89e695b7 0x6f2576c1e71771 0x8bc0bc41bd8086 0x138436d4b178452)))))) (q (q (q (q (q (w 0x6f40fb4b1d89ca 0x126c43b41bd83e6 0x21de2728a3e8937 0x6021a5c1a10695) (w 0x1a640f981f50026 0x112c1ba40138cba 0x1a6619481788303 0x2e3251fc0870411)) (q (w 0x2344d84b43836a 0x1d54562888496b7 0x126c3328b1d10fe 0x21fc384827b06b6) (w 0xfe213dc87f0d8e 0x8945d14ac58782 0x61c1ce8b4a96bf 0x2d8e20c875c873b))) (q (q (w 0x16b213fc27f02f1 0x23d21d7c3b3075e 0x7c5a44b73955a 0x2df6125852c96eb) (w 0x17625c2c4db0525 0x15ac30e45d988ba 0x15a445242e585ca 0x6ee0e681ba971b)) (q (w 0x18da0e6c01113b9 0x10e41fc49dd8bb6 0x136c336443990ba 0x17844dd4ba18022) (w 0x16e42ec85bc9783 0x199434887410a5e 0x6dc0f945d98cba 0x170c05a84c0836f)))) (q (q (q (w 0x130621285ac816b 0x16ac2d68587159d 0x10b621684308b0f 0xa1431a44318b0e) (w 0x2ab461a4587850e 0x11842eb46918b56 0x2b02230c6070c16 0x171c3dd4acf842e)) (q (w 0x1b8c3ff4bcd8f6e 0xaec3d246e3901a 0x2ff65aa830297cb 0x22525ffc491108d) (w 0x6fc4be4895881a 0x26fe10a89be9833 0x206a60fc8f102f1 0x14842918491081a))) (q (q (w 0x312e096800a9893 0xc0418381df0681 0x31a6046820a98a7 0x7bc636c20b0f95) (w 0x7be107806502f6 0x1f2a616c08d1859 0x8143e54a9b9536 0x87e10f835e98fb)) (q (w 0x2752640c415109d 0x13643134c89810e 0x327e24481089937 0x1f2a650c3190f55) (w 0x2f2c3e54ca39176 0x79c0f18c38994b 0x8f611e84309873 0x1f2a218c08d0419))))) (q (q (q (q (w 0x12443c14ca7923e 0x312662485211953 0x32ae3dc8c8d1151 0x13a442a8c8b1151) (w 0x1df2454cc491956 0x13a44244bd197a2 0x32ae631890c9893 0x21321d9c3b30079)) (q (w 0x148c29084150922 0x13a412c8888995b 0x32c615d8846995f 0x203a659c4930f1d) (w 0x149426c8cb5881a 0x13643794cb78a42 0x6fc11482089973 0x26d409e878a9977))) (q (q (w 0x26d4503878e827b 0x281e06b8798936b 0x1e263c783470f11 0x8be11781830415) (w 0x9aa65ec2170eb5 0x224c2ce4a2b9456 0x1a960bf86a49127 0x1dba2cbc32d0b2d)) (q (w 0x85465fc7830576 0x16b2660c35d06b6 0x153456e4cc38ada 0x1ff4035877295bb) (w 0x1f3c56187c8998b 0x32a663c7c50f86 0x742054c0a908ea 0x1dda065c40b0a12)))) (q (q (q (w 0x213a284c78509b2 0x20ba664c7b50632 0xc3c3d94ccb8ca6 0x5fc3538b9e999b) (w 0x333e4968c768d4f 0x1df2668c5ef1089 0x17e441c4cd3842a 0x335e53f817899ab)) (q (w 0x19b437e83c70975 0x335a1e3c4d714a6 0x226c6644cd78e36 0x4bc6254cd986b6) (w 0x105e37684169897 0x1d7a376c30f0ed5 0x32f266dc64d042e 0x95429d4cbd8ca2))) (q (q (w 0xc343811299bb 0x44e63b883e8007 0x10fe25d843f0971 0xc02343c17f1929) (w 0x102c4214c9584c6 0x2f965f287b899bf 0x33863ec82bb1035 0x25f2639c65318e5)) (q (w 0x208a671c5a903ce 0x339e4248ce589b2 0x1ea2267c43b099d 0x160c53b4ce989b6) (w 0xc9454e81a299d7 0x33be19b865699db 0x210c678c03b108d 0x192c3228cf39092)))))))) (q (q (q (q (q (q (q (w 0x20e463b877c99eb 0x1fc463b877099ef 0x210c438884699f3 0x305a67dc5c51072) (w 0x91a67ec1770666 0x1f2a67fc17502ee 0x177c60b43398672 0x340e11f86729a03)) (q (w 0xdaa682c415110d 0xdec41d4d078476 0x1e4424f881a9a13 0x343624f87f89a17) (w 0x10343c1849f0ed1 0x343e29085231a16 0x2152688c06b0ef9 0x1e32689c7a1093e))) (q (q (w 0x13a43dc4d0d9a1a 0x1eac274881c9a2b 0x148426c8c8a9a2f 0x13a43da4d198a4a) (w 0x13646894d1b909e 0x124c3d04d1d9a1e 0x345668a88549a3f 0x219a68ecd1d1a31)) (q (w 0x14842918d0b0816 0x31ec40c4d218a32 0x209a691c7ab101e 0x1eb4415882504b2) (w 0x44c3c142599052 0x33be0bb8cee8227 0x213c4128cb91095 0xc0454a8b1e9973)))) (q (q (q (w 0x13e609084f91886 0x32da58fc40b110d 0x3474284882b17be 0x33946404c439a1e) (w 0x320629285210a12 0x32de4278a2d1095 0x1484292840b1a2d 0xef612e83bc99cb)) (q (w 0x21f268bccb71099 0x1e0c445877f180a 0xc0411f871a9a4b 0xcdc6834d2786d6) (w 0x263643f898c9a0f 0x26324e6c3331399 0x2f843b84d298a9e 0x2f863fc87f10fea))) (q (q (w 0x25f2695c9cd04d9 0x5cc11f8d2d8ace 0x34c6550859a9a5f 0x102c29281f10e11) (w 0x91e0f282469a67 0x167269ac6f71621 0x34de2a784150432 0x2c3a449c54f1125)) (q (w 0x17cc4234d398432 0x339468d88849a77 0x346a672c87f0e12 0x22144438d25082a) (w 0x124468dc87f0e8a 0x12446384d3d8bfa 0x210441e87b10b8e 0x2074667870898e3))))) (q (q (q (q (w 0x250a667c7851152 0x31444424d3f8be6 0x32326a0c51912d2 0x221c645cc8b09d2) (w 0x13a45ee4d43910a 0x1c246a18d0f1a26 0x31245e64bdd90fe 0x1d74477854d0c0a)) (q (w 0x221c3a28d1507fe 0x21fc5ee8d41110a 0x5541d0851918a2 0x23be2fb85f90be6) (w 0x1ed25e6c4930f35 0x2f425eec76b082a 0x1faa624c3ff07f6 0x124c3c64cf999f2))) (q (q (w 0x221c52a8bdc9a1f 0x1e14682884e9a2b 0x1e1a68acd151a0b 0x34dc3b44d418926) (w 0x218c4338965093e 0x1fe46868cae9a8b 0x1fdc3fa85f30022 0x443fd87710f4e)) (q (w 0x1e1469c884e9a8f 0x1b9e37386269a93 0x346c4238d450c81 0x5546a385f90be6) (w 0x23be28c88ef0bee 0x35164278c991a91 0x23ba6a3c5c71119 0x1e32477c15b02be)))) (q (q (q (w 0x2140a74be197c2 0x121421e89489a93 0x148438486ef1822 0x31e61ec8c78887b) (w 0x1aca054c28d0151 0x44178428d83d2 0xbbe00882ee85e3 0x2e7a1a7c011069d)) (q (w 0xa144a046b38a2e 0x2d7e3288b5e9283 0x33ba5c2c50d1709 0x194444d4b9f8076) (w 0x126e288849a9137 0x25c221ac6490869 0x192469b4511868e 0x251e27d894692e3))) (q (q (w 0x226232bc1770cad 0xdc45c648998246 0x26fe1a389be971b 0x336a352c34d0d49) (w 0x441794cdb869a 0x21ee325887a85e7 0x1c1a30ac6510c29 0x193c58747078022)) (q (w 0x9f6289827c961f 0x1d7a064c50f0191 0x143c6564513868a 0x143628686f28ebf) (w 0x2f5a27cc32f09f1 0x143c45446f38022 0x220600888808a1f 0x126a44dc3471135)))))) (q (q (q (q (q (w 0x191464d449b8c96 0x17762ee89469153 0x26fa065c64f0195 0xb343ba49478c9a) (w 0x18561a386148eeb 0x1a9a289c64d0a25 0x145421f46a7869a 0x1a844b4843c887f)) (q (w 0x2c02c83fd1a86 0xd9c18f81790d5e 0xab415583070602 0x31440af81550bf2) (w 0x56c28c85f70be6 0x3ac0a3814b019a 0x10f64778b7701d2 0x10f41b282a10601))) (q (q (w 0x349a150c8ef028e 0x44c40d443d96ee 0x145620683e88227 0x1abe2928c8b0a41) (w 0x1a824dfc40d0d65 0x16344de4bd780a6 0x22c488845506e6 0xd9c1328bd70016)) (q (w 0x53c50f8303060e 0x7a428c85f70256 0x23bc5bb82a102be 0x4fe05f813e8b1b) (w 0x189c2e38cf71031 0x24b40898c71199e 0x148438588fb0e12 0x9944c5851912d2)))) (q (q (q (w 0x10f41848a1f060e 0xa840af85f9029e 0x31440aa858d16ee 0x7a447785f70be6) (w 0x5e2089c15b0a32 0x2a741b5443d8312 0x10f4157458d96ee 0xef42c682f70016)) (q (w 0x2ddc08981270246 0x44e15081e911de 0xd9447782a30601 0x33dc69142a18226) (w 0x31844dd8b0085ef 0x1c24496888505ee 0x115c063852108ee 0x49c09189690a0e))) (q (q (w 0xa8408581490256 0x17e408982cd0bce 0x3144257815f02aa 0x146447785f70be6) (w 0x1a8400540c782b6 0x34441f441139246 0x2c35083b7102a 0x23bc06385f717a2)) (q (w 0x31443578709125a 0x57c28c815b0be6 0xa8607480eb02aa 0x205c40989f310f9) (w 0x10f620a8d2485ef 0x83c42188470692 0x21a4373830906d6 0x1c2c386896511f6))))) (q (q (q (q (w 0x25a464083498e1e 0xa82257cd450a32 0x31442fc84af0226 0x14642fb85f302b6) (w 0x23bc063815502be 0x2b1a089c0e901d6 0x244422a846906e6 0x2f5c005808b0543)) (q (w 0x2423e80908a0f 0x44c0a78507000e 0x17dc0af8155095e 0x31440f488ef018e) (w 0x17e428c815b0be6 0x14841a48d448227 0x56c0af85f318a2 0x44c09589690bee))) (q (q (w 0x31c28c815511de 0x111442241138bf2 0x12be20a877c8693 0x1ecc4248caf1089) (w 0x34543be8843108e 0x57c0aa851918a2 0xb5406385f702b6 0x1cbc50e40c78226)) (q (w 0x33b2089c79b109a 0xc941de894303ca 0x1ddc26d876a877b 0x19cc0f483bc8a0f) (w 0x32721dec5f3018e 0x221c44e8bdd082a 0xa8c17f458d910a 0xb544a18b610bcf)))) (q (q (q (w 0xc941de82d1059a 0x33fc4fc42d5818e 0x189e08886aa877b 0x208a355c3a11109) (w 0x1aac373c7b309b6 0x18144dd8aa88d57 0x24b443487f919f2 0x2214384870d0022)) (q (w 0x18d426985c50a42 0x3a412f487d8c72 0x26941b1800b0326 0x1c24008892d19f2) (w 0x97e0f48521110a 0x11541b180e9088d 0x134c26589cd1592 0x21f42c1837504be))) (q (q (w 0x8fc3558a9502f2 0x7a41de8d070bf2 0x56c628815f02aa 0xb54063836b0a32) (w 0x134c2f4863684bf 0x111e2a78b0e877b 0x1fc43fc87710432 0x442fc887d8fea)) (q (w 0x1dc24dec58d11df 0x1fd43f887f912e2 0x2214387801112ca 0x162c55949cd8a42) (w 0x444438bd11172 0x273426984cb10fa 0x1aaa43ec9bd0bf2 0x120a45cc51918a2))))))) (q (q (q (q (q (q (w 0x9b415789cd819a 0x69c2b68375089a 0x276c265843b0b5a 0x221c26988ed07fe) (w 0x1fcc00888850ec2 0xcdc43e83671172 0x56c628825f0666 0xb540aa815f0a32)) (q (w 0xcdc1998179018e 0xef212fc0c704be 0xe842c68885152a 0x15b632b8178877b) (w 0xb441668365077a 0x55416a80c704be 0x14640ad8c5102be 0x9b433f800a84bf))) (q (q (w 0x26f4136c129024a 0x9c62443bd82ea 0x34ac2fc82af0326 0x2214443812509a6) (w 0x7a41de88ef0b1a 0x57c0aa82d5018e 0x51c28c815b18a2 0x18da1dec25f0292)) (q (w 0x134c43485f919f6 0x31c1d088850ec2 0x14640ad8c5105aa 0xef61de83650562) (w 0x5540ba826d1171 0xb5412f814702b6 0x31440aa86aa84db 0x19fe16a851902b6)))) (q (q (q (w 0x23d431b89db18d5 0x1fac496889490fb 0x2c43e836319f2 0xd8c56448958ee2) (w 0x276c005887d0bca 0x4444284d30c6e 0x17e40bc8333112a 0x57c33f8129024a)) (q (w 0x97c28c815b18a2 0x31c1de8d0705aa 0xd942b6425f84da 0xef412f82d1059a) (w 0x5ec15740c7818e 0x31e2f980c684bf 0x31a136c54f1a71 0x1c2469040c78bee))) (q (q (w 0x58c063882e85ab 0x18140eb8624818f 0xb1443488fb09d6 0x28b43b08a530eae) (w 0x75e2e380110626 0x20ba162c00917ad 0xb4433943bd82c6 0x15b624b879889d7)) (q (w 0x2d840f08ced09d5 0x13ae1928943156e 0xcfe140833f055d 0x32622f2cd35113d) (w 0x1d5a33fc98d145a 0x20d4419883712d2 0x2c441bd882090fb 0x103c3594895890a))))) (q (q (q (q (w 0x313c430898c9173 0x26f611687ca91df 0x2a7617a814b055d 0x257c62d82050396) (w 0xdac0b987cb0306 0x2aa616880c7137a 0x53a559c2a705f9 0x7f44d482af05f6)) (q (w 0x2aca55bc1fb038a 0x8340c5891b028e 0xda455b89f1175e 0x346c4174ab38742) (w 0x31440aa815f1566 0x249c17e4ab382b6 0x82404181490112 0x23bc65b4ab7837e))) (q (q (w 0x5e455b83a11a36 0x2acc648836b0562 0x57c06387cb1552 0x211c0ad8c5102aa) (w 0x32642e3853e91df 0x1c3443d88690c16 0x23ba559c8a3082a 0x111c3f748ef8bf2)) (q (w 0x443fa87f10ee2 0x136421e8824888f 0x221468288870e8a 0x12443f74ab790fe) (w 0x2c060088447158f 0x19fe4c6867f0a7d 0x23ba5bbc4970f2d 0x32bc3d348ef82c6)))) (q (q (q (w 0x1fdc3fa87ef0ee2 0x1fba5d7c0110ff6 0x20c43ca87af03ae 0x2ebc69e88371066) (w 0x57c4238c51121a 0x2aa42fc815502b6 0xbf20ebc16311de 0x814104829f0292)) (q (w 0xb344ae817903c2 0x1f2c2b8891f046a 0x329a14fc1d7018e 0xc4c3f742d385a6) (w 0x231431286af0f5e 0x18243a3874d11f6 0x211c42288490b8e 0x31440aa815f177e))) (q (q (w 0x15e40f082050412 0xac4166895d02f2 0xa7c3e5891f046a 0x31c0eb82d30ae2) (w 0x2a74102429f8bf2 0xd94486818312be 0xa7c06387cb06ce 0x25740f38982859b)) (q (w 0xb344db836705a7 0x75e0eb829f06ca 0xcd40bc81830a85 0x17e41b381d70662) (w 0xa7c06382cd0f96 0xa7e1d7803c83af 0x1f2a0ebc16303ad 0x19fc68b40c7818e)))))) (q (q (q (q (q (w 0x75e2fb81d6859b 0x20da189c491105d 0x7f41fc43318922 0x127c20a86d8866b) (w 0x1fbc3b885c70a9e 0xd963fb87f10f1a 0x13ac5b081490411 0x19cc64882d11286)) (q (w 0x51c15742d1864a 0x27e438d8a7f0eea 0xb441b48227045a 0xb460eb80c7064a) (w 0x15c411a82d91925 0xda42fb82d086d3 0xb460eb8325018e 0xda60088b010ff1))) (q (q (w 0x87411185cd0cb9 0x1fc43c687ef0ee2 0xd3c1b487f90fea 0x62c471421d8022) (w 0x23c4d889a9029e 0x16344438bd1134a 0x56c628821d105e 0xd44148816302be)) (q (w 0xb440aa80c703d2 0x21342488830843b 0xda656387f8869f 0x155a1d7c4db1051) (w 0x56c3cc44eb8b96 0x8d416c8b308ae3 0x75c168821d018e 0x13a448940c78bf2)))) (q (q (q (w 0x21a421e888683af 0xd943fa421d8ec2 0x1fda168c7f90ff6 0x1fec3fa87f11a8e) (w 0x10f60c18c5a86cb 0x1d143ce854f16f5 0x127c4318d1310ce 0x2ff22c6c2cd10fe)) (q (w 0x286a2e6c12702a6 0x9b43b9467f8592 0x9b61a38803100e 0x9b43e082c917c5) (w 0x1ea2357c7890a32 0x201c406880903ae 0x1abc0a98bd50db3 0x2f444668a6e8e8f))) (q (q (w 0xa3c68a8ab70016 0x2f4a3bac51918a2 0x54c4428ce514de 0x351c4044863824e) (w 0x292c67248cd901a 0x218c005411f823e 0x146462887470eea 0x54c1a04775818e)) (q (w 0x1abc180817502e6 0x3a409182af0326 0x265a431c265018e 0x23be0048ab7025a) (w 0x64c18081751419 0x3a409182af02a6 0x99443188ef04ca 0x31c3ba851918a2))))) (q (q (q (q (w 0x200c46688068eeb 0x1e5c6a3879c90c7 0x218c164879b0f42 0x1d1a466c7bf059a) (w 0x1dd4158858d018e 0x146462880c7119a 0xa9c19582fc8e8f 0x25644ea820d049a)) (q (w 0x5bc0938083038a 0x2c0418127029e 0xcae3a38519018e 0xd4c3d08af50f39) (w 0x2c4429f43538592 0x23ec43483530c16 0x1c2c38682590dde 0x1b644b485210e12))) (q (q (w 0x31440a780cd02a6 0x33465c453f8a32 0x3144483814f0a7e 0x1734101453f8a32) (w 0x53c0e28307054e 0x4ac0a789a900fa 0x31c195807d0a7e 0x2264157432b8e8e)) (q (w 0x1cba29fc26501d2 0x2f4443d8c051566 0xac40a7891d00fa 0xcac29f80e90246) (w 0xcae3a3851918a2 0x16362c682c90f31 0xcac28c8c5110c6 0x54c3d3432b818e)))) (q (q (q (w 0x1fd43fb82d103ae 0x146462880110ff6 0x14642c641d78656 0x146462881d710c6) (w 0x1f3a0ebc5f7018e 0x1e8c3e987cd195e 0x5640a8826d0eda 0xcae29f891685a3)) (q (w 0x1736083858d81ca 0xb4606381d705a2 0x146462e834712cd 0x41c168858d0db3) (w 0xfe2168c1d7018e 0x47c181807500b2 0x1d141ff830905ee 0xa3c65e821d163e))) (q (q (w 0x2d0c4f8407590fe 0x1aa41588309055e 0x85c34682cd197a 0x2c07082650f96) (w 0x31c43181d700ea 0x1d6a03ac2d10f96 0x2c7443b89e708c6 0x18142aa811f910a)) (q (w 0x21fc16382c30e8a 0x213c41d872f196e 0xb4443187cb00ea 0xc2417e4075818e) (w 0x32ec107871b0eb6 0xbdc4ad8a4b1912 0x2c7c3a283ff00e6 0x218c43f828f043a)))))))))) (q (q (q (q (q (w 0x422039c1c5018e 0xea40bc80c5818a 0x32ec1fd838d074a 0xbdc15780810306) (w 0x2c7c3a282b107fe 0x21fc166828f043a 0x1cc00580e104ca 0x210c0eb82d100ea)) (q (w 0x2c02039c5f70922 0x1fd40ac8771044a 0x1d628c80110fd2 0x2b042e385930c49) (w 0x206420883d0622 0x5c457c830d0eb5 0x2234232836d0db6 0xb0c20884130102))) (q (q (w 0xa3c4428755058e 0x218c1b2887f059a 0x31c0eb807300ea 0x155c0ec875a8103) (w 0x139427086050c4a 0x1d5c3a287550586 0x1cbc41d887f059a 0x218c42783111096)) (q (w 0x1b0c45440e1818e 0x20407041d989b2 0x75c039807506ca 0x111a039c491018e) (w 0x1ca03ac771044a 0x54c67440738bee 0xb52040c0cd0a1a 0x1ff426d840b03e2)))) (q (q (q (w 0x53c0a9807f0f52 0x31c401854f0102 0x2c4d287fc8103 0x200c06680e91752) (w 0x1fc69987fc81c3 0x2043ff80e1029e 0x200c2a787c10d5e 0x31c4838809018e)) (q (w 0x2040ac826c8103 0x31c36c80c70f82 0x49c54187c48103 0x3344d489610906) (w 0x255c03f84d31236 0x102c37788c50f86 0x182c52387450e9a 0x31c3c482c90d5e))) (q (q (w 0xd1c3e4854f0f9e 0x2c3c3b640e18102 0x31c070815910ae 0x2041a387c90a9e) (w 0x2062fb80c70db2 0x386181832d19ad 0x14320ebc0c71009 0x2c5c10141f189b6)) (q (w 0xcbc19482a702de 0x49c0418c3d060e 0x14640e28915043b 0xb3603e816e84db) (w 0x48c180814f065e 0x2c13280e905a3 0x9b62e6851904da 0xb5628c85cd18a1))))) (q (q (w 0x1cc063826d0101 0x8341148c7e8103 0xddc539817b0416 0x102c3f58b371426) (w 0x2f84523807d07fe 0x443f8878d0592 0x9b40ac807484db 0x2043f487bf0a32)) (w 0xda203ac0c70022 0x20403a80110a32 0x2c0e2821c80eb 0x8181d2))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,2139948428184489377798),(7,370242004494155684002153376734995344924686),(8,516155),(9,50180425800181033961131493015947657256),(24,25390246351217788077613065),(25,299612925157396176192720281617),(29,139104932995265),(32,386607293668238145668766643469147292467217),(34,6774557567550973927755008600244294),(36,124824321182498850242396171),(45,15717511525130361974661126),(46,85837127803408787347546131),(48,111611974123661),(57,41875712499087294454457318150903701598),(58,337599989490851838629855240043234178351167),(64,5132004284896811715662526419230854),(74,14942218493972044701702),(75,1085497268139139241),(80,7160007531152248088733600763568157),(84,134700644655253),(89,103366643761299),(90,9003105606939358675099),(97,47189460052425859839010432891090083866),(98,65288783476244755810246792),(99,1116998822741934174),(100,34760196396652087292125209),(101,4169432588352093806640),(110,1992356458997280227334),(112,9334894775044075225242),(121,82209907568657337390530567),(123,31073828172354534151408020882800689166),(131,12416393279),(137,7626810007715158032248881940398136),(139,86322065850502),(143,174245343018581123484384259041466763305000),(158,1116992773347090489),(159,85837127663793350608363532),(184,222104838832168),(192,1094495120135913672),(200,100067437764751),(203,102262299353139),(205,1819518574713471015),(209,76473708765688919074701484),(214,900821640501395593),(219,91276187042908412123127846),(221,1918682085339187970058),(222,747805850989588476222392074278),(230,11585073225236054728730),(232,1585329197751697487),(235,1116993321492529216),(236,316950433269001833483510415420),(247,3288653839),(248,38689869415704284327288854),(255,100615649910926),(271,96718788228421268019683345),(279,824254950418817166),(286,1121528812594897041),(289,85768417288283),(291,8855504605810728960144),(292,1080969475564880016),(293,123709286916303),(297,93694038682141518159069203),(300,480520577804869152488502464714038332555327),(301,34456525915544702910005266),(303,828762948696719399),(307,1094478076094898346),(308,1094478076094660755),(311,9187577554573475643545),(317,174245343505366383425907045336826421542952),(318,12323460919185424113678),(319,101716839465128),(325,103371422700243763445039126),(326,1080969473349263407),(327,4464548966684519170110),(329,104575551798932480008347677),(335,8892123369431062618246),(336,8929210533253850742922),(338,11437499272096421175334),(352,11806492703664504217625),(354,8929210522808490254475),(358,8265006132368071917711),(360,5132004284896811693144528282370195),(361,76171477306276164662591656),(362,614074783519912134850158207039),(364,9335169526511208620205),(368,106115288629401),(369,1121502422705234089),(370,9187577559522083152025),(375,1414163272303001642),(376,1414163272303001626),(377,4722789853673566847002),(393,15033376857),(405,6899911046515867697286),(408,1135030259722166361),(410,7674777890848593273003),(412,102266796621887),(415,57128534202868602909147270),(417,103372086810108639601950742),(420,16241090643),(421,36271648864101102483046444),(423,1117024664016519257),(425,7707939644313055034628114230009913),(433,132505044328583),(436,1117015865373171770),(438,222656742391880),(446,100949106390483070995275783),(447,29319808829433625991946266),(448,846849518089057878094476066888),(462,8523233528353272463529),(464,1523775),(469,119861331747017),(471,9150566911255912357917),(473,1049431081818857606),(478,1581152),(483,38689205319406831163392026),(485,936862533691826311),(488,1747432393037717551),(490,128452353245149422426865676),(513,1139531116342476954),(523,33853022367048455967801360),(526,116562259992721),(534,132505379938449),(535,132506252378321),(536,932341341542989959),(537,6862981525173181931655),(538,13577348635934797389872),(539,111225640025577860217970735),(540,72543814313632103021019278),(542,824255500577480843),(543,856689267197407851383156326406),(545,116009685147786),(548,14352084853336527945734),(560,7627107077052457967525339045756980),(561,1819489987075645487),(572,37783396492989187330867255),(574,932347939485016207),(589,1585333595798102089),(593,123709622419609),(594,136903761952921),(596,7626978365443625745080110658600985),(598,38689094494803559316799526),(599,79172421296209),(601,121510599188622),(608,1085495068646301872),(615,990912328102002771),(629,299616854830509825973505589292),(630,37480131907821365445066780),(636,1139543761330069661),(640,139103053611165),(641,139104060383445),(642,9150620988537844391975),(643,8043483056850581823504),(644,9298140877039728304144),(646,38689869415704834284912662),(647,871585959134056323021737558113),(648,11806492703664302841873),(649,544987236320862256),(650,100948885029553636389298190),(654,4243161012902765838362),(659,75264561540101164989128888),(661,50179614501320403205255507223513284614),(664,8265069165717538734161),(666,1859767),(669,4722789854223926706202),(671,842274297670394003),(672,136354877808745),(673,837766299459616934),(674,1049465718582927530),(675,136355079839911),(676,109413622153383),(685,120410617757883),(687,7627077366491404415415201427030088),(694,10201538649),(696,1581080),(699,1117024664621293736),(707,139104060121269),(708,1139531665762648237),(714,2596448044912654372142095438168120),(715,1139543211641364653),(731,2140056523923073073162),(742,6899906538516717289535),(748,7504798598752878630140239046606888),(750,9335147007962980720844),(754,38689869402193485445447702),(755,846779546699489450),(757,38690090808142421100380185),(758,136355885326525),(769,911162559004888571988586995760),(778,36574175493948579860906031),(787,38689205305894383349358621),(788,4694874476548903830025081086564994970336821300),(800,233105055793214),(810,213856219643910),(811,9335169527061702738093),(812,216055242899462),(813,33853797224871843798024232),(814,213308745809960),(815,213310893555784),(816,222652312666118),(817,224851335921670),(818,224853617901608),(819,1117015859333111863),(820,3449143),(821,309519165813099835279980863505),(822,4722803383716721328190),(823,3547451),(824,40213812257534393097408327299344236566),(825,1139516821147680944),(826,218256548134952),(827,279798327856941718981478326286),(828,3514641),(829,3547409),(830,32946327979816186408239144),(831,36574175471422335386771481),(832,2892057),(833,3514649),(834,3547417),(835,13208337187767436369967),(836,3514653),(837,3547421),(838,237503102304318),(839,1139516821147631770),(840,1139543212715114672),(841,824254950485975182),(842,3187015),(843,102816485294234),(844,1139514622124327080),(845,164380478373928),(847,3350827),(848,73148092670419289255329931),(849,96718788444595699803717679),(850,38689426680315922522431502),(851,255044060801384146818707087374),(852,3547439),(853,65893320060424627098992728),(854,102814740201606),(857,1504258905759932430),(859,3547447),(860,36269877760486248263516184),(861,3350841),(862,3383611),(863,3416379),(864,13872496542762679066649),(866,15906513073),(872,3547457),(873,11806479192865622130736),(874,3099395317538511470598),(875,34155733486843123370377230),(877,224306009833544),(878,193522167455824),(879,7674777889749484298379),(880,828762948696924295),(881,76170370280882236046180414),(882,3023183),(883,119857237205085),(884,3481935),(885,3514703),(886,5756032705081943482384),(887,3383639),(889,10402971711),(891,3514711),(893,3383643),(894,3416411),(896,3514715),(898,316950433269001833483577524284),(899,91282385702865980080119822),(904,38689205292379186219532358),(905,76171477306276165937881288),(907,76171477306276165937889480),(909,842273747646120104),(910,3449191),(911,3481959),(912,869297544769167533),(915,9334894772295564476554),(916,4575283464424284061736),(920,136355549028417),(921,96718788228421268221132829),(923,105561236906039),(924,136352327213111),(925,3449203),(929,95669055742107),(932,316949224343182218854402818104),(933,116011027513491),(936,176480206962750),(937,38690090862203210626949145),(939,37783396492988639789695036),(940,1013409981851123846),(941,4722789856972907184176),(942,1035948324778795213),(943,106394622792082213135155217),(944,230906032537662),(945,76473708761179823231574216),(946,38689869442725882091921470),(947,34760417753075722844979226),(964,864786796167815192),(990,819750799893970967),(991,105565599940671),(1067,864786795631353905),(1068,14832836817),(1069,113813010628689),(1070,113813011112078),(1071,9150233644884560453681),(1072,9150621011627119288416),(1074,4612109392530649776157),(1075,9150666047626010296409),(1076,3449209),(1077,3088705),(1078,316949224343213728106862280752),(1079,9150404784419448447030),(1080,113643749955257346237980728),(1081,11806425166163170754577),(1082,105565331505215),(1083,1824026575072108616),(1084,986399381686542483),(1086,41875712504037242514240564064210632764),(1087,227057741840446),(1088,11437499272096421175318),(1089,38690090862203211029659704),(1090,4722803383716721393726),(1091,4722803383716452892734),(1092,12987016787981905682449),(1093,8855473062466563088465),(1094,36574286196931022201487422),(1095,977397681265098894),(1096,284754923422195783419971215386),(1097,316949224232528776009104212016),(1098,846820508149126330986011418646),(1099,91277699689437103546294314),(1101,1441214007528063023),(1102,8855419025868775497821),(1103,235304079048766),(1104,8855139778499468304443),(1105,12987016787982040104977),(1106,1085495068646342832),(1107,105565600006207),(1109,1094477525801844870),(1110,11437526296992653131814),(1111,981899081869263046),(1112,139104596893867),(1113,53174251825758666165099982740552925240),(1114,132502896590993),(1115,136904298930380),(1116,12322934004626023915534),(1117,842269349062525062),(1118,6936818045462168944774),(1119,37782916796574629567627293),(1120,864791193610469439),(1121,1085463729074946190),(1122,3514721),(1123,2892097),(1124,136901614207129),(1125,37783211921949166332772408),(1127,316941969976585272188461531210),(1128,1013426478418354380),(1129,1013431426891784399),(1130,139103322218696),(1131,3481903),(1132,255044362479333145473217339406),(1133,113809252540550),(1134,6899906535768945041562),(1135,113813011087535),(1136,120406926311558),(1137,14698111110),(1138,3383607),(1139,36574286084320138648584248),(1140,28714386540302495658483734),(1141,614064202171868113228238471190),(1142,3449175),(1144,6899906541816393212043),(1145,2810191),(1146,139103053766856),(1147,1117015865104736310),(1148,2892119),(1149,3416445),(1150,9150593972441799458873),(1151,869293696008708268),(1152,7121294495597676847276),(1153,106114953126063),(1154,113811266068650),(1155,12550627462),(1156,990912328437547147),(1157,120960977100942),(1158,106115557187752),(1159,120409073827982),(1160,986403780940742794),(1162,102816082477195),(1164,4169450606599229603919),(1165,102814404690054),(1166,113811198787734),(1167,1085473625686343855),(1168,93469830922286),(1169,986402131471908998),(1170,842272648134213766),(1171,842273747645841542),(1172,34155253799430815851380785),(1173,1585337444088905808),(1174,3383631),(1175,2892111),(1176,29319698108434588064948238),(1177,792729751819272330),(1178,4243165518152600174618),(1179,76473745672688418151997656),(1180,136352327802993),(1181,138555109933185),(1182,136355549806721),(1183,136354475802753),(1184,139104328556725),(1185,9335169527061367193780),(1186,1040432130981970062),(1187,11806461178466844139537),(1188,1089997568291422291),(1189,1134992872366907451),(1190,8486340029205837258813),(1191,8929061886975671803965),(1192,842269348726947979),(1193,9297942725251046023214),(1194,138548934615101),(1196,102816149790859),(1197,932347939015483531),(1198,9150670557827942449320),(1200,12618117945200270843926),(1201,132505715417264),(1202,3481969),(1203,1117015864567865390),(1204,1135030266030686301),(1205,1080987070167130256),(1206,1040445877024571527),(1207,1116994424628682904),(1208,111225640025575111036100625),(1209,1835103),(1210,8929070911221921120426),(1211,8043712772873949134986),(1212,981898531509231754),(1213,120406792102030),(1214,1135039612819210412),(1215,9298244482376448442537),(1216,103366643826845),(1217,76171477306276163790143656),(1218,846779546565034131),(1219,7084382987553988771984),(1220,8486484158686758821927),(1221,13892731023),(1222,38690090808160015501213752),(1223,1049465170437791912),(1224,102816753819802),(1225,101716906614956),(1226,6973711530860741869706),(1227,842270998531358858),(1228,828762947891413043),(1229,5679292589441038684265956960772106),(1230,1121528814205796553),(1231,299616552525231895232242720785),(1232,3416435),(1233,13892706350),(1234,120410416021643),(1235,100615448510598),(1236,12282159242),(1237,936862532081139847),(1238,13651153631026661179442),(1239,1035941727305842822),(1240,837765749099577482),(1241,9298167940976341516444),(1242,1116998270905163831),(1244,120960977617083),(1245,132505379938511),(1246,106114751733806),(1247,12322888965331215327246),(1248,113643749955255696299327544),(1249,1040455769877454919),(1250,1139531116342493384),(1251,109411541598346),(1252,1117027414004408500),(1253,284754923422200288668865994774),(1254,1540314091997560914),(1255,990912328639144083),(1256,139104060407989),(1257,103915594293390),(1258,96218677321870),(1259,8486322025257252348046),(1260,837765749099683982),(1261,9335169527061703000269),(1262,1139547611231649980),(1263,96768432914478),(1264,134706416476306),(1265,139100906021032),(1266,1085481323139809415),(1267,1842040971433844776),(1268,10268893322),(1269,1085497268072218825),(1270,120409074057386),(1271,127557308907632),(1273,9298248997517256466510),(1274,1085491220020134095),(1275,1085463729074913426),(1276,76473708765688919074701489),(1277,1139544860908855483),(1278,8486186851289478258712),(1279,1080959577744744497),(1280,13872496536165475090457),(1281,792729753027199111),(1282,36574175471426183677476889),(1283,10200997911),(1284,113810661916807),(1285,986404330495197326),(1287,123709890977992),(1288,121510599155912),(1289,114363102478511),(1290,8855301946026721869968),(1291,9150670557827942711496),(1292,1135039612819579088),(1293,36574175471422335386845231),(1294,13872528070710124806169),(1295,95669055742095),(1296,1139544862251253964),(1297,1785951),(1298,1687647),(1299,9335169527061367455961),(1300,1139544861244612796),(1301,73146727512274246242238635),(1302,37783396492988639521259576),(1303,38689094629935189986885658),(1304,27506161805062804009533446),(1305,139104597278893),(1306,990912328639299788),(1307,11806479192865823457309),(1308,138554371711148),(1309,120409141239986),(1310,114852675792886370364956717),(1311,932341891634380939),(1312,1121528813870252208),(1313,4722803380417381056534),(1314,134702725243050),(1316,12765709902292852490266),(1317,114363102093451),(1318,38689205310399632647012378),(1319,120406858768467),(1320,1035925232752582790),(1321,228707009282110),(1322,38690238350587407786033181),(1323,601701730873113600380110192774),(1324,38689094494807957900247062),(1325,38690090763106424826773529),(1326,114363102478471),(1327,932356183876026503),(1328,1085491219147604103),(1329,31133418919787753877528598),(1330,1035942277397692616),(1331,1040437628540108969),(1332,38689205319407381657567254),(1333,76473745663681217957617864),(1334,38689205310397982842601494),(1336,1139544312226996437),(1338,1139544861982859464),(1339,1121528814205984976),(1340,11806425149669825175577),(1341,981886983818403975),(1342,1139540462862344379),(1343,1139513522210095258),(1344,5132046386646391757549858316468368),(1346,1094495120135938191),(1347,28714386544808844065030166),(1348,15975456864323064266808),(1349,136902151184556),(1350,8486439136441965019275),(1351,69521278345119850548519112),(1352,8486484172988263006408),(1353,113811735634063),(1354,1139531116543705242),(1355,1139544860908806301),(1356,1540284404378034201),(1357,792727003308638254),(1359,96217603424391),(1360,37783101318056363772248104),(1361,9335174029560409325768),(1362,9335174027361318961352),(1363,316946806048744554688426737712),(1365,132506990485703),(1366,132506990485680),(1367,1040430481714544807),(1368,1135039612752502985),(1370,116008611299462),(1372,8929066404872709161106),(1373,842274846687944858),(1374,15200693613227263066160),(1375,1089992070801293514),(1376,563001634830377008),(1377,12618090917005437370447),(1378,986402681496125579),(1380,8929215044004196499660),(1381,846779546028318867),(1382,1139544862318362829),(1383,4612194976866689835055),(1384,103916265373864),(1385,96718788498638895332155448),(1386,1441220604597854256),(1387,1139547609687875765),(1388,1139540462862180509),(1389,96718530118121073832067097),(1390,132502963167313),(1391,986402131404865678),(1392,1094478076094898330),(1393,1139544862318100653),(1394,8486430115490425069607),(1395,1035947225267167434),(1396,1089992070801252557),(1397,1139547611365736648),(1398,8744598960837414461610),(1399,846779544618852499),(1400,34156139337734042256015377),(1401,936862535503929483),(1402,14020088512500852293692),(1403,8265136760399987286172),(1404,1842034374364004401),(1405,767558189680284468151704805398),(1406,1085495067505434827),(1407,9298280541962209190092),(1409,1135039612819472587),(1410,1094477525197996179),(1411,8486511180284925698087),(1412,990912328840200339),(1413,2596433175123781686979756030353430),(1414,84628054112583101765001223),(1416,1540294300586934294),(1417,1540294300586934342),(1418,111225898316026437949849648),(1420,309521584070535900716010537016),(1421,8892375600151817486536),(1422,1837537373954220104),(1423,38689795628729638756933694),(1424,9335137992516986142927),(1425,76473745654662473696542925),(1426,69521278340611848713355398),(1427,119861331779730),(1428,1040440927142142094),(1429,8486322025257252274310),(1430,1139544860908757171),(1431,120960977551507),(1433,9335137998563024797872),(1434,120411087610010),(1435,114363102445743),(1436,918845936159113366),(1437,8080601730480551911562),(1438,9150684065326947549362),(1439,299615645461891779186087362582),(1440,1094478076094881962),(1442,139102986313901),(1443,896316391606640786),(1444,1049465169229701254),(1445,1040428282691272873),(1446,1085497266528559277),(1447,1085481323207401670),(1448,69521278340598654573822086),(1449,15975159617400802197518),(1450,9298023808193931911324),(1451,284754923422195782868470538262),(1452,6899906535768877908119),(1453,7637789812264853913735),(1454,98416425255046),(1455,13577312602188029632529),(1457,1035951624051876045),(1458,8929066404873044705419),(1459,6863013050368560021639),(1460,1135009371148263485),(1461,72846045570359781437407376),(1462,67707557569739948162424879),(1463,1581072),(1464,1878064824006098994),(1465,9335137998564434337968),(1466,1049465169229701263),(1467,1035911485299933273),(1468,11806780968675473588280),(1470,1013430876934668495),(1471,120410684416142),(1472,139102919409821),(1473,100065759912075),(1474,12765583798204147130397),(1475,133055739748498),(1476,8264843975289668640829),(1477,1135039611141693582),(1478,1121528813467541680),(1479,127007553347719),(1480,130306759286922),(1481,8043712773423704948874),(1482,121510666264714),(1483,1859699),(1484,128108541304966),(1485,126458401448070),(1486,9150684072473773129906),(1487,1139543762806513837),(1488,38689205319406831364694045),(1489,111225898279992691517685777),(1490,106390195055573523063570461),(1491,29319808793404828972982298),(1493,846779546095444141),(1494,38689869415704834284912666),(1496,12214329391),(1497,12215238719),(1498,842272098110234792),(1499,6936818041062713081990),(1500,846779546095444138),(1501,29319808829438024038457370),(1502,102814606057614),(1504,9335174032310597722319),(1505,1035933472713662528),(1506,102816753819818),(1507,76473487157030168680571050),(1508,121510666330258),(1509,842269349196808334),(1510,1080947480969617497),(1511,833262149740863630),(1512,1080977169931051089),(1513,1135026963334570077),(1514,11677474879),(1515,73148092602847152366018699),(1516,102815948431406),(1517,1008891537675518010),(1519,9150566928848098377817),(1522,9150404801458388541468),(1523,46524764892700989860755427303318700039),(1524,8486434613047034208390),(1525,12885418039),(1526,12886392895),(1527,103366643761295),(1528,12886327359),(1529,12885418031),(1530,4543804502870635753196970512089228),(1531,120409141239978),(1532,11677458487),(1533,73146948904731627220058258),(1535,16643792985),(1536,1008906383766847551),(1537,133049296560245),(1538,9298248963432396005392),(1539,36574286124867380446748728),(1540,73146911988722732079726738),(1541,1080963977804906559),(1542,98967926169768),(1543,1139547611231781052),(1544,3579082729849386164246),(1545,819750799357239312),(1546,9187347846252192981163),(1547,1139544862250991788),(1548,76171219011303095710113963),(1549,1139513522210095274),(1550,833262699832221838),(1551,56524034350027497285066891),(1552,1892466),(1553,9150675059226399129766),(1554,38689205292379185615396889),(1555,981890284097585215),(1556,1135012671428460607),(1557,1990883),(1558,1040445325188653191),(1559,96768768532615),(1560,1085466478122492072),(1561,132503232192687),(1562,1139540462124204220),(1563,9187564045973885362352),(1564,1121528813870096557),(1565,1139547610761617589),(1566,6936818041062713122950),(1567,1085491220020134100),(1568,9335151512112900833489),(1569,58491143595840572172175143684769849438),(1570,1116994972370542650),(1571,1116992773347287094),(1573,120409073868934),(1574,891813343278465159),(1575,123155503849561),(1576,136354475475033),(1577,76169411027718040785748122),(1578,927825092632322126),(1579,15033630809),(1580,1139516820946280621),(1582,864791740279365696),(1583,128104850071694),(1584,981898531710288010),(1585,1135044011469701289),(1586,15100985407),(1587,918845935957803149),(1588,932341891634348167),(1589,1139545409590984885),(1590,96768164479022),(1591,1121528814205788361),(1593,29319919406308679481688093),(1594,131957301805227),(1595,12322888965331215573009),(1596,14832722075),(1597,34760196392146837256249370),(1598,96768433111086),(1601,38689869415704284327534621),(1602,74960522106096258035064984),(1603,869294791224598582),(1604,932341341543014539),(1605,76169927396920719559073873),(1606,7600761199081552486428),(1607,792729752087707787),(1610,1094478076094881946),(1611,1135033563760001095),(1612,9298276032309361516649),(1615,6789090952341407989849),(1616,7600761188634916823101),(1617,842267148361449518),(1618,842268248410013742),(1619,1085473625686343726),(1620,1116971878935371792),(1621,76171514199743971116671152),(1623,2535600816706752579998725724938257),(1624,136343804387383),(1625,864774697849135168),(1626,8043708210992957235217),(1629,842269349196734606),(1630,4169387534761620635695),(1631,9150404794861318774800),(1632,6490985146439458115534816769703983),(1633,1085481872895901865),(1634,7600923328665922953231),(1635,846824135369770964982606528558),(1636,9298239962829606625341),(1637,15033442369),(1638,85766269542459),(1640,2039922),(1641,79169199677487),(1642,1499238),(1643,9334894775044209442970),(1644,6490995067489639504846908025143343),(1645,4464621024277013389359),(1646,38689869402176441069002778),(1647,131947905556559),(1648,9150512902143969075257),(1649,1135039612819316912),(1651,138553095626845),(1652,7084252339178893434944),(1653,9335174030110903369933),(1656,139104395731064),(1657,106111194562672),(1658,106111530041441),(1662,1139544862251032757),(1664,9335147007960497430700),(1665,9335137974922652352681),(1667,1139543209829400749),(1668,1080990361922953287),(1669,9150512885652569923662),(1670,9150422813660022513722),(1671,837753100084912186),(1676,7140032164530180769848697385869400),(1678,58491143595836943402431902241421770843),(1679,1134990677303369817),(1684,316949224232528776009641082936),(1686,9298244507665215881385),(1687,1135039612752240809),(1688,61147084264054562642551903959329931304),(1693,1499256),(1695,9335142502161846821044),(1696,702645111263797276),(1700,113809789468811)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574520,get4 s2574520 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574520 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2454005826505a1 0xd1c3e685cd0102 0x4403a88070fea 0x1ce0398519018e) (w 0x335a03ac2650e4d 0x2a040c0e10386 0x17943bb40e180ea 0x249c180421d8f02)) (q (w 0x10ec2698a6884db 0x19f2168c4d1099a 0x74217bc2c70586 0x76c21a436589b6) (w 0x1b6c57c86650eb6 0x223416382c308ca 0x104c43f872d1a52 0x124414788850822))) (q (q (w 0x1cc06388051072 0x111e67487fe80e7 0x9b2270c5f71079 0x1cc42144e5865e) (w 0x155649786b280e7 0x24a2039c073108d 0x14ec209845b04e6 0x2e141ad8885078e)) (q (w 0x136c63981111742 0x1c0443f86c7061e 0x2472139c011113e 0xddc24243c781d2) (w 0x10a438483fb0dde 0x394628816f0a42 0x31c042814f019a 0x23e4663445b8a32)))) (q (q (q (w 0x14ee28c89670a42 0x14ec1a384911109 0x3940b7445b88b6 0x14ee0e28915116a) (w 0x14ec2fb86e708b5 0x1e7222dc0c70a32 0xfec16483771626 0x1b4447683ff0a22)) (q (w 0x1a343b0828f043a 0x33462887cb068e 0x1464042814f02a2 0x11d40a2421d82a6) (w 0xc0414185e90096 0x134c19786370606 0x21fc38488851a32 0x32241158c1e8097))) (q (q (w 0x26bc10e895900b2 0x17dc402845b010a 0x12a10ec073018e 0x2754618404b97aa) (w 0x714041895911e2 0x54c10e804b08eb 0x201422d815118a2 0x146403980c70bee)) (q (w 0x8761bd88188097 0x14ee1a387510a21 0x1ddc16484750f8a 0x54c0a8804b0f26) (w 0x1cc063880508b6 0x116e02c8af28097 0x2c132899504d9 0x155e673888488eb))))) (q (q (q (q (w 0x2a23ac04b08e9 0x16360b781070a7e 0x164e4d3814f00fa 0x9f22e6c519018e) (w 0x301c4f98c05081a 0x23ec032807d06a6 0x1c2c0a7891d125a 0xd4e29089a70e12)) (q (w 0x207464b80651261 0x54c1e3814f0a12 0xd4c26c800b01d2 0x31c40285cd02a2) (w 0x14642c942d585aa 0x12c16a80c709ca 0x7ec4c142d588ea 0x11d6248855686a7))) (q (q (w 0x9b41848adb01b9 0x2c4c087810d002e 0x111436886ef149a 0x1ecc38a87090a1a) (w 0x90c1488521108a 0x31c02582d5100a 0x12c16a847509ca 0x5e41185f70922)) (q (w 0x2c44242821d1079 0x1eac0a887908097 0x5443cb40dd9586 0x22bc06e87b1043b) (w 0x376589837713b6 0x3743db81510f39 0x1bdc43f86c70952 0xa3c1ff84db09a6)))) (q (q (q (w 0x21a4673889f100a 0x31c24888850ec2 0x5e03980170742 0x5a06ec2c7043d) (w 0x1d8c1ba40178bee 0x90e118843c843f 0xfd41b783db142d 0x2bf41e242d5915e)) (q (w 0xdcc20d821e887b 0x8c40c1820488eb 0x5e00b882289cb 0x142643f86c71165) (w 0x9b402c80090d41 0x2d64106455797ee 0x1a840298059122a 0xf5c38945938012))) (q (q (w 0x247426683c306de 0x16322e6c5931352 0x53c03e85cd0286 0x155c5ea85931352) (w 0x5c0398519018e 0x9ec4f9414383ae 0x18141cc811e84f7 0x8443a2888704f6)) (q (w 0xd6c161875b0426 0x11fa08fc87f0d8e 0xc0c184811f192e 0x227c37b83c100b2) (w 0x133421d874b0016 0x1f2c44284d30996 0x2f2c38d8306823f 0x1a8402980590486)))))) (q (q (q (q (q (w 0x60c1a9427b8012 0xc1c15881bf055e 0x211413280b11632 0x1cc0eb84cb0016) (w 0xd4e00b88bd0612 0xd4c2698c030e09 0x9ec42488bd0612 0x5c0398143023e)) (q (w 0x171c382411f83ae 0x47e248811e8287 0x1be4015868501f9 0xffc1648241013a) (w 0x298c3c4816f090a 0x1f0c06680e506f6 0x2f5c1e0804d029e 0xd1c28c80090d42))) (q (q (w 0x1f24070808109f2 0x53a015c805068e 0x10ec37b8053139a 0x132c266874b0016) (w 0xac442889f09a6 0x31c0398017023e 0x18c45b9402b8922 0xdd44dd8cc28103)) (q (w 0x13344ed844d0786 0x90c00580810996 0x22f419481790462 0x5c08f802b05b2) (w 0xdc4389402b80e6 0x199451e875a81c3 0x18141cc8b1d13ce 0x1d143aa82c3058e)))) (q (q (q (w 0x21fc4428887145a 0x212442283a10b8e 0x1244063802b100a 0x13b4099833c823f) (w 0x18dc22c8585067e 0x187c4f084550c66 0x294466141d789a6 0x1134157821f0326)) (q (w 0x11fc1c981d7016e 0x10ec1e683ff096a 0x75e1418b2c8327 0x10ec15889cd0325) (w 0x221c26984cb0a12 0x1bdc00b8805110a 0x1efc039811f113e 0x64e24880c70056))) (q (q (w 0x2ce2015c02b0741 0x276c21d8483019a 0x1bdc26984cb099a 0x1244015889f110a) (w 0x5c0398193023e 0xae5e187fc802f 0x16b200bc5f7002d 0x13a43d4411f8462)) (q (w 0x49c0054193901a 0x136c5d6421f802e 0x47441188450f66 0x124400b810b043e) (w 0x1aac08ec0171896 0x45e2488017022e 0x1eca10fccb50eed 0x208c42287f31906))))) (q (q (q (q (w 0x5c08b8491022a 0x238400b4115823a 0x45400b8125022a 0x15c02789ae802f) (w 0x5e2fb8016822b 0xac412f4117908e 0x97e0b08972823b 0x210a13dc3bf116d)) (q (w 0x211c41c8799140a 0xd4e0d4824c867f 0x13b642a8a050f41 0xaba2c6c9ff067d) (w 0x79c19e8281050a 0x11c407085031452 0xfec29680270962 0xd8c530842518f2))) (q (q (w 0x57412f85f30b1a 0x53c095880502ae 0x17e4075808b02c6 0x4ac5b38a2512e6) (w 0x3ac512808b029e 0x62c5ad40e1800a 0x1f4c4a98b1884bf 0x38451145938f9e)) (q (w 0x17360e2830681c3 0x1dc22f2c8d50a59 0x17a61ad88730dda 0x1896004812f0d41) (w 0x134426684ef08a9 0xb2430a467d92e6 0xe601c83b48c2b 0x28a2350c3110ee1)))) (q (q (q (w 0x289c0bb81e71392 0x49458441e789e6 0x1abe09489088d57 0xcfa361c6ab0015) (w 0x584402884310ae 0x4941e3816302ba 0xf0433e433f92e6 0x38419f800b0252)) (q (w 0x288c2f98a250bee 0x18fc31d85e8867f 0x29444c382ae878f 0x115405b84b112c6) (w 0x5240a584cb166a 0x79c0b183fb166e 0x27d40b084a31736 0x109407084f30be6))) (q (q (w 0xcfc4b985f716c6 0x1c4c1d88b0283cf 0x1a8442445e995ce 0x1d3c368835b0a22) (w 0xb2424b8a010b26 0x11f4423863f0c76 0x2e645c58b370016 0x38450c87170a9a)) (q (w 0x5840ab85f716c6 0x27d40ae8799134a 0x17cc2f48163100a 0xcfc4b9842503ce) (w 0x16aa070ca251446 0xaac18341e79472 0xf0452584c88557 0xf0452584cc867f))))))) (q (q (q (q (q (q (w 0x1324597800a8993 0x3862fc80e08993 0x164e31f863b1615 0x189233ec0e10fc1) (w 0x177412546a18782 0x1e6236cc4250832 0x30436d46e7857e 0x22443fc46ed81fe)) (q (w 0x2f9a382c8510f72 0x58c4b940018002 0x1cbe1128a048e2f 0x288a3a3c4970f21) (w 0x1d364b9852d141e 0x1d461fc8a5d11b5 0x292c3aacb83029d 0x1db645783c507e6))) (q (q (w 0x9c2f489d90b19 0x5241fd85f5071a 0x20140b084cb0256 0x119c5128a2302c6) (w 0x1d344b9815d0962 0xcfc5c786c28b1b 0x1d340ae84b108ce 0x25cc5118a25141e)) (q (w 0x283c2c680e10bf6 0x2cf219fc9731446 0xfec140800b070e 0x16140958149067a) (w 0x1aac51084030c6e 0xdcc281846708e2 0x55c0ae81630962 0x25cc19f84f30d5e)))) (q (q (q (w 0x288c3a68a2501c2 0x11c60a483f8867f 0x1b2a281c5170f55 0x173c2e886c90c52) (w 0x18ec24b88e7146e 0x145c40c458d8c7e 0x1b2c4348a008b9f 0x4f431f863b06b6)) (q (w 0x1e640708163100a 0x1daa2f4c97302ba 0x254c3d287b111b2 0x19404785e90632) (w 0x28645588b8b0a9a 0x201409e816102ae 0x13cc070815d02c6 0xcfc5128a2312e6))) (q (q (w 0x1f4c46c88408bd3 0x19404787e70f0a 0xcfc5588b8b0bd2 0x201409e8161144a) (w 0x13cc070815d02c6 0x24722f4ca2312e6 0x130c0058b3d015e 0x284c1c283c1097e)) (q (w 0x288c19f80e1166e 0x35c4744629944a 0x58c402824f0d87 0x12fc3a8474d92e6) (w 0x27fc3a685c3089e 0x18fc46585c50c52 0x58c402813d02c2 0x17a43cc84d301c2))))) (q (q (q (q (w 0x288c51285f50a66 0x1ec23a6c97302ba 0x55c18c8cc90e5e 0x1d464b98163100a) (w 0x1d343d2858d0fc5 0x58c402813d02ae 0x5743cc84d301c2 0x1daa2c6c5e912e6)) (q (w 0x5840ab83190ea2 0x16344b98163100a 0x17a40ae87990bea 0x1636511897309e6) (w 0x2104427822509d9 0x5742f4858d0f0a 0x17d40b1880502c2 0x13b6511897309e6))) (q (q (w 0x5fc2e286290fa1 0x35c18c88eb1196 0x1f9442a87b9107e 0x134c279879909da) (w 0x201409e81570c7e 0x3844b9815d02c6 0x132a276c5f51446 0xe944478149150a)) (q (w 0xcfc1b884ed0a5a 0x13b64b98a251446 0x18ec601856d0c11 0x2d5c07b87fa8b1b) (w 0x1eec42987d301ae 0x20140ab80e10fce 0x211a07bc97302c6 0x21a408980f70b1a)))) (q (q (q (w 0x1944ff835f0d96 0xfd41fd8ab10986 0x18fc31d8383166e 0x4f40b08a25067e) (w 0x13cc0708163100a 0x25cc0ae87991446 0x3de07084ed0bf6 0x27fc33e8a07150d)) (q (w 0x152c0bd819112c6 0x58c402813d02c2 0xec4070897302ba 0xdc41d2888f0a6e) (w 0x14b41d28b370bf6 0x289419f84ed01ee 0xc207bc0e112e6 0xc607d80fd017e))) (q (q (w 0x44e07085170fb1 0x1f8219fc5170f21 0x281c3f043a58572 0xfd62f780f68763) (w 0x1faa276cb5f0ef9 0x44c28b80d716ae 0x35c33887f28227 0x72c0b985488a2f)) (q (w 0xa14293458d9362 0x16341808bcb0682 0x2cac005891d015e 0x284c1c283a70986) (w 0x55c070808f166e 0x269427983f502c6 0x17c44b9815d1446 0x19f22c6ca2501ee)))))) (q (q (q (q (q (w 0x20140b089ff0a2e 0x1e641fa897302c6 0x13bc57f85f102ba 0x289451184f309e2) (w 0x201228bc97301ee 0x17a64b981630d86 0x4ac4cb824f0fc2 0x26943cc80e10a2e)) (q (w 0x13bc57f89ff02ba 0x289451184f309e2 0x58c402816101ee 0x201407083a512e6) (w 0x25cc0ae879902c6 0x130c012891c874b 0x2cdc509858d071a 0x17c45118a25074a))) (q (q (w 0x9ec55f43a581ee 0x128451283f51446 0x3dc4b983a50a5a 0x211c397883881ef) (w 0x25cc36c80f684f7 0xfd62128842874b 0x2012261c97301ee 0x71459544f182c6)) (q (w 0x16362f789748a2f 0x164a314c7171009 0x1da43b882b90622 0x13bc4688a248b27) (w 0x3dc1ef89731446 0x14e029814e87bf 0x3dc4b983f51449 0x211423c87f287eb)))) (q (q (q (w 0x17d413d44798576 0x25cc213877d0f32 0x201451283f501ee 0x5744b946718e2e) (w 0x11e43f046718ce2 0x19c40708717100a 0x17d44294479908e 0x89413d88e904aa)) (q (w 0x1fec213878507ea 0x35c51280f712e6 0x18a407084790fce 0x25cc0ae84790f42) (w 0x6ac50189fe84f7 0x18ec2a68577154e 0x11e607b83ff0c7e 0x4f423c81811845))) (q (q (w 0x20140ae80ed0886 0xfb40b1814f16fe 0x4ac26584cd07de 0x288c07086af04f6) (w 0x109c212841907be 0x3dc4b98a25083e 0x11ec440418187ea 0x18243c5879d0f1a)) (q (w 0x9ee070863b143a 0x21a413d87050fc9 0xf1c36386cb11ca 0x574085812b027a) (w 0x1c5c201880502ae 0x92c1d285c508d6 0x107c1fa81811442 0x289420c8425084e))))) (q (q (q (q (w 0x3dc070897307be 0x35c4e541819446 0x1e6c3fa8cc91096 0x25cc0ab80e10fc6) (w 0x8940cb85e884f7 0x1f843cc80d70b26 0x2d5a0cbc0e1108a 0x1fec42987bb01ae)) (q (w 0x9ec0cb87e70f42 0x6020cbc0e102ae 0x10940cb427b8bde 0x9ec07b8973084e) (w 0x234c5114197944a 0x13c213dc0f712e6 0x14a0cbc973032e 0x13341eb83c31706))) (q (q (w 0x3dc07089730a52 0x130c029ca230256 0x259469843a5832e 0x15442f486cd04a2) (w 0x19ac11288730aa6 0x21143be87b31072 0xffc31d87990572 0x58c4028157084e)) (q (w 0x115422c85f112e6 0xfbc5bf81810bde 0x9ec26580f7099a 0x288c0cb812b00a6) (w 0x212407087e1074a 0x44c2f785ce81c3 0x55c0b18503100a 0x44e19f89730302)))) (q (q (q (w 0x10940cbc41f1545 0x13cc0c080f70832 0x44a07bca2312e6 0x57407080f700a6) (w 0x26d43eb405392e6 0x3de37387e081c3 0x2b02089c01115a5 0x190c423418180a6)) (q (w 0x9ee171817884a3 0xb8e407840b1049 0x211a19fc54f16bd 0x1ffa1d2c8050c9a) (w 0x201a1e3c8290c9a 0x82a1efc9390e62 0xdbc57b43ed846e 0x193c329880687eb))) (q (q (w 0x211c324884288b3 0x2044325881a88f3 0x130e450880688f7 0x1d6a278c13d06bd) (w 0x328440e450380a6 0x173e1a386a28b27 0x17a640286471091 0x18a63bd817f0edd)) (q (w 0x34b231dc2631769 0x18ec180463f82e6 0x22ac4cb463b8606 0x19c61188a028cd7) (w 0x19f60298cdf07d5 0x1f8a0b2c16505cd 0x28ba351c83b02fe 0x148c41746c380a6)))))))) (q (q (q (q (q (q (q (w 0xb340a7452380a6 0x2b8402a8266859b 0x1b362c3817884cf 0x11fa36cc0530e91) (w 0x14c292447f80a6 0x148602985208a4b 0x12e225dc0530975 0x14c25b44b980a6)) (q (w 0x147e029851e896f 0x121a242c0530909 0x14c241448780a6 0x12f602984bc8907) (w 0xfa2240c0530901 0x14c1f543e980a6 0xf9e02983e687d7 0x2212373c05310c9))) (q (q (w 0x14c451470580a6 0x1cbe0298a2c8e2f 0x296a398c05314b1 0x14c43f474980a6) (w 0x1d4602988828e9b 0x1d82346c0530d19 0x14c529475b80a6 0x1dd6029889e8ec3)) (q (w 0x1d4a320c0530c81 0x14c179475380a6 0xdf6029837c85e7 0x282022c0530089) (w 0x14c57840a180a6 0xe0602983808f13 0xa4a3d1c053110d 0x14c336429380a6)))) (q (q (q (w 0x1d5e02987568cdb 0xa3a289c0530a25 0x14c567428f80a6 0x12b602984ac8f77) (w 0x1a9a352c0530d49 0x14c68e46a780a6 0x1f060298c728f7f 0x32f23e2c05319b5)) (q (w 0x14c66e47cf80a6 0x1f4e029887c8fa3 0x14523fbc0531129 0x14c5d2451580a6) (w 0x20760298c429033 0x2952429c0531319 0x14c063485780a6 0x50e0298142818f))) (q (q (w 0x14ea00bc053002d 0x14c0ec453b80a6 0x12e029804a83b3 0x2c7a039c05300e5) (w 0x14c2ca486380a6 0x219602988928b2b 0x9ca168c05305a1 0x14c284427380a6)) (q (w 0x21ce02988ce8a13 0x2a3a029c053022d 0x10942d58a6507b6 0x22dc3098afc822f) (w 0x29dc532487b884a 0x21fe37b848490fb 0x1aca441c2350f95 0xe3c01c41ef83de))))) (q (q (q (q (w 0xe3e00f81948073 0x22161028b750411 0x9f613e86b31041 0x19cc19282dd12e9) (w 0x6fc545867285bb 0x127436d42dd85ba 0x231c29244998932 0x10ac675449d86be)) (q (w 0x24ac1e9859a910f 0x104620887090e5a 0x223620084d71255 0x2d32090c12111b9) (w 0x2b542c0488f8b0a 0x224604188c28b03 0x1f3a449c009191d 0x24bc1f547cf868e))) (q (q (w 0x173a44ac40b0a4a 0x1c6c60d48998632 0x4ac266489f82f2 0x228e37784829143) (w 0x1dca454cb110ffd 0xff2459c807081e 0x4b459d48c392ee 0xa8e1518306918f)) (q (w 0x12da101cb550405 0x1212465c6f10dfa 0x18f4249881911f2 0x24ac49785149033) (w 0x2b0a28ac63d081a 0x246a359c6b311e6 0x171c50e48cd8316 0x1b0e22286c2919f)))) (q (q (q (w 0x12f246ccccb1009 0x194442148dd888a 0x1f2a473c80511c3 0x2dfc22a48e98462) (w 0x23be5468b9491d7 0x15241da48f194ca 0x200200cc1950032 0x65622c88310ca2)) (q (w 0xed63fc864d0fd1 0x235455589eb05a9 0xf7c4fa84f3084a 0x214216ac5e9127e) (w 0x11142e188090c9a 0x4243cf44598876 0xac405d80f1019a 0x23b41ab813b090e))) (q (q (w 0x1c0c37f86d10d16 0x1ee418781110526 0x134c402863d0c9a 0xea41bb83c709fe) (w 0x22bc1d384c1041e 0x27d446a84fd09e6 0xf7c49f84250bd2 0xd5c0ae813c8177)) (q (w 0x17dc17886bd0d8e 0x1ee4428830f0222 0x116412788050c9a 0x13fc31e80bb088a) (w 0x83c1c18533078e 0x13cc45783a70982 0x17a44fa88d509fa 0x2ee1ef893f084a)))))) (q (q (q (q (q (w 0x2ec1da89070605 0x22bc1c286310c56 0x235427e84f305aa 0x24fc21285e913ea) (w 0x7f463040bb87be 0x130405d845b0392 0xb542c288af074e 0x27d427984fd11aa)) (q (w 0x17a449f83df084a 0xf1419a81c88177 0x2344078c1dd08b6 0x4ee2f484fb09fa) (w 0x178430e81a90d99 0x7742d285a31376 0x160c1ec887c8527 0x65414980f106de))) (q (q (w 0x2b3209dc5e90276 0x6542c185a70c1a 0xb562f4852d01e2 0x187219ac2930bd1) (w 0x7f462f81a915d6 0x924126841f0832 0x4ec16a8335032a 0x4ee05d85e903ba)) (q (w 0x10641ba84fb1545 0xb562f48195083e 0x72c002808717d1 0x42c25c4335838e) (w 0x287c0028be88707 0x109446c43a98392 0xb5605d82d5076b 0x160c2b483c514c9)))) (q (q (q (w 0x29042d585ad08b6 0x2ec09d82d511ce 0x2f144ba413b8bd2 0x18742cf8c3485ab) (w 0x15ac0d485ac878f 0x160c2b48a90883f 0x11662d58a410b5a 0x13062f4888f15a1)) (q (w 0x11642d0861b0c69 0x1524047820c8c37 0x160c12288af0be6 0x130430d85a70b0a) (w 0x107c2f484590276 0x236209dc0bb076a 0x187431584c18a5a 0x130230dc5e90b42))) (q (q (w 0x299454683c507b2 0x4ec30d8c6f14ee 0x2ec2f483b508b2 0x24144ff413b91ce) (w 0x2d8c0cb43b5841e 0x17a40ca84f30a5a 0x2ee05d813b0be2 0x4ec05d8b2111b1)) (q (w 0x107c30e40bb8bd2 0x129c1d2413b8ad6 0x23620cbc8d90176 0xdd41ecc3a50942) (w 0x107e1df81970176 0x13cc25085ef157d 0x17a405d83df032a 0x29ac22a4195883e))))) (q (q (q (q (w 0x23d44e28b2f08ce 0x107c2f481970176 0x298426444a7832a 0x129c49f842509e6) (w 0x6562f4841f032a 0x1284532888706e9 0xae43ee441f884a 0xe9420f88d88943)) (q (w 0x239c2f480bb032e 0x11d42128a8e883f 0x65c2f4893f07be 0x2ea0cac41f032a) (w 0x210c20f819510f6 0x65646c88050ca2 0x17a21ecc3d90175 0x5e2253c3df1502))) (q (q (w 0x159c253822b13a2 0x28441ed85ab0b4e 0xf7c25884250946 0x107c0cb80bb0bd2) (w 0x17c41ec88d9032a 0x2ee46c8161032a 0x6560e480590c49 0x65e46c88b70749)) (q (w 0x2e721ecc8d90856 0x1f5a1efc5c30a6a 0x38220fc78f01ae 0x13f44ed40e1827a) (w 0x129e05d88148947 0x17a40cb84fd1645 0x65e46c83a507b2 0x23821ecccd10749)))) (q (q (q (w 0x169a0cbc805032e 0x18342178c3f0c56 0x6a413f44c18bc2 0x15a45c683010c3a) (w 0x9fe2c288d50c62 0x208a1ecc44507b1 0x2ec2158529146a 0x10ae473843b07b2)) (q (w 0x10ac29684f31045 0x23641ec85e9032e 0x2402c8c0887b3 0x132661987ca8857) (w 0x1792294c1e30b51 0xa6a29ac5690b3e 0x1adc374835703de 0x121c37c86f50da2))) (q (q (w 0x1f8418480d706f6 0x17cc15883ff0c6e 0x178427d861d0a5a 0x1bf41c1827e83df) (w 0x1404486f11362 0xdec00c8039090e 0x1f840d4824501ae 0x18ac30e85f3114a)) (q (w 0x30fc1ba842f09a6 0x5840ae879903de 0x18f440288231072 0x14d42c185850176) (w 0x239c1ec88d90be2 0xa8200cc5e9032e 0xcf409588a10856 0x1aac514861d050a))))))) (q (q (q (q (q (q (w 0x13cc61f85f30bc2 0x2ec2c285350032 0x16c42f4819702ae 0x6647388d919a2) (w 0x23640cb84c111cd 0x14a44c940398bd2 0x18742c386350b52 0x239c0cb85e90072)) (q (w 0x15a453a40398032 0x236400c8039126e 0xe942f4819711ce 0xe660e81788033) (w 0x2b6205dc195038d 0x111425c41958b0a 0x71e620861c832f 0x2af200cc019094d))) (q (q (w 0x1a943ea41ef8e9a 0x18da13fc7070fe2 0x23bc319433d91ea 0x15a430685a114ca) (w 0x1d541e2435788b2 0x9121c1c3f918f2 0x18dc1c1808f00fe 0x178c30e828505be)) (q (w 0x161422c85f302ea 0x9161ab85a70b06 0x18b405988d704fd 0x261c30e800b0c82) (w 0x214045807f0f96 0x6403288c1011e 0x1db41fc4383841e 0x121a1d2c0f10706)))) (q (q (q (w 0x17cc1d243d9888a 0x169c2c184590b0a 0x1eb21d2c5f106ae 0x111440f87ed0f82) (w 0x121c4028503129e 0x3340a8875b11da 0x9ac183814f10ea 0x140048a4b1656)) (q (w 0xe0c0ae83f9078a 0x22bc1bb8245074a 0x169c2c2858301e2 0x6422c820f06ae) (w 0x9162f885f30bde 0x5e4485862b0275 0xdd42f0813a86af 0xd5c00589e502f2))) (q (q (w 0x4ee3ae83f90782 0x5e42b583830b59 0x17cc09d808f0752 0x1aaa09dc2450be2) (w 0x1c121abc37511ea 0x134c41781ef1966 0xb7c4c88637114e 0x187410782b1050a)) (q (w 0x4941ab85690b5a 0x2c842f980190016 0x178c2f882450eba 0x21456243578276) (w 0x9450584768707 0x23d419e83fb0512 0xd8c52e808b06ea 0x1d7409d85e306ae))))) (q (q (q (q (w 0x4ee2f882450706 0x4ea144cc6f1549 0x9143ae82890b0a 0x2314291413b8be2) (w 0xa265bc82458d9e 0x20043f787330f5d 0x64144433d8032 0xd5e3368b6c8513)) (q (w 0xcd41ae88850f96 0x169421283ff048a 0xe963638b78848b 0x25e2b580970c39) (w 0x229c00c82451009 0xa14194861d0612 0x18bc04b85f302f2 0x19b441740978c62))) (q (q (w 0x6404b832d114e 0x25e1ff84250be6 0x2cc402835704fd 0x194042808b0016) (w 0x6434686a907fe 0x2c0988a5e848b 0x4045c14131878a 0x40600281151a92)) (q (w 0xf140988007135d 0xf1c12282d50202 0x1f2c5e088f50a02 0x109420d842110ea) (w 0x4c604b85ef0be6 0x108448285a31869 0x230a098c0970262 0x82c08081a50a92)))) (q (q (q (w 0x2f0447a8293078e 0x40621085f3011e 0x4045e08ae30751 0x18da04bc0970262) (w 0x21d414441019782 0xffc21282b103d2 0x2f0408081c70612 0xe2098c0970be6)) (q (w 0x184431985850b46 0x23c5e081c7050a 0xe409887ca8073 0xe9204bc0970202) (w 0x4c618480190e9a 0x21d45e081c70562 0x25c26981010072 0x20542f8813b0be6))) (q (q (w 0x25e4b286408073 0x166a080cce10ff9 0x2594301413b844a 0x144a0e3c64103de) (w 0x1bdc2434245844a 0xa265b8876084ff 0x1482149ca890d19 0x159c2d6435789b2)) (q (w 0xc841138bb8874b 0x841c543c7837e 0x8241c782048043 0xe3e05b826a8717) (w 0x250a215c4151255 0x96a22cc2d503c2 0x9d412d44778146 0x129e205852484b7)))))) (q (q (q (q (q (w 0x305c141827b0345 0x178c60b427b837e 0xfc42a544c182ee 0x22921f8c20b0b5a) (w 0x148e46a84fb0aca 0x82294c19f0cb5 0xe94105854b0746 0x25f2010c567030e)) (q (w 0x82a1d1c5a915da 0x14d604789790a8e 0x21b22a3c6eb0ee9 0x16ac2d3820f0a9a) (w 0x167e10a85028b0f 0x30ec1f185a104dd 0xfea137cad70bc6 0xfea0c8c54b0322))) (q (q (w 0x1d0c17f45a180fe 0x30641d145a38602 0xb6e16d891e8747 0x1b6a2d3ca5705fd) (w 0x1f7a2d5c48b091e 0x17963f286491382 0x12a636387450951 0x17a62fa85370a95)) (q (w 0x180e047812b1361 0x183632284e90cd9 0xd4418780190a05 0xdec43f87748c37) (w 0x18b622789108c4b 0x18c618d831d0cb9 0xaba32dc2a9060d 0x111446545e78bce)))) (q (q (q (w 0x137c3d946ab9626 0xaec3f446bd9092 0x17b426546cd8ff2 0x17bc2e085bf0602) (w 0x5cc2c2895c8b7f 0xbce12a82f28bdb 0x1e0a0f9c21703e5 0x1dba374c769057e)) (q (w 0xb2415c87830be6 0x4b43a589108deb 0x2b4577412d8012 0x1c0e10687ca815b) (w 0x26020c2c185040d 0xddc5214207865e 0x26cc268432f87fe 0x30c41024707899a))) (q (q (w 0x1da23a1c25d09ca 0x293c241475d8926 0x1db63ad88ed0e0a 0xf62404c4451045) (w 0xf7463343d986f6 0x13cc27e83c487bb 0x13f4196858890db 0x1626042895089fb)) (q (w 0x21d600c8bf30ee9 0x16ea43dcbcd1061 0x136c33648099012 0x21fe5c4880090fb) (w 0x14c65e885311061 0x1b62443c3190ed5 0x143441246d98c96 0x21ec2058c549143))))) (q (q (q (q (w 0x230619984c0914f 0x20621f5c40f07d5 0x8d421c481981ae 0x2c013820b02be) (w 0x131c0948125141e 0x23c42e88df09a2 0x1e346878c24898f 0x440b1815b0fde)) (q (w 0xddc1a288050c7a 0x56c5a3891c9197 0x131c5bf88cb0256 0x284c1ff88df0522) (w 0x131e0478345100a 0x124c465c0d70909 0x23662f88c5091a3 0x334012838d1486))) (q (q (w 0x56c0b183770c7a 0x1e62470c345100a 0x24ac38486ef11a2 0x1b1421c863912d2) (w 0x83410582f9046a 0x2454091800b004e 0x217431e88e1029e 0xffc46f8377011e)) (q (w 0x5540af84c71426 0xd14402815b02c6 0x30f41b38b288873 0x2a2c1b544c7804a) (w 0x2386104890d037e 0xe840b18439105d 0xe8a21cc345100a 0x30f44b5890d18be)))) (q (q (q (w 0x230c1eb89b90a16 0x26e21d1c08f166e 0x18ec475827b0a16 0x8d4116896b0602) (w 0x30bc10688c307ae 0x1450480250796 0x5540af808f187a 0x24ca13dc14702c6)) (q (w 0xd9c13d48e792b6 0x2064415427b91ce 0x2d4240cc7ad0f26 0x23c0a38979098e) (w 0xe8c0c3838c898f 0x273c2858371121a 0xc9410584c7077e 0x2405880ad06ce))) (q (q (w 0x23c0a3827b000e 0x20140b1815502be 0x22243cd427b868a 0x23b438488d10ed2) (w 0x206425d86ff0df6 0xf6c53e8969105e 0x82c11a8c79078a 0xd144028377004e)) (q (w 0x2c461810b076e 0x53c48a812b0246 0x5540b1815b04f6 0x23c1a2880502be) (w 0x2fe440a84390742 0xd1601388c284f7 0x18f41d1c5f3018d 0x10e63e58bb317e6))))))))) (q (q (q (q (q (q (q (q (w 0x93213dc27b0fc1 0x2d4217ec2fd13a6 0x26a448e800b024a 0x6a437044c7811e) (w 0x26c40df82fb049a 0x24740c584310416 0x131a0d4c08f1352 0xbf20d4c1a90bf2)) (q (w 0x7142c489d5054e 0x23c48a88e7024e 0x17cc25842fd8012 0xf1463c837313ea) (w 0x6a4630800b14c2 0x57448e812b0246 0x97c26341a9811e 0xe320d4c1a90bf2))) (q (q (w 0x15446f885d128a 0x6a4002805580ae 0xaaa02bc08f123a 0x26a41d08127038a) (w 0x10e413d816300ae 0x275460f816e80af 0x25640e282fd0456 0x9ec4d480e500ae)) (q (w 0x1a4a0d4c439011e 0x23c4d482fd80b2 0x237c1978a128963 0x1fbc68784b10c7a) (w 0x4406680e50352 0x6a602b843904f6 0x5a08ac0050229 0x4542f987f916ce)))) (q (q (q (w 0x247431e80110bf2 0x45600887ef011e 0x10c408382fb0dc1 0x464005816f0316) (w 0x247408a89150246 0x15c21c827b0352 0x15e13d863d0746 0x63422d809b0415)) (q (w 0xbf44d74115928a 0x23c07589a9022a 0x224c04d8a4a822b 0x1fb4687837e8353) (w 0x246c4718bdb0f4e 0xbf608580110316 0x445ed85f300e5 0x1bec25d432f8c7a))) (q (q (w 0x25a4290870904b2 0xba41438285182e 0x17dc2f9860318a2 0xbf4085863d0dc2) (w 0xa1e047891d076e 0x207c4198c510a39 0x17dc17d82870be6 0x83408583350256)) (q (w 0x24741db82fd065e 0x2cdc2fc8377011e 0x8a404d82371426 0x57c0ac8161045e) (w 0x247404781a902a6 0xedc4d7409b822a 0x82c0c6818b05fa 0x5840ac81530136))))) (q (q (q (q (w 0x23c02b8115123a 0x15e40a827b0872 0x30d204dc283182d 0x21741fc81158d8a) (w 0x29f41ed8c748353 0xa0c18081a918f2 0xf1c60b820b1206 0xf5c1fd41a9864a)) (q (w 0x25c2ce422987fa 0xe8c2f9847884f7 0x31c1288848850f 0x192c67842518be6) (w 0x944417803b018e 0x1f2a063c163050e 0x5c41742519126 0x13dc5744287908e))) (q (q (w 0xcbe0bb8bc685fb 0x20e21bfc4910a41 0x22c0a743a38be2 0x12c62b585ac88f3) (w 0x53a25dc5f1108d 0x4ac263c08901d6 0x14760c587ca8a17 0xe22c4c0ad029d)) (q (w 0x58c00c46038076 0x17761b985dc8d27 0x44a37fc4f713b5 0x19442e741138c8e) (w 0x191e0e088908b9f 0x10aa3f6c34d112d 0x19141ab442b8c9e 0x129e32784a686af)))) (q (q (q (w 0x15a40cc93100ad 0x192c00b40338066 0x76632281d8802f 0x233a42ec6511131) (w 0x193c20848918c86 0x224e00488c68823 0x1d228ac51500ad 0x4439940758012)) (q (w 0x7ce1a381f28e67 0x18b206ec64d01b9 0x17cc2c6462d8012 0x225e5468a648b1b) (w 0x15a33bc67700ad 0x2cfc02b489994c6 0x1f0600887c0918f 0x15230dc0110c35))) (q (q (w 0x191442b404f809e 0x50e321814280ab 0x2192321c651154d 0x49c2ab46458c92) (w 0x19261a38cc08aaf 0x3362010c2310041 0x194c2ca4347868e 0x16060e985808b2b)) (q (w 0x161a22cc32d08b1 0x193428445878c9a 0x109c03f83f88a13 0xd4400c835c8c9b) (w 0x19460128b9a86bb 0x225200bc5fd002d 0x1402748578c9e 0xb1609782c4809f)))))) (q (q (q (q (q (w 0x1162431c64f10c5 0xb7c137445982ee 0x9ce329827284df 0x280a16fc5bf0b85) (w 0x38c54f45bf811a 0x1df40b0882e8ca7 0x616044818490cb 0x1eca44ac11b0f65)) (q (w 0x30ac05a48cf82a2 0x237e192830113f6 0x20bc36cc4910db1 0x4bc2e648e7908e) (w 0x17361c283fa825f 0x18e2475c5c513f5 0x17dc42248ef87b6 0x241622289ac91e7))) (q (q (w 0x1dfa0c1c1830f95 0x18346a0490980d6 0x22e2489c7a31a3e 0x1d3438445478a8e) (w 0x1e8c6458704922f 0x24c64d088089253 0x124c68f84d90f25 0x5e2499c5251256)) (q (w 0xb243fc493783ae 0xafc3a849398f1a 0x1fcc4a588048ea3 0x2516206866c927f) (w 0x1f524a5c0150ca9 0xaec42646cd8d9a 0x21324a7c7e3100e 0xaec089495190c6)))) (q (q (q (w 0x206c685867e92a7 0x255e40988170f22 0x13424adc37b08fd 0x116a4aec4cd170e) (w 0xddc355495f884a 0x1aae1fc83fb076e 0x2c6a4b1cd09102d 0x1e5a237c46f10b2)) (q (w 0x256c24187df01ae 0x201c20587fc92cf 0x12c611884b092e7 0x1161f383c90089) (w 0xf9e25388f912b5 0x6ea4adc9ff0a05 0x6ee17882ef008e 0x1d4a061c3970185))) (q (q (w 0x3d42434397888a 0x1fca07ac4451626 0x311c2f249778606 0x1ac10c86a68bcb) (w 0x1a9e00288c28433 0x201c40188711015 0x643a6874503de 0x200c58a880a90e3)) (q (w 0x31924c0c019100e 0x4444bb49878be6 0x1a4c36149778216 0x7743d9898712ee) (w 0x2d1426981e309fe 0x21145a284f31046 0x25de0f181e5181e 0x161a4c3cc0f1089))))) (q (q (q (q (w 0x8fc1d245878576 0x264e11787ca931b 0x26563c982b90ffd 0x4ea4d2c40f0ef9) (w 0x85c2cd413b881e 0x19044b28843135b 0x2eac3e5880517e6 0x7942bc80c70032)) (q (w 0xffc19686390b0a 0x28cc2f989c90a5a 0xffc23849b382ee 0x210c32683b50b36) (w 0x643208965100a 0x31e41f28057018e 0x15e40f0832d0606 0xcb40bb8d3f1366))) (q (q (w 0xcb40bb8d3e88e3 0x226c37a87688c9b 0x1b444b288050276 0x6434686410f96) (w 0x1f0a09dc0c717e2 0x1e4440987fd0c2a 0x5740b0813b1036 0x2fcc361413b818e)) (q (w 0x4ec42588250f9a 0x642f982a9040a 0x42c17f84d3018e 0x15e40f281e10606) (w 0x26cc279832d0c9a 0x30da09dc5f908e2 0x25dc27d88d5085e 0x26cc09d86570b0a)))) (q (q (q (w 0x1ea209dc5f7065a 0xafc16487a5018e 0x206c4a888348553 0x323426d821e88e3) (w 0x1e1a10fc7050f46 0x6dc32e42a98552 0x6de15982b707a2 0x120a06cc0d904a5)) (q (w 0x94e37788e515f6 0x1a9a27dc4910f45 0x23c1068b2b004e 0x19365258d488c2b) (w 0x1a9e21384250519 0x2d0237ac31f1929 0x6c41d947c3863e 0x1f3620687a28767))) (q (q (w 0x11e244dc0c71009 0xb2424e495181d6 0x31444238799105e 0x39c1e583ff084a) (w 0x5d412e824d055e 0x6fc063801900ae 0x234105820f0862 0x39e0c585f307ca)) (q (w 0xa3a24ec12b12a1 0x25de4268831069e 0x7bc158871b055d 0x26d610781ee9367) (w 0x210642083190f61 0xdbc1c283ad115d 0x2d3a2b9c573075b 0x141b78385078a))))))) (q (q (q (q (q (q (w 0x6bc2b981af131e 0x15ba1c2c5f9093a 0x16f21d6c5f3075a 0x14f629e883d1292) (w 0x16cc423849108fd 0xdfa23fc82f1012 0x214441987b709b6 0x93c29e847f104e)) (q (w 0xa4157811906ee 0x1c7c4d080eb12a2 0x19043b086f7118a 0x69c0d881170eea) (w 0x15c63085750356 0xf942fb80c70032 0x17e41d685f30a9a 0x22c24e8385000a))) (q (q (w 0x1e0c4828784822f 0x1b9c3d641b18eee 0x7ba1c2c8dd1056 0x31c00c8057051a) (w 0xeb615883e51136 0x10c410581bf06a5 0xeb43e5808d0316 0x24c43b04353818e)) (q (w 0x20a407a86b8875b 0x3d613c85c7062e 0x215441586011625 0xa4428183ad01ea) (w 0x31c00c87750dee 0xbd44fc81ef108a 0x5d40cc82af049e 0x83c1268377004a)))) (q (q (q (w 0x82c2f981bf1186 0x15c046818b0862 0x1444d80c70032 0xd4c24e83e50bee) (w 0x26b41ff8a5c81eb 0x18d41f18579078a 0x1406380190c6e 0x93418485ce849b)) (q (w 0x1d34396868d0da2 0xf9402b80c70032 0x18842f98854849b 0x29741ff859b0c8a) (w 0x1f3c1c28841076e 0x9344a881190216 0x27fc3e583ad0b8a 0x1cb43ba87011136))) (q (q (w 0x15c07a88430e9a 0x12742fc80c70032 0x3d62fb884507ca 0x5ec17f81b50959) (w 0x9360638019055e 0x741c2c0251185 0x7c1a243e3800a 0x3d412783e3055e)) (q (w 0x7e1a9849d000a 0x2e4a07ac49d07c5 0x20cc58983770116 0xffc00287a3103e) (w 0x10943ba86f70836 0x31c00c8057003e 0xd4e24e83e50bee 0xa24184824f0499))))) (q (q (q (q (w 0x111430085030562 0x20cc41a8b6d0a76 0xf9402b8779103e 0x2542126c0c70032) (w 0x20a426d87b90232 0xd4c126866d0922 0x10941ff80f51136 0x31c00c8057003e)) (q (w 0x17cc24e83e50bee 0x3d421e8a5c81eb 0x45c24e80050f96 0x1c4c52e40f5803e) (w 0x31c00c89b2822f 0xac40738178849b 0x6438a86d106be 0x82c1078231018e))) (q (q (w 0x10c40df801f011a 0xf9402b889b0316 0x339c1bf40e781ea 0x640738847105e) (w 0x279408b8425018e 0x3d400f808d0bf2 0x1a6461a40e7893a 0x11d407841178d8a)) (q (w 0x27942fc80e7022e 0x82c1188431037e 0x3d4046849d0316 0x7ba00fc5f3003e) (w 0x286c41840e793fe 0x19fc3ca40f1906a 0x1e8c4bb882d106a 0xffc214842718a2)))) (q (q (q (w 0x7c44d80c70032 0x3d61f280570f96 0x20d43ca82c901e1 0x75423284ea81e3) (w 0x2b6c0f786091096 0x1b44164860b0cfe 0xf343a687450d1a 0x1ee208bc7a30e0a)) (q (w 0x20a40eac4db02a6 0x1c1400f889b022e 0x15c24e80c70032 0x104c17b411787ca) (w 0x13543e784370b2a 0x45c3c9879f0f36 0x3c43d18705079a 0x15c3a6872d1136))) (q (q (w 0x1274063801907ca 0xb242ca40f198a2 0x20fc41d882d0f2e 0xf9402b8c5101e2) (w 0x1f2c00f81611136 0x58400f40f18bee 0xf3426a8416822f 0x2c4c3d1870506f2)) (q (w 0x1bdc08b8c510f2a 0x1e4c3cb879d10ea 0x31c00c83e500ae 0x163c24e801f0126) (w 0x15c3a684a8822f 0x31c00c8c5107ca 0x285a08bc89b022e 0x1453089e51722)))))) (q (q (q (q (q (w 0xbde00f807b093a 0x20a441a81d50e09 0x3c417b8c51022e 0x7c063801901ea) (w 0x12741f280570f96 0x56400f40f18bee 0x932078c5f901e2 0x32ec44d83e500ae)) (q (w 0x94117820b041e 0x62c24e80051186 0x7e00f807b01e2 0x303438d82cf055d) (w 0x7e2f9801e80f7 0x97a078c6f70905 0x744d540f5800a 0x45e29d8778803b))) (q (q (w 0x347c3b483110b3d 0x201a0eacd0f0926 0x8be40087730e2e 0x145a126ccf50031) (w 0x812043c005010e 0x8160c581bf0456 0x1f2a12fc0830f95 0x85c0f742cf985e)) (q (w 0xd4e0ba8a1485ef 0xd445f981c7051d 0x99c5b441c7842e 0x22443c343798612) (w 0x17e45f642a98552 0x3541dd8002879b 0x14344398a4d01a2 0x15544954003888a)))) (q (q (q (w 0x15c31e84d9081a 0x55c2f9828681ab 0xa143c63d000a 0x1e043b480038926) (w 0x15c31e801101aa 0x54c0a8813309b2 0x4642fb814f00ca 0x26a40ab882f0742)) (q (w 0x138206ac3cd050e 0x4441684d90006 0x55c1e680570c7a 0x2fb406a81510f2e) (w 0x80a001c3cd0266 0x49c45e8307054e 0x26a40758083038a 0x53a06ac0030c3e))) (q (q (w 0x314c4c882af0402 0xc3568927060e 0x12e2099c0d50c3e 0xd8436386fb0692) (w 0xabc158820b041e 0x62c2fb88050c7a 0x832101c10b0112 0xc6426f820305f6)) (q (w 0x4cc044818b100a 0x4cc044814f01aa 0x35448a87b301aa 0x5c2001cbed0006) (w 0x15442a986db0ba6 0x2fc400183a081ab 0xc0638bb08007 0x35c60841338f96))))) (q (q (q (q (w 0xecc30e42038926 0xd263728ba2850f 0xa1b0c5f10715 0x157437643b3877a) (w 0x19d424c82bd005e 0x1b521e6c69d0d3e 0x3fc03380cf0182 0xbc2ae809901fa)) (q (w 0x33c04a402f8002 0x15c55080310cee 0x15f40b8857b0002 0x43c03380488063) (w 0x33c330805b0776 0x5c401880c101f6 0x19ec3848001005e 0x5e413883cd0372))) (q (q (w 0x56c3cc822d044e 0x15ec3f087b30efa 0x15f406587150d0a 0x4409981e90b36) (w 0xecc495870f12ca 0x18f425a815512d2 0x57c2c78531041e 0x31c0b1805707ca)) (q (w 0x2112018c0030c3e 0xafc42385ef0192 0xecc0ad87990fc2 0x14c425a815512d2) (w 0x15c1f2815f0b1e 0xc30f80c702c6 0x12462b80308093 0xc6001816302b6)))) (q (q (q (w 0x1260b1815b18ad 0x15c4001405b8006 0x19540698b0c80cf 0x294087894a812b) (w 0x2e9c38886d710e6 0x112204cc0570c7a 0x156433e85d500d2 0x163c22e86db072a)) (q (w 0x4d404a40698e82 0xeec0348bbb021a 0x197433280990772 0x188c18e831b033e) (w 0x14c431e88bf0f12 0x16c02b83e50b1e 0x1c5434287e100ce 0x1c2c47d8709125a))) (q (q (w 0x57c3be87b31112 0x58c0aa8969105e 0x12d4001861f018e 0xb601680f280d3) (w 0x3542e8839f0ac1 0xad405f81d901fe 0x198c391865d0c62 0x25632c86550cc2)) (q (w 0x3e4220839f1541 0x2f406784b90636 0x19c02d810d00ba 0x1c5434586850fc2) (w 0x1ecc44487090df6 0x25a4417815f0efa 0x187c063816302aa 0x26603484b50006)))))))) (q (q (q (q (q (q (w 0x15c1dd810f174d 0x16c04c8094814b 0x15ec2be86850fc2 0x19ec0348591005a) (w 0x12d44b488890e2a 0x20bc05280670efa 0x163c29881550f66 0x58c02b83e502be)) (q (w 0xb600180c70c3e 0x164401682bd005d 0x19ec34280690af6 0x20bc3be88890e2a) (w 0x5544b487e10f66 0x57c2c78531096a 0x31c0b1805707ca 0x19c02d80030c3e))) (q (q (w 0x18c405f8040805b 0x266c06786550cba 0xdf41d140018002 0xdac184805d0caa) (w 0xad415f865d108e 0x1a2c49680010562 0x15f42bd82230d0a 0x29406587150e12)) (q (w 0x20bc3be88891232 0x16c01687e10f66 0x163c298803100ce 0x25a40af805707ca) (w 0x187c063816302aa 0x211a000c4b50006 0xac415f891f1956 0x35c4cd402d846a)))) (q (q (q (w 0x57c3be8843005a 0x187c09980a5005f 0xd5c38a86850002 0xa018c0030742) (w 0xc43f0404196de 0x31c02b8041081a 0x18c409f40318006 0x542bf86550cba)) (q (w 0x1c4428a83d5021a 0xc41dc805f174e 0x1c54345870f014a 0x1034024863d1256) (w 0x5544b480570082 0x187c00184b502c6 0x145403288e0802b 0x8d401983b9108e))) (q (q (w 0x1f84421802d005e 0x1a143d980a50332 0x15c206892b0e2a 0x12d40b1815512d2) (w 0x5402480c70c7a 0x55409987b30082 0x4001861f0742 0x1e640018163105e)) (q (w 0xb9a00ac00302b6 0x5cc0df872106c2 0x31c30f897d02ee 0x60008842805b) (w 0x4cc00082350059 0x153400183a102b6 0x6fc1b04001802a 0x56c4b7400382e6))))) (q (q (q (q (w 0x31c4be87210006 0x243416d81788007 0xb60c7800a802b 0x430f89170f7d) (w 0x24ec4ac8535105e 0x56c30f84b50006 0xe2c60a891e805f 0xbc6318563121a)) (q (w 0x57c30f8003018e 0x1e542f588348007 0x77c2a2402f8fba 0xce06b88988063) (w 0x1e8c26a84070db5 0x231444684990e0a 0xedc52440418eea 0xa4c34480c28093))) (q (q (w 0x13a43ba80550c1a 0x1761e7872880b7 0x17e10583ed16d5 0x159c0c3823107e1) (w 0xe11a800280cf 0x232a034c2bf0535 0x4ec1974095892e 0x1644614099837e)) (q (w 0x16463040a587fa 0x5a05ec38d135e 0x142205fc18b031a 0x1d8a060c2c9092e) (w 0xd241f540c386de 0x33e08887a88197 0x34e3d080010f25 0x8d46718c8512f9)))) (q (q (q (w 0x8943b440d5818e 0x64070829281e7 0x135c32f40198f1e 0x7ac17740f989aa) (w 0x1e6a07fc255054a 0x192c327879f0076 0x68c0338020821b 0x19e29b845905ce)) (q (w 0x52404488ab0d1d 0x5e42ef88de821f 0x4ce55d81a505f6 0x714099810f0415) (w 0xc941b583c71772 0x89c6808178821f 0xc940878235045a 0x8d41928c16821f))) (q (q (w 0x290c49a881e8267 0x2c01480d706ee 0x31441fa803f0fc2 0x4ac0a381230f32) (w 0x2114269814102b6 0x4d608580c7021e 0xddc06b8a43105d 0xfc00580290fc2)) (q (w 0x51c091879918a2 0xdbc49e80c702b6 0x24f409a8a7d0b16 0x7142f182330a62) (w 0xc0452281fb03fa 0x4cc11a83250506 0x6a40b1822d02f2 0x4cc52281fd03f6)))))) (q (q (q (q (q (w 0xa611a822d02f2 0x524091802d0415 0xb840e280671322 0xdac06382dd05aa) (w 0x17ec192810f0052 0x43c063802905ba 0xa40df832e8053 0x22c2014c0c7021e)) (q (w 0x5dc0f089430c22 0x31c19781dd06d6 0x91c642402d864a 0xc940638a7d13ba) (w 0x3dc36c403f82e6 0x19e2e28847105e 0xfc31a8c0f09a6 0x19cc683823903ca))) (q (q (w 0x56c0b18029018e 0xb9a01fc325005a 0xb40ad803f0bde 0xb6063817702e6) (w 0xb419285db182d 0x28ac2d1403f8076 0xc9406385e312ea 0x305c01f802d0052)) (q (w 0xfe01d8325005a 0x1de441882191021 0x14c43e3882d0fba 0x43e12785a281ef) (w 0x4ce2ef826311bd 0xb4192809b0b45 0x153c01741358052 0x20d4583882d1062)))) (q (q (q (w 0x214335402f927a 0xf841fb808b0292 0x29f40d1858b07b6 0x4fe0168029064a) (w 0x4fc2698067182d 0xfc0b18135005a 0xa6a033c325018e 0x321c20a817f0dd2)) (q (w 0x148209ac15f018e 0x1adc3848135113a 0x121444586f90dde 0x314403383771486) (w 0xa43e5802f127a 0x554063803f02c6 0xf040e4406782be 0x19c0958bf705a2))) (q (q (w 0x24f4628802d064a 0x58c01487cb005e 0x1f8a033c0c7007e 0x1e5a09ac79b01ae) (w 0x4fe3cf876912e2 0x1f943ef89710edd 0x4d404b813f01ae 0x1f2c017893d00ce)) (q (w 0x31c01f81630052 0x14c43d1406782be 0x1f2c017815f00ce 0xfc49e8c51018e) (w 0x1f7a017c02902c6 0x1ef2033c7c9069a 0x24b4033889918ee 0x102c0af87091826))))) (q (q (q (q (w 0x15c6008c0b094e 0x314401480c7005e 0x2262017c03f02c6 0x2064206806b0f7a) (w 0x19c0af837b1826 0x19e06380571802 0xec204bc0c70fc1 0x4cc2fd413f818e)) (q (w 0xac4339823f02f2 0x147a0a0c02d018e 0x17041ff89fb09a6 0xdac0d785a30b5a) (w 0x17ec0998179047e 0xb40148325018e 0x66626988ea8317 0xa6c35a88c50315))) (q (q (w 0x19c3e5817f0282 0x58c01f8c51005e 0x5061de813f0052 0x1b0412785c511bd) (w 0x17ec35b88690532 0x31c0c587150e1a 0x19c0a0883f057e 0x58c01f8c51005e)) (q (w 0x5061de813f0052 0xa6c0bc82b11a05 0x1c542fd86b70266 0xef409f802d0316) (w 0x1f2c0a0879702fe 0xfc628802f00ce 0x1f8401480c702c6 0x26c0d1402f818e)))) (q (q (w 0x192c29240678b46 0x5061bb85e88137 0xa6435a86f7090a 0x14320c5c5a3049e) (w 0x1eb432583970332 0x7c441141998f72 0x1a3c0428924833f 0x12e45c7810b0d56)) (q (w 0xffc20686fd08f6 0x111458880c90de2 0x192c3c1882909b6 0x6640cf81550332) (w 0x7c43c9419982aa 0x5540cc810d0f0e 0x21b 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8389353535),(1,72846045642423973819949147),(7,370242004494155684002153376734995344924686),(8,516155),(9,50180425800181033961131493015947657256),(10,72844901917263208792785049),(11,1035928528602734689),(12,74960485185570012525985816),(14,114363102060679),(15,113812004331655),(16,8892371099300566261929),(20,139101174456495),(21,1035941176878358592),(22,139101174456493),(23,1139537162515472536),(24,8597223173778235056301),(25,31133418919787752803721241),(28,9335174030109896605774),(29,139104932995265),(31,139104932602043),(32,123315156404074242401353753),(34,826972057088732343383112613958),(36,12766061198457352970266),(37,103372086837123639960862742),(39,932345739924955275),(41,9150620989088540393569),(42,563003285641347101),(43,639039),(45,2596457943596084640974478208376858),(46,4575283467173063131176),(47,72846045561347634380341390),(48,111611974123661),(51,626472622208523625060424335532),(52,93696215411453014768295958),(57,74962256289190918019350625),(58,9334894775044343546003),(61,3793263735438554786575352534868118),(64,9335137990317962666160),(67,8486434621845811880075),(74,1540297597712261145),(75,1581110),(76,9335142496114465693869),(77,1585333595798175824),(80,874024356756316928273650507805),(82,981898531509198990),(84,134700644655253),(86,103366643605651),(89,103366643761299),(90,9003105606939358675099),(93,1089991518025253035),(94,69521278340611850659545222),(95,824254950284402785),(96,9335043359739870691353),(97,9335169526511208890573),(98,65288783476244755810246792),(99,1581239),(100,34760196396652087292125209),(101,316946806048740053836638593038),(103,7084252335878412132379),(105,1135026963065856024),(106,76171477306277264442646680),(108,11437260581316103290899),(110,11806461178467313852433),(112,1116998272919207993),(115,72541969292404120854446136),(120,235851150409750),(121,5608458778880814489624),(122,932347389729431687),(123,594280740356679559741478928480),(124,1747449987975569480),(127,6369444173129812637842476311650351),(128,9150512907648506642489),(131,12416393279),(134,1551071084091109122573030707634411006437205116018552659990),(135,846779545961201715),(137,1441220604597854264),(138,1139525618113151153),(139,67705159137225995358502959),(142,824256598410469415),(143,1085495067505189033),(144,8080516178031825715357),(150,986401580642582675),(151,986391134678147211),(152,105565800349752),(153,1139544309341053109),(154,1080963976328511511),(157,1139534413333717165),(158,1116992773347090489),(159,12953255959),(160,127558852329543),(161,37783396492990289057349692),(178,74960522092585459421347997),(184,222104838832168),(192,68723839295536),(193,100616656707630),(194,792729753094529159),(197,2587200895177238373954912959644368987906039830),(200,574474002033364376239985836209),(201,9298023790046486437952),(202,1139543211641249949),(203,1558308699163549722),(205,1819518574713471015),(209,76473708765688919074701484),(214,900821640501395593),(216,916151800548384049514617913360),(219,7870322661647908724924154431004710),(221,777444480735463047443700367400),(222,747805850989588476222392074278),(227,38690090848694060878143535),(230,11585073225236054728730),(232,1585329197751697487),(234,41874454771788427202233887773323411503),(235,139102986346675),(243,9298244502169805258924),(247,576496490592534576),(249,11142342363015744405542),(255,100615649910926),(257,3579082726549576146969),(258,8892172917275381571719),(259,139100771729565),(270,126454374121496),(271,539804122564168692977491443774),(276,113813212414094),(279,106394327572154627270574144),(286,1121528812594897041),(289,1085468127255666827),(290,544997681681326097),(292,1080969475564880016),(293,123709286916303),(294,8657961057),(296,96767426256942),(297,1022573837773095322779061248022),(300,480520577804869152488502464714038332555327),(301,34456636623030742931537938),(303,9597706286),(307,1094478076094898315),(308,1094478076094660755),(310,6936818045460759527558),(311,76473745654644329338511513),(313,4169401059854355226653),(317,4722875446807511941168),(318,12323460989004412477454),(319,235850747658262),(323,75264635254997320633229446),(324,4722888963653842223154),(325,103371422700243763445039126),(326,1080969473349263407),(327,544988887132012606),(329,576496490592567352),(335,8892123369431062618246),(336,8929210533253850742922),(337,842274847426166938),(338,11437499272096421175334),(340,113644783112542010760650780),(341,842273747041992855),(352,11806492703664504217625),(354,1089991518897430667),(358,67706930236359245284180118),(359,96767157788718),(361,76171477306276164662591656),(362,8929070911222122463402),(364,9335169526511208620205),(367,73450582456313818746601626),(369,8855419053355559501905),(370,9187577559522083152025),(375,1414163272303001642),(376,1414163272303001626),(377,4722884429266077171738),(379,4722875425365827190831),(382,1139543761330233549),(393,15033376857),(405,6899911046515867697286),(407,9335142475223409205418),(408,1135030259722166361),(410,1035941726232346795),(412,102266796621887),(414,792349332072929274772731707448),(415,111225640025575109828288529),(417,103372086810108639601950742),(418,8043712753078981705863),(419,792357796324418884869007278127),(421,36271648864101102483046444),(423,1117024664016519257),(425,1080969475833340048),(427,1585335794821455960),(430,1441187619047702576),(433,132505044328583),(434,12987016787981838704669),(436,1117015865373171770),(438,222656742391880),(444,76171292577585963893006397),(447,1585337445699559516),(448,103375185313602399072010312),(449,120410483581067),(450,8043712744282888683655),(453,8486322025807343861928),(455,1089987120515678387),(462,8523233528353272463529),(464,1523775),(465,2039910),(466,1085494517749383337),(468,1035941725427040427),(469,119861331747017),(470,8043356940669060366386),(471,9150566911255912357917),(474,8855369493971603038257),(483,106115422871725),(485,936862533691826311),(488,1747432393037717551),(492,12618090917005437296662),(494,111611974221965),(495,1117026864315646130),(499,4169428084752198025295),(500,1504246261309063182),(502,1085463728604979342),(506,1008927827197239452),(513,1139531116342476954),(520,1855545175393804336),(526,116562259992721),(527,864791194214334487),(533,1585329197751697425),(534,132505379938449),(535,132506252378321),(537,6862981525173181931655),(538,13577348635934797389872),(540,1425471),(543,856689267197407851383156326406),(545,116009685147786),(547,8043645193034236928064),(557,114363102224523),(560,7627107077052457967525339045756980),(561,1819489987075645487),(567,1085495068377948360),(568,74962256262181963698995262),(570,76473708761179823164465352),(571,34456525915544702910005271),(572,113809789468807),(574,932347939485016207),(576,1540279456575832086),(577,188022394601494),(578,188022394503190),(579,188021991850006),(589,1585333595798102089),(592,8264961052934981230617),(593,9335169527061703041229),(594,136903761952921),(595,1585329197751664719),(598,4722645732437975711782),(599,79172421296209),(600,1121528812326477993),(601,121510599188622),(603,1558296054712647754),(604,1558296054712647706),(605,1892472),(606,1558295504352788506),(608,1139547611030061237),(609,8855301932278463569979),(611,100617059254407),(612,132503232192558),(615,990912328102002771),(626,1085468127255675049),(630,13577452218725958279233),(632,792356585258758943291015151664),(636,1139543761330069661),(637,576527279267119166),(638,1139534414541709485),(640,139103053611165),(641,576496490592567344),(642,9150620988537844391975),(643,8043483056850581823504),(644,76472675203001665288912952),(645,986391135013691527),(646,38689869415704834284912662),(647,871585959134056323021737558113),(648,11806492703664302841873),(649,66524816007216),(654,100616522227758),(656,1585337444088905816),(657,9335137995815923720368),(658,1585337444088873040),(659,75264561540101164989128888),(660,33853797224871843798065196),(661,50179614501320403205255507223513284614),(664,1080987069696835665),(669,576496490189807633),(671,842274297670394003),(672,136354877808745),(673,837766299459616934),(675,38689795655742988438609934),(676,109413622153383),(683,73148092607368896418242694),(685,120410617757883),(687,7627077366491404415415201427030088),(694,10201538649),(699,1117024664621293736),(704,901317066687058527838989058091),(707,596758433233301089616807837751),(708,846779544618819726),(710,1121499673859096746),(713,9298086840439994327101),(714,36574175444400737622671416),(715,1139543211641364653),(720,114363102445713),(721,846779546229653676),(723,73449918319471875046326406),(725,224306882355276),(731,2140056523923073073162),(735,932341891634372743),(742,936862535436583047),(743,1441214007528095791),(748,7504798598752878630140239046606888),(750,1139544312495481045),(754,931005871429744086342015844406),(755,56826413428427738337034390),(756,127558852591782),(758,9335169526511208628397),(769,1139547611097399374),(778,8486484172436829233322),(781,35738087718941),(786,4722830402015078105110),(787,38689205305894383349358621),(788,8486322008206566809616),(790,1094495119799959699),(797,8965964399368870363290),(799,1135039612752101545),(800,28455206974),(801,34155991687204314250936368),(802,4464621029225822404656),(803,132502896615563),(804,792356585258722914493996171311),(806,114363102052491),(808,126458401448087),(809,96217603448967),(810,213856219643910),(811,9335169527061702738093),(813,842273747042099354),(818,224853617901608),(819,1117015859333111863),(820,3449143),(821,8965959888621007880326),(822,576514084792041534),(823,3547451),(824,1085463728806281351),(828,3514641),(832,2892057),(833,3514649),(834,3547417),(835,13208337187767436369967),(838,28992077886),(840,1139543212715114672),(841,1843329),(842,3187015),(843,102816485294234),(844,1139514622124327080),(845,164380478373928),(848,1089991520239968395),(849,8855473083357954695207),(850,4722830383871055749134),(851,8301976199303757439023),(852,3547439),(854,102814740201606),(855,120960977592459),(857,34760417753075722912129038),(859,3547447),(860,36269877760486248263516184),(861,3350841),(862,138548934844507),(863,3416379),(865,4722884447410435112986),(866,15906513073),(870,9150449853955188408377),(872,3547457),(873,11806479192865622130736),(874,3099395317538511470598),(876,544999333096554552),(878,193522167455824),(879,7674777889749484298379),(880,828762948696924295),(881,76170370280882236046180414),(883,562985691710357533),(885,3514703),(887,3383639),(889,10402971711),(890,1094480824873951386),(891,3514711),(894,3416411),(895,9335169527061702992077),(896,3514715),(897,93469629595694),(898,576514084792107070),(899,76170591763467142023053466),(905,76171477306276165937881288),(909,842273747646120104),(910,3449191),(915,9334894772295564476554),(919,4612231017210124419128),(920,4722645736836559159318),(921,11806492703664504242205),(923,105561236906039),(924,136352327213111),(925,3449203),(929,72844680538322124993282214),(931,927825094242934862),(932,4722911452513108901913),(933,116011027513491),(934,27717009470),(936,38690090862199910749888537),(937,4722911482201734832153),(938,819739804778479755),(939,4612231017210392854588),(940,1013409981851123846),(941,28186771518),(942,684626314707804176),(943,106394622792082213135155217),(944,27918336062),(946,38689869442725882091921470),(947,34760417753075722844979226),(950,66194370797589734380519446),(954,28723642430),(977,576514084523606078),(989,563012080190840879),(992,436884901942657053),(993,1094480824873951402),(994,544997681681326127),(998,4722803380417313882129),(999,62126769537071),(1000,4722884429816101527578),(1001,5111781311527983705351631355232316),(1014,11142297321521979711530),(1019,103371644061172647422713878),(1036,3579064705553996587022),(1038,7140032177226632345236223594332257),(1065,4722911475605067776056),(1067,4169401058206027399182),(1068,14832836817),(1069,113813010628689),(1070,11806479219254303776797),(1071,9150233644884560453681),(1072,9150621011627119288416),(1073,508960090113040446),(1074,786448),(1075,9150666047626010296409),(1076,3449209),(1077,3088705),(1078,1139534415615582346),(1079,9150404784419448447030),(1080,614090803521092522911132483632),(1082,28724166703),(1083,1824026575072108616),(1084,986399381686542483),(1085,1080987066072694873),(1086,4722803382066648432669),(1087,8265006121920630620221),(1088,11437499272096421175318),(1089,132504104607790),(1090,8597218666330316988586),(1091,5756032738067560767504),(1095,1139543210836074669),(1097,986401580642394259),(1098,14698111004),(1099,1035942277397676171),(1101,1499200),(1102,8855419025868775497821),(1103,9334894775044209459368),(1104,4868318085423398810808773868453910),(1105,227055057387542),(1106,1085495068646342832),(1107,72543814246047864993816657),(1108,103371201222221288081719318),(1109,1094477525801844870),(1110,11437526296992653131814),(1113,8855301925679313576000),(1114,132502896590993),(1115,136904298930380),(1116,12322934004626023915534),(1117,842269349062525062),(1120,1139547611030102197),(1121,981898531508961418),(1122,3514721),(1123,36574175471422335252627478),(1124,136901614207129),(1126,6899906538517656944782),(1127,1253404),(1128,1540284403572727833),(1129,1013431426891784399),(1130,139103322218696),(1131,3481903),(1132,127008626638937),(1133,113809252540550),(1134,1558308699096301594),(1136,75262753556493017099337870),(1137,14698111110),(1138,3383607),(1139,1117015860675575864),(1140,132503030800430),(1142,3449175),(1143,1139531665762771132),(1144,8486497689284770390216),(1145,1499250),(1146,139103053766856),(1147,1117015865104736310),(1148,2892119),(1149,3416445),(1150,9150593972441799458873),(1151,869293696008708268),(1152,7121294495597676847276),(1153,106114953126063),(1155,12550627462),(1156,8855085735304879267855),(1157,120960977100942),(1158,106115557187752),(1159,120409073827982),(1160,986403780940742794),(1161,76168082704490154001301566),(1162,102816082477195),(1165,102814404690054),(1166,113811198787734),(1167,1085473625686343855),(1168,93469830922286),(1169,986402131471908998),(1170,842272648134213766),(1171,842273747645841542),(1172,623984045235574551670631891006),(1173,1585337444088905808),(1175,2892111),(1177,106394770266968807229366352),(1178,4243165518152600174618),(1179,1139531664017686696),(1180,9150422813657874776121),(1183,1135012671697158205),(1184,139104328556725),(1185,9335169527061367193780),(1186,4722803382616337137681),(1187,11806461178466844139537),(1190,8486340029205837258813),(1191,9150666030035837517881),(1192,113811735658631),(1193,11806479223652350386231),(1194,138548934615101),(1195,5030631862445306618670890688716847),(1196,102816149790859),(1197,72541969292404120854446140),(1198,1089991519904153746),(1199,1085491219147350155),(1200,12618117945200270843926),(1201,1080990368231456839),(1202,3481969),(1203,103371643899063401802514511),(1204,1135030266030686301),(1205,1080987070167130256),(1206,1040445877024571527),(1207,1116994424628682904),(1209,8855365002463449587776),(1210,8929070911221921120426),(1212,981898531509231754),(1213,120406792102030),(1214,1135039612819210412),(1215,9298244482376448442537),(1216,911198831170329078187952701488),(1217,76171477306276163790143656),(1218,846779546565034131),(1219,1139547610761625714),(1220,8486484158686758821927),(1221,13892731023),(1222,1085494517749522601),(1224,102816753819802),(1225,824251650273296430),(1226,8043645190834743615543),(1227,842270998531358858),(1228,828762947891413043),(1229,5679292589441038684265956960772106),(1230,1121528814205796553),(1231,299616552525231895232242720785),(1233,13892706350),(1234,79172421165135),(1235,100615448510598),(1236,12282159242),(1238,111225898279994890608189487),(1239,1035941727305842822),(1240,837765749099577482),(1242,797207507151339576),(1244,120960977617083),(1245,132505379938511),(1246,106114751733806),(1247,12322888965331215327246),(1249,1040455769877454919),(1251,109411541598346),(1252,1117027414004408500),(1259,8486322025257252348046),(1261,9335169527061703000269),(1263,96768432914478),(1264,134706416476306),(1265,139100906021032),(1266,1085481323139809415),(1268,10268893322),(1270,120409074057386),(1271,127557308907632),(1274,1085491220020134095),(1275,1085463729074913426),(1278,8486186851289478258712),(1283,10200997911),(1287,123709890977992),(1289,114363102478511),(1291,9150670557827942711496),(1294,13872528070710124806169),(1296,1139544862251253964),(1304,27506161805062804009533446),(1305,139104597278893),(1307,11806479192865823457309),(1309,120409141239986),(1311,932341891634380939),(1313,4722803380417381056534),(1314,134702725243050),(1317,114363102093451),(1319,120406858768467),(1326,114363102478471),(1331,1040437628540108969),(1334,38689205310397982842601494),(1336,1139544312226996437),(1340,11806425149669825175577),(1341,981886983818403975),(1343,1139513522210095258),(1349,136902151184556),(1353,113811735634063),(1354,1139531116543705242),(1355,1139544860908806301),(1356,1540284404378034201),(1357,792727003308638254),(1361,9335174029560409325768),(1362,9335174027361318961352),(1366,132506990485680),(1367,1040430481714544807),(1370,116008611299462),(1372,8929066404872709161106),(1380,8929215044004196499660),(1381,846779546028318867),(1382,1139544862318362829),(1387,1139547609687875765),(1390,132502963167313),(1391,986402131404865678),(1393,1139544862318100653),(1394,8486430115490425069607),(1402,14020088512500852293692),(1410,1094477525197996179),(1411,8486511180284925698087),(1416,1540294300586934294),(1417,1540294300586934342),(1424,9335137992516986142927),(1426,69521278340611848713355398),(1427,119861331779730),(1431,120960977551507),(1433,9335137998563024797872),(1435,114363102445743),(1444,1049465169229701254),(1445,1040428282691272873),(1449,15975159617400802197518),(1450,9298023808193931911324),(1453,7637789812264853913735),(1454,98416425255046),(1455,13577312602188029632529),(1457,1035951624051876045),(1458,8929066404873044705419),(1462,67707557569739948162424879),(1467,1035911485299933273),(1470,1013430876934668495),(1471,120410684416142),(1472,139102919409821),(1473,100065759912075),(1477,1135039611141693582),(1479,127007553347719),(1481,8043712773423704948874),(1482,121510666264714),(1483,1859699),(1485,126458401448070),(1487,1139543762806513837),(1489,111225898279992691517685777),(1497,12215238719),(1499,6936818041062713081990),(1502,102814606057614),(1508,121510666330258),(1511,833262149740863630),(1513,1135026963334570077),(1516,102815948431406),(1519,9150566928848098377817),(1522,9150404801458388541468),(1525,12885418039),(1526,12886392895),(1527,103366643761295),(1529,12885418031),(1530,4543804502870635753196970512089228),(1531,120409141239978),(1532,11677458487),(1533,73146948904731627220058258),(1535,16643792985),(1536,1008906383766847551),(1542,98967926169768),(1547,1139544862250991788),(1552,1892466),(1555,981890284097585215),(1556,1135012671428460607),(1558,1040445325188653191),(1562,1139540462124204220),(1564,1121528813870096557),(1566,6936818041062713122950),(1567,1085491220020134100),(1570,1116994972370542650),(1574,891813343278465159),(1575,123155503849561),(1576,136354475475033),(1577,76169411027718040785748122),(1579,15033630809),(1580,1139516820946280621),(1582,864791740279365696),(1584,981898531710288010),(1585,1135044011469701289),(1588,932341891634348167),(1589,1139545409590984885),(1590,96768164479022),(1591,1121528814205788361),(1595,12322888965331215573009),(1596,14832722075),(1597,34760196392146837256249370),(1598,96768433111086),(1606,7600761199081552486428),(1611,1135033563760001095),(1612,9298276032309361516649),(1615,6789090952341407989849),(1617,842267148361449518),(1618,842268248410013742),(1619,1085473625686343726),(1620,1116971878935371792),(1623,2535600816706752579998725724938257),(1624,136343804387383),(1631,9150404794861318774800),(1634,7600923328665922953231),(1638,85766269542459),(1640,2039922),(1641,79169199677487),(1642,1499238),(1657,106111194562672),(1662,1139544862251032757),(1667,1139543209829400749),(1670,9150422813660022513722),(1687,1135039612752240809),(1693,1499256),(1700,113809789468811)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574520 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1be435b810f0531 0x43460086670686 0x31c0168029064a 0x31440af8097005e) (w 0x4360998845007e 0x4cc08680bb17ed 0x4360168029064a 0x18f460081411485)) (q (w 0xffc15881a50316 0x8fc4c6856706d6 0xa4192810d02f2 0xbc04b80c7005a) (w 0x25c503803f18a2 0x1e4c24b8828821b 0x43e2428487088a 0xba086c1630219))) (q (q (w 0xc9401480670bea 0xa601f802d021a 0xb63ca80d70685 0x20c409a889d1141) (w 0xa60ad8028805f 0x20ba01fc64f0499 0x163201fc03f0d26 0x132a033c1770642)) (q (w 0x10941fc410d89e6 0x5cc0b28d068267 0x50601d80c702ee 0x59641b80c91055) (w 0x53a0c5c85f1099 0x2dc4f6419980fa 0x2c14422419f9222 0x6a625887ca834b)))) (q (q (q (w 0x210a0dcc03f0ee9 0xacc0dd41d98a82 0x1cc20cec19d04aa 0x2b920ddc03f019a) (w 0x205a0eec62900d6 0x98c42241df9212 0x7962ef884483c3 0x21120f5c5c31089)) (q (w 0xfc1af41f19156 0x86601f835883f7 0x1492111c5b104d5 0xfc2904231807e) (w 0x8fe01f86088473 0x1812123c03f0c15 0xfc303424d807e 0x9ae225884484c7))) (q (q (w 0x1152138c5b108a1 0x16c422b42b58b62 0xb462278844857b 0x166216dc03f0b35) (w 0xfc49542dd807e 0xc6e2d885fa85c3 0xd6a18ec5c11089 0xfc2ce4325807e)) (q (w 0xd262d889e08687 0x290a1acc5b11391 0xfc382435b807e 0xd8601f873086bf) (w 0x29b21bec03f0e91 0x17744224395807e 0xec601f874c872f 0x1a321d9c03f0abd))))) (q (q (q (q (w 0xfc3ad43bd807e 0xf5601f8760879b 0x1d4a1f0c03f0c81 0x29c442243e3807e) (w 0xfc62d88ac887d7 0x282209c03f0ec9 0x16c44ed40a1807e 0xb0601f82c0882f)) (q (w 0x2d92218c03f0f45 0x2d442244378b62 0x9a61348844816b 0x2e8a21ec5b117f5) (w 0xfc3364441807e 0x112e2d886568893 0x149a227c5b11285 0x16c40d144518b62))) (q (q (w 0x115601f8a1c8347 0x118222bc03f0a05 0xfc2564459807e 0x118601f851088bb) (w 0x1d7a232c03f0d49 0xfc286447b807e 0x126601f850e88ff 0x1f4212cc5b104b1)) (q (w 0x16c43e9449d807e 0x12b601f86268953 0x2072258c5b1173d 0xfc42944d5807e) (w 0xb162d882c489af 0x14ea270c5b109f1 0x16c402544eb807e 0x1ce01f80728097)))) (q (q (q (w 0x14a27cc5b10dfd 0x16c42ab4053807e 0x14362d886a08a07 0x2112278c03f09e1) (w 0x18ec422426784ce 0x144633588448a1f 0x1b0a251c5b10945 0x16c405d4515807e)) (q (w 0xa862d882a08177 0x25d216ac5b105a9 0xfc0f745178b62 0xf7e1ef884483df) (w 0x1cca179c03f05e5 0xfc324451f807e 0x149631688448a43 0x2112293c03f0c49))) (q (q (w 0xfc1bf45358b4e 0x14de01f876c86ff 0x244a29dc03f1265 0x16c417e453d807e) (w 0x15062d88ab885fb 0xa222a2c03f1251 0xb7c4224289807e 0x151e01f854685bf)) (q (w 0xcba1a3c03f068d 0x16c44ae432f8b62 0x87e01f821e8aa3 0xa4a2aac03f12b5) (w 0xfc3a84293807e 0x156601f89b48aaf 0x7521bcc3791089 0x1bd442241d5807e)))))) (q (q (q (q (q (w 0x157e3e188448abb 0xbda08bc03f022d 0xfc07342f7807e 0x158e01f894481cf) (w 0xeb20e3c03f038d 0xfc02043ad807e 0x9ee01f827a8083 0xe3a2b3c03f1359)) (q (w 0xfc3e6438f8b62 0x16e01f805a8adf 0x21f204cc5b10131 0xfc0654571807e) (w 0x13ee01f84fa8197 0xba016c5b10059 0x32fc3b9402f807e 0x15840e987ec807f))) (q (q (w 0xe6c1b6872502e2 0x235c2b3834307a6 0x1fd20b8c21712ca 0xb5c16641d38986) (w 0x48c103830113c6 0x2c07480c704ca 0x2d7a103c0890106 0x461442cd90c2)) (q (w 0x112441742d7984e 0x207c000883687a7 0x158600088488987 0x10fa1d7c3af1069) (w 0x2f7c12c443f8936 0x130c26a88490002 0x15ce298896907a6 0x25fa254c4c30951)))) (q (q (q (w 0xc42444c382e6 0x9a45db40039046 0x1f6c00087e684d3 0x15862b088228aeb) (w 0x8ba2bdc2b90525 0x8be1d884570e12 0x22022b1c5630ff9 0x7ba2bec6c711ca)) (q (w 0x160c635413d827a 0x20a22bfc6390c6e 0xb822c1c81f0922 0x1ee426d84ad0142) (w 0x2863fc88351016 0x10fa256c313108d 0x10fe0dc8701118a 0x2c2c5c0890f95))) (q (q (w 0x58c0ae80e08b23 0x2c4447683cc8b33 0x167638482308b37 0x211a2cfc4d90891) (w 0x2022c3c8050b0e 0x1cdc36c45a783c6 0x171442385b1905e 0x161411d81e30c6a)) (q (w 0x161455684f309a6 0x30842f645b391ea 0x16142d9863903c6 0x169c57145b399a2) (w 0x11241ff899c8b4f 0x17062c2899c8b7b 0x8ac3e5806b08c9 0x1de434885c3841e))))) (q (q (q (q (w 0x16f441685c1085a 0x23d431784f50c06 0x161426984f30b4e 0x10b62d984b117d6) (w 0x1e5440082b90ab1 0x216425282390b5e 0x15a427b842d0912 0x161426984f311ea)) (q (w 0x12c45f583b10e12 0x133a216c5f10b66 0x95424e85bb0216 0x171444783d70fe6) (w 0x12c45f583cd0e76 0x18e41848569154a 0x28cc2d985970b0a 0x18e40f185a9085a))) (q (q (w 0x17b21ebc585085a 0x16cc1eb844b03c6 0xaec07f8218885b 0x1b445f587cb108e) (w 0x16a210cc66f0d6e 0x10b40f185850062 0xc62d983d70896 0xaec51985c504c5)) (q (w 0x8643a788470102 0x153418484b10062 0x112c0f185850b52 0x12c440285b307ae) (w 0x112c19687f30b66 0x113a018c5b307ae 0x18e210cc177065a 0xf5e19d858509fe)))) (q (q (q (w 0x10b60ca85c10a01 0x10b41ff84d307a5 0x6541eb803b17d6 0x18d42e285b0832b) (w 0x161431c84d309fe 0x6560ca88470676 0x65219dc22b0f95 0xfd459941418282)) (q (w 0x18e468382e702da 0xec2c2817302ee 0xc414883370476 0xebc3dc41958282) (w 0xa4a11dc44909f6 0x1ff43d587eb061e 0x7060e08a3e866f 0xe2e0b981bf0715))) (q (q (w 0x205430c8c6f08dd 0x1df21ebc5850c06 0x1614348823d0b86 0x18e431a85e107ae) (w 0x8f62c287f3065a 0x1b3418482930fd1 0xf5e2c2844b0432 0xa441eb823d1071)) (q (w 0x208a11ec19517d6 0x19bc18781cd0222 0x65411e8beb077a 0x1ecc0ca88050062) (w 0x17c422541118282 0xf5e47e833c847b 0xef436888d50679 0xfd446a88fc87eb))))))) (q (q (q (q (q (q (w 0x2fac14884d30892 0xaec06787fe87eb 0xfd451985c504c6 0x2ab41ff854d108e) (w 0x78c44781cd0b52 0xbac11e83091872 0x19bc08881410b0a 0xc41e68869077a)) (q (w 0x1fba018c19517d6 0x18cc269852305c2 0x21a446282630b8a 0x1fa419286cb0d9e) (w 0x16a42a687f90d9a 0x78c44783ff0062 0x17c422582190612 0x2fac2c282910222))) (q (q (w 0xaec1494031832a 0x654067cbeb100a 0x4460188cd1108e 0x10bc2e28beb0b0d) (w 0x261c31c863508e6 0xc42c281110612 0x65439c4141832a 0x16140888309130e)) (q (w 0x134c47341958062 0x261c2e28141032a 0x44418486390c6a 0x1fc2018c5850062) (w 0xeca088c0110052 0x11141c041418e4a 0x21dc4378140832b 0x1a540ca41418fca)))) (q (q (q (w 0xb5c1e940f981f2 0xb20cac9690a62 0x78e37b88c50932 0xf8a10cc34d0ae9) (w 0x229c1af423d8b8e 0xafc397434d8892 0x35c2cd882b1052 0x1cbc14a82888703)) (q (w 0x1e7c222859b0b8e 0xa263c587930f42 0xa2614483810fc1 0x110214ac127086d) (w 0x23e404d43818a9a 0x2240c7820c8137 0xf4e3ae87788767 0x20ba1f1c2150c35))) (q (q (w 0xd821a6c969069a 0x2a6440043f5940e 0x10b64ca82b9088a 0x48c05982010b11) (w 0xa5400586990167 0x11062fc8187031e 0xc02227c5131009 0x305c0d182830d5a)) (q (w 0xc020d1c2930612 0x68a141c329124a 0x17e414a81790042 0xa0c0478089172e) (w 0x241c42388050576 0xa540148beb0112 0xaec19241a38bf2 0x82c107844e8507))))) (q (q (q (q (w 0x11042f887e10346 0x17c442380290bf2 0x16940d585768347 0x6ae5c783870a96) (w 0x8f20d1c1a30f95 0x1ffc3c7880d088a 0x43c37c86d10506 0xf9402b897906ee)) (q (w 0x125c12984548883 0x23ec4348af50f42 0xc9436386c90d96 0x1104402890b09a6) (w 0x53c0708309019a 0x23c0918bbd0b12 0xa543f083e500ae 0x30b40c781aa8883))) (q (q (w 0x17c45cb84410016 0x6ae25d85f9052a 0x2e0a220c53d105d 0x15da227c91502b6) (w 0x8b411a85e90be2 0x30b45c78387031e 0xd9c557820a845b 0x48c0478589063e)) (q (w 0x6ac227822d0016 0x4ac2b941ab8bf2 0x1cf41c081b0845b 0x93c2f480570e6a) (w 0x941a681e3005e 0x8b40a782a10602 0x113c2f887e118a2 0x78e0c78007018e)))) (q (q (q (w 0x8b40a7858901d9 0x5540ad81e30be2 0x8cc11a890102c6 0x31c0d181ab041e) (w 0x324249825883c7 0x14f42ba80d311c2 0x20bc0aa853b17a6 0x58c07685311126)) (q (w 0x82c0c7891b030e 0x6ac0ad815f018e 0x3b444980028193 0x246c064801502c6) (w 0x78c1058187031e 0xe06381a30356 0x52431f899102f1 0x243200ac235123e))) (q (q (w 0x34a00ac0151a5e 0xd344b4814302ca 0x32bc3c340c9905e 0x2a6409a87a10ed2) (w 0x126438486ef0906 0x8f43ca41438a7a 0x244421d8143106e 0x58c2988c510192)) (q (w 0xbe43f0815b018e 0x113c2f88b4b108e 0xc8c184807d018e 0xc7c00a81ab02f2) (w 0x68c001831f11fe 0x15c1bb88568193 0xd34417802f0bd2 0x2dc1738911035e)))))) (q (q (q (q (q (w 0x313c1808991087a 0x5540b1815b0292 0x211c10081fd06d6 0x5406485f117de) (w 0x31c227800300ca 0x652001c1a30356 0x13c200ac15d02a2 0x543c7879b044a)) (q (w 0xdf439d86d10362 0xe3c48883cd077a 0x211c03e81750042 0x20c0448beb120e) (w 0x5e41278b970bf2 0x241c180800b04c2 0x6ac2fc85f10fc2 0x20c04480030346))) (q (q (w 0x1f840678846802b 0x5418485f90be2 0x2ef400540158006 0xb5c098402f81c2) (w 0xbe42218911005e 0x2564104818f1236 0xecc00540838416 0x326091812705f2)) (q (w 0x208c09788930541 0x1b2447d8af50d7a 0x2014423884906ba 0xc9c1408083041e) (w 0x2fb4064814f0612 0x83c11740838356 0x61c5cb820b0042 0x54c0a8817918a2)))) (q (q (q (w 0xc24041834102ae 0xa4a010cbed0356 0x82c4ac818f005e 0x2fb44028457041e) (w 0x63c059800a805f 0x20bc256847e8107 0x5440ae89691046 0x24545c18bf7019a)) (q (w 0x98a041c083038a 0x1bbc43484871386 0x2ce0fd86c70d96 0x208a064c9e901c1) (w 0x2cc21d84451222 0x3240668b97028e 0x171c4aa8119029e 0x83c4238849100a))) (q (q (w 0x20c106820b038a 0x6ac010802f17da 0xe0d18003002a 0x863e585f90be2) (w 0xbe15d84910b29 0x20e479850d0579 0x6e2059c2bd11e5 0x5dc11140c984fe)) (q (w 0x33e2a089970392 0x202a097c33110a9 0x120a098c80109f6 0x211c41784910136) (w 0x50e4dd801c8137 0xd4c319822318a5 0x8c63489b10d8a 0x55c0a380ed1706))))) (q (q (q (q (w 0x1094213815d02c6 0x23c125846908d6 0x1cb44c041658162 0x3b45c18384830f) (w 0x23c0b2826b02ba 0x61a047c24b0162 0x33442cc83b101ce 0x1f2c35383ff1842)) (q (w 0x23c0b183e500ae 0x3b20b2c425084e 0x1406741878162 0x5740a380b1030e) (w 0x20120b2c165011e 0x55c510893f0aaa 0x11ac20c8425084e 0x23c125846902c6))) (q (q (w 0x23e0b283e500ae 0x23c00e80b10eb1 0x11a415a88f2811f 0x59604780b10a5a) (w 0x19444918a9307ed 0x2c9c23382b51842 0x23c07580b102ca 0xe5c1bc855482cb)) (q (w 0x20c49f4187857a 0x15541848a950016 0x63e06383e500ae 0x15c0c781870015) (w 0x31c402815707ca 0x61e1258425084e 0x82c0e0818d0669 0x115a0c6c20f076a)))) (q (q (q (w 0xf0415e8397127e 0x31c1f28057135e 0x17e4005808302ae 0x2c041889b031a) (w 0x10940a58147030e 0x3ac0b284270496 0x2b7a047c0b1011e 0x52e22981478782)) (q (w 0x20a20b2c08f105d 0x33440b284fb0142 0xffc1f280570876 0x23c0a980b10106) (w 0x28620e826b018e 0x2c405086af0579 0x1672050c41d08d2 0x4a40a541878dde))) (q (q (w 0x2c4050896b08a6 0x2864d48085011e 0x63611888f90901 0x2c40c7c3830165) (w 0x182050c9a90142 0x752030c3dd02a6 0x8c42338c510072 0xf9402b83ff1376)) (q (w 0x225a01cc093018e 0xddc1b8848111b2 0xe41c183fb08a6 0x1b1c36786ef118a) (w 0x65604180850876 0x2f24026846d17e9 0xe0c52583f908a6 0x315c241404d810a)))))))) (q (q (q (q (q (q (q (w 0x13401c87090dde 0x8540ca835d0612 0x10ec1f280570126 0x1c2201cc083018e) (w 0x10a41e982311146 0x63c026c43b07fe 0x39404780b1019a 0x3342041c9a90142)) (q (w 0x17e41e08053057a 0x23640c6409387fa 0xffc0498377071a 0x13c0a583710dbe) (w 0x10ec06680390f96 0x28407580e5011e 0x20c05889a9010a 0x13e1e080b28073))) (q (q (w 0xff41ff83770319 0x1e3c249804f07f2 0x3344d480850072 0x39406380b10876) (w 0x288201cc08f105e 0xbf425f84670c06 0x13e1f282bd056a 0xf940a184670c05)) (q (w 0x24e25f8bc88107 0x61a027c349009d 0x314400e848307fe 0x2c421d80cd01da) (w 0x512050c039011e 0x5e4030805f064e 0x1f2c5ad89f70ce2 0x1341e284c509d6)))) (q (q (q (w 0x50c00e822908da 0x24c011808b004a 0x2c406680ed1706 0x1360b28039011e) (w 0x33c3e581d50a6d 0x131413585a518d2 0x11ac21483c50c3a 0x74041822908ce)) (q (w 0x8c04580250286 0xf9402b80ed1706 0x38401c80b1019a 0x59401c804d0562) (w 0x54c29e401d900a 0x334415a804f12d6 0x15c1fd80a107fe 0x22c0b2808f07ca))) (q (q (w 0x2c401c80ed004a 0xefc229401d803a 0x284417402386e6 0x180c220404d811e) (w 0x15c1fd83ff009a 0x22c012808f07ca 0x136058803901da 0x119c026896b07f5)) (q (w 0x3b4012808b011e 0x2a62026c0b10072 0x1e642578493030e 0x50c41788430fc2) (w 0x3b40aa815f009a 0xe404780b10876 0x136c215401d803a 0x1f8c3b787db0f4a))))) (q (q (q (q (w 0x23f408b404d8fba 0xffc098823b009f 0x33444eb88970f96 0x23c1f280571842) (w 0x114c1b882bd0072 0x8c1e28059010a 0x5440ac815b0162 0x740718923003a)) (q (w 0x262c56f801d8162 0x741fe40238162 0x4a44e38023029a 0x216a011c0b10046) (w 0x17c4005809b010a 0x74047843b019a 0x8c2298371071a 0xff2011c0250162))) (q (q (w 0xe600e8023010a 0xe455a808b07f9 0x2d4a00ec023003a 0x8e22e83bd03ba) (w 0x1a201cc2190511 0x130c4c1405f81ae 0x1a6188828280c3 0x14b2041c1cf0b6d)) (q (w 0x8940f7408f8c56 0x8fc2e585288127 0x1dc0a7409b848e 0x2c60eb82228143) (w 0x1f8a059c5430f95 0x33e5f982f707ea 0x213440385130fc5 0x10c426d82e2822f)))) (q (q (q (w 0x1a43fa414386be 0x213c40387e3109a 0x173c4a7829280d3 0x5165f983b10d8e) (w 0x52e40b810105ed 0x7dc28285130fc1 0x53610b83e111ae 0x5961a8816b01c1)) (q (w 0x102c0e8845f02e1 0xadc0b288fd08e2 0x1ac65f87e10f8a 0xf8417b8279029a) (w 0x52c0a281b9118a 0x1b432a414d86a2 0xc2417f406d80de 0x7e40da82ed0fea))) (q (q (w 0x28c13a83d100da 0xa6c14b8513049e 0x1f8c351884d129e 0xf34334814b029a) (w 0xd440a283e111ae 0xa411a8c6280db 0x8418d406f8742 0x28e0b981e9018e)) (q (w 0x259c2e2843b03d5 0x211c3778869049a 0x14cc384870d05ea 0x18fc24c854d110a) (w 0x3144051882f01aa 0x15c1f2891f00de 0x57c014815b046a 0x31c1d0815502c6)))))) (q (q (q (q (q (w 0xe8401482350986 0x1840018c2080df 0x19a051c1e912de 0x247c0518a8b037e) (w 0xe84014806f121a 0x2ecc063823502b6 0x2fe404b4067818e 0x1fbc249803280df)) (q (w 0xce2019c78d0a62 0x44204bc0c71206 0x56c0af81630066 0x19c02b83e50be2) (w 0x31c00880290faa 0x316408382e68067 0x442051c0c702e6 0xafc06b88c7073a))) (q (q (w 0x5e40ad878d188a 0x25c01987f90146 0x1f5403387f50672 0xce06380110052) (w 0xccc033894106d5 0x171467e40978066 0x1dc40b187ef133e 0x1e3415f80970466)) (q (w 0x1f5403387f50672 0xa43fc8033018e 0xcc0ad88c10022 0xf9c41c401180ce) (w 0x2062019c05718ae 0xf943bf887b12c6 0x19400a803300ae 0x10ec0cf8b7f037e)))) (q (q (q (w 0xf9441789110542 0x56c0af806700ae 0x113c0f4812b02c6 0x158403780c70742) (w 0x124c1ca40118022 0x15d40698bd301ae 0x460088c208067 0x10ec095844f1221)) (q (w 0x427482031042 0x325c3ef87b10f2e 0x56c02b83e506f6 0x44063802902aa) (w 0x8c447c89668003 0x244421d8c5700ae 0x4019812b089e 0x14c4014815502b6))) (q (q (w 0x19c02b83e502c6 0x20bc00880c702be 0x61d0806f02c6 0x10e4044832b0741) (w 0x83417d82ae8023 0x440a784390742 0x10e41d08011119a 0x14fc45d82aa8023)) (q (w 0x4407583a10872 0xe8400880eb120e 0x41c2b68d3a8023 0x6b462640338022) (w 0x20bc1c881610712 0x1d9c63d84dd1462 0x1ecc01980d1126a 0xdec08c810b0f32))))) (q (q (q (q (w 0xe8429c86f3001a 0x44083805707ca 0x266c26d886480cf 0xeec3cc87b30066) (w 0x1bf425e84b90772 0xf6437c86f10d0a 0x42c158844500ce 0x41c02b83a10232)) (q (w 0xe8409588230022 0x45f987cb11e6 0x19e263803399aa 0x1acc1ff840f13dd) (w 0x41c02b877d0ada 0x153c065406f8022 0x44028057044a 0x1be03788228113))) (q (q (w 0xe844be88a5040d 0x2243be40978022 0x244422680971086 0x15c1f2837b00de) (w 0x17cc423807d00ca 0xe844c88179035e 0x2c41c80110066 0x45f981fd002a)) (q (w 0xe840e281bf00ce 0x269c0a7401591e6 0x19c0e280150066 0x91a00ac4390742) (w 0x5415140578a9e 0x4601980110742 0x6008800117d9 0x4600084fb1035)))) (q (q (q (w 0xef200ac0010371 0x124c11840338002 0x201c0e9829280cf 0x42bd406f8002) (w 0x25e2be851e8113 0x1182051c89d0471 0xae404b40cb8572 0x34615c851e812f)) (q (w 0x28e418887b0145 0x7d2069c00103ed 0x40fd40d58002 0x446000835c820f) (w 0xa6a0a6c0010531 0x419241658002 0x5c6000829682d7 0x1b9a0b9c0010539))) (q (q (w 0x41af41878002 0x63e0008a36831b 0xd820cac0010e5d 0x41be419f8002) (w 0x6ae00083b08347 0xf520d6c0010799 0x41f041af8002 0x6e600084128363)) (q (w 0x11220dfc0010861 0x40de41c18002 0x74e000852a837b 0xa3a0eac0010ead) (w 0x422b41d78002 0x78e000845c83bb 0x135a009c0010025 0x402a41eb8002))))))) (q (q (q (q (q (q (w 0x7d6000864280ab 0x19120fbc00110c5 0x428441f98002 0x80e00086e283f7) (w 0x1452103c00109e1 0x40f742098002 0x82e000833c83df 0x149a06ec00101b9)) (q (w 0x429b420d8002 0x8b600085448433 0x87a117c0010a8d 0x42aa421f8002) (w 0x8d600082928467 0x94a11ec00110e1 0x42ab42538002 0x36600080d884b3))) (q (q (w 0xbda0dbc001036d 0x407342638002 0x9d600083ac81cf 0x9ea020c0010081) (w 0x42b7427b8002 0x16e000805a84ff 0x15c2060c0010181 0x400c42818002)) (q (w 0x6ee00081ba8033 0x8ea144c00109f5 0x4098423b8002 0x4f6000813c8263) (w 0xcda011c0010045 0x4017428f8002 0xa0e0008282805f 0x322149c0010ac5)))) (q (q (q (w 0x42cf40c98002 0xa66000843e852f 0x24a02fc00100bd 0x41eb40938002) (w 0xa76000859a8537 0x1a20a1c0010285 0x40a540698002 0x6000806c8297)) (q (w 0x1a8c01986b702c9 0x3172036c7e30f96 0x140c13342a3818e 0xad6219854284cf) (w 0x20143f98953108d 0x70215ec8490fc2 0x2140a342d787fe 0x17141ef41298252))) (q (q (w 0x85403580d4828f 0xbd6184823485c7 0x67c00a85b501e1 0xbde15f80d704b2) (w 0xaec11f85b50299 0xbf64d887ca847f 0xfb218fc9a504f9 0xac44cc407980f2)) (q (w 0x2152191c16b05e2 0xbc2192c7a10592 0x8e2023c2ef008e 0x1bbc4628483149e) (w 0x1e42177c6c70d9e 0x28c2178c81b057e 0x16c0ee432b8916 0xe6c1a5405b8632))))) (q (q (q (q (w 0x44408384a704f2 0x2012198c6c70e12 0x134c0fd43338506 0xfa41e481c083f7) (w 0xcde00a86eb0802 0xcc219cc2410749 0xb6e1a182db03b6 0x2c1c01986b702e5)) (q (w 0xcf645a87ca8663 0x63211bc2370f95 0x2b740f543498922 0x94c384434b837e) (w 0x1eca129c2390db2 0x33cc02a815582aa 0xddc2d0877d082a 0x6fc37b83ff11a2))) (q (q (w 0x17f43cc87e1002a 0x14640ad8c57018e 0x35c10683a280ab 0x31c3f0851918ae) (w 0x15440a815b0f32 0x4fe0ad813e80ab 0x1cfc2eb8277033d 0x1a0407e420d86da)) (q (w 0x8341cc839f0462 0x4fc24f82bf03d6 0x56c3cc8055108e 0x139c27180c70fc2) (w 0x127c12c815509d2 0x56c3cc8055108e 0x127c0c680c70fc2 0x56c3cc8055108e)))) (q (q (q (w 0x127c15f825281fb 0x1e6402a8847027e 0x3f406387e102b6 0x4dc09c81cc83d7) (w 0x1ac434186bf01f6 0x1fca07dc8810d6a 0x13a442480fb0052 0x55409f80fd03d6)) (q (w 0x15442382bf093e 0x31c3f0815b0f32 0x3ee1e387ca80ab 0x20a207ec2050f95) (w 0x6e43ef41379622 0x63209cc7d90fb6 0x8fc241413f83f6 0x556434866911da))) (q (q (w 0x1bdc589839301f1 0x3e600a818d037e 0x23b414e87f7101d 0x4e609c81ad01ae) (w 0x6720e6c20f03dd 0x55409b419d86aa 0x23b4454813791da 0x7ae115838a82ab)) (q (w 0x1b1c0c0819d0225 0x6060d786bf0356 0x20ba0d7c2c90a3d 0x2543c7402f805e) (w 0x24fc27481d483f7 0x932102c7fb0f4e 0x16b20a0c1410732 0x1f820c8c5650322)))))) (q (q (q (q (q (w 0xffc144420d8bf2 0x279423a83c507f2 0x12441a5422b800a 0x4fe248813e8463) (w 0x10d41a181db00b9 0x153c16182c706aa 0xfea02ec7cf04c6 0x21ac12341db9376)) (q (w 0x8940fa423f82d6 0x1d0422c41f5882a 0x8ac00b424d8cca 0x3d607a87ca8457) (w 0x10945c587130265 0x51e21d814684a7 0x96641f83d91051 0x9de15b8221020d))) (q (q (w 0x7720c0c1811091 0xafe0d5872d05b6 0x206a02ac055105d 0x15e461a42db8e8e) (w 0xbc416d80568687 0x15e40b88131036 0x102c0e8837b0089 0x1f2a022c48f0916)) (q (w 0xaa43dc42f19426 0x1fac686827e8553 0x125c17b427f8ee2 0xd2e0b1805485ef) (w 0x242046c08d0f95 0x7a40e4409183d2 0x7160e287ca8393 0x1f2a03ec07d0f95)))) (q (q (q (w 0x7f43e542018402 0x9260f4824883fb 0x1d2a113c2270f95 0x25e43e5434d83d2) (w 0xd4e21b87ca86a3 0x1f2a1aec1e90e4d 0x2f3c3e542d985b2 0xd8661e87ca86bf)) (q (w 0x1f2a1b3c91d0f95 0x2cdc3e543718dc2 0xdf61e587ca86f3 0x1f2a15ac2b50f95) (w 0x13943e543819596 0x90e12187ca8707 0x1f2a1c2c9150f95 0x143c3e543898a7e))) (q (q (w 0xe460f489968717 0x1f2a1c9c1e90a21 0x7a41d44395910a 0x2ee0f480ba872f) (w 0x1d21ccc6470f95 0x7a42d1407583d2 0x4b60f4812c8737 0x1f2a1cec6710f95)) (q (w 0x142c3e54185830a 0xe863a187ca873f 0x1f2a1d1c6530f95 0x7a411943a58b7e) (w 0x39e0f480e68467 0x1f2a1d4c6150f95 0x31a43e54087810e 0x26604c87ca875b))))) (q (q (q (q (w 0x1f2a07bc1e901ed 0x2fc3e541998332 0x7ae0f587ca817f 0x1f2a134c2690f95) (w 0xc3e543b18766 0xa5614a87ca8007 0x1b208fc11f0f95 0x299c3e5406d83d2)) (q (w 0x1e603c87ca83d3 0x9321d8c3b10015 0x1d14110821b0616 0xaec0d58513046a) (w 0x88618481dc8437 0x1ee20fdc02b03f5 0x1b1c28f824d82ae 0x36c0e943b38356))) (q (q (w 0x74e0bf817301b2 0x10c04143b585da 0x10e3f884650fda 0x95418681d30bb1) (w 0x9dc13182790086 0x6ac36382170f9e 0x1cec01986b70d52 0x17f43dd8043835a)) (q (w 0x74e04487988107 0x20344b982970ffd 0x9e415b83b4852f 0x1aa40ee81ef0fda) (w 0x1dca15bc0330d6e 0x19920c9c1930526 0xb04152830d02fa 0x1b1c02082b90112)))) (q (q (q (w 0x10601986b70356 0x1ffc07cc49101f1 0x1e7a0bec80b1002 0x3fc369429381ae) (w 0xc4436886b70cde 0xb0610b82dc81ff 0x2002092c12506cd 0xd2c4024297852e)) (q (w 0x6060c0880485bb 0x42c08d8ccd0939 0x5ec0b980cd06ce 0xd2c402812905fa) (w 0x268c12a80330d6e 0xd9c01280bc876b 0x6d405282f30216 0xa444d183b50752))) (q (q (w 0x20e402284a6814b 0x1c244178843102a 0x12d400a86eb0356 0x1e62022c7f3014a) (w 0x208c0208273119e 0x20bc42188151072 0xd2c0528045100a 0x3443d940418fe6)) (q (w 0xae43cb40458f32 0x5740ab8044814b 0x6ac363834b100a 0x772020c7f30082) (w 0x5743cc4045844a 0x20e4117877c817b 0x210a068c843102a 0xd2c02088050086))))))))) (q (q (q (q (q (q (q (q (w 0x10440288430f8a 0xaf2021c61f0696 0xa441a588430106 0xb7402081ab0d8e) (w 0x1ee2020c7f30086 0xbc421404382a2 0x55c3d9402f908e 0x1e6406b80970107)) (q (w 0x1fcc16e802f02ba 0x3344017c0410be2 0x25e2a7821a8083 0x8fc18781530f65) (w 0x7640fa83130efa 0x211c41788430576 0x30841a587f3100a 0x86a0ecc041005e))) (q (q (w 0x32c442381131932 0x6ac3638069005e 0x1a61a587f30522 0x2532089c15d03b1) (w 0xecc0ab806f012e 0x308408980e1046a 0x187c16e87f30696 0x1be0ec8291005e)) (q (w 0x1ba04bc0f10029 0x3084034406f8082 0x10403782dd005e 0x5ec10780b2805f) (w 0x211c45685130083 0xcc35b82dd0062 0x1a601787f304aa 0xde40ed86c507d5)))) (q (q (q (w 0x248438183a90a92 0xa444d1833513be 0x1be0178c210062 0xffc36e81510f29) (w 0x5ec5a4805f0b5a 0x1adc10780b3056a 0x6ac01985130e12 0xbc0348c210062)) (q (w 0x1e7a02fc2dd0522 0x206c1bd88d102a2 0x17c37b8835107e 0x1a40378c21002a) (w 0x83c118829a80bf 0xd2c0d585130d8e 0x211c15d802f0522 0x1e3202fc2dd00be))) (q (q (w 0x1fac1bd809502ba 0x5437b87f90fe2 0x17c0348c2100de 0xdec04a87868167) (w 0x147c147894d02ba 0xd2c15d81570506 0x1bdc0d586c705ba 0x1a4610806f002a)) (q (w 0x17e42380b300be 0x17c27581530ef9 0x82a034c2dd0576 0x1b1c1a58069027e) (w 0x211c16e82bb0356 0x1a40b0877080d3 0x1bc28f808280df 0x6ac36382bb09d6))))) (q (q (q (q (w 0x211c16e805f00d2 0xa9402081ee80bf 0xbc01986b70062 0x1e643e088ce805f) (w 0xcc337882f033a 0x1fcc16e802f0572 0x1ec2020c05f19a2 0x147c0bf877b02a6)) (q (w 0x6ac36382a509d6 0x10440280330d6e 0x11a034c34b0fe6 0x36415b865506aa) (w 0x5fc0b981b701b6 0xcc33786b70d52 0x1be41c804784aa 0x1fcc1a5880500d2))) (q (q (w 0x17c402f8cd10082 0xbc16e404180be 0x5a44a6402f8fe6 0x11840bf82350ef6) (w 0xd2c152802f100a 0x1adc0d586c70082 0x3332017c7f30066 0x6743cc81dd02ce)) (q (w 0x10415c80330cde 0xd2c3f9802f100a 0x1fcc017880500de 0x17c402f8cd10696) (w 0x11bc566402f80be 0xd2c15e404186de 0xbc0d586c70522 0xbc0c087f280bf)))) (q (q (q (w 0x11c07f40698696 0x1fcc40288491072 0xbc1a5803300d2 0xc541098476805f) (w 0x5ac0f7817102ca 0xcc35b81ab0d8e 0xbc668805e808f 0xbc2f8805e805f)) (q (w 0x20ba02fc7e1005f 0x1a602f80f500e6 0x1a4037c02f0419 0x20e2f9805e80d3) (w 0x494005406980d2 0x24a059c1291352 0x1fa43fa87711272 0x62c0ee40d98696))) (q (q (w 0x3643d9830f035e 0x55c16e81610f32 0x17c2f980330da2 0x1c0a034c06902ba) (w 0x2c9446140d9855a 0x3fe029882e81e3 0x364326411381ea 0x4cc06183c512be)) (q (w 0x3d40598113084a 0x30e4d1805f00d2 0x1a406182530225 0x17c2f989a300be) (w 0x29ea034c05f0bf2 0x30e07580a102a6 0x210c41c87bb00b9 0x3660d5872d0fe6)))))) (q (q (q (q (q (w 0x3d6131811d03e5 0x1a416e80d9108d 0x43c066864c81b3 0x2e6c4fa8b2110da) (w 0xfec479815d06ee 0x20bc21282530266 0x14c00a86f701b2 0x13ac3b5411380be)) (q (w 0x6ac36382c9035e 0x20bc4238157017a 0x1fcc029811300fe 0x2f603482dd00be) (w 0x1e7c10a861b0085 0x10a414480670f06 0x10e00a88c507fe 0xc8c18788950455))) (q (q (w 0x42c019866f004e 0xfec0d586c708f2 0x3ac44d87f30086 0x17c05e808b01b2) (w 0xc8c188884900d2 0x19bc02183fb004e 0x1b1c23c810b0066 0x1fcc07580690356)) (q (w 0x17c06c808b1136 0x20ba021c847017a 0x1a602180d9084a 0x15fc3d78359011d) (w 0xc8c184830f0c6e 0x31e41e280270236 0x1a452e83fb142e 0x42c1b188f308ea)))) (q (q (q (w 0x22c44d80eb08f2 0x1b1c05e800501b2 0x17c019866f0356 0x20ba034c0430fe6) (w 0x22c021806904a6 0x1602021c0bd01b2 0x17fc160827b079e 0x1c64395852f0b72)) (q (w 0x1cec009866505da 0xb1c363872d0d52 0xcc0d6830b061a 0x85c3e782630356) (w 0x17c2fc80428027 0x1a6479805e8087 0xbf2021c0830085 0x1cc002851d0b16))) (q (q (w 0x23e041805f0bf2 0x91a05ec0431029 0x56462887950592 0x20d416688610ef2) (w 0x23e047882e81b3 0xd2c3fe82a303ed 0x14c2089c05f0086 0x23c008895702b2)) (q (w 0x1ae2008c1130086 0x9e41b48493061a 0x7dc0e3827b0342 0x4420582630f9e) (w 0x23c0898217005e 0x1fac009881a8023 0xafa009c043005e 0x4762058217038e))))) (q (q (q (q (w 0x23c00885390026 0x1aec16540118226 0x19c15f85ab0aa6 0x104420581f704f6) (w 0x6ac13187cf04f2 0x21d446280bd042e 0xd2c08980110bfa 0x20bc421808f005e)) (q (w 0xcfc3b8401180d2 0x10c3fc87eb0fe2 0x153c27680bc8027 0x932017c1b112ca) (w 0xbc3c182250c36 0x8744a6402f82c2 0x8940f781dd0592 0x4c017883f0ef6))) (q (q (w 0x4e0d8896502c2 0xbe40782db0095 0xdec12c8b770fed 0xb72017c10f005e) (w 0x20c42180110026 0x4e0d787988023 0x4602f85f90021 0x72c12882ad029d)) (q (w 0x12e0088c6d05b2 0x6644d483991305 0x31b428e899311c6 0xcf403e82370096) (w 0x14c25440678022 0x12c0a9893f00ce 0x8dc636805f0a3a 0x441a5833d00fa)))) (q (q (q (w 0x19e20682888097 0x1a642388150efa 0x12e025882f0086 0xb743f980130f65) (w 0x6ac36381530027 0x3a047c159108e 0xb8c06981d70586 0x85420684eb01ba)) (q (w 0x10c3f5877100d6 0x1b1c1a588750cf2 0x3e01986a90356 0x2f63be83e30f65) (w 0x2f413f80ef001d 0x141e18b8105ba 0x20bc0478043002e 0x3e00884f900be))) (q (q (w 0xd2c102815104fd 0x46c15040118086 0x1c16e8011017a 0x211c00b800f000a) (w 0x17c021882f011e 0x30c029400f8096 0x3c417806900be 0x4a007c06f0086)) (q (w 0x1b1c007815d02ae 0x1e5a007c8470356 0x463c88769137e 0x1e443c983d90f2d) (w 0x23cc041800e8027 0x90c0bc400f80be 0xbac00740178732 0xa6014800e8087))))))) (q (q (q (q (q (q (w 0xc1c1a9838f1221 0x3a025c00f0d2e 0x984007405f84ba 0x20e0f0800e80df) (w 0x3a047c329001d 0x7c400740bd864e 0x376095800e8187 0x3a077c127001d)) (q (w 0x464007411385f6 0x46e091800e8233 0x3a091c2ff001d 0xc1400741258606) (w 0x4ae180800e824f 0x3a0b3c307001d 0x714007416997b2 0x606190800e82e7))) (q (q (w 0x3a0c5c265001d 0xcb4007419d8386 0x6be17c800e8343 0x3a0dbc907001d) (w 0x264400741c388fa 0x72e522800e838b 0x3a0ebc34d001d 0x243c00741d995ae)) (q (w 0x6960d2800e83b7 0x3a0f0c90d001d 0xd7400741f186a6 0x8164c2800e83eb) (w 0x3a105cbbd001d 0xd84007420d994a 0x87638d800e8437 0x6f2115c879001d)))) (q (q (q (w 0x29fc00741bd8086 0x8c61c0800e845f 0x3a11fc2c5001d 0xe14007424389c2) (w 0x936136800e848f 0x3a128c389001d 0x314c00742558716 0x9761c8800e84b3)) (q (w 0x3a130c393001d 0x145c007426585aa 0x9ce4dc800e84db 0x3a13dc893001d) (w 0x484007427f8556 0x1d603a800e8243 0x3a147c39b001d 0x14d400742918bce))) (q (q (w 0x4b6096800e8537 0x3a056c0ad001d 0x196c00740fb81f6 0xa962c6800e8547) (w 0x3a137c26f001d 0x156c00742ab89fa 0xad61cf800e855b 0x3a15bc3a1001d)) (q (w 0x150400742bb8b12 0xb0651d800e857b 0x3a161c2df001d 0x4ec00742c5865e) (w 0xb1e54b800e8277 0x3a165c55d001d 0x21c00742cd8abe 0x1ee03d800e810f))))) (q (q (q (q (w 0x3a16ac597001d 0x3f4007401f803e 0x26604c800e81fb 0x3a16dc697001d) (w 0x328c007426784ce 0x7ae0f5800e85bb 0x3a134c269001d 0xa5400740038006)) (q (w 0x86010800e852b 0x3a16fc927001d 0x10c12d400f913e 0x10e021804684b7) (w 0x1dba023c92102f1 0x1163eb87e3008a 0x1ed2175c20d008d 0x201c418884f00b6))) (q (q (w 0x30c16882c285db 0x26f41d282d185ba 0x5cc0b482cb02f2 0x23a404084cc85e7) (w 0x23c27c81790786 0xccc3f042f982e6 0x7740c942fb908e 0x774400820f046e)) (q (w 0xe541f7811e8327 0x13240bc804709a2 0x12c16d8167016e 0x20da023c1eb057a) (w 0xf6c1f8411f90fe 0x15ac04085a9165e 0x3344117817911d2 0x7c07f40818256)))) (q (q (q (w 0xf0c11582a0846f 0x8ae27c817305f2 0x8ac151c2a318f9 0xaba115c5f305b2) (w 0x9ec4c180610306 0x5a40b982a10316 0x20ba030c22b0be6 0x1844238c7d017e)) (q (w 0x2f40c940618be6 0x4ac606830905f2 0xcec474821d02ce 0x23cc0638061041e) (w 0xd141d640618be6 0x23417540bd811a 0x2fe0d282db0016 0x50e0a181f70f55))) (q (q (w 0x5ce0f5839512f9 0x318c54581e1194d 0x72c15241839106 0x93c095418b8c3a) (w 0x1ce409f88468327 0x1dda0d2c8050fc2 0x8c2033c80f00ce 0x8220d0c1790342)) (q (w 0x82441141e189b6 0x56c0af84d483ef 0x81c177882e82bf 0xb3c1d1820f18a2) (w 0x7440282c30186 0x2fc1b382f3019a 0xc6c06e85330252 0x1ff4080813e8187)))))) (q (q (q (q (q (w 0x91c2c841019036 0x8640edc0cd03b6 0xc6c06e852517fe 0xf12061c82f0186) (w 0x318417888f111de 0x2f463081151346 0xbc208ac9a301e2 0x1c042c1812f0092)) (q (w 0x8ec00a818d07fe 0x45408c810b12d2 0x3c40128367035e 0x21c1d483511346) (w 0x4aa024c82f0186 0x1214127802b05ea 0x314407080cd0376 0x1bdc2c583a3029e))) (q (q (w 0xa40d2422b802a 0xa0c10141a5905e 0x37c16e42038922 0xc2410188468463) (w 0x1b1c18d822b04d2 0x6940d5870902be 0x6320afc0c30092 0x12644b4815918a2)) (q (w 0x1c243f0815f0232 0x12406181a50356 0x1d1406c4049905e 0x6ac06388010e5a) (w 0x18442180731022 0x12415a80dd0166 0x3ac2c5814e80c3 0x1eaa029c0530167)))) (q (q (q (w 0x1ea061c80f03c2 0x1c0c636816f11d2 0x102c42180fd00f2 0x1474479823b0186) (w 0x46c00580eb0b16 0x14c085811901de 0x1844178237018e 0x315c10c40498092)) (q (w 0x334094800b12f6 0x14e06e83671346 0x134c02982d706f9 0x3741b3801d0996) (w 0x12404080d080a7 0x37413d8199089a 0x1865bf8065016e 0xf41b783c30e0d))) (q (q (w 0x8b40ba84890212 0x544464806104b2 0x1f8454c801102b6 0x2ac5bf819900ca) (w 0x244413d843b016e 0x12c14a816905ba 0x1bdc37580dd0092 0x1246688053002a)) (q (w 0x1c1508cd0807b 0x124029803d000a 0x3c201ec82f01ba 0x21c1b38351004a) (w 0xa1c08440259346 0x12e055827108d6 0x4140d9856b01a1 0x19411781790172))))) (q (q (q (q (w 0x14c2029c8c9029e 0x5e413e85c505ca 0x1bc030c81504ea 0x23240258053049e) (w 0x5a416e820103fa 0x53c03e80650092 0xb1412780608097 0x1224025816705b6)) (q (w 0x1bac0248151043e 0x19401e8025002a 0x4e2025c14f00fa 0x1f400840538926) (w 0x1bac0a7804b00ca 0xf40128053002a 0x4c11881668097 0xa5402580cd16ba))) (q (q (w 0x9402980150dee 0xa7c062404b807a 0xb740fe88c902f2 0x83c0c3880480c3) (w 0x7ac0d4806102e6 0x7041ff8531191a 0x54411689690912 0x1f4424801102b6)) (q (w 0x1bac024814f00ca 0xf40128053002a 0xb7415e40118096 0x44066801301be) (w 0x9400a86f700a6 0x460248cd1007a 0x3344025c0530025 0x162c1d1814f019a)))) (q (q (q (w 0x9400a80110dee 0x452008c03d0092 0x7dc668406181de 0xea40d7806112d2) (w 0x464085803d0092 0x327c10f40618022 0xde0ac88c9006e 0x28c3c383650f25)) (q (w 0x5e4054803700f3 0x1c2408c84c1182e 0x7da01bc1af0356 0x12a03dc1d909a6) (w 0x5e203ec0cd01c6 0x5a403d8037073a 0x14c08c810b0186 0x1bdc0db807d0b16))) (q (q (w 0x8841364037802a 0x141c44e81d9044a 0x2a629881c109a6 0x1c24054815900f1) (w 0x9bc0bc40798356 0xcf454d892102de 0x201401b82c500f2 0x30c08d80490052)) (q (w 0x162c02981190216 0xf40088061036e 0x1e4c0ac87768053 0x7041048037881a) (w 0x30c029802912d2 0x4408c810b007a 0x20bc0248cd100c2 0xdd2008c0490be6)))))))) (q (q (q (q (q (q (q (w 0x132a014c24b0b9a 0xa201ec4ef04d6 0x14cc1688b63011a 0x4401e8129017e) (w 0x10bc0f38c3e8053 0x260c0d38c6c807b 0x72c60b404992fa 0xec0c1406184da)) (q (w 0x1e618481928077 0x22dc309860f0081 0x2ae01580c8811b 0x107c3cf82450ed1) (w 0x179405cc13501ae 0x2fe0d58745026a 0xc2421d816b0155 0x53412782c10586))) (q (q (w 0x1adc0b1859903b6 0x1f8429280330da2 0xc6c29980290022 0x51c064402981ba) (w 0x45412980b9047a 0xddc08981af041e 0x2c1a883a9017a 0x5742cc81610236)) (q (w 0x21c01287e102c6 0xa418d80111346 0x21e2f287e28053 0x64405802b0129) (w 0x4ac184801982d6 0x2fc043814d049e 0x1adc3a2815d01c2 0xcc0d586f70da2)))) (q (q (q (w 0x440b18161002a 0x1bdc00c40958052 0x38401986d1002a 0x9542c5839c8033) (w 0x57400c40ab84d2 0xc240b187e10052 0xc6c04a80110156 0x2ae0ae8010812b)) (q (w 0x83c10388b31301 0x2e40b2817b18da 0x1cb401986b70da2 0x6ac3a280e1010e) (w 0x15c005858b02c2 0x2ac0b180e1010e 0xa400881ab0e8a 0x15e04a811b01de))) (q (q (w 0x18da043c1fb1015 0x83c02481e5016a 0x5e4041808703de 0xc24005858b073a) (w 0x14cc00a80190dee 0x1f840f5811b01de 0x15c0b180ab01c2 0x4418d8029012a)) (q (w 0xd040e284508033 0xde41be83a70436 0x9cc08688d3141e 0x33440b1801d041a) (w 0x55c4d1802506ce 0x1dca00ec0190022 0x9640187fd1172 0x94088808901e5))))) (q (q (q (q (w 0x210c09580650612 0xa843f080b716fe 0x1bac0b081f11222 0x58c01986d1002a) (w 0xa65c18246804b 0x4400c802519a1 0xf2012c01d0156 0x2040fe897d0c26)) (q (w 0xa8405b8b7f089a 0x640f58cd1008e 0x2ac01489110022 0x6ea012c025003a) (w 0x4c15c808900f2 0x20142c5814f019a 0x1bdc15e82dd0fc2 0x58c00e8025002a))) (q (q (w 0x22440240298022 0xc240098045007b 0x1bdc0a782bb019a 0xc7c40a4045802a) (w 0xa4421804500ca 0x54375816102c6 0x4400e802502ba 0x4a022c01919a2)) (q (w 0xaec0668309007a 0xf600a86f7029e 0x6a40d0806f045d 0x234301827d07fe) (w 0x6400a86eb0022 0x12618481d2808f 0x132463140578256 0x11c02b806f02f2)))) (q (q (q (w 0x1f8401e8065100a 0x3344012801d0052 0x1140f5803b02ba 0x4200ec0110032) (w 0x1af4104402582c6 0x6bc08a88230053 0x46408583a919a2 0x7400c80dd01de)) (q (w 0x1ddc4ca80928077 0x123436a403d904a 0xf241dd8799092a 0x111410488dd12ce) (w 0x95c0b08815007a 0x305c00685c504ea 0x1bdc08d81af05ba 0x201400a87010fc2))) (q (q (w 0x57406e80250216 0x4404c801d0076 0x2c10781848077 0xc24047811102f2) (w 0xec01986d100c2 0x201408d80ef0132 0xee008801d004a 0x20ac3d68995031d)) (q (w 0xf601986d10052 0x2c1ce807b02f1 0xf404c803b0292 0x443f0880502ba) (w 0x46c07781190216 0x6400e80dd004a 0x59a00cc01919a2 0x1474005401d843a)))))) (q (q (q (q (q (w 0x7609d801c804b 0x4940b38b550545 0xb4a01dc0c70242 0x11618481dd041e) (w 0x5438084d3032d 0xac417a8204808f 0x31c16e8251100a 0x3ca02bc0190166)) (q (w 0x201411a81110592 0x210c06381270612 0x1b44008816102ba 0x15c42380190066) (w 0x97c153870280c3 0x15c03082df048e 0x2012030c0190166 0x162c1588c6d039a))) (q (q (w 0x31c08982dd06e2 0x1be077811b004a 0xba203cc01900c2 0xa440ae835f050a) (w 0x31c075858b06e2 0x6dc2c5870280f7 0x3bc08d802500f2 0x752030c01900c2)) (q (w 0x20343ff87a909be 0x49c1848157008a 0xec42388f3018e 0x15c1c18011003a) (w 0xb7a00ec01900c2 0x2cc00e805f002e 0x1bc00bc0610032 0x1ec0db401d8032)))) (q (q (q (w 0x46c012801d056e 0x44030801701de 0x4600c85f30032 0xbea00bc0fb02f1) (w 0x5a00cc1250612 0x5e00881e9059a 0x5a400ec0031841 0x56c17340258022)) (q (w 0x84113818106d6 0x4401281e9002e 0x5dc00182ca802f 0x12a2001c011002e) (w 0x6200bc83710fe 0x9400181ab0d8e 0x440b483b08007 0xc00e811b01de))) (q (q (w 0x17e400885f10022 0x1a6c0de40038022 0x5fc0f14011839e 0x6c446b80d48033) (w 0x7cc00885ce803b 0x2c42008c21704ee 0x1e82010c82b025e 0x96415885512c2)) (q (w 0x23dc144814106fd 0xee43787e50fba 0x972022c08f0981 0xc094805785be) (w 0x20c402e883480bf 0x1760d5872d105a 0x6d400580ad01e9 0xc3e783090246))))) (q (q (q (q (w 0xd5c42a406185be 0x742037c8351052 0x1e63fe8801088e 0x50c3ca8a791001) (w 0x7d203dc0330da2 0x20600280070446 0x1c60ac80710ea9 0x6d413640838016)) (q (w 0x85c3e7801d0612 0x2d740a7806500f2 0x24421812d03ea 0x5446280030106) (w 0x1e6001808102a6 0x5640518c5700f5 0x54c03c80dd0fc2 0x1e600a88c50006))) (q (q (w 0xc2400e82331989 0x88c15e812b036a 0x2d740a7407b851a 0x1c040c0030122) (w 0xc03d800903ea 0x77c15f80c280f7 0x9b40da801d105e 0x46440282330612)) (q (w 0x14c403d810b01ba 0x21e0018079051a 0x21a044c0650039 0x17f429c80450bf2) (w 0x25cc249835a810f 0x2004015878f083e 0xaec0da80888057 0x23e1848089824a)))) (q (q (q (w 0x4a03cc04500f1 0x1bdc066807d0942 0x11403d4013802a 0x2a4223407b80f2) (w 0x46401181c1036a 0x14c407b807b01ba 0x21c0018079051a 0x5dc0e440798be6)) (q (w 0x1ee12e82bd0446 0x1f6001808104b9 0x21e10b808f0f9d 0x20c42181590056) (w 0x4a041c5f10006 0x54c01583470542 0x1400380a102b2 0xc01986d10106))) (q (q (w 0x202009c5f100f2 0x6d415e81670012 0x4c14685f10046 0x6d4011402b8006) (w 0xac003828d057a 0x4e00185f10026 0x1f3c2c981d1023d 0xa5c00a82ed118a)) (q (w 0x37408c802b92d2 0x1e400180130216 0x26543ed40138be6 0x1e6c42e878680f3) (w 0x2061a382b90f42 0x2c15e819d072d 0x20e2f880130006 0x210c00180871009))))))) (q (q (q (q (w 0x86421640838106 0x107c3c781650926 0xcc35b80150dee 0x88a043c7d71002) (w 0x21a049c25d008a 0x21e40187d702fe 0xa3407380190149 0x21c3f0808102a6)) (q (w 0xcc36882bd036a 0x1c23c80e30126 0xc2f88083000a 0x111c10440198026) (w 0x159a040c8010ffe 0xc1ff84230686 0xedc46e80788107 0x98c184808314ba))) (q (q (w 0xc0ac80a30f9e 0x1cb400a88c50e02 0x1ec203cc0810356 0x26240bf84150502) (w 0x1b440088b070c52 0x8cc13c80330d52 0x231402685f101ce 0x8244124011802a)) (q (w 0x42041c831113a 0x20c0db801300f2 0x42c06e81190102 0x1eb2008c0030032) (w 0x25a4104882b10ba 0x1b4404080830022 0x42c06e81190066 0x462f980030032)))) (q (q (w 0x2c15e80590aa1 0x98c08e88fc8027 0x6600085390296 0x82a03cc15910cd) (w 0x20e00481590122 0x41c108834f0135 0x253c42685390936 0x231436887451062)) (w 0x6ac00c80010296 0xc40280150066 0x85c04440198022 0x43c00b1086))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,74962256289203565623779375),(1,46),(7,1139511322582794408),(8,1121528263644545139),(9,8080493644089159368819),(10,428),(11,623996741465771000862222475360),(12,8855446074959699820659),(14,26391433527310),(15,13893034119),(16,846827158348429816400565919766),(17,69520835506133846121111594),(18,846827158348402758518917980182),(20,1134992875722596378),(21,5111761499046967536049116875710490),(22,846818694760563553773871104055),(23,846825948758500386924892413974),(24,139104395567159),(25,432),(27,8043217314784679157784),(28,623996741244247920398138277935),(29,62480855824157497461093052862511759414),(30,5111707020011544782898130749677594),(31,9150449851753615007760),(32,9335151512112833700045),(33,309519466605533047057358880806),(34,139104932987061),(35,121503753134106),(36,103914049904695),(37,6937153602761000607210774677168150),(38,871582331471207821086140006454),(39,614085966415816494191678595119),(41,69521278336098901424873497),(42,1835201),(43,824243403466260527),(45,563003284097572890),(46,614090803521236642499536625711),(47,986402130129797254),(48,11142657655127673806913),(51,8043708236833560993882),(52,136353267449953),(54,72544035498868365467181078),(55,106394770402116384509067352),(56,100065894080651),(57,9150666050926625734753),(58,1139511321374646319),(60,9150666047625540534361),(61,6715308477446502637615),(62,927826195298467974),(64,67707889543612269228195866),(65,927825645743947823),(67,72542485846279683184271407),(68,846761402206388271),(70,1139547611097473241),(71,693635160813731887),(72,7600707155339020124207),(75,5906251798),(80,84672462856327),(88,9335043393282626437235),(93,986382887870685231),(96,1139531660124495897),(97,65894057930180428655345690),(101,11806208971389616201745),(103,594269254011623459863489036335),(105,1360113478899384334),(110,1794203),(112,1116998272919207993),(115,1080943079768653871),(119,1269899),(124,4464630035876462420046),(127,1117019166458962054),(128,76473708603532943806963790),(135,103372308143979643743551510),(136,175926223011888),(139,9150666030035837517872),(140,1286299),(141,1269907),(142,4169423581151966535727),(146,12617859226),(148,14698537099),(150,120410348871727),(152,1117015865775751232),(153,1085491219147604110),(154,1080963976328511511),(155,1042420474522404676951280640022),(157,139103321907373),(158,1116992773347090480),(159,1139477232688308280),(161,72543592885121180576260184),(162,74962256118053577792389167),(170,1042420474522751468967538647062),(178,1396146674501730326),(184,1396146674501828646),(190,614085967375092206078333141056),(195,68723839205405),(197,9187523502580780433578),(198,6510313560),(200,596756922740501221188371529910),(202,563016481593032760),(205,1819518574713471015),(207,30790016974870),(209,66524144877593),(213,413),(214,420),(219,1269894),(220,517970588104065103),(223,6510280784),(224,6510313552),(225,113811735601295),(227,4464621025927287545903),(228,94569476735023),(235,14161174575),(238,4362567728),(247,4362534960),(250,1139508572595503151),(252,544997684231667760),(255,100615649910926),(259,11807033199947460124720),(260,63228093358106),(268,986372987299758102),(271,8043708243432174264408),(272,12684107824),(276,113813212414094),(281,1080943079768686639),(282,4362567736),(284,193520556802136),(285,9150593986733705797712),(287,120406120947827),(289,139102919041139),(292,1080969475564634159),(294,846777345595490438),(297,76171477306276167078764686),(301,4206132396423546994706),(302,97866870767663),(304,693630217910894639),(305,62126769504303),(306,846778446986428531),(307,986391684769210502),(314,119854552997938),(318,12323460989004412477454),(319,100616723710103),(325,103371422700243763445039126),(326,1080969473349263407),(327,103366039797807),(329,1116976278525108247),(332,299616249703458678612812840966),(333,7674777883151541780594),(334,63228026224662),(336,8080601730480216293491),(340,113648177331480815503040540),(341,139103322087597),(342,14698561738),(350,819748601005752435),(352,14698381490),(355,139104597278877),(362,139104395952301),(363,14026547292),(368,193520556802128),(369,11142189240628413808657),(379,66528171450393),(397,136354878374003),(398,16443138162),(402,9298275989428407640121),(405,240187873967636276871535149062),(408,569520124632220564321810636822),(411,53331616178190),(412,1085494517749325969),(420,8120967260),(438,222656742391880),(459,1035941725292814383),(469,119861331747017),(471,9150593986731289845789),(513,1139531116342476954),(523,9335169526510537777267),(547,8043645193034236928064),(549,9335169526508390031475),(557,114363102224523),(561,1819489987075645487),(567,1085495068377948360),(572,113809789468807),(573,12987624852547017867281),(579,188021991850006),(588,106394770402106484743864417),(593,9335169526510873321587),(594,136903761952921),(601,121510599188622),(603,1558296054712647754),(629,35737886384145),(642,9150620988537844391975),(649,66524816007216),(656,96723215973965195295293487),(664,1080987069696835665),(669,12987642854854590472272),(705,1117015867520663641),(769,1139547611097399374),(788,8486322008206566809616),(835,13208337187767436369967),(852,3547439),(859,3547447),(872,3547457),(878,193522167455824),(885,3514703),(891,3514711),(896,3514715),(910,3449191),(994,544997681681326127),(999,62126769537071),(1082,28724166703),(1091,5756032738067560767504),(1101,1499200),(1102,8855419025868775497821),(1108,103371201222221288081719318),(1122,3514721),(1130,139103322218696),(1133,113809252540550),(1145,1499250),(1150,9150593972441799458873),(1175,2892111),(1179,1139531664017686696),(1187,11806461178466844139537),(1191,9150666030035837517881),(1192,113811735658631),(1204,1135030266030686301),(1206,1040445877024571527),(1209,8855365002463449587776),(1236,12282159242),(1239,1035941727305842822),(1278,8486186851289478258712),(1326,114363102478471),(1361,9335174029560409325768),(1454,98416425255046),(1462,67707557569739948162424879),(1470,1013430876934668495),(1473,100065759912075),(1477,1135039611141693582),(1479,127007553347719),(1481,8043712773423704948874),(1482,121510666264714),(1483,1859699),(1513,1135026963334570077),(1522,9150404801458388541468),(1552,1892466),(1576,136354475475033),(1584,981898531710288010),(1595,12322888965331215573009),(1620,1116971878935371792),(1640,2039922),(1641,79169199677487),(1700,113809789468811)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2574520 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x210c10b808f0289 0x23e00181290016 0xfc3e283af08f5 0x1345f2894f11fa) (w 0x2e0c146815103de 0x544628d4900e2 0x23c0a28309010e 0x640088003100a)) (q (w 0x200410c88a8809b 0xb02043c0150dee 0x33c1848825049e 0xa74043814504c6) (w 0x3340718c5101c2 0xc00c804d08f2 0x71c1d740198022 0x98c47e8be505c2))) (q (q (w 0xb82026c015118a 0x23140268831113a 0x105401f404d802a 0x98c09e88fd02b2) (w 0x1e40c64087842e 0x20c44a7889d01ce 0x464402804d010e 0x44001801901ba)) (q (w 0x18203cc89b0033 0x1f3c354830904ce 0x6403c80030066 0x3e440740619086) (w 0x1cc29c811d1036 0x640088003105e 0x186421806100f2 0xc3e783090499)))) (q (q (q (w 0xffc22d8124810f 0x394628828b037e 0xc240438d49019a 0xc00a87cf0dee) (w 0x1e4030805f0022 0x14e407c40798032 0x20c4426882500e6 0x1841f2805f00f2)) (q (w 0x492030c0190022 0x8cc00e8309036a 0x2014050828d00ca 0xc03080eb029e) (w 0x111c0e0401d8032 0x8ea030c80112e6 0x50c62881590a62 0xac30f85f900ba))) (q (q (w 0x18400c810b0006 0x4400e80dd0232 0x209444e82988057 0xac40b8831109a) (w 0x3408c80dd0216 0x74077811b0016 0x46c005801f0022 0x3600c801d01de)) (q (w 0xaf2008ccd30045 0x17c44028011036a 0x66001800b00e2 0x12da00ec003025a) (w 0x6e422284d90656 0x1e4c3d080db080e 0x14ec3c587910f2e 0x1c0437b80530096))))) (q (q (q (q (w 0xcc2011c015118a 0x1e6402987dd01ae 0x7d4011882e8057 0x742f8802b049e) (w 0x64004809f0106 0x103465440198006 0x126411d821f0202 0x1c40a780ed02a2)) (q (w 0x231415e800b00a2 0x4e00c8013002a 0x204440082e30ef1 0x2c00981b500e2) (w 0xcc3548003057a 0xb5419c89368027 0x97403e83ff09a6 0x4b40df818d0072))) (q (q (w 0x640068c510012 0x7600180130106 0x7409680530f31 0x7600180130106) (w 0x20d43ee82f70f29 0x640098083003a 0x1ec00140138006 0x4c00cc007000a)) (q (w 0x17cc034882e8027 0x4a00ec0eb0142 0x17e407f40238be6 0x4c00e80130046) (w 0x7611080888027 0x53c011cb5d03e9 0xae001807f00e2 0x144a011c0230005)))) (q (q (q (w 0x4c43ee883516da 0x116c30183ff0476 0x2e0c15e810302a2 0xc01180090252) (w 0x8e006801307ca 0xc6a01cc4ab0c05 0x10841f980390322 0x90c20182ad02de)) (q (w 0x5ba01cc00d07ca 0x11bc02082c7094a 0x180c309860f0756 0x724092404b87ca) (w 0x5f429083090896 0xe4025831b0a72 0x35240a7800b03ae 0xf94001802b0046))) (q (q (w 0x1b445cb800d0026 0x2d7412e40238066 0xe600180710057 0xae00181290055) (w 0x20dc3d78b6d030d 0xfec1ff82e11002 0x2e2c0a8838d12d2 0x3b446d8015118a)) (q (w 0x24057825c8097 0x8c00185f10096 0x176009802b001a 0xfec4b482d70f5d) (w 0x121c042837702a2 0x160c18c84450016 0xec0be81370a42 0x23141f2858f0006)))))) (q (q (q (q (q (w 0x6ac3a280330da2 0x840d6800d0072 0xac00a86f700ba 0x3b406680230026) (w 0xe429c804a8073 0xac00680230006 0x65403740398026 0xe406f8c5101c2)) (q (w 0x334015805d0042 0x5446286f70026 0x334c00e40218046 0x2c00ec003100a) (w 0x846a4814f00fe 0x1c03d40218026 0x1e0018021000a 0x17e44d7805904fd))) (q (q (w 0x4c4d48021810a 0x352402b4023800e 0x4c00380030046 0x1e009800712a2) (w 0x20ac009c05b0f59 0x8e4b48209103e 0x554016813f0525 0x1bdc0d68c5101c2)) (q (w 0x19c414402b802a 0x2c42698209105e 0x5642908309051e 0xcc36880310056) (w 0x1262015c7e1100a 0xac01e801702b2 0x5446288050fc2 0x46408580030be2)))) (q (q (q (w 0x3400380dd0236 0x7b419b836c802f 0x8d408882b308c6 0x2082016c0330da2) (w 0x153426986870412 0xa3c132818b0162 0x123c245802d0612 0x564008821f0912)) (q (w 0x1c7406180530f32 0x1f840158031035a 0x1e640ac8011036a 0x46402882f00a6) (w 0x4442480290025 0xc00b8805105e 0x46c08c810b001a 0xda008c00701ba))) (q (q (w 0x8e410480c30926 0x54462882f05c2 0xd4120809c8027 0xffc28d821f00ee) (w 0x3c20b80630476 0x2f4c16a85f30392 0x6dc00984d3105e 0x42c00680030022)) (q (w 0x1c06e811901de 0xe1c20d8b928023 0x1294024401392da 0x183c25980410c6e) (w 0xc6c30186130fc2 0x3741f280ef0026 0x2040db80230116 0x37408c810b001a))))) (q (q (q (q (w 0x6da006c011000e 0x1c008800d003e 0x4b411f82a0800f 0x4602882bc801b) (w 0x1ea003c055000d 0x2440a740118022 0x5e31481648027 0x1e12011c161000d)) (q (w 0xa62758235110e 0xc0768011029d 0x4e0b080128023 0x44004802300f9) (w 0x2ec13f814e8023 0x772006c13b001a 0xae092830919a6 0xbc066814f00a2))) (q (q (w 0x1bdc2fc8805001a 0x58400185f3002a 0xb243c1400d800e 0xa40c382150ed2) (w 0xc940d587450552 0x55c017c029005b 0x58400685f3100a 0xc00380110016)) (q (w 0x240748012801b 0x1c0018011001a 0x3609e88048013 0x240768d490015) (w 0x1c0b0801c8023 0x846a440118022 0x4400180750016 0x61c01240138012)))) (q (q (q (w 0x1bdc14687b31136 0x10941fd401d802a 0x55c087801d06ee 0x2c6a48085019a) (w 0x4c00a86f700be 0x240b080110be6 0x7fa005c003000e 0x24008800b0386)) (q (w 0xa2005c0190013 0x2012008c16102ae 0x4e09d81c90056 0x4c402802d0021) (w 0x58400581570be6 0x1c0018009000a 0x240ae80068013 0x2e0b180068013))) (q (q (w 0x460db80098012 0x32c15c80d7002d 0x8c2f887e10f32 0x201401986b70da2) (w 0x1df2009c5f30006 0xc070880509d6 0x30200ac0230026 0x1da43c18777008e)) (q (w 0x5e00480dd0216 0x11c1b685c91051 0x18dc0cd8409080a 0x1714069827d039e) (w 0x205413a806b05c6 0xac418482af049e 0x5c10a84eb0222 0x1bac36886a9100a))))))) (q (q (q (q (q (w 0x6242fc88750066 0x72400880eb001e 0x42c00380150276 0x4c00180dd01de) (w 0x2012007c0090046 0x8c0078119005e 0x57400480030026 0x3e0038163000e)) (q (w 0x9c30b86130365 0x8a45be81790036 0x235455183730556 0x3bc022824918c2) (w 0x3c0b081b70292 0xc00480dd000e 0x1c0468602802b 0x5600a800f07ca))) (q (q (w 0x8c14682071009 0x5400180330da2 0x5241e28132802f 0x37407780070946) (w 0x4200cc00f0012 0x6400b8011803e 0x1c0b1800f002a 0x2e0058012802b)) (q (w 0x440b0828d0019 0x2c00780070006 0x22c5c78252801b 0x1c00681b7084a) (w 0x2c00a800f0012 0x1c0ae800702c6 0x7bc1088042800f 0x2e0038cd08013)))) (q (q (q (w 0x1e5c18b817f0085 0x3082006c2350f42 0x4d4036400f800e 0x35c4fe401184c6) (w 0xa3c127819f02e2 0xcc35b80030062 0x38400880028027 0x1c479800f0016)) (q (w 0xc240094011900a 0x2c0708011046a 0x3c402800711e6 0x1c47987e08023) (w 0x2442a40118022 0x2600380030a0a 0x68c04b80a704b5 0x3400380d7092e))) (q (q (w 0x8d40f782110426 0x23cc00580e10012 0xc0088805000e 0x1c47987e1001e) (w 0x240b180550013 0x98407184788013 0x1c00180dd0252 0x544004400d8012)) (q (w 0x4e0ac80088023 0x2c00780011009 0x10540fc40018006 0x200c40588070ee6) (w 0x45a00ac28d1002 0x13447e803f082a 0x4006801501ce 0x2c0088013051a))))) (q (q (q (w 0xa2000c00f0006 0x24bc36e4015807e 0x1ff4405840d18ee 0x5e40088030ee6) (w 0x4c00b8069009d 0x2e007800b0006 0x200440584470691 0x29745ca8636802f)) (q (w 0xa3c14d831d000a 0x8ec01883ff072e 0xc0038cd10fc2 0x1b442908309009e) (w 0x334400680170066 0x3c00380030022 0x6000800b0026 0xc643f3894710a9))) (q (w 0x4400a802917ca 0xcc36888050a42 0x1c001800119a2 0x23cc004815d0026) (w 0x5b402a8001800e 0x90002 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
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
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2071 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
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
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h53 h55 h59 h61 h79 h80 h95 h107 h117 h123 h128
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z4007 u53 53) u117 117)
  have u81 := (R (R Z4008 u53 53) u117 117)
  have u33 := (R (R Z4093 u53 53) u117 117)
  have u97 := (R (R Z4094 u53 53) u117 117)
  have u43 := (R (R (R Z4119 u53 53) u107 107) u117 117)
  have u50 := (R (R Z4143 u53 53) u117 117)
  have u114 := (R (R Z4144 u53 53) u117 117)
  have good : Claims4 f s2574520 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4070,(R u1 Z8 1),(R u1 Z8 1)⟩,Z1167,Z2013,Z3087⟩,⟨Z336,(R u82 Z1319 82),(R u43 Z2192 43),Z3434⟩,⟨(R u80 Z597 80),(R (R Z1496 u95 95) u125 125),Z2374,Z3739⟩,⟨(R Z941 u17 17),(R Z1769 u33 33),(R (R Z2778 u50 50) u53 53),Z3915⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4127,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1200,Z2043,Z3195⟩,⟨(R u1 Z415 1),Z1370,Z2261,Z3536⟩,⟨Z654,Z1528,(R Z2458 u16 16),Z3791⟩,⟨(R u18 Z985 18),Z1824,Z2898,Z3939⟩⟩,⟨⟨⟨Z194,Z4157,Z194,Z194⟩,Z1227,Z2071,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63)⟩,⟨Z472,Z1406,Z2309,Z3596⟩,⟨(R u80 Z701 80),Z1552,(R (R Z2619 u55 55) u59 59),Z3849⟩,⟨Z1052,Z1893,(R u123 Z2942 123),Z4019⟩⟩,⟨⟨(R Z296 u66 66),Z1267,(R u34 Z2131 34),Z3325⟩,⟨Z541,Z1437,Z2341,Z3661⟩,⟨(R u80 (R u79 Z812 79) 80),(R Z1632 u16 16),(R Z2671 u50 50),Z3883⟩,⟨(R u82 Z1109 82),(R u98 Z1943 98),Z3003,(R (R Z4045 u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4076,(R u65 Z28 65),(R u65 Z28 65)⟩,(R (R Z1179 u95 95) u119 119),Z2018,(R Z3094 u59 59)⟩,⟨(R u79 Z343 79),(R u82 Z1331 82),Z2223,Z3456⟩,⟨Z615,Z1500,Z2379,Z3758⟩,⟨Z951,(R (R Z1793 u97 97) u107 107),Z2799,Z3922⟩⟩,⟨⟨⟨Z139,Z4131,Z139,Z139⟩,Z1211,Z2047,(R Z3201 u61 61)⟩,⟨(R u65 Z437 65),(R u123 Z1382 123),Z2267,Z3543⟩,⟨(R u79 Z659 79),Z1533,(R u80 Z2476 80),Z3813⟩,⟨(R u82 Z1007 82),(R u98 Z1829 98),(R (R Z2907 u119 119) u128 128),Z3946⟩⟩,⟨⟨⟨Z218,(R (R Z4161 u53 53) u117 117),Z218,Z218⟩,Z1232,Z2083,(R u63 Z3269 63)⟩,⟨(R Z507 u66 66),Z1413,(R Z2324 u111 111),Z3615⟩,⟨(R u80 (R u79 Z752 79) 80),(R u63 Z1566 63),(R u123 Z2640 123),Z3860⟩,⟨(R (R Z1072 u81 81) u117 117),(R u34 Z1910 34),Z2968,Z4028⟩⟩,⟨⟨Z307,Z1280,(R u98 Z2148 98),Z3333⟩,⟨(R u79 Z550 79),Z1446,Z2345,Z3684⟩,⟨(R u80 Z818 80),(R u80 Z1649 80),Z2690,Z3895⟩,⟨Z1129,(R Z1982 u55 55),(R Z3015 u114 114),Z4050⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4105,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1184,Z2025,(R u123 Z3101 123)⟩,⟨Z349,Z1341,(R u43 Z2229 43),Z3491⟩,⟨Z628,Z1504,(R u63 Z2390 63),Z3762⟩,⟨(R Z964 u81 81),Z1799,Z2872,Z3928⟩⟩,⟨⟨⟨Z159,Z4137,Z159,Z159⟩,Z1215,Z2056,Z3223⟩,⟨(R u65 Z447 65),Z1394,(R Z2273 u107 107),Z3574⟩,⟨Z669,Z1538,(R (R (R (R Z2513 u17 17) u33 33) u50 50) u53 53),Z3829⟩,⟨(R u82 Z1012 82),(R u98 Z1839 98),Z2912,Z3955⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4165,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1239,(R (R Z2111 u97 97) u107 107),(R u63 Z3273 63)⟩,⟨(R u43 Z516 43),Z1425,(R (R Z2328 u111 111) u125 125),Z3619⟩,⟨(R u80 (R u79 Z804 79) 80),Z1606,Z2653,Z3866⟩,⟨(R u18 Z1082 18),(R u34 Z1918 34),Z2978,Z4032⟩⟩,⟨⟨(R u79 Z328 79),Z1288,(R u98 Z2157 98),Z3341⟩,⟨Z568,(R Z1470 u61 61),Z2357,Z3718⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z1736 98),(R Z2695 u114 114),Z3902⟩,⟨Z1146,Z1991,(R u127 (R u123 Z3049 123) 127),Z4059⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4111,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1192,Z2039,Z3111⟩,⟨(R Z378 u16 16),(R Z1364 u59 59),Z2236,Z3498⟩,⟨(R u79 Z647 79),Z1516,Z2435,Z3774⟩,⟨Z970,(R u34 Z1811 34),(R Z2881 u55 55),(R (R Z3935 u53 53) u117 117)⟩⟩,⟨⟨⟨(R Z188 u66 66),(R (R Z4153 u53 53) u117 117),(R Z188 u66 66),(R Z188 u66 66)⟩,Z1222,Z2063,(R (R Z3227 u125 125) u128 128)⟩,⟨Z455,Z1400,(R Z2299 u61 61),Z3582⟩,⟨Z690,Z1542,Z2594,Z3835⟩,⟨(R (R Z1045 u17 17) u53 53),Z1854,(R (R Z2934 u59 59) u61 61),Z3959⟩⟩,⟨⟨(R u65 Z239 65),(R Z1256 u17 17),Z2117,Z3319⟩,⟨(R u43 Z528 43),Z1430,Z2332,Z3639⟩,⟨(R u80 (R u79 Z808 79) 80),Z1628,Z2664,Z3875⟩,⟨(R u18 Z1089 18),(R u98 Z1936 98),(R Z2991 u50 50),Z4038⟩⟩,⟨⟨Z332,(R u18 Z1299 18),(R u43 Z2171 43),Z3397⟩,⟨(R Z587 u16 16),Z1481,Z2365,Z3724⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u43 Z1754 43),Z2753,Z3909⟩,⟨(R Z1155 u55 55),(R (R Z2008 u111 111) u119 119),(R u127 (R u123 Z3062 123) 127),Z4063⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4073,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R Z1176 u95 95),Z2014,Z3091⟩,⟨(R u79 Z340 79),(R u82 Z1323 82),(R (R u43 Z2193 43) u59 59),Z3437⟩,⟨(R u80 Z598 80),(R (R Z1497 u95 95) u125 125),Z2375,Z3741⟩,⟨Z948,Z1778,Z2793,Z3916⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4128 u53 53) u117 117),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1201,Z2044,(R Z3198 u61 61)⟩,⟨(R u1 Z420 1),(R u123 Z1371 123),Z2262,Z3539⟩,⟨(R u79 Z656 79),Z1529,(R Z2459 u16 16),Z3794⟩,⟨(R u82 Z997 82),(R u98 Z1826 98),Z2901,Z3943⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z4158 u53 53) u117 117),(R u1 Z206 1),(R u1 Z206 1)⟩,Z1228,Z2074,(R u63 Z3265 63)⟩,⟨(R Z483 u2 2),Z1407,Z2311,Z3606⟩,⟨(R u80 Z713 80),(R u63 Z1557 63),(R (R Z2620 u55 55) u59 59),Z3854⟩,⟨Z1057,(R (R Z1901 u97 97) u117 117),(R Z2963 u125 125),Z4022⟩⟩,⟨⟨(R Z298 u66 66),Z1268,(R u34 Z2132 34),Z3327⟩,⟨(R u79 Z543 79),Z1438,Z2342,Z3675⟩,⟨(R u80 (R u79 Z813 79) 80),Z1643,Z2678,Z3884⟩,⟨(R u82 Z1113 82),(R u98 Z1948 98),Z3004,Z4046⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4077,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R (R Z1180 u95 95) u119 119),Z2019,(R Z3096 u59 59)⟩,⟨(R u79 Z344 79),(R u82 Z1332 82),(R u43 Z2224 43),Z3458⟩,⟨Z618,Z1501,Z2381,Z3759⟩,⟨Z960,(R (R Z1794 u97 97) u107 107),(R (R Z2802 u114 114) u117 117),Z3923⟩⟩,⟨⟨⟨Z141,Z4132,Z141,Z141⟩,Z1212,Z2051,Z3220⟩,⟨(R u65 Z441 65),(R u123 Z1383 123),Z2269,Z3553⟩,⟨(R u79 Z660 79),Z1534,(R u80 Z2479 80),Z3817⟩,⟨(R u82 Z1009 82),(R u98 Z1836 98),(R (R Z2909 u119 119) u128 128),Z3949⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4162,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1233,Z2096,(R u63 Z3270 63)⟩,⟨(R Z510 u66 66),Z1418,(R (R Z2325 u111 111) u125 125),Z3616⟩,⟨(R u80 (R u79 Z755 79) 80),(R u63 Z1568 63),(R Z2643 u119 119),Z3861⟩,⟨(R (R Z1074 u81 81) u117 117),(R u34 Z1911 34),Z2969,(R (R Z4029 u53 53) u117 117)⟩⟩,⟨⟨Z310,(R Z1285 u81 81),(R u98 Z2151 98),Z3335⟩,⟨(R u79 Z555 79),Z1447,Z2348,Z3686⟩,⟨(R u80 Z821 80),(R (R Z1654 u95 95) u128 128),Z2691,Z3896⟩,⟨Z1130,(R Z1983 u55 55),(R Z3016 u114 114),Z4053⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4108,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1187,Z2028,(R u123 Z3105 123)⟩,⟨Z353,Z1342,(R u43 Z2230 43),Z3493⟩,⟨(R Z639 u15 15),Z1510,(R u63 (R u43 Z2394 43) 63),Z3763⟩,⟨(R Z966 u81 81),(R u34 Z1800 34),Z2875,Z3930⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4138,(R Z165 u2 2),(R Z165 u2 2)⟩,Z1216,Z2059,(R (R Z3224 u125 125) u128 128)⟩,⟨(R u65 Z449 65),Z1395,(R Z2274 u107 107),Z3575⟩,⟨Z671,Z1539,(R (R (R (R Z2537 u81 81) u97 97) u114 114) u117 117),Z3830⟩,⟨Z1021,(R u98 Z1841 98),Z2920,(R (R Z3956 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4166,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1247,(R (R Z2112 u97 97) u107 107),(R u63 Z3274 63)⟩,⟨Z520,Z1426,Z2329,Z3620⟩,⟨(R u80 (R u79 Z805 79) 80),Z1607,Z2654,Z3868⟩,⟨(R u18 Z1083 18),(R u34 Z1922 34),Z2984,Z4033⟩⟩,⟨⟨Z329,(R u18 Z1290 18),(R u98 Z2160 98),Z3357⟩,⟨Z573,(R Z1473 u61 61),Z2358,Z3719⟩,⟨(R u82 Z906 82),(R u98 Z1739 98),(R Z2696 u114 114),Z3903⟩,⟨(R Z1151 u55 55),Z1997,(R u127 (R u123 Z3051 123) 127),(R (R Z4060 u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4112,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1197,Z2040,Z3112⟩,⟨(R u80 Z399 80),(R Z1366 u59 59),Z2240,Z3517⟩,⟨(R u79 Z648 79),Z1519,Z2446,Z3784⟩,⟨(R u18 Z972 18),(R u34 Z1813 34),(R Z2883 u55 55),Z3936⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4154,(R Z189 u66 66),(R Z189 u66 66)⟩,Z1223,Z2064,(R u63 Z3235 63)⟩,⟨Z459,Z1401,(R Z2300 u61 61),Z3587⟩,⟨(R Z694 u16 16),Z1546,Z2604,Z3837⟩,⟨(R (R Z1046 u17 17) u53 53),Z1867,(R (R Z2935 u59 59) u61 61),Z3960⟩⟩,⟨⟨Z249,(R Z1260 u17 17),(R u34 Z2119 34),Z3320⟩,⟨(R u43 Z532 43),Z1432,Z2333,Z3641⟩,⟨(R u80 (R u79 Z809 79) 80),(R Z1629 u16 16),Z2665,Z3880⟩,⟨(R u18 Z1094 18),(R u98 Z1937 98),Z2992,Z4040⟩⟩,⟨⟨Z333,(R u18 Z1302 18),(R u43 Z2177 43),Z3399⟩,⟨(R Z588 u16 16),Z1490,Z2367,Z3733⟩,⟨Z917,(R u43 Z1763 43),Z2767,Z3912⟩,⟨Z1156,(R (R Z2009 u111 111) u119 119),(R u123 (R Z3068 u107 107) 123),Z4064⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4074 u53 53) u117 117),(R u65 Z24 65),(R u65 Z24 65)⟩,(R (R Z1177 u95 95) u119 119),Z2015,(R Z3092 u59 59)⟩,⟨(R u79 Z341 79),(R u82 Z1325 82),(R (R u43 Z2195 43) u59 59),Z3439⟩,⟨(R u80 Z602 80),(R Z1498 u125 125),Z2377,Z3745⟩,⟨Z949,Z1779,Z2794,Z3917⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4129,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1202,Z2045,(R Z3199 u61 61)⟩,⟨(R u1 Z424 1),(R u123 Z1376 123),Z2265,Z3540⟩,⟨(R u79 Z657 79),Z1530,(R Z2460 u16 16),Z3799⟩,⟨(R u82 Z998 82),(R u98 Z1827 98),Z2904,Z3944⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R Z4159 u53 53) u117 117),(R u1 Z207 1),(R u1 Z207 1)⟩,Z1229,(R u43 Z2076 43),(R u63 Z3267 63)⟩,⟨Z488,Z1410,Z2320,Z3613⟩,⟨Z722,(R u63 Z1560 63),(R u123 Z2629 123),Z3858⟩,⟨Z1063,(R (R Z1903 u97 97) u117 117),Z2965,Z4024⟩⟩,⟨⟨Z300,Z1273,(R u34 Z2134 34),Z3328⟩,⟨(R u79 Z544 79),Z1440,Z2343,Z3680⟩,⟨(R u80 Z815 80),(R u80 Z1644 80),Z2679,Z3885⟩,⟨(R u82 Z1115 82),Z1958,Z3010,Z4048⟩⟩⟩,⟨⟨⟨⟨Z88,Z4078,Z88,Z88⟩,(R (R Z1181 u95 95) u119 119),Z2020,(R u123 Z3099 123)⟩,⟨Z345,(R u82 Z1334 82),(R u43 Z2227 43),Z3488⟩,⟨Z625,Z1502,(R u63 Z2385 63),Z3760⟩,⟨Z961,(R (R Z1796 u97 97) u107 107),(R (R Z2804 u114 114) u117 117),Z3924⟩⟩,⟨⟨⟨Z146,Z4135,Z146,Z146⟩,Z1213,Z2053,Z3221⟩,⟨(R u65 Z443 65),(R u123 Z1387 123),(R Z2271 u107 107),Z3559⟩,⟨Z663,Z1535,(R (R Z2482 u111 111) u128 128),Z3826⟩,⟨(R u82 Z1010 82),(R u98 Z1837 98),(R (R Z2910 u119 119) u128 128),Z3951⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4163,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1234,Z2097,(R u63 Z3271 63)⟩,⟨Z512,Z1421,(R (R Z2326 u111 111) u125 125),Z3617⟩,⟨(R u79 Z761 79),(R u63 Z1571 63),Z2647,Z3863⟩,⟨(R u18 Z1077 18),(R u34 Z1916 34),Z2971,Z4030⟩⟩,⟨⟨Z316,(R Z1286 u81 81),(R u98 Z2152 98),Z3337⟩,⟨(R Z562 u107 107),Z1452,Z2354,Z3691⟩,⟨(R u80 Z822 80),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2692,Z3900⟩,⟨Z1132,Z1985,(R Z3017 u114 114),Z4055⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R (R Z4109 u53 53) u117 117),(R u1 Z101 1),(R u1 Z101 1)⟩,Z1190,Z2031,(R u123 Z3106 123)⟩,⟨Z365,Z1344,(R u43 Z2232 43),Z3495⟩,⟨(R u79 Z645 79),Z1513,(R u63 Z2396 63),Z3764⟩,⟨(R Z967 u81 81),(R u34 Z1802 34),Z2878,Z3931⟩⟩,⟨⟨⟨Z173,Z4139,Z173,Z173⟩,Z1217,Z2061,(R (R Z3225 u125 125) u128 128)⟩,⟨(R u65 Z450 65),Z1397,Z2276,Z3578⟩,⟨Z677,Z1540,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3831⟩,⟨Z1023,Z1850,Z2922,Z3957⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4167,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1248,(R (R Z2114 u97 97) u107 107),Z3317⟩,⟨(R u43 Z521 43),Z1427,Z2330,Z3632⟩,⟨(R u80 (R u79 Z806 79) 80),Z1617,Z2655,Z3873⟩,⟨(R u18 Z1087 18),Z1929,(R Z2989 u50 50),Z4034⟩⟩,⟨⟨Z330,(R u18 Z1293 18),(R u98 Z2163 98),Z3361⟩,⟨Z575,Z1478,Z2361,Z3721⟩,⟨(R u82 Z907 82),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2697 u114 114),Z3906⟩,⟨(R Z1153 u55 55),(R (R Z2005 u111 111) u119 119),(R u127 (R u123 Z3055 123) 127),Z4061⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z4113,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1198,Z2041,(R Z3123 u128 128)⟩,⟨Z402,(R Z1367 u59 59),Z2241,Z3521⟩,⟨Z650,Z1520,Z2456,Z3787⟩,⟨(R u18 Z981 18),(R u34 Z1814 34),(R Z2884 u55 55),Z3937⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4155,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1224,(R u43 Z2067 43),(R u63 Z3236 63)⟩,⟨Z460,Z1402,(R Z2302 u61 61),Z3589⟩,⟨(R Z695 u16 16),Z1547,(R (R Z2615 u55 55) u59 59),Z3840⟩,⟨(R (R Z1048 u17 17) u53 53),(R (R Z1877 u33 33) u53 53),(R (R Z2938 u59 59) u61 61),Z4017⟩⟩,⟨⟨Z261,Z1262,(R u34 Z2125 34),Z3321⟩,⟨(R Z533 u15 15),Z1433,Z2336,Z3642⟩,⟨(R u80 (R u79 Z810 79) 80),(R Z1630 u16 16),Z2666,Z3881⟩,⟨(R u82 Z1103 82),(R u98 Z1938 98),Z2997,Z4041⟩⟩,⟨⟨(R u79 Z334 79),(R u18 Z1303 18),(R u43 Z2183 43),Z3417⟩,⟨(R Z590 u16 16),(R Z1494 u95 95),Z2369,Z3735⟩,⟨Z926,Z1765,Z2768,(R (R Z3913 u53 53) u117 117)⟩,⟨Z1158,(R (R Z2010 u111 111) u119 119),Z3071,Z4067⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4075,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1178 u119 119),Z2016,(R Z3093 u59 59)⟩,⟨Z342,(R u82 Z1329 82),(R (R u43 Z2196 43) u59 59),Z3445⟩,⟨(R u80 Z603 80),(R (R Z1499 u95 95) u125 125),Z2378,Z3756⟩,⟨Z950,Z1791,Z2795,Z3918⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4130,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1210,Z2046,(R Z3200 u61 61)⟩,⟨(R u1 Z426 1),Z1381,Z2266,Z3542⟩,⟨(R u79 Z658 79),Z1532,(R u80 Z2474 80),Z3800⟩,⟨(R u82 Z1000 82),(R u98 Z1828 98),(R (R Z2906 u119 119) u128 128),Z3945⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R Z4160 u53 53) u117 117),(R u1 Z211 1),(R u1 Z211 1)⟩,Z1231,(R u43 Z2077 43),(R u63 Z3268 63)⟩,⟨(R Z506 u66 66),Z1412,(R (R Z2323 u111 111) u125 125),Z3614⟩,⟨(R u80 (R u79 Z751 79) 80),(R u63 Z1562 63),Z2630,Z3859⟩,⟨(R (R Z1071 u81 81) u117 117),(R u34 Z1906 34),Z2966,Z4025⟩⟩,⟨⟨Z304,Z1274,(R u98 Z2145 98),Z3331⟩,⟨Z546,Z1444,Z2344,Z3683⟩,⟨(R u80 Z816 80),(R u80 Z1646 80),Z2680,Z3886⟩,⟨(R u82 Z1120 82),(R Z1979 u55 55),(R Z3013 u114 114),Z4049⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4104,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1182,Z2021,(R u123 Z3100 123)⟩,⟨(R u79 Z346 79),Z1337,(R u43 Z2228 43),Z3489⟩,⟨Z627,Z1503,(R u63 (R u43 Z2388 43) 63),Z3761⟩,⟨Z962,(R (R Z1798 u97 97) u107 107),Z2859,Z3925⟩⟩,⟨⟨⟨Z158,(R (R Z4136 u53 53) u117 117),Z158,Z158⟩,Z1214,Z2054,Z3222⟩,⟨(R u65 Z446 65),(R Z1388 u95 95),(R Z2272 u107 107),Z3572⟩,⟨Z664,Z1536,(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z3828⟩,⟨(R u82 Z1011 82),(R u98 Z1838 98),(R Z2911 u128 128),Z3952⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4164,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1235,Z2109,(R u63 Z3272 63)⟩,⟨Z515,Z1423,(R Z2327 u125 125),Z3618⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R Z1574 u15 15),Z2652,Z3864⟩,⟨(R u18 Z1081 18),(R u34 Z1917 34),Z2977,Z4031⟩⟩,⟨⟨Z319,(R Z1287 u81 81),(R u98 Z2154 98),Z3339⟩,⟨Z565,(R Z1469 u61 61),Z2356,Z3716⟩,⟨(R u80 Z829 80),(R u98 Z1735 98),(R Z2694 u114 114),Z3901⟩,⟨Z1135,Z1988,(R u127 (R u123 Z3045 123) 127),Z4056⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4110,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1191,Z2034,(R u123 Z3107 123)⟩,⟨(R Z377 u16 16),(R Z1363 u59 59),(R u43 Z2233 43),Z3496⟩,⟨(R u79 Z646 79),Z1515,(R u63 (R u43 Z2399 43) 63),Z3765⟩,⟨(R Z969 u81 81),(R u34 Z1810 34),(R Z2880 u55 55),Z3934⟩⟩,⟨⟨⟨Z175,Z4140,Z175,Z175⟩,Z1218,Z2062,(R (R Z3226 u125 125) u128 128)⟩,⟨(R u65 Z452 65),Z1399,(R Z2297 u61 61),Z3579⟩,⟨Z678,Z1541,(R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117),Z3833⟩,⟨Z1025,Z1852,(R (R Z2933 u59 59) u61 61),Z3958⟩⟩,⟨⟨(R u65 Z238 65),Z1251,(R (R Z2116 u97 97) u107 107),Z3318⟩,⟨(R u43 Z522 43),Z1428,Z2331,Z3635⟩,⟨(R u80 (R u79 Z807 79) 80),(R Z1627 u16 16),Z2656,Z3874⟩,⟨(R u18 Z1088 18),(R u98 Z1932 98),(R Z2990 u50 50),Z4035⟩⟩,⟨⟨(R u79 Z331 79),(R u18 Z1297 18),Z2166,Z3392⟩,⟨Z581,Z1479,Z2363,Z3722⟩,⟨(R u82 Z910 82),Z1746,(R Z2699 u114 114),Z3908⟩,⟨(R Z1154 u55 55),(R Z2006 u111 111),(R u127 (R u123 Z3057 123) 127),Z4062⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z4124,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1199,Z2042,Z3177⟩,⟨Z406,Z1369,Z2242,Z3525⟩,⟨Z652,Z1527,(R Z2457 u16 16),Z3789⟩,⟨(R u18 Z983 18),(R u34 Z1815 34),Z2897,Z3938⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4156,(R Z193 u66 66),(R Z193 u66 66)⟩,Z1226,Z2070,(R u63 Z3246 63)⟩,⟨Z471,Z1404,Z2307,Z3591⟩,⟨(R Z697 u16 16),Z1551,(R (R Z2616 u55 55) u59 59),Z3848⟩,⟨Z1051,Z1880,(R u123 Z2941 123),Z4018⟩⟩,⟨⟨Z262,Z1264,(R u34 Z2128 34),Z3324⟩,⟨(R u79 Z539 79),Z1436,Z2339,Z3658⟩,⟨(R u80 (R u79 Z811 79) 80),(R Z1631 u16 16),(R Z2670 u50 50),Z3882⟩,⟨(R u82 Z1107 82),(R u98 Z1942 98),Z2998,Z4044⟩⟩,⟨⟨(R u79 Z335 79),(R u82 Z1316 82),(R (R u43 Z2191 43) u59 59),Z3424⟩,⟨(R Z591 u16 16),(R (R Z1495 u95 95) u125 125),Z2371,Z3737⟩,⟨Z935,(R u43 Z1766 43),Z2773,Z3914⟩,⟨Z1161,Z2011,Z3086,Z4069⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
