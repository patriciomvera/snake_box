import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2577967 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 126455514972206) (lf 548871) (lf 548871)) (lf 106114751783081) (lf 8929206034056095482002) (lf 3326211)) (node (node (lf 1187857) (lf 119860592590926) (lf 1187857) (lf 1187857)) (lf 106115288719529) (lf 14832853197) (lf 3342663)) (node (lf 7969822190145161576584) (lf 1745097) (lf 136905372803303) (lf 3539321)) (node (lf 127005338443943) (lf 8634058123378647646346) (lf 16443662547) (lf 1278053))) (node (node (node (lf 1543626759) (lf 131953610063926) (lf 1543626759) (lf 1543626759)) (lf 8855301943827497320592) (lf 14832803989) (lf 3277083)) (node (node (lf 5570224147) (lf 14630559834) (lf 5570224147) (lf 5570224147)) (lf 483379) (lf 6376087631) (lf 3539287)) (node (lf 4228112407) (lf 98531217821732469624815622) (lf 130307900334251) (lf 95667175669776)) (node (lf 8560118009301034123400) (lf 12322848423038629232654) (lf 2040051) (lf 14362001438))) (node (node (node (lf 13745036271623) (lf 12885450816) (lf 13745036271623) (lf 13745036271623)) (lf 8929061901273753084066) (lf 972895731106496662) (lf 3162411)) (node (node (lf 117108525670547) (lf 16644874360) (lf 117108525670547) (lf 117108525670547)) (lf 4228341815) (lf 63229100089443) (lf 3309929)) (node (lf 10805780625) (lf 7047028807) (lf 16175177901) (lf 10470227992)) (node (lf 8633913990596238000266) (lf 114912858316945) (lf 13872528070710125199416) (lf 12886237248))) (node (node (node (lf 25840603766799) (lf 14630469699) (lf 25840603766799) (lf 25840603766799)) (lf 11437260579666835947542) (lf 16711885001) (lf 3522871)) (node (lf 47830836371463) (lf 106115221553312) (lf 57731273252903) (lf 3539313)) (node (lf 1482921) (lf 8560262142083443769480) (lf 132506789224625) (lf 128653061865496)) (node (lf 97318524510351) (lf 50033618231379) (lf 16376496348) (lf 16107044899)))) (node (node (node (node (lf 1335431) (lf 136351119769646) (lf 1335431) (lf 1335431)) (lf 132504104607919) (lf 5704933397) (lf 3514795)) (node (node (lf 97317584773263) (lf 128656685744206) (lf 97317584773263) (lf 97317584773263)) (lf 106115288703129) (lf 121510733455517) (lf 3408207)) (node (lf 6107389983) (lf 1876181) (lf 136905372803241) (lf 3359103)) (node (lf 6715398561535624495238) (lf 6241787981) (lf 1099011914909499570) (lf 16107405424))) (node (node (node (lf 4764917767) (lf 12482797626) (lf 4764917767) (lf 4764917767)) (lf 32439284424723) (lf 48934106587159) (lf 3473695)) (node (node (lf 10134659219) (lf 131956025983066) (lf 10134659219) (lf 10134659219)) (lf 12550815914) (lf 6375989279) (lf 3318163)) (node (lf 1318945) (lf 127008023060679) (lf 129758144315562) (lf 9664225296)) (node (lf 1342130966965346338) (lf 113813078204559) (lf 1990887) (lf 15435874334))) (node (node (node (lf 110510650499207) (lf 119859653066816) (lf 110510650499207) (lf 110510650499207)) (lf 12416622771) (lf 66526426882121) (lf 3440943)) (node (node (lf 954862087250813074) (lf 136354877866086) (lf 954862087250813074) (lf 954862087250813074)) (lf 4228309023) (lf 8929260084949279064226) (lf 3441003)) (node (lf 1335331) (lf 5973286921) (lf 1974385) (lf 95667712540696)) (node (lf 15906250925) (lf 16174948559) (lf 16712114409) (lf 1597603))) (node (node (node (lf 43432789794823) (lf 1876163) (lf 43432789794823) (lf 43432789794823)) (lf 12416639143) (lf 9150562459341049888920) (lf 3375425)) (node (lf 118207768879251) (lf 614467) (lf 1612345298024710182) (lf 3473779)) (node (lf 1876149) (lf 58829979639883) (lf 132506722107568) (lf 1277982)) (node (lf 96768768688270) (lf 63227757748243) (lf 210015311609918) (lf 16643981347)))) (node (node (node (node (lf 1597579) (lf 13087719478) (lf 1597579) (lf 1597579)) (lf 132503030833297) (lf 14564368595) (lf 3244303)) (node (node (lf 936845490254913678) (lf 119861129461846) (lf 936845490254913678) (lf 936845490254913678)) (lf 136902151184553) (lf 1810645) (lf 3539279)) (node (lf 120957017759892) (lf 56630151028807) (lf 9150634525732254580904) (lf 3473791)) (node (lf 12416524455) (lf 15906480331) (lf 1675405039932047444) (lf 1335326))) (node (node (node (lf 13355786375) (lf 119859250413626) (lf 13355786375) (lf 13355786375)) (lf 11289920815357025861650) (lf 12617996333166656897046) (lf 3195173)) (node (node (lf 14161207443) (lf 15436914790) (lf 14161207443) (lf 14161207443)) (lf 12550815914) (lf 14564335777) (lf 3342691)) (node (lf 35736342700049) (lf 118211393151111) (lf 1639370194860933196) (lf 119856431841296)) (node (lf 129205167038635) (lf 114363102445710) (lf 1892535) (lf 16643981342))) (node (node (node (lf 900812294115631238) (lf 128655746220096) (lf 900812294115631238) (lf 900812294115631238)) (lf 16443187381) (lf 12691760790363645214744) (lf 3211569)) (node (node (lf 17044108140551) (lf 133057014022256) (lf 17044108140551) (lf 17044108140551)) (lf 4362543137) (lf 893029) (lf 3178861)) (node (lf 811043) (lf 15638012103) (lf 62129454063665) (lf 10201096216)) (node (lf 26941189349391) (lf 14027432081) (lf 136905641238745) (lf 14362632278))) (node (node (node (lf 113809185431691) (lf 15705071722) (lf 113809185431691) (lf 113809185431691)) (lf 828762948696850582) (lf 12765570287955625001034) (lf 3522881)) (node (lf 963853893275631750) (lf 1663171) (lf 15503777959) (lf 3309941)) (node (lf 56628540203047) (lf 129206509478091) (lf 64329148555315) (lf 12215091254)) (node (lf 35737416622097) (lf 133605361361107) (lf 3162371) (lf 105564793733166)))) (node (node (node (node (lf 1105927) (lf 12214640694) (lf 1105927) (lf 1105927)) (lf 132504104607889) (lf 14832836821) (lf 3293461)) (node (node (lf 172051) (lf 128657222615126) (lf 172051) (lf 172051)) (lf 9150418326558640242840) (lf 1810589) (lf 3408215)) (node (lf 120957017759892) (lf 56630151012359) (lf 1630362445917470762) (lf 10470162448)) (node (lf 15637815465) (lf 1695823) (lf 16712114389) (lf 12885426206))) (node (node (node (lf 11208417415) (lf 128655343566906) (lf 11208417415) (lf 11208417415)) (lf 102816619585683) (lf 14564384967) (lf 3326245)) (node (node (lf 151738241949714) (lf 16108003440) (lf 151738241949714) (lf 151738241949714)) (lf 4362592315) (lf 14765654176) (lf 3457383)) (node (lf 106113677893777) (lf 8486466154191170060422) (lf 132507057873069) (lf 128652524994576)) (node (lf 129205167022219) (lf 62127843434513) (lf 66528306077785) (lf 12215148598))) (node (node (node (lf 13624500363) (lf 13825065027) (lf 13624500363) (lf 13624500363)) (lf 31339772698647) (lf 14564384921) (lf 3408183)) (node (lf 30238650327059) (lf 106115288670369) (lf 1941733) (lf 3375473)) (node (lf 1859747) (lf 14027399305) (lf 13577380161131920359472) (lf 119856968712216)) (node (lf 11142112670088899674126) (lf 132505178546321) (lf 1999084) (lf 15435874339))) (node (node (node (lf 113811198697611) (lf 16241942642) (lf 113811198697611) (lf 113811198697611)) (lf 66524279136281) (lf 14765744330) (lf 3293509)) (node (lf 84628054252200188107210760) (lf 1646787) (lf 66527500755017) (lf 3408249)) (node (lf 10847144907794593103878) (lf 120410416439435) (lf 1666395641519816754) (lf 1597596)) (node (lf 1369155862660497424) (lf 133605361344659) (lf 3227907) (lf 117659421818926))))) (node (node (node (node (node (lf 1161964990027153414) (lf 128654538260526) (lf 1161964990027153414) (lf 1161964990027153414)) (lf 97318524493969) (lf 1744981) (lf 3350935)) (node (node (lf 44532435656719) (lf 13825253454) (lf 44532435656719) (lf 44532435656719)) (lf 106115288719513) (lf 1810651) (lf 3424585)) (node (lf 7969822190145161560200) (lf 1876169) (lf 132506789404873) (lf 3187075)) (node (lf 100617059360903) (lf 5436448843) (lf 16443662515) (lf 1876124))) (node (node (node (lf 2617368583) (lf 133053121708086) (lf 2617368583) (lf 2617368583)) (lf 8855301943827497287824) (lf 16443416725) (lf 3359007)) (node (node (lf 417811) (lf 15369715802) (lf 417811) (lf 417811)) (lf 483371) (lf 6376087583) (lf 3342681)) (node (lf 4228112399) (lf 118211393167559) (lf 130307900137643) (lf 100065222246416)) (node (lf 1400875) (lf 114912858300615) (lf 2040039) (lf 14630469662))) (node (node (node (lf 40133852274697) (lf 13087801408) (lf 40133852274697) (lf 40133852274697)) (lf 8929043885775664726162) (lf 1777753) (lf 3309867)) (node (node (lf 99516339658901) (lf 128658296356966) (lf 99516339658901) (lf 99516339658901)) (lf 4228341807) (lf 106993846205060452603936802) (lf 3342697)) (node (lf 12953329817) (lf 5973352521) (lf 132507057627309) (lf 10200793112)) (node (lf 8633913991695749628042) (lf 14027448521) (lf 13872528070710125068344) (lf 548899))) (node (node (node (lf 43432789811215) (lf 14631329882) (lf 43432789811215) (lf 43432789811215)) (lf 11437260579666835849238) (lf 14564270233) (lf 3244349)) (node (lf 47832447049751) (lf 106115221553312) (lf 1612345848116297798) (lf 3359091)) (node (lf 1876137) (lf 1663051) (lf 132506990739664) (lf 131951596797976)) (node (lf 97318524477583) (lf 63228026200147) (lf 1056863) (lf 16107462768)))) (node (node (node (node (lf 1597575) (lf 102266795671606) (lf 1597575) (lf 1597575)) (lf 132503030849681) (lf 7852466261) (lf 3547567)) (node (node (lf 114910844690577) (lf 131955220676686) (lf 114910844690577) (lf 114910844690577)) (lf 136902151184565) (lf 14832853197) (lf 3440975)) (node (lf 6107389971) (lf 1026937276964864194) (lf 132506789159081) (lf 3383707)) (node (lf 8486285992611741450374) (lf 7315529805) (lf 2007157) (lf 16241623154))) (node (node (node (lf 4765048839) (lf 13087752250) (lf 4765048839) (lf 4765048839)) (lf 63225878470707) (lf 52232775721031) (lf 3490079)) (node (node (lf 12013707411) (lf 133055537627226) (lf 12013707411) (lf 12013707411)) (lf 1532082) (lf 14832836817) (lf 3514795)) (node (lf 18144022437905) (lf 118210990497927) (lf 129207784521898) (lf 13087408144)) (node (lf 102816082665643) (lf 114363102478534) (lf 1990871) (lf 15704342558))) (node (node (node (lf 92919001391241) (lf 12885729344) (lf 92919001391241) (lf 92919001391241)) (lf 12148170901) (lf 48934106505241) (lf 3457327)) (node (node (lf 954862087519248530) (lf 131957099724906) (lf 954862087519248530) (lf 954862087519248530)) (lf 4228243487) (lf 8929278099347788546210) (lf 3457387)) (node (lf 319523) (lf 99135754527527676485877768) (lf 70926084186217) (lf 100065759117336)) (node (lf 129754184655018) (lf 14027448465) (lf 16712114393) (lf 13825064995))) (node (node (node (lf 43433863536647) (lf 15435874371) (lf 43433863536647) (lf 43433863536647)) (lf 100617327796375) (lf 1794139) (lf 3440961)) (node (lf 100615582834823) (lf 680003) (lf 15638257863) (lf 3506547)) (node (lf 1026919682631073954) (lf 12175256455500821782594) (lf 1085497268139327664) (lf 1277987)) (node (lf 96768768655502) (lf 63228026183699) (lf 8658034801) (lf 16644333688)))) (node (node (node (node (lf 1335443) (lf 113261912113206) (lf 1335443) (lf 1335443)) (lf 106114751733905) (lf 14832804051) (lf 3522833)) (node (node (lf 7674638256168252850312) (lf 14362124374) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 136902151184537) (lf 14832803997) (lf 3244369)) (node (lf 120957017759892) (lf 56630687899719) (lf 9150666052578913616040) (lf 3506559)) (node (lf 15637749927) (lf 14832771277) (lf 16712114419) (lf 11677319198))) (node (node (node (lf 10134610055) (lf 12483076154) (lf 10134610055) (lf 10134610055)) (lf 102816619602099) (lf 12617996333166656798742) (lf 3227941)) (node (node (lf 14161436819) (lf 15704342629) (lf 14161436819) (lf 14161436819)) (lf 21206925370) (lf 14765719760) (lf 3359079)) (node (lf 88521223381137) (lf 127007486173319) (lf 1639371844329701452) (lf 9664503824)) (node (lf 102816082649227) (lf 113813011087502) (lf 1761463) (lf 11677319203))) (node (node (node (lf 900812294652502150) (lf 131954281152576) (lf 900812294652502150) (lf 900812294652502150)) (lf 1098979476296319124) (lf 14564384981) (lf 3244337)) (node (node (lf 30238650343447) (lf 136355548954736) (lf 30238650343447) (lf 30238650343447)) (lf 4362477601) (lf 958565) (lf 3244397)) (node (lf 1368227) (lf 13490512009) (lf 13577380161132188991568) (lf 13087473688)) (node (lf 26941189316623) (lf 132505178579089) (lf 1121530463204868280) (lf 14630469667))) (node (node (node (lf 96216999387271) (lf 16107044931) (lf 96216999387271) (lf 96216999387271)) (lf 1515577) (lf 121510733439179) (lf 3547567)) (node (lf 963870385950048390) (lf 1728707) (lf 1044962122311188646) (lf 3342709)) (node (lf 56628003266567) (lf 113813212455051) (lf 64329148424243) (lf 12483526714)) (node (lf 62126769446959) (lf 120410819158163) (lf 3187075) (lf 11677491246)))) (node (node (node (node (lf 1006706695) (lf 15369420854) (lf 1006706695) (lf 1006706695)) (lf 7084346957107568115856) (lf 16443449557) (lf 3424537)) (node (node (lf 3422724115) (lf 131955757547606) (lf 3422724115) (lf 3422724115)) (lf 9150449853405299277976) (lf 14832803997) (lf 3424599)) (node (lf 2214846487) (lf 56630687883271) (lf 1630362445917274154) (lf 9663922192)) (node (lf 12416524425) (lf 12322848423588720623686) (lf 16712114357) (lf 548894))) (node (node (node (lf 13355901063) (lf 131953878499386) (lf 13355901063) (lf 13355901063)) (lf 133603213631667) (lf 14430134471) (lf 3162407)) (node (node (lf 86321931657363) (lf 16241279077) (lf 86321931657363) (lf 86321931657363)) (lf 4362592311) (lf 14497218720) (lf 3506535)) (node (lf 10805813393) (lf 1646665) (lf 15906726093) (lf 131951059927056)) (node (lf 6862972516324592599178) (lf 12396576851988690042896) (lf 66528306077753) (lf 12482723875))) (node (node (node (lf 1171471) (lf 13826023502) (lf 1171471) (lf 1171471)) (lf 34638307680295) (lf 16711885013) (lf 3424567)) (node (lf 47830836371475) (lf 12953518256) (lf 2007269) (lf 3441009)) (node (lf 19596607522) (lf 15638143177) (lf 132507057856721) (lf 10201374744)) (node (lf 11142112670088899641358) (lf 16174948497) (lf 1999068) (lf 15436374118))) (node (node (node (lf 113811198697607) (lf 16643981379) (lf 113811198697607) (lf 113811198697607)) (lf 66524816023577) (lf 14698561738) (lf 3342661)) (node (lf 6789122479188201341064) (lf 1679555) (lf 13282160193960349040712) (lf 3424633)) (node (lf 10847144912192639614982) (lf 129206509461643) (lf 1666395641519685682) (lf 13825704014)) (node (lf 1369155863667154960) (lf 8043744303020015894674) (lf 3252619) (lf 119858445107246))))) (node (node (node (node (node (lf 1138823) (lf 131953073193006) (lf 1138823) (lf 1138823)) (lf 132503030849705) (lf 5973385299) (lf 3449251)) (node (node (lf 44533509398543) (lf 15369617486) (lf 44533509398543) (lf 44533509398543)) (lf 136902151184567) (lf 14832853149) (lf 3244363)) (node (lf 3959676947) (lf 1745101) (lf 132506789404841) (lf 3219847)) (node (lf 127005875364007) (lf 6241755211) (lf 134706483585203) (lf 15436316774))) (node (node (node (lf 4764852231) (lf 136351656640566) (lf 4764852231) (lf 4764852231)) (lf 8855301943827363070096) (lf 9003002018649834406036) (lf 3408159)) (node (node (lf 679955) (lf 126458467762266) (lf 679955) (lf 679955)) (lf 3959840811) (lf 6376054863) (lf 3391835)) (node (lf 6375596047) (lf 127007486189767) (lf 129758144512202) (lf 102264245534736)) (node (lf 58827831894059) (lf 114912858300559) (lf 2040023) (lf 827422))) (node (node (node (lf 1188989885655097350) (lf 113262583201856) (lf 1188989885655097350) (lf 1188989885655097350)) (lf 8929061900174174208146) (lf 66526426882133) (lf 3359023)) (node (node (lf 117108525703317) (lf 131956831289446) (lf 117108525703317) (lf 117108525703317)) (lf 4228341791) (lf 133606435250403) (lf 3359083)) (node (lf 12953329809) (lf 7047094345) (lf 15906480301) (lf 10200834072)) (node (lf 11879686315) (lf 132505178595529) (lf 13872496542763149099064) (lf 1597475))) (node (node (node (lf 43433863553039) (lf 827459) (lf 43433863553039) (lf 43433863553039)) (lf 11437260579116744491030) (lf 16711884953) (lf 3277117)) (node (lf 47832446984199) (lf 1597507) (lf 1612345848116297766) (lf 3391859)) (node (lf 1482925) (lf 50033081294923) (lf 132506990739632) (lf 133051108442136)) (node (lf 96218744414351) (lf 63228026216531) (lf 1056831) (lf 16241279011)))) (node (node (node (node (lf 1204363) (lf 105565330604086) (lf 1204363) (lf 1204363)) (lf 106114751766673) (lf 7852499029) (lf 3383707)) (node (node (lf 936836693155233928) (lf 133054732320846) (lf 936836693155233928) (lf 936836693155233928)) (lf 136901614280857) (lf 121510733389981) (lf 3457359)) (node (lf 155037179789330) (lf 1630279) (lf 9150666052579048063176) (lf 3408255)) (node (lf 8486322021408760414342) (lf 14027432139) (lf 66528306159701) (lf 16644276344))) (node (node (node (lf 9597689991) (lf 113262180548666) (lf 9597689991) (lf 9597689991)) (lf 63225610002451) (lf 47834326425623) (lf 3522847)) (node (node (lf 14161191059) (lf 136354072559706) (lf 14161191059) (lf 14161191059)) (lf 1532074) (lf 14832836769) (lf 3162467)) (node (lf 35736342749209) (lf 127007083520135) (lf 1941613) (lf 113259361976336)) (node (lf 129204361732267) (lf 936862535504150670) (lf 1990839) (lf 16107044894))) (node (node (node (lf 110512261243017) (lf 15369502784) (lf 110512261243017) (lf 110512261243017)) (lf 16443154611) (lf 66526426882073) (lf 3506479)) (node (node (lf 1237015) (lf 133056611369066) (lf 1237015) (lf 1237015)) (lf 1581121) (lf 827491) (lf 3506539)) (node (lf 352291) (lf 14027399367) (lf 62129722695729) (lf 102264782405656)) (node (lf 1433647) (lf 132505178595473) (lf 16712114361) (lf 13825761358))) (node (node (node (lf 43433863667727) (lf 15436636262) (lf 43433863667727) (lf 43433863667727)) (lf 12282388647) (lf 6241869907) (lf 3473729)) (node (lf 118207768879239) (lf 811075) (lf 15638257831) (lf 3178869)) (node (lf 1368103) (lf 12175328519691929477186) (lf 1990771) (lf 1335452)) (node (lf 96218677297294) (lf 102158438020455122562727954) (lf 8658034753) (lf 100067235512366)))) (node (node (node (node (lf 1597587) (lf 117659958689846) (lf 1597587) (lf 1597587)) (lf 132504104607913) (lf 16443416787) (lf 3178773)) (node (node (lf 936845490254913672) (lf 15369683030) (lf 936845490254913672) (lf 936845490254913672)) (lf 136901614182553) (lf 1810637) (lf 3342675)) (node (lf 14765260957) (lf 56630687948871) (lf 1925227) (lf 3539327)) (node (lf 12416589993) (lf 15906513101) (lf 16443662549) (lf 12214255646))) (node (node (node (lf 11208351879) (lf 15369453626) (lf 11208351879) (lf 11208351879)) (lf 102816485367955) (lf 12617996332616565440534) (lf 3260709)) (node (node (lf 945853788350218387) (lf 15705350250) (lf 945853788350218387) (lf 945853788350218387)) (lf 2588730) (lf 120960776274080) (lf 3408231)) (node (lf 106113677893785) (lf 7896134315035445444742) (lf 16175177963) (lf 15369109520)) (node (lf 129205167055019) (lf 1712209) (lf 1117025763931635894) (lf 11678277678))) (node (node (node (lf 11476787339) (lf 133053792796736) (lf 11476787339) (lf 11476787339)) (lf 1499191) (lf 14564384969) (lf 3309875)) (node (node (lf 47830836387863) (lf 136355683172466) (lf 47830836387863) (lf 47830836387863)) (lf 35737953509409) (lf 1876195) (lf 3342701)) (node (lf 1400995) (lf 14564335817) (lf 13577380161132188991536) (lf 113259898847256)) (node (lf 25841409253391) (lf 16174948553) (lf 16443613405) (lf 14631067738))) (node (node (node (lf 113809185431687) (lf 16107724912) (lf 113809185431687) (lf 113809185431687)) (lf 35737953558553) (lf 120960977617098) (lf 3178821)) (node (lf 1253401) (lf 1859779) (lf 1908841) (lf 3252619)) (node (lf 56628540137479) (lf 129207314784459) (lf 63228563054643) (lf 12886179904)) (node (lf 62125695688721) (lf 133605361377491) (lf 3195139) (lf 13087653934)))) (node (node (node (node (lf 2617319431) (lf 126456051843126) (lf 2617319431) (lf 2617319431)) (lf 8855301943827497320616) (lf 14564368533) (lf 3490073)) (node (node (lf 188435) (lf 133055269191766) (lf 188435) (lf 188435)) (lf 1531963) (lf 14832738461) (lf 3473751)) (node (lf 2214846479) (lf 98530627489893313900199942) (lf 1630361895557480490) (lf 9663963152)) (node (lf 15637881001) (lf 12322848423588720623630) (lf 16443416757) (lf 1597470))) (node (node (node (lf 13356032135) (lf 133053390143546) (lf 13356032135) (lf 13356032135)) (lf 133603213598867) (lf 118211661586583) (lf 3211559)) (node (node (lf 99516071190675) (lf 16242221170) (lf 99516071190675) (lf 99516071190675)) (lf 4362592303) (lf 120960776274080) (lf 3539303)) (node (lf 12953329821) (lf 5436416071) (lf 15906726061) (lf 133050571571216)) (node (lf 8633913991695816810658) (lf 14027448525) (lf 66527500640313) (lf 12483584058))) (node (node (node (lf 17043571204103) (lf 14362001475) (lf 17043571204103) (lf 17043571204103)) (lf 30239992635415) (lf 14564368537) (lf 3473719)) (node (lf 47832446984211) (lf 12953518240) (lf 1892455) (lf 3457393)) (node (lf 1482915) (lf 14564270217) (lf 132507057856689) (lf 15369175064)) (node (lf 11142112669538808283150) (lf 8855378520966094717072) (lf 1933532) (lf 15704342563))) (node (node (node (lf 783705509597364358) (lf 16644595832) (lf 783705509597364358) (lf 783705509597364358)) (lf 106115288719541) (lf 1810525) (lf 3162439)) (node (lf 7969714099905612644488) (lf 1745091) (lf 13282196222757368004680) (lf 3449251)) (node (lf 100617059377319) (lf 8043708269824413548682) (lf 1666395090623021106) (lf 14362574934)) (node (lf 106114751783085) (lf 8929188018558074372242) (lf 3260675) (lf 11677769774))))) (node (node (node (node (node (lf 1204359) (lf 133052584837166) (lf 1204359) (lf 1204359)) (lf 106114751783057) (lf 7852433491) (lf 3482023)) (node (node (lf 82209907429036952849072136) (lf 126457662455886) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 101717107875993) (lf 14832853205) (lf 3359055)) (node (lf 6107160595) (lf 1876173) (lf 136905372803273) (lf 3416479)) (node (lf 127005338427527) (lf 7315497035) (lf 16309313715) (lf 15704752234))) (node (node (node (lf 2617434119) (lf 105565599039546) (lf 2617434119) (lf 2617434119)) (lf 1466419) (lf 1761367) (lf 3440927)) (node (node (lf 5570453523) (lf 128657491050586) (lf 5570453523) (lf 5570453523)) (lf 12550815914) (lf 6376054815) (lf 3490139)) (node (lf 86441664369572614550765582) (lf 113812943986823) (lf 129758144512170) (lf 105562780467216)) (node (lf 1342104577880973346) (lf 114912858267791) (lf 2039991) (lf 1875998))) (node (node (node (lf 84122371432583) (lf 117660629778496) (lf 84122371432583) (lf 84122371432583)) (lf 8929061901273685835922) (lf 48934106603545) (lf 3408175)) (node (node (lf 117110136348821) (lf 133056342933606) (lf 117110136348821) (lf 117110136348821)) (lf 4228309039) (lf 8634112179769926238370) (lf 3391851)) (node (lf 864779649611399312) (lf 7047159881) (lf 8855504637150434525356) (lf 10939990040)) (node (lf 15906218155) (lf 114912858284177) (lf 13872528070709319761976) (lf 1335363))) (node (node (node (lf 25840603750407) (lf 1597541) (lf 25840603750407) (lf 25840603750407)) (lf 12416639155) (lf 136903761928345) (lf 3350935)) (node (lf 100615582834835) (lf 581699) (lf 1612345848116068390) (lf 3424627)) (node (lf 1876141) (lf 58829979623499) (lf 132506990543024) (lf 136349643374616)) (node (lf 96768768688294) (lf 50033618214931) (lf 778303) (lf 16241680498)))) (node (node (node (node (lf 1335435) (lf 12214362166) (lf 1335435) (lf 1335435)) (lf 132504104607917) (lf 7852433429) (lf 3293449)) (node (node (lf 936845489248256136) (lf 136353267253326) (lf 936845489248256136) (lf 936845489248256136)) (lf 106115288604825) (lf 14832853149) (lf 3490127)) (node (lf 10738704532) (lf 47834058006599) (lf 9150666052579048063144) (lf 3441023)) (node (lf 11879653543) (lf 14832738507) (lf 1675403390463279188) (lf 286750))) (node (node (node (lf 11208302727) (lf 117660227125306) (lf 11208302727) (lf 11208302727)) (lf 11289668611578869858322) (lf 12617996333166656897094) (lf 3178789)) (node (node (lf 12013723795) (lf 15435874405) (lf 12013723795) (lf 12013723795)) (lf 12550815914) (lf 14832771233) (lf 3309923)) (node (lf 35736342749201) (lf 127008023109831) (lf 62129722712141) (lf 117657408552976)) (node (lf 102815948431499) (lf 114363102478478) (lf 1892567) (lf 16241279006))) (node (node (node (lf 756688309946753158) (lf 126456722931776) (lf 756688309946753158) (lf 756688309946753158)) (lf 12416622741) (lf 66526426767385) (lf 3522863)) (node (node (lf 17044108140563) (lf 136355146301546) (lf 17044108140563) (lf 17044108140563)) (lf 4362543153) (lf 860261) (lf 3539307)) (node (lf 417827) (lf 14564270279) (lf 70926084186193) (lf 105563317338136)) (node (lf 26941189349415) (lf 16174948557) (lf 16712016089) (lf 14362001443))) (node (node (node (lf 9961593105863934074886) (lf 15704342595) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 12282388631) (lf 6107586635) (lf 3506497)) (node (lf 118209782145159) (lf 1630403) (lf 128108608413863) (lf 3277173)) (node (lf 30239724199943) (lf 120410416455883) (lf 64329148555347) (lf 11678220334)) (node (lf 1450033) (lf 120410953392339) (lf 8657969217) (lf 102266258800686)))) (node (node (node (node (lf 873787397950750854) (lf 119858981978166) (lf 873787397950750854) (lf 873787397950750854)) (lf 132503030800529) (lf 14295916693) (lf 3277077)) (node (node (lf 1204243) (lf 126458199326806) (lf 1204243) (lf 1204243)) (lf 9150449853405433594024) (lf 14832738461) (lf 3359063)) (node (lf 14765236372) (lf 47834057990151) (lf 1630362445917470794) (lf 83572547584016)) (node (lf 11879653513) (lf 15906611405) (lf 16443662517) (lf 12482723870))) (node (node (node (lf 13355835527) (lf 126456320278586) (lf 13355835527) (lf 13355835527)) (lf 133603213615283) (lf 119311441748119) (lf 3309861)) (node (node (lf 1220629) (lf 16107044965) (lf 1220629) (lf 1220629)) (lf 2588736) (lf 14765719712) (lf 3424615)) (node (lf 10805813401) (lf 8486430125394151096454) (lf 132507057873101) (lf 126453501706256)) (node (lf 129204361715851) (lf 62127843434573) (lf 2039929) (lf 12214255651))) (node (node (node (lf 13624270987) (lf 136352327729216) (lf 13624270987) (lf 13624270987)) (lf 31339772796967) (lf 16711885015) (lf 3359031)) (node (lf 47832447000599) (lf 96718788228421268019740704) (lf 1908965) (lf 3285391)) (node (lf 1466531) (lf 15638077641) (lf 13577380161132188794928) (lf 117657945423896)) (node (lf 11142112670088899674150) (lf 14027399313) (lf 16376496348) (lf 1335397))) (node (node (node (lf 113811198713999) (lf 16241279043) (lf 113811198713999) (lf 113811198713999)) (lf 66524816023607) (lf 14765744338) (lf 3227973)) (node (lf 84628054252200188107210772) (lf 11953940565911115726914) (lf 66528037642343) (lf 3375481)) (node (lf 10846928735012479320070) (lf 129207314800843) (lf 1666395641519816786) (lf 1278019)) (node (lf 62126769446929) (lf 120410953375891) (lf 3219847) (lf 113261375242286)))) (node (node (node (node (lf 4764803079) (lf 128655075131446) (lf 4764803079) (lf 4764803079)) (lf 8855234388183685070992) (lf 16443482325) (lf 3522841)) (node (node (lf 3422740499) (lf 136353804124246) (lf 3422740499) (lf 3422740499)) (lf 3959840811) (lf 6376087639) (lf 3490135)) (node (lf 2080563215) (lf 98531217785703672605851654) (lf 130307900334283) (lf 10939924496)) (node (lf 15637749897) (lf 12322848423588720590862) (lf 9150688575524852891828) (lf 13825064990))) (node (node (node (lf 7305658333200028598407) (lf 136351925076026) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 6863008549520194945170) (lf 14430134423) (lf 3309863)) (node (node (lf 117108257235091) (lf 16643981413) (lf 117108257235091) (lf 117108257235091)) (lf 4362592287) (lf 1859683) (lf 3178857)) (node (lf 106113677861009) (lf 5973286983) (lf 16175177933) (lf 136349106503696)) (node (lf 8633859947400709554314) (lf 132505178595533) (lf 13872528070710125199448) (lf 12885426211))) (node (node (node (lf 43431850270727) (lf 14362894422) (lf 43431850270727) (lf 43431850270727)) (lf 11437260579666835947558) (lf 136903762026649) (lf 3506487)) (node (lf 30238650327047) (lf 12953452704) (lf 57731273482311) (lf 3482023)) (node (lf 1417385) (lf 15638012041) (lf 132507057660081) (lf 126454038577176)) (node (lf 97318524510375) (lf 1728595) (lf 16376496348) (lf 15704809578))) (node (node (node (lf 927820697673220230) (lf 117661569302606) (lf 927820697673220230) (lf 927820697673220230)) (lf 101717107974297) (lf 14832853205) (lf 3293511)) (node (lf 7969822190145161576596) (lf 1679561) (lf 13282196226605860028488) (lf 3473785)) (node (lf 96218610196615) (lf 8634004080183119200394) (lf 16443662563) (lf 14631010394)) (node (lf 132503030849709) (lf 8929206032956583854226) (lf 3293443) (lf 15369355310))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x235e0fa81f70fe1 0x235c39081f30e4d 0xb9c17684e291af 0x52c0a884e491b3) (w 0x23761aa830a91b7 0x237e1d9834d075d 0x762470c8d70ab1 0x1c2c35948e380c2)) (q (w 0x188e38586228d67 0x1922472c109106d 0x23a635b88e78dfa 0x20fa475c70b0cd1) (w 0x15403e48ed8212 0x23c61e083ae91df 0x19ba338c60b0ce1 0x19be31582d70c12))) (q (q (w 0x19ac479c6fd0df5 0x1bec37e86da8cd7 0xb5a47ac5590df7 0x1c2c32248f783ee) (w 0xaf415d87ec8c8b 0x23ee0fb855891f3 0x229247ec4f70b7d 0x1c242f448e591ca)) (q (w 0x1c2c37b460d8c1a 0x2406385870891ff 0x1ae2481c6b30ded 0x241627486b98c0e) (w 0x22a441d81090f59 0x24260308736920f 0x17a4480c9010ded 0x195a486c8fd1217)))) (q (q (q (w 0x42441748ff91fe 0x24461bb8474921f 0x1492489c1b50551 0x237248ac2f105ea) (w 0x24661d88917871a 0x1c2448dc70b0db1 0x24762f485590e13 0xf061e083c70615)) (q (w 0x11e231bc63702b5 0x182c316491f86f2 0x18cc37a86d29243 0xad2298c15b0a62) (w 0x56c31985fb0cc6 0x17ee0da81ec856b 0xab2369c17103ad 0x7cc16b49238346))) (q (q (w 0x249e11e82aa924b 0x1c52494c7130bd1 0x18b631685e90c16 0x24ae32586df0c51) (w 0x1e62496c30d0761 0x202a497c80d0592 0xeca498c2b90576 0x13dc47049199232)) (q (w 0x24ce0d281d891c3 0x8f60ab823d002d 0x97a49ac3cb0761 0x1bec2aa493784ee) (w 0xefc18549398b8e 0x8fa49dc34d066e 0x71c2ec423f8492 0x24fe2418848927b))))) (q (q (q (q (w 0x245a4a0c5350ac5 0x11dc25b84b90822 0x1bd433b494388f2 0x251629a85248cef) (w 0x12ea4a3c28902d5 0x1f4400b49498792 0x1b7c346494b90be 0x253e10a82e0929b)) (q (w 0x1a3a4a8c3d50975 0x255632689538d56 0x1e8a4abc6050cb5 0xb043cb4959893e) (w 0x257624c811892b7 0x1f5643187d5002d 0x1f0642187c1002d 0x257e41587bd002d))) (q (q (w 0xc2a4aec13d12b9 0x125424889618786 0x259625b84bb12c7 0x25824b3c32f0755) (w 0x1c3c2f449618902 0x12541de84b88e1f 0x2594231845d0616 0x25ae248830a92d3)) (q (w 0x72416f496d892a 0xa3c4a3496f8bba 0x25c61b78478928f 0x25a444049738916) (w 0x250a4bac8631146 0x181c32549778906 0x25ee33681db12f3 0x25f626c84db0bb1)))) (q (q (q (w 0x21144bfc3bd0615 0x129c43f4981909a 0x129c42349838f3e 0x12943d049858f32) (w 0x11d24c1c9830952 0x195a4c3c2f105e6 0x262633486578e16 0x98c4c5c6090cbd)) (q (w 0x136c2eb498d8c56 0x1bf434d498f89b2 0x10cc4c9c6271323 0x265e3858696932b) (w 0x255c31349998dee 0xae416287989337 0x20443dc80168573 0x192c36f87108f73))) (q (q (w 0x267e0ed899d8bd2 0x76c305c60b0c9d 0x1a2a4d0c6a10c9f 0xe7c21989a39322) (w 0x269e0fe82de934b 0x211c40a8277113d 0x26ae245830a9353 0x1a5a315c6090c55)) (q (w 0x11fc185469791d6 0x206c4b4881291d7 0x263c4a149ad9022 0xb1c0fe87ee935f) (w 0x1ef441a880b128e 0x22543e8816a8f7b 0x5540ab82a88fa3 0x26c44be89469363)))))) (q (q (q (q (q (w 0x56c3018638928f 0x18e60d582ac8c07 0x79a4d8c2bb0f29 0xb1c3f849b3836a) (w 0x26de10482da936b 0x1a1a4dcc4c50a4d 0xf544b649bb8e16 0x1a9638386a4937b)) (q (w 0x26f43d649bf8d32 0x17b43d849bd8f4e 0xc8c1d849c18f32 0x27162f6889e9387) (w 0xf5442d888512d9 0x17bc42b49c78792 0xe7c3cf49c98bd6 0x27364a686289397))) (q (q (w 0xf943d149cf873e 0x274e35c869c93a3 0xb7a32dc8e70cb5 0x50c16e48e7841e) (w 0x1fdc4e7812693ab 0x49c4e549cf8f26 0x181c30486290d1e 0x1fe2304c64b0c9a)) (q (w 0x1f2325c793094e 0x1a3e1d883ab00ae 0x22524e5c2ef0671 0xc2a4ebc7a7094e) (w 0x12e41d582f1071e 0x26564ca812693b3 0x1fba4edc7930ff2 0x1e5a3f7c793058a)))) (q (q (q (w 0x27763f782cb0586 0x1e7a4efc6fd0d15 0x1e824f0c7a1134a 0x128c448495992b2) (w 0x217a4acc959094e 0x22924f1c79d094e 0x1e4a4f2c8c707ca 0x1fc24f3c799057a)) (q (w 0x279e4f382bf0596 0x27a63d884a31159 0x223a4f5c4f709cd 0x227a4f6c7b10952) (w 0x49a4f7c7b1094e 0x21fa337c2bf0cde 0x1a6c3468433073e 0x189c31486050c0e))) (q (q (w 0xab2302c9e1024e 0x1fd400b468d8366 0x2694422469b8f6a 0x1f3400b47b5908e) (w 0x13043d547cd90b6 0x49a4f0c7af134b 0x27c616581db1256 0x62a49dc93b0ad1)) (q (w 0xd5c288418b82a6 0x1c4a4f9c5670aca 0x18b409347138d56 0x27d611982a88c5b) (w 0x27de1aa835b0ad1 0xb7a4fcc6070db9 0x1b124fdc299032a 0x59414c46c58e16))))) (q (q (q (q (w 0x7c416b49fd82be 0x7c44bd82d693ff 0x11024bdc5e70bc6 0x1bf43734a0187be) (w 0x1b8e38586e29407 0x86a385c2390555 0xbcc2204a05832a 0x5c44524a0785de)) (q (w 0x5c44bd4a09902e 0x282e11382a892f7 0xbcc23d4a0d8346 0x1bdc2e34a0f85e2) (w 0x284e1da83b09423 0x28562d785ab118d 0x285444b85a91139 0x285e12482aa942b))) (q (q (w 0x28660ee865b04bd 0xaaa50dc65b03b9 0x1c0c2f84a1d844e 0x56c001862f143f) (w 0x288e2c685c29443 0x17d62fb85f50005 0x1bda2fbc7070dc9 0x772512c5790dc6)) (q (w 0x1c1c35a4a27834a 0x9dc4284a298dca 0x169444e4a2b919e 0x16ac44f4a2d8b42) (w 0x2272517ca2d11aa 0x208a518c8150b5a 0x28c651885b30b56 0x17c62f985f10005)))) (q (q (q (w 0xec22f9c34d1395 0x23fc2e34a338076 0x17cc1d748ff84c6 0x7140e045f38766) (w 0x28de3838646946b 0x28d60f68a3503d5 0x7b251cc0af0555 0x28d651a815302aa)) (q (w 0x28ee13a82770ecd 0x202251ec21505b5 0xc2a51fc83f034a 0x5c40ee4a41878a) (w 0x21fc2d2888e9487 0x291e05982aa948b 0x1322524c17109d1 0x149a525c15909aa))) (q (q (w 0xeca526c1a30a5a 0x15c2954a4f86ee 0x9dc16b4a5180aa 0x2956247877a94a7) (w 0x13dc2e34a5788ee 0x296e29a852694b3 0x1a1a52ec58b0bb1 0x181c33646879236)) (q (w 0x19b62c585d68c0f 0x1b7248dc1b503d1 0x1b7616b86078c0e 0x162c2ed4a5f8aae) (w 0x298e29a85d694c3 0x21f2532c2770f31 0x15f2533c84304ee 0x16842644a698456))))))) (q (q (q (q (q (q (w 0x16c42644a6b8b46 0x121c4d54a6d8b5a 0x11ea537c4751357 0x179c5214a7187ee) (w 0x29ce20d859e9487 0x176a53ac48f08ed 0x28dc3724a77849a 0x29e606c8a208dcb)) (q (w 0x29ee2bb852d0cd9 0x7a2365c6df0d95 0x177436fc1c70392 0x29fe0c781e894fb) (w 0x175a540c1a50a35 0x14b42ec4a838a5a 0x1c1e38386c6950b 0x14b452e4a878cb2))) (q (q (w 0x121c1f8847494bb 0x11d42c085d69513 0x2a24185848b072a 0x2a2e20a85da9513) (w 0xb6a546c41507f9 0xf141d84a8f8502 0x2a4e2af85469523 0x1b2254ac52d0bb9)) (q (w 0x15dc28b86e70dfa 0x2a5e28185628dcf 0x1b1a54cc48f0ef9 0x14740ec86c7946e) (w 0x9cc16d4a378bce 0x2a7629685629537 0x138a54fc41f0bb9 0x11fc4b04aa189ea)))) (q (q (q (w 0x2a8e25b84bb12c3 0x23da552c3c90965 0x176a47bc5e70bc6 0x7c439d4aa78b32) (w 0x11342e34aa9900a 0x7340f98aa89557 0x2aa646b8aa8955b 0xac252cc5e314b1)) (q (w 0x9e442b4aaf8346 0x2ace25487989563 0x128c3cc4ab5908a 0x1ada55cc849156f) (w 0xcbc1d94abb8dfa 0x210c1e18980957b 0x10641854981908a 0x2b061f78ab8957f))) (q (q (w 0x11da561c48108f1 0x5941124ac5871e 0xc8c47584b2958f 0x23ae1b784390746) (w 0x11041d884531301 0x1e64254884511d6 0x23ae55c884d1086 0x21141d88ac11301)) (q (w 0x10ee55988eb0876 0x158c2b381990a21 0x10ee21d898491d7 0x2ace22984550615) (w 0xc2a32dc65b03ad 0xd3c1854ac188c2 0x2b2e2418ab89593 0xdbc2598ab31309))))) (q (q (q (q (w 0x2b2c421884d1572 0xa6a21dc43b074a 0x10ec55a4acb82be 0x212449f84788877) (w 0x1c0221dcab70876 0xaac413464f8c9e 0x2ade22685c2956b 0x886111815f0441)) (q (w 0x88e42784c110a1 0x11da566c3f508ed 0x29ec28b4acf8906 0x12a44c084b294f7) (w 0x2b3c21b83ef0f32 0x1b6221bc43b0906 0x162c2e0443b8cae 0x10de21b8ab895a3))) (q (q (w 0x261255cc6cb0a35 0x87c16f4437886e 0x25fe1e1897e930b 0x2962569c3c90755) (w 0x193e2f381710c9e 0x1d1e3a98747002d 0x261256ac1ef05c1 0x19d24c2c16102ca)) (q (w 0x19d617b8003143e 0xb7c16e81950531 0x2b5e1ea830a943f 0x2b6625d8393096d) (w 0x2b6e17f830508d2 0x12da56ec28505b9 0x175a56fc4b906aa 0x261c4a14ae18836)))) (q (q (q (w 0x2b960cc821e95c7 0x2b9e3fc849f0ff5 0xaaa263c4d5098d 0xddc1d54ae98476) (w 0x2bb624185da95d7 0x2626130898905ad 0x1fb4577c0610e45 0x2b16562847a95e3)) (q (w 0x2bce0a283d10971 0x24062f489010b85 0x17a423886a50e19 0x16ac2d784c895eb) (w 0x2bde1b286748993 0x2be6130899b024d 0x161612685850b3d 0x12cc25b813b07b9))) (q (q (w 0x15f257dc3050602 0x159257ec51d054a 0x14042b44aff842a 0x2c0e09a82dc9603) (w 0xeec17b86770d25 0xf9c1f086748777 0x118c22e830a87c3 0x7bc27a856887cf)) (q (w 0x19de13d82d70b8e 0x2b5a349c45b1581 0xb40294ac1879e 0x7b2029c0950122) (w 0x66c0284a7f94fe 0xdc429d852495af 0x262e4c5869e960b 0x2c1e2188993024d)))))) (q (q (q (q (q (w 0x1a7a0c5c18f0315 0x10cc389c5e90e26 0x2c2e29082b09613 0xbda386c70d0bd1) (w 0xb243f6467b8cf6 0x2c3e13d87f0961b 0x13dc27189030b8d 0x2c460a189689207)) (q (w 0x2c2234fc6ab0d3d 0x176a584c0e30592 0x2c4e3fa87ff12da 0x279c03180e3139d) (w 0x50c1da87210f26 0x12dc25981290282 0x19cc33049cf8fee 0x17a413087150cc3))) (q (q (w 0x2c5e06b8279162b 0x2c661d780370755 0x2c6258dc27305c1 0x16545894b1d8792) (w 0x2c7e09484b89627 0x2c6419c4b21876a 0x115c25943398756 0xb2411d87ec9647)) (q (w 0x14ec1854b2593ba 0x1ffc3fa8b13164f 0xe5c1ca84b29627 0x1c2638485e89653) (w 0x1762595c4f709c5 0x164c2eb4b2d8b26 0x1fd43ff896d165f 0x2cce1b883389663)))) (q (q (q (w 0x11d259ac30b12fe 0x1d2259bc3750902 0xbda59cc43301aa 0x25b42ee42f78cf2) (w 0x2cee27f84e28cf3 0x982353c6ab0d4d 0x2c943c94b3d81c6 0x149402c837c964b)) (q (w 0x2c343c94b3f8a4e 0x1ade4ef86b6961b 0x277e2ca84910bad 0x2d0625c84190975) (w 0x175a5a1c4f50ac9 0xc541cd4b4592da 0x2d262808562968f 0x19e25a5c999085d))) (q (q (w 0x2c4e58987f50ffe 0xb5a5a6c13d0edd 0x7bc16f4b4f84ea 0x2d4e1ba8ac296a3) (w 0x2cc659885eb1011 0x2d561da83cb11c1 0x131a525c2f51495 0x55c12244c782b2)) (q (w 0x6260a98188848b 0x167a1fdc2f307f5 0x564265459f89b6 0xcd617783348997) (w 0xffa121c1570485 0x5540dd43ff85e6 0x6f60aa81bc8377 0x6fa0e0c1550381))))) (q (q (q (q (w 0xbc41be41bf82aa 0xff617983fc86fb 0x632200c2f30801 0x55c123418d82a6) (w 0xcde1778336848f 0x70a120c1570481 0xbc41c041c382aa 0x151e26c85468703)) (q (w 0x245a1bfc2f106fd 0x135c287491785e2 0x143626b850c8a1f 0x1442289c4d70a25) (w 0x55c11f451189ae 0x2aa61668aa8847f 0x29ca546c2f31519 0x5645354a7389b6))) (q (q (w 0x29b60ac8a6c94d7 0x13222c2c4db0b09 0x17ac47e44c982b2 0x13ee26784fa91fb) (w 0xc822c7c4d30b1d 0xba41b6432185ce 0xdae174836a86db 0x13f20d4c14d0351)) (q (w 0x133c27f44fd899e 0x1646269859089ff 0x8ba118c14f0461 0x52c0bb422f829e) (w 0x14ce268853282ef 0x69a1f6c2eb07d9 0x52c0bd41a7829a 0x5e60a5817882f7)))) (q (q (q (w 0xc7218fc2e7063d 0x544261431d85ce 0x2a4e26c8a928987 0x1ef249bc2bb126d) (w 0x1e744de47bd8506 0x2bee2498afa937b 0x2be25abc14d1441 0xba457b4af98592)) (q (w 0xf8617583e095ef 0x1ed249dc2ef1275 0x192c4ed47b5886e 0x18164c1860493b7) (w 0xa2ffc5ff0005 0x17e400146018c02 0xe2fe80028bf3 0x56a2fec62f02b5))) (q (q (w 0x18cc0ad462f8c62 0x56e31a815a8c63 0x17a21a5c6830695 0x1c442f446338e2a) (w 0x186e37e861a8bd3 0x18721a5c6fd0695 0x19cc309461d8d56 0x187e339861e8c27)) (q (w 0x19f231ac7030d59 0x1c0c31d46738e06 0x190638186408c77 0x17e2317c7050c5d) (w 0x1bd431845f98dea 0xe36b80028c63 0x183a0adc6d702b5 0x1aa430c460f8d52)))))))) (q (q (q (q (q (q (q (w 0x19f6354867e8c33 0xbda2ffc6a90bfd 0x199c30042f78d52 0x54e0a980168c03) (w 0x5a0aec15d002d 0x52400b415982b2 0x5560aa80168293 0x5a0abc157002d)) (q (w 0x1f5c00b46678f8e 0x1a0e3c880168cff 0x5a354c7db002d 0x1f8c00b46ab8fce) (w 0x1b5e3b680168d5b 0x5a37ac7eb002d 0x1c7c00b46fd8fbe 0x26004816a802f))) (q (q (w 0x5aa007c00f02d5 0x1f240b540138026 0x133417684c282d7 0x1c0e17a84c68987) (w 0x29aa265c4d50995 0xbd4536470585ea 0x161620a85848e23 0x562264c2f50991)) (q (w 0x1f140a4415985ea 0x199e17286668293 0x5aa33fc8670cfd 0xe54549416b90d2) (w 0x1a0e3ce86828e2b 0x1aaa354c86d0d51 0x21d435646ab90f2 0x1b5e3bc86d68d5b)))) (q (q (q (w 0x1bf237ac87d0de9 0x1cac00b46fd90e2 0x1c7e2f588e0802f 0x138a3b6c4a71611) (w 0x111417b479193a6 0x2d2c47e47c78892 0x1f5e09b876e8f93 0xda45a347db88d2)) (q (w 0x1f8e35286888fbf 0x17023f3c7df0fed 0x240ab47eb859e 0x128c3c94869801e) (w 0xed41de87e691c3 0x274e1cb85668fcf 0x1772535c27b05ad 0xaac4ee4a6d8a7e))) (q (q (w 0x2c2630686689527 0x25b2384c7090aad 0x29b25a3c7ff0fea 0x18c4ed4b4b892a) (w 0x19562ff865496b3 0x10c25adc38d08f1 0x12ca4ccc5c31332 0x1e4a5aec4b90fb6)) (q (w 0x2b125afc43101aa 0x2cc44024b6187ea 0xce2598c395079e 0x1ffc4b54b6386de) (w 0x16542ed496b8fea 0x1ffc185896d16cb 0x1f9c5ae4b678fea 0x2d1c58685e9129a))))) (q (q (q (q (w 0x16843fc85ad1002 0x16ac5738b67060a 0x1f9e58988030ff6 0x2014573c53f11d5) (w 0x20243ff8b310bd6 0x2a22598cb670b42 0x2a263ff87f5071a 0x1e4c39080e316b1)) (q (w 0x110c23483150282 0x12e425987f70252 0x12045868a8916c6 0x2d9c1828b310fce) (w 0x16ac2d087ed0ff2 0x1f9e40087f50b5a 0xe02544cb251525 0x2a4e1d883ab00ae))) (q (q (w 0x19d2592cafb0edd 0x297a598c317061e 0x1c8446b827b0772 0x1fc409b813b0e92) (w 0x4ec25c4a5f8252 0x2d7624b83d116b3 0xb5a5b4c055037d 0x19ac2e34b6b9612)) (q (w 0x13d45b7c2d716db 0x2dc62b3856303de 0x1a6a34ac6010d29 0x2dce00780130012) (w 0x1e4a5bac3950bb9 0xda44a9839d00c6 0xef439087f71252 0x12cc5bbc3b507a2)))) (q (q (q (w 0x200a5bcc4951006 0x1f5c25c4b7796ee 0xc145bc846916ee 0x2a245b384951626) (w 0x2dde2c985da9627 0x2c4e5b384951626 0x2de65b3849516e9 0x12545bdcb4d0971)) (q (w 0x2d9c24a85dc96fb 0x1fdc52f876e96ff 0x2dfc296839112ce 0x1f9c5448b7d0972) (w 0x2d9c24a8b791012 0x125453688051626 0xe5459147e796ce 0x125458987e7165e))) (q (q (w 0x12045ad47e796ce 0x259e5b387e70ff6 0x1f6a52fc3910bb9 0x120425984b9060a) (w 0x2d9c3f387fb12ce 0x2d9c3f387fb16c2 0x259e1ef84768fb7 0x1f6a544c38d08e9)) (q (w 0x1f9c3fd848116ee 0x23843fd47db96ce 0x1f9c5b0864a8fcf 0x11da3edcb670fb6) (w 0x29b440248e187e2 0x2d1c3ed8b670bd6 0x20245a38b768fb7 0xc641cf47db8fb6)))))) (q (q (q (q (q (w 0x35c4cc405f80be 0x2c4e13982dc9333 0x1ffc145829116e5 0x144e583b0968f) (w 0x2d9e1c08b6180ae 0x1a5c16b4b798672 0x113413d80d50862 0x1fc44f387490f26)) (q (w 0x4ec09e813711ae 0x44a34bc76f0252 0x2df62ed876f0846 0x1a5a5bfc52d0a49) (w 0x1f6c403869787ca 0x2d343f84b81900a 0x16cc34b87f89707 0x2d545924697961a))) (q (q (w 0x16bc400860d0db2 0x1a5c5a68b810ff2 0x1ffc18584b3096e 0x201c404896b0fea) (w 0x176a34bc8050fb6 0x1ffc185841b12d6 0x266234bc6970fea 0xc3c57b499984f2)) (q (w 0x1b025aac317164b 0x4ac5834b8185ee 0xc2a5c2c44d01aa 0x2df63fa87ff16fa) (w 0x2df25c3c6010d85 0x1f5c3a44b7d92d6 0x29842e14b89889a 0x2d7c5c5c9970dee)))) (q (q (q (w 0x2e243eb874904f6 0x2e261f28b4d0fe2 0x145a5c6c5b31619 0x14d42e0880309be) (w 0x17741cd858b0a5a 0x254c02f8af70bb6 0x1c3449486f70e0e 0x1ff42d788010c1a)) (q (w 0x1fc413d83eb0f66 0x2e343eb8749169a 0x12cc1da83db0e42 0x1fdc2018b890ff2) (w 0x1f6c403896b154a 0x17e3fa87ff0616 0x1c3a26fc063024d 0x200427c83110696))) (q (q (w 0x17c021844f0b5e 0x2e341da87d70e92 0x1fe425983db0e42 0x25ac55287f71712) (w 0x200a02fc7db100e 0x162c29a85770982 0x1c342fb85db0bba 0x113e06987ec8697)) (q (w 0x17c1a585af1001 0x25ac5c487f9171a 0x1a7202fc7db100e 0x130421785170d96) (w 0xd2e1f28369062a 0x17c27cc41b0bb5 0x1ffc185869716fa 0x17e404896b0fea))))) (q (q (q (q (w 0x2bb234bc37708f1 0x1f5e23b87b3882a 0x25ac3fa87ff0616 0x2df620884768ffb) (w 0x17e02f87fd0ff5 0xe6c3fec36308f1 0x24b602d892c9713 0x2e125c6c3ef08ed)) (q (w 0x1d243c98b8f80c6 0x2e343fc4b918286 0x2e5623b87e69727 0x1f9c5ca83ef0c95) (w 0x1fd43ff830b00be 0x25ac553405f92d6 0x17c3fa87ff0616 0x1804340831e80bf))) (q (q (w 0x2e562cc85d692d7 0x2e5e16b86070ab1 0x1d225ccc31509c5 0x4dc3f888d714d6) (w 0x1d22535c129027a 0x4ec09b8721171e 0x2e3e3c983e50ede 0x2c0a535c13b14d5)) (q (w 0x13d42b14b9b8506 0x2e7e09e89e6973b 0x17725d0c38f0a49 0x1ffc5b94ba388fa) (w 0x2e961b48af496e7 0x145a5d3c5350bb9 0x2eae1b48ba98982 0x2eb629685351006)))) (q (q (q (w 0x127624d849d0615 0x180c36a4baf8bba 0x2b8620c8ae09763 0xaaa54ec4f51539) (w 0x86416f4bb3849a 0xd441a68562976b 0x159c1ab8564976f 0x2eee10c85689773)) (q (w 0x2002262c4c50a49 0xe141cd4bbd8b52 0xe441bf43858712 0x14dc1ba8524977f) (w 0xdb6342836c86eb 0x1b0a5e0c67d0c6d 0x14d42ec4bc38c06 0x2f1e4d58476978b))) (q (q (w 0xab25e4c36308f5 0x18840864bcb8a46 0xd8c1ce410d8006 0x2f3611982aa8c43) (w 0x25025cecb9d09c5 0xb5a5e7c35506b6 0x2b0425c4bd18cd2 0x110c2318b3897a7)) (q (w 0x137e06a84de9673 0xc542174bd58e42 0x2f6606a862c97af 0x12da5edc1b10559) (w 0x17a5eecbd308a6 0x2f7e25983d5079e 0x2b7c25c8b7500bd 0x2f8e5e7895097c3))))))) (q (q (q (q (q (q (w 0x2f845f2c4990edd 0x17741c8847897c3 0x1dbe535876e97cf 0x29b440286330ce2) (w 0x29ae5f0880900be 0x50c3c984df0e91 0x27e4315855711ae 0x1c8409485e91252)) (q (w 0x12cc40283b507ae 0x17742968be117be 0xdfc23c44df94d6 0x11dc1fe800d17d3) (w 0x2fb62c58aec97d7 0x1e4a5f7c27b1202 0x2fbc3f8814517aa 0x4a440489290c56))) (q (q (w 0x110c53584630e92 0x2f563fc8be109be 0x1fe45ea8b8f0ff5 0x2e3e5f08809100e) (w 0x113a384c8d70e11 0x1d24031862d0b66 0x14b438481430f26 0xed45f081290bba)) (q (w 0xf5c3908bdf100a 0x29ac5c784550966 0x2cfc2818a4a889f 0x113a384c5351282) (w 0x2a4065444f97ca 0x2402054c1010206 0x1fc413d810394c2 0x110c5f08809169a)))) (q (q (q (w 0x1f6c5ef84630e92 0x2a542a94a6b889e 0x16ac3fc4b3f93f2 0x2c3a26fc44f09be) (w 0x1bdc39085c7028a 0x2ce44ed899700c6 0x35409484f7062a 0x29ac40284430f26)) (q (w 0x11543fc880917c2 0x1f6c26f84630e92 0x113e2278bbd089e 0x113a26fc6030de5) (w 0x1224185444f97ca 0x14fc2eb4489891a 0xf7c1b18a7a891b 0x1c1c4edc47708f2))) (q (q (w 0x1304387870d1406 0xf7c530857a94d7 0xf7c23a4a7b88ee 0xfa406d8434961f) (w 0x2e3e29b85249673 0xc2a5dec5070615 0x237222fc46708be 0x158a233c4190726)) (q (w 0x14f42ee48dd8a6e 0x2f7e2d1844e97ab 0x1fe2593cb270bb9 0x1b0459d4be18b4a) (w 0x2fc62cd85da97df 0x10d25f9c63d02f1 0xc545c44bf592ce 0x19040d34b898ff2))))) (q (q (q (q (w 0x280c2bb4bf78bfa 0x35c5fa4bf98e1e 0x273c34587491322 0x20043f68b89062a) (w 0xe643fc85a30b4e 0x113c24184b3076a 0x273e22785a50ff6 0x273c349848117cd)) (q (w 0x113c3ff87f50ff6 0x2e260838af6939f 0x2dfe2a9836316fd 0x86a5fac53b0bb9) (w 0xc1402f4bfb838a 0x38c3c94bfd8602 0x1a7c21a85a70fda 0x2f7c40083151252))) (q (q (w 0x113c40389cf07ca 0x2f7e5608940939f 0x273e22789cf17c1 0x2e8e28b852d1745) (w 0x4525f0c31517c1 0xf945eb4bff8252 0x237656088dc97af 0x2d7a389c71317ad)) (q (w 0x1d241f289290d3e 0x2d7e22b84650ff2 0x11d2600c2110ad5 0xc2a601c3970722) (w 0x15042ec4c058726 0x113c2d089ce980f 0x273e04e85fe889f 0xaa2604cbe50965)))) (q (q (q (w 0xd3c19c4c0b8492 0x10444884c0d8756 0x303e2338b749223 0x1942608c1c70375) (w 0x17620fcc1f90c5e 0x16442bb46518b32 0x30562cc830a9827 0xc2a60bc59b0bb1)) (q (w 0x2e541854c19954e 0x65c0284c1b9356 0x122423c4c1d85c2 0x307e02a83ae8913) (w 0xeaa488c4191221 0x16142ef4c21864a 0x2e3e1b88b8e9847 0x2f12612c4f51281))) (q (q (w 0x2f0418e4c278b16 0x2f060718126863b 0xeba614c48f0bb5 0xe3c55f4c2b86c6) (w 0x30be1fc847a985b 0xeaa478c37111e1 0xefc5204c3186e2 0x2cce17f8b329483)) (q (w 0x14d45e78ae10615 0x30d61918a929867 0x171a57fc50515fd 0x89c2be490b9216) (w 0x284e1868a12986f 0x11da61cc3f308ed 0x10740884c3b87f2 0x30f634f86ea883b)))))) (q (q (q (q (q (w 0x276a61fc18f0311 0x151a620c7070bee 0x71c1564c43860a 0xec2623c547188b) (w 0xf942184c49864e 0x313606281129897 0x462627c3e5085d 0x13dc2ac40c18182)) (q (w 0x314e11e82aa98a3 0x2c1e06a83e5160d 0x315623889bf0869 0x1c01983ff0881) (w 0x3540934c578d1e 0x1a4a62cc1290f26 0x110c5af4c5b9586 0x2c9e4b68b2696bf))) (q (q (w 0x12e40948b070f25 0x1fe423187490886 0xd3c1d8805b08aa 0x113c3fb8bfd12fe) (w 0x2bd262ec7f50ffe 0xf941b18c5d08fa 0x11541a787f90756 0x1fdc5fe897f164e)) (q (w 0x201c3fa87ff089e 0x25b43b784b895eb 0x113c3fb8bfd12fe 0x19c440287f50ffe) (w 0x1dbe5af88090c66 0xbfc5afc34f1525 0x2ff44bf8af50ede 0x1fd43ff844f0fee)))) (q (q (q (w 0x17823b7c8070ff6 0x2bd629f85630ba2 0x17c62ec96d14d9 0x2a4a62fc7f50ffe) (w 0x318617f834f179e 0x2ff44bf876f18be 0x1fd43ff844f0fee 0x1fdc5fe897f1812)) (q (w 0x1dbe3fa87ff089e 0x202413c85ad0fd9 0x1f6c231874908c2 0x16a440084f71216) (w 0x11844048443100a 0x25fc604876f0fb6 0x1ffc22787f717fa 0x30cc5af4c5f8fea))) (q (q (w 0x1f6c62f8c0905fe 0x1ffc5fe897f0ede 0x1dbe22787f70fea 0x1fe40948bd90f25) (w 0x16c1f387491566 0x25cc02f834f0762 0x1dbc24184b90966 0x1fd43ff8bfd12fe)) (q (w 0x305202fc44f0fee 0x174a227c5db0a7e 0x8545a38b730b36 0x1dbe2b185690a82) (w 0x17c5fec5ef1705 0x12e4230896c98bf 0x14ec2eb4c638976 0x319634985d1095a))))) (q (q (q (q (w 0x1ffc3fa8c5f18c5 0x317e02f85eb1012 0x1ffc3fa8c0f0d25 0x319e0698af8981f) (w 0x303c5a68be5096d 0x17bc40487f118be 0x303e02f88050bd6 0xc545eb84c10f21)) (q (w 0x140463288011006 0x1fe4403856309ea 0x1a4c22b87db0a7e 0x1ffc3fa844308c2) (w 0x1d2406a8c548a03 0x1fe40a083e50f26 0x16945028be1100e 0x168c2e988010b42))) (q (q (w 0x200c2a085d506d2 0x25042b185690ede 0x12cc23e896d0a0e 0x1ffc3fa8c630a02) (w 0x176a280c7f70ff6 0x2dec3f8476f8b2e 0x20245f2805f0bda 0x28162cb85d88f23)) (q (w 0x140660785010f21 0x2b043c8c49109f1 0x1b325f0c7ff0fea 0x200c3ef8be592a6) (w 0x175c53187f9175a 0x16642d188010b4a 0x2b0424883b50fee 0x1f6c40387ff0fea)))) (q (q (q (w 0x17b45c147db87aa 0x2f8425b87db1012 0x303c2808ac10922 0x17c3fd87ff0fea) (w 0x1f6e5368ab28a03 0x17723fdc66104c5 0xe5c2b148018922 0x2bd440248038616)) (q (w 0x12e45a687f10bde 0x1184349896d077a 0x140402f87ff0fea 0x20141e48b7a9707) (w 0x17b43f885010bd6 0x25b402f8b831012 0x17ac40283c918c2 0x1ffc3fa8b831012))) (q (q (w 0x30245bdc50100be 0xf245fe88049707 0x2dec4b2805f1706 0x140628087f50ffe) (w 0x177429f8b7d0615 0x2e0e05983fc96f7 0x1ffc3fa8be70d25 0x2dea5d6c5010906)) (q (w 0x2dee24187ff0fea 0x11dc3fc83df1721 0x5143908b7b08aa 0x17b42f587f1100a) (w 0x120c25c8bad1012 0x2f86280805f0fee 0x20125adcb5b0d25 0x2d6c4048b7b0bd6))))))))) (q (q (q (q (q (q (q (q (w 0x1fd42418be106aa 0x2d6e280805f0ffe 0xc2a5bdc3bd0d25 0x106c5764be189f2) (w 0x1fd44b9830b17fb 0x2a3423b4c098ffe 0x2dcc576859718bf 0x1a3c0e48215000e)) (q (w 0xd6c1a789f70ac6 0x25cc0a28ab31812 0x201424183c90972 0x20242f685eb0fe2) (w 0x1ffc3fa8b5b175a 0x12ca5adc50100be 0x2d6c2808bad8906 0x31962cc8aec9813))) (q (q (w 0x1ffc3fa8c0f1582 0x1882607cc090a02 0xf7c3148475129a 0x1d241da8b9118b2) (w 0x12dc3c980630286 0x1fc45ad85010906 0xf6c39087f70bda 0x202460485eb100a)) (q (w 0x2b045c9805f181e 0x20242f588050906 0x1ffc3fa8c09181e 0x306223ac50100be) (w 0xef44bf83c308fe 0x11fe3ff87f5175a 0x2014310c4831549 0x11d423f88090bd6)))) (q (q (q (w 0x17e02f850116b6 0x176223ac1c90bb1 0x664289447f84a2 0x17f432081a88a03) (w 0x1d2613d88248e43 0x18023fbc2370011 0x41c2ff47ff820a 0x202624e84b2900b)) (q (w 0xac25adc38b0a65 0x6d41564b91846e 0x4c00787b89727 0x78c61f4bad9036) (w 0x8240f341e3806a 0x2eb60048bac9813 0x7aa607c1090f29 0xfea2b0c4ed0ac2))) (q (q (w 0x6340f64c3f8822 0x42440b4c5994fe 0x7b2635c80b18d3 0x4dc3b84c6d807a) (w 0x31c610482de98df 0x16d24cac0d51329 0x2842263c4c70b12 0xe341c04a11932e)) (q (w 0x149c1c8837c98e7 0x206c5d64c758a56 0x31de1e584b8975b 0x31e6109828f05c1) (w 0xb7a63dc28905b9 0x126463b4c7d841a 0xec41c78ac898ff 0x1dc0f54ac9875e))))) (q (q (q (q (w 0xce42d285109903 0x2dba275c4eb06a2 0x6325b7c1f309ee 0xd7c02944f189e2) (w 0x1772029c095033e 0x64c0c6419f8392 0x32160c081e69907 0x321e144828f1759)) (q (w 0x32262c084150b3d 0x2e72645c6f10b1d 0x1d41d84b9d8d72 0x2a1c1314c8d8662) (w 0x32464d58b8c991f 0x15da649c3c50755 0x9341214c959452 0x57c0ff89f2992f))) (q (q (w 0x326e30581d89933 0x55a4c4c2751311 0x104c6024c9d815e 0xd3464fc47b08f2) (w 0x31ce63983b09943 0x26262f385e31311 0x328e0aa815303d9 0x30462958c110a49)) (q (w 0x764652c6c70a35 0xecc65083ae994f 0x32a61bb852a9943 0x1c92655c1731441) (w 0x8ac2bd4cad83ea 0x190632085fc995f 0x75a658c5f70af5 0x8ac12f4cb38c16)))) (q (q (q (w 0x2d3e0f98b4e996b 0x32de17684cd1441 0x1ad265cc20f05b5 0x13a428e8cbb8e0e) (w 0x122e2458a6c997b 0x11e265fc0550559 0x2ba41fe4cc1891e 0x330e23d84790826)) (q (w 0xff4662c41308f1 0x9ec3ab4cc788f6 0x332e05681169993 0x2a42666c0c9022d) (w 0x2a2c5e34a91864e 0x333e5078301090e 0x12dc25d849312fd 0x334e5bd8c6299a3))) (q (q (w 0x2aaa66ac32512d9 0xd444e54aab8bc6 0x33661a789ca99af 0x113416b866b14b1) (w 0x19ae2f385e304f6 0x158a66dc4c10af1 0xe442954cdd8a0e 0x1b438d4cdf8a4e)) (q (w 0x1843964ce180ca 0xe7a670cce10f3e 0xee42ac4ce3862a 0x23e44da880c99cb) (w 0xb2c163879491f3 0x339e036862c936b 0x149a674c0e30861 0x38c57c45398a72)))))) (q (q (q (q (q (w 0x231418a83a099d7 0x1b43cc4ced9116 0x17fc3214cef908a 0x2435541a7834e) (w 0x22678c8bd001e 0x257a679c20103fa 0x33d641a800f0012 0x1e5267bc14305bd)) (q (w 0x1f8c1ce495b92b6 0x5540a981e68fc7 0x33e60b5800f0012 0x1da467dc2c90ee1) (w 0xa0c16f813519fb 0xb24162880a99ff 0x33d60098cf49a03 0xb0c64381fd0fd9))) (q (q (w 0x251a161c2830582 0x33fc16187bd03fa 0x26d64da8b0c9a07 0x2dcc682c1c50559) (w 0xb1c6828c869a0f 0xb0c3de8d031a0e 0xa3c144828319fe 0x6be0d782ac8587)) (q (w 0x33e23decd0112b5 0x1e9c31c8c878026 0x24bc15f89b099f3 0x240078682925f) (w 0x26c63d380130f4e 0x33fe2ec841f0b3d 0x18e44d84d018bba 0x28942e04d038f2e)))) (q (q (q (w 0x279c15c8d02944b 0xb0c497828704fe 0x341e00987c09a07 0x21340d581b30012) (w 0x9fc14382ad1a13 0xafc41389e7125e 0xb0e16182b91a06 0x2134004800f1a0d)) (q (w 0x341e1fb84409a07 0xaa255ac2491569 0xc544234d0b84ce 0x1c4463a4d0d909e) (w 0x6540c881e69a1f 0x14f467f8bd49a23 0x33fe35984e497ab 0x167a689c41307f5))) (q (q (w 0x6b451a4a9f953e 0x150464c4d1583da 0x6b429e85269933 0x346656085689a2f) (w 0x24c441382c11019 0x24c629a85648583 0x43a68dc3690735 0x2b141bf4d1d849e)) (q (w 0xa440044ac588f6 0x2d4c5594d1f8516 0x2eb41638b469a43 0x348e148828b050a) (w 0xb7a692c2430555 0x3492682cd231a0a 0xb1c3dc4d25942e 0xc54409469b8d36))))) (q (q (q (q (w 0x34a6260881c9a4f 0x285c4fd8d0511f1 0x23e24fdc2c311f2 0xf824fdc9fb05ba) (w 0xe5c2a3436586ca 0x176c2ec81b51a0b 0x26c41648bac9a57 0x34be061810e9a5b)) (q (w 0x14aa63ac1b518e9 0x16a42634d31836a 0x34d627985b49a67 0x1eb269bc2df125d) (w 0xb8269cc8210592 0x34142ed4d3b8522 0x34f61288d058bb2 0x34fe15682dd036a))) (q (q (w 0x7f410482011a5a 0x27ee49789fb1a6e 0xc2a69bc443096d 0x7aa6a0c3d107ae) (w 0x26c26a1c0330072 0x30126a2c20503fe 0x740224c05883e 0x183c31b401d8692)) (q (w 0x25b200ec087003a 0x702022c7a70f3a 0x3444043c1eb00aa 0xd260ca819102be) (w 0x7cc307c4f70aa9 0x10bc4d1839a9a8f 0x176460285dc9a93 0x352e24e8768980b)))) (q (q (q (w 0x1e9c3ce85690a0e 0x15244de4d4d97e2 0x118450b85d29a9f 0x353c6a6855d12da) (w 0x1e742cd8bf1182e 0x6542e94d4d8f4e 0x14242b185690baa 0x1e744b689bd08c2)) (q (w 0xb6a6a7c5490f4e 0x2a9c5604d518522 0x1e9c3ce85691aa7 0x2b042594d558a12) (w 0x35662e985991aaf 0x1e9c3ce8d55032a 0x176a6aacd4f0a12 0x353c6aa8d5b8b96))) (q (q (w 0x76a6a6cd4d1362 0x35c0b881f10c12 0x1c6c6708129062a 0x12dc3d089830f26) (w 0x1ea41a483b507b6 0x168c53185690b4a 0x1e643a18d570b32 0x1e741488295032a)) (q (w 0x169c4ad87950f4e 0x353c552879f0a12 0x1e742848d4f1ab2 0x2742304cd4d0f4e) (w 0x19642fb857d15da 0x8ac29a826113c2 0x1ebc2ec874301ae 0xa343ca895b0f42))))))) (q (q (q (q (q (q (w 0x169c2d285a104e6 0x168c3d487970ba6 0x352c2ed47938b36 0x1e4c28387a70f3a) (w 0x353430489b10b36 0x176429f86928c13 0x1e4e3ce87a70b36 0x18243c98d4f1361)) (q (w 0x1e4c6ad86088f27 0x1e4e30586a08c13 0x256e2ed84990ed1 0x26d24e8c2370555) (w 0x352e1198249136e 0x1ea26a6c3690f45 0xf641854d4f93c2 0x325664a84e29aab))) (q (q (w 0x14626acc35b0a25 0x25540ed4d5b834a 0x266622689989abb 0xeba6afc377075d) (w 0x17a26b0c3cb00ee 0x3152482c4c1120a 0x11343a64d6387ca 0x16cc3ab4d65907e)) (q (w 0x11343a54d678e96 0x11343d84d69904a 0x35b61ab85129ad7 0xb726b7c29d0f79) (w 0xa041704d7184fa 0xf726bac2011ae7 0x252a6bbc301060a 0xd7c0474d798b66)))) (q (q (q (w 0x35ee09e876886bf 0x79a6bec1fd05b5 0xd64028405580aa 0x15602a81ea80a3) (w 0x35fe17f83e712a1 0x360610a820f1361 0x360e1e483db19c1 0x3616148828b1361)) (q (w 0x15f26c3c5a90f5d 0x30f61f28c4b187a 0x36260cc819303d5 0x362e17f838111bd) (w 0x1bf26c6c29313a9 0x22d468f800f0026 0xaaa68fc2910516 0x6cc64e4d8f846a))) (q (q (w 0x250a6c8c2ab055a 0x114c4bf4d93890a 0x2acc25d4d958972 0x366603688129b2f) (w 0x132a6cdc59d0615 0x135438244cb85ea 0x1c4626a87108e0b 0x2562264c4d50991)) (q (w 0x72438a4d9d884e 0x367e09a8c7a8e2b 0x13c263cc13f18f1 0xbc461644f1807a) (w 0x21a60098868985b 0x33a21e2c3c519b9 0x127c6254ce9894e 0x32660b38c989897))))) (q (q (q (q (w 0x2f5a3efc4a10fbd 0x129c59c4bd78942 0x31861aa8c609673 0x32da5e0c4a71781) (w 0xbbc2754cb782a2 0x2f560b28bd489d7 0x1c4a6a3c5eb1a8d 0x106456447138942)) (q (w 0x327e5078c9e9593 0x2d3a0d3c14d034d 0xc246674b4f8576 0x34fe0b28d3e999f) (w 0x2d8a486c5eb1219 0x129c5c24b6385fe 0x1c2617c8708970b 0x2d9262ac49f18a9))) (q (q (w 0x128c5834da1890e 0x32ae0a58caa960f 0x35224cac4a71329 0xaf45b74d49894a) (w 0x2dc62f68b7096df 0x19da5c5c5ed1715 0x1641be46778bda 0x21a26d1c5250a4e)) (q (w 0x127c627486982d6 0x2f061648bc0989f 0x2d3a564c4671591 0x12845d24b4f8bde) (w 0x1c2617f8708974b 0xd2a6b1c49f1ac5 0x17bc5b7434b894a 0x36960e3854696df)))) (q (q (q (w 0x1ba117c655045d 0xb6a037c5f90c22 0x20d467a461193fa 0x369e1058d1899eb) (w 0x11e26d4c3771ac1 0x81c16f4dab8906 0x36be26084e49b5b 0x320a6d8c3771941)) (q (w 0xb6a277c03d09de 0x36d66438db384fa 0x1646dbc1c70381 0x1546db4db98a46) (w 0x9f46434db783ce 0xc542734dbb8502 0x16c0b681ea9b7b 0xc1c26c8da29b7f))) (q (q (w 0x9f45b94dc189aa 0x13642b24dc38502 0x5f44f94dc589ae 0x1642f94dc7830a) (w 0x71c54f893c9b93 0x28442194dcb9362 0x179c2f2831509ee 0x373616f82b89423)) (q (w 0xee46e7c1450e35 0x104c1ee84b29ba3 0xae26e9c301060a 0x37361628dcd1af6) (w 0x6ea6eac29d13b9 0x375e293852500b2 0x6ea6ecc63d02ed 0x26e42628059038a)))))) (q (q (q (q (q (w 0x13165e184fc8377 0x215a064c4230191 0x1e434144238b4e 0x12642ed44fd80f6) (w 0x256e2c5895a9373 0x1ea26edc07b1465 0xb726eec3150b62 0x7f44d8827d1af6)) (q (w 0xb146e68dd50402 0x176a15cc2b91ade 0x2352162c2dd095e 0x328a6b7c8c709ee) (w 0x33cc0078dcd8026 0x33ce0fe820102d6 0x2400780130de9 0x9f41428dd59182))) (q (q (w 0x17ca6efc19503fa 0x14726f0c00506f6 0x18bc31e4de386d2 0xcda6f3c1771bcb) (w 0x239c6dd43378602 0x8246e289fb05c2 0x33ec15c87971af6 0x37a609e877099f7)) (q (w 0x33ea05ac3df0169 0x326267dcc71027a 0x6144db8dbb050a 0x37ae67d82091b8a) (w 0x27ca6f6c3a50a49 0x36ec14081c70b62 0x79c67d8dc5136e 0x33ec2d382091bd6)))) (q (q (q (w 0x37ac2d389b49bd7 0x36041658b729bdf 0x27746a582aa9be3 0x120c2ee4d4b9bd6) (w 0x37d610a8a8e9be7 0x37ac10782151be1 0x26c26f8c2db1a96 0x37ac4da8dc30596)) (q (w 0xf942bb4dc39a96 0x150454f8c069bef 0x27746a58ae9180f 0x37ac4da82811b86) (w 0x2aca4eecdf11bde 0x51416e4d4b892e 0x36ee6ef8dba9b87 0x24007801302b1))) (q (q (w 0x8cc4344ddf89aa 0x1cf41dc888c9bd7 0x27d40ef82da9bdf 0x37e610082da9be3) (w 0x37ee3d182c9102d 0x312a6fcc2911bf1 0xb243cf4dfd81aa 0x35a440a4dff9026)) (q (w 0x1ea44f08b989c03 0x18e46964b998f42 0xeaa701c9b50f7a 0x2072606cc0d05de) (w 0x1702702c7a90592 0x11345084e0789ee 0x1ec43d0827901ae 0x277469c87430f2a))))) (q (q (q (q (w 0x37ac1554e09925e 0x383603981ec9c17 0x279a707c239054d 0x1eb2708c9dd1a8a) (w 0x171c29684f70aca 0x265c36586f70a32 0x384e3d885e50d3a 0x385615c82ab0f2d)) (q (w 0x23ea70bc92f04ce 0x32041d5871b076a 0xc3437f879f13f2 0x13dc48185c71732) (w 0xd8c29685650f5a 0x1acc362851d0a32 0x26cc4f087ab0bca 0x23ee3d482b90f2e))) (q (q (w 0xc346ee8ad30f3d 0x1e8a481c5b30f42 0x10bc62783df08f6 0x16b43d785e71206) (w 0xdfa481c5b30f42 0x15a429f8903074a 0x171c27b87ad0aca 0x278470988fb0dee)) (q (w 0x26cc02a81eb0f56 0x6740ca879913ce 0xae43cb85e50502 0x16c43d4826904e6) (w 0x16cc3d0844d0b5a 0x1563d882c30e86 0x15470b827d1b95 0x34f202ac1a30b5a)))) (q (q (q (w 0x38246ff48fb82ca 0x16a42d58e050672 0xe441cb85db0b3e 0xbfc18282fb072a) (w 0x24bc4da8cfb0a8e 0x34f62c182aa9207 0x354448185d9153e 0x2e4c47d8cf902be)) (q (w 0x26d44fd8cfb05b2 0xb0c15c8797125e 0x99c02a82a89207 0xae43cb89030b4e) (w 0x240e2f28a2480ab 0x289615c82ad0f2d 0x12ca67cc44d1895 0x310c2cf4dcb88d2))) (q (q (w 0x33fa621cd051a02 0x170448186f704b6 0x1e542f284f713c2 0x165c3d7858b1a72) (w 0x35f46968cfb1a0a 0x26d402a82db0402 0x300c2a3425b925e 0xf946fd84830bba)) (q (w 0x16bc3d0899907be 0x179413c825b0f52 0x162c3d887950bce 0x33ec68285970f5e) (w 0xb6c1008d7d1a5a 0x1e5c0da892f00aa 0x1ea212dc9b50572 0x50c3a149038b5e)))))))) (q (q (q (q (q (q (q (w 0xae43cb89fb04b6 0xae43cb82ad125e 0x34140da8a2484b7 0x804696825b0b36) (w 0x26d467d82db1afa 0x15415c8797125e 0x26660c181ec84b7 0x3402601c5f70af1)) (q (w 0x33fe6218cfb8392 0x310a696c1f50e35 0xae43cb81b50356 0x34e612d85a7144a) (w 0x38440f5802d0341 0x37ac13686831a72 0x1543d382330472 0x28940d981ab04b6))) (q (q (w 0x279c15582b90f2e 0x23aa6eec2b90f2e 0xe7c28c83b50a5a 0x1aec35a89530e0e) (w 0x16c3cf8b99062a 0x1a0c6c4850b00f6 0x8cc11c8deb1a72 0x27846ee84f51c2a)) (q (w 0x169c2d987a90f42 0x96c2f387a70b62 0x1eac0d981ab0346 0xae43cb89e7036a) (w 0x1aee12d85ad144a 0x8ec35d89dd1a71 0x1e5c12d8e150466 0x2e7c3b4425b8572)))) (q (q (q (w 0x1aec02a825b05ba 0x278427b84e480ab 0x1aee18a879e84b7 0x2896147814305c1) (w 0x9e422680d711fd 0x2e66115826091ff 0x2e7e3ac84a30e85 0x4c3a34d398906)) (q (w 0x1d74004875d001e 0x3c00486fc9bbb 0x5526fdc8b50026 0x1f326ffc0130012) (w 0x2214009800f0012 0x221c0b888129c0b 0x13a447481da9c13 0x1f34260831500ca))) (q (q (w 0xeac355894b02e2 0x1ee42d085a50d52 0x21c42d385a30d36 0x2c0f785350e2a) (w 0xbc400a801105de 0x5400b85d90fea 0x1e1234dc00b0022 0x1fbc02f46ab82e2)) (q (w 0x1fd6084877e8fdf 0xae40d28ca51265 0x157434985d291d3 0x1a6c2ec84d90a7e) (w 0x1a6e16d8219136e 0x5c42bc86e503ad 0x2eb4354822b0982 0x69415c85a70b46))))) (q (q (q (q (w 0x296c6fd82af12be 0x245b98cf102aa 0x21a40b58013001e 0x136c2c9859b1bbe) (w 0x28f44db869b0b16 0x1a6e16d820f03de 0x323a372c4c11149 0x348c67a8d5b02e2)) (q (w 0x302426082af168e 0x54c354815501ae 0x37740b58cf10fa2 0x4c0048dfb175a) (w 0x14d42a0800f10d2 0xa2c13984d90a5a 0x1a6c1488293050a 0x17642d185a50b42))) (q (q (w 0x97a34dc69b0b9a 0x13040b88d5b150e 0x2e0251ec22b058e 0xd0427f8387080e) (w 0x13a428e857d0af2 0x13040d28a3d09ca 0x17dc32e86cb0d72 0x5c4115825f0cb2)) (q (w 0x34c3ab4a87858e 0x4244554b4781c6 0x69440f4b81907a 0x2436b4c099016) (w 0x32d2647c00f0026 0x7040f44ca58572 0x1da265ac005006a 0x128c3cf4d238212)))) (q (q (q (w 0x348c3b94e118942 0x385665a818c9c27 0x1d343cb80d5105d 0x1d2c06a88149c2f) (w 0x34c3af4e19968e 0x4243ea4e1b82e2 0x12643c1896c9c3b 0x388600780169c3f)) (q (w 0x3c00980090d51 0x5436b4e239162 0x25b4712c00b0022 0x33c2714c4991c4f) (w 0x18438c4cf18026 0x1840b889f09c57 0x1c9441b879701a6 0x4f43b94e2d8e9a))) (q (q (w 0x32ce65986329c5f 0x38c641281711191 0x15a2719c1090f5d 0x1b41d04e35879a) (w 0x38c1314e37862a 0x7cc36e8d469c73 0x8a611482648dbb 0x13ea71dc4d30c6d)) (q (w 0xd1e2e185c1068e 0x13ee0f880610cdd 0x152657c3e5195d 0xb2c02a4e3d857e) (w 0x2244614877c9c7f 0xc541b488c29853 0x214a720c39f073a 0x230a721caad11ae)))))) (q (q (q (q (q (w 0x76c499881f02e2 0x391e0ca821c9c8b 0x39262f785ed11a5 0x1df424b885f07cd) (w 0x872725c459112a 0x876048808d032e 0x39363af812d0f51 0x36b25b5c27716d5)) (q (w 0xa547024e4f828a 0x106c2344e51851a 0x2b2e0b28aca8837 0x1df24dcc9b90ef9) (w 0x5fc0f54e53822a 0x395603087a082ff 0x5ea72bc1a903ad 0x5ee0eb81d90046))) (q (q (w 0x224272cc02702f1 0x18ec0bd4e5b8212 0x37ac154417b8bfa 0x30ae02d8c2a8c77) (w 0x146272ec0771305 0x1ec51a4e5f8d96 0x3444605829a9cc3 0x398e1bb8b1c8537)) (q (w 0x399610281ff0fa1 0x2562733c07b1295 0x12ea734c98306ee 0xde47334e6b8796) (w 0xc2c1a78c0d1232 0x399e42f889516c6 0x12ec25b84931a81 0x39be5ae83e71cdb)))) (q (q (q (w 0x4a4097872f0efa 0x4b43ab885f112a 0x39ce0fb8ce49ce3 0x250a73ac05b03d5) (w 0x1df473bc485027a 0xb7a73cc85f112a 0x93c08c4e7b826a 0x39f61de8b628233)) (q (w 0x39fe0a183e71545 0xb72740c13d05bd 0x39e444841198232 0x37c2f84e798212) (w 0x3a161de83e69d07 0x1272743c249136d 0x3a262a085dd1772 0x43a72dc48f1cb5))) (q (q (w 0x396c08a4e8b8176 0x3a363d0882f026e 0x1552641c0351905 0x3a343be4a5d94ba) (w 0x1f440c98db69d1b 0x225474485351a32 0x64e24c85dd10be 0x3a2615c82a11629)) (q (w 0x30ec4bf8e670965 0x3a244c189590b52 0x164c2ca889f0bda 0x217c44a84990bb6) (w 0x1e8470c881504ea 0x20bc4238e8d0eae 0xe541f34e678efa 0x29e606f8a789d13))))) (q (q (q (q (w 0x1642746c97f0965 0x119425b4591880e 0x3a3e15c8b6b113e 0x1f444dc859d1581) (w 0x11940ff8205097a 0x17b42f7889f1136 0x4dc4b489831d1e 0x211c40a885f112a)) (q (w 0x4dc4b444bd83de 0x217c44a89831373 0x42423b88909d1f 0x1c342fb857b07be) (w 0x8ac2ed858b0572 0x64a748c815113a 0x227c44d859b0b32 0x176c74885ed0bde))) (q (q (w 0x3a3c25e882f108e 0x1df473387a1105e 0x12f62c185da8327 0x20bc1158e671139) (w 0x29ec4484e8f902a 0x2e6432c85f70212 0x386413a8e67113a 0x20bc15c81930eae)) (q (w 0x3a3c3d08847102a 0x196624189588327 0x1df253dc5071a31 0x1e8441781931cb6) (w 0x64e42387a11ce2 0x396e5e9845b096d 0x12dc25c841d1a81 0x12e422e8d409ccf)))) (q (q (q (w 0x19b42e04e8f896e 0x3a4630784f70a5a 0x462749c4990ef9 0x8043e8877d027a) (w 0xa244ea4e9583fa 0x64c7498e949d2f 0x3a5612885da9d27 0xd260ce89310691)) (q (w 0x1df2498c5eb1c0d 0x64c74982df027a 0x2a6654c88908327 0x1f4273cce790f41) (w 0x29446504e9397e2 0x13a41a084fe94a3 0xe5c1854e9989ca 0x9921cbc56713ee))) (q (q (w 0x32da74dc1dd023e 0x4142f84e9d82de 0x3a0a750c5fd1d3f 0xa2c16e4e8381b2) (w 0x3a9634989509d47 0x25fc753c6930975 0x1a4a754c493092e 0x3aae25c84bb092e)) (q (w 0x16462bc85910af9 0x180c31a86f30986 0x273c58a46358bfa 0x351c21d8936939f) (w 0x196c49b443b82e2 0x3ab603385fe8cb7 0xada757c2a1105d 0x1f3c449815b0cca))))))) (q (q (q (q (q (q (w 0x14d42b342b7859a 0x226c39783db0ccb 0x3ac60f781f303e2 0x226c397813b17a5) (w 0x217c44a81f303e2 0x226c0948bd29d67 0x19a436c8e9105ae 0x75c324864511e6)) (q (w 0x22742ed85951d66 0x217c44a822b053e 0x12640b885ed0572 0x10ec44d46458efa) (w 0x10ee2ee852d0a6a 0x69452181250f41 0x25e4319843b1132 0x191449b865d0cc2))) (q (q (w 0xae40b8877d0932 0x2c8416b41258bda 0x195c4fc86690aae 0x3a0c3d0443b8cba) (w 0x226c21d82610bfa 0x3ac42ee852d0a6a 0x1f3c449885d1132 0x191624c85ed0572)) (q (w 0x1cbc590c3db16b1 0x196c0f981f11136 0x1f3c42e89ce8cb7 0x23cc1a349cf8572) (w 0x11e41b1851b0d92 0x2bb42ee858b0a5a 0x17721a3c49912b2 0x38643d04e918932)))) (q (q (q (w 0x11a275ac1371d63 0x12dc1ca83e7083a 0x98475a84b915be 0xd1c748852d0876) (w 0x4942f6885f112a 0xae444f8499034a 0x7cc1a3443b902a 0x180c36189cf0876)) (q (w 0x69432d816f0c6e 0x1df424c8eaf0c8a 0x211c4d485ed024a 0x20bc15c87cf1126) (w 0x227c0c987f9102a 0xd1e0a28c76824b 0x4921cbc419072d 0x3a242ee4125856e))) (q (q (w 0x120c25c84b70877 0x196e1e485688c8b 0x1e842c981091851 0x119409b84b69353) (w 0x319475949cf8932 0x4b458a898912b2 0x12644e787571c32 0x8ac3d082b90efa)) (q (w 0x4dc4a14989902a 0x4243be88910932 0x364a4a1c85f112a 0x1cbc3be88910276) (w 0x4b457c80610212 0x217c44a87571c32 0x178c4a188150456 0x1d5a4c4c7a11312))))) (q (q (q (q (w 0x22744c482751286 0x205441787a11352 0x211c09281930ff2 0x64e4b684b6824b) (w 0x4964178e790249 0x14a24a1c92b03b1 0x2ef24c4c1c50392 0x150e2b385690a86)) (q (w 0x150c1e9c3d31aa9 0x2ef62ae85d89353 0xd22614c90f1121 0x13042be4349840a) (w 0x243c54c8ba69aab 0x5942cd8d04921f 0x39e61ec8a969533 0x17042e3840b0b1d))) (q (q (w 0x395672a872e8b1f 0xe1c5d8cbb10a65 0x14ca744cd5b0a3a 0xf642b44eaf870e) (w 0x39e45d74eb38a06 0x1c34383851c975f 0x1b0c74c4eb58982 0x2d6275cc6031d6f)) (q (w 0xae43064b59890a 0x14d429d83dc9d77 0x25a425c8adf1cde 0x1d5c24c81370bba) (w 0x225416b827b0efa 0x3af62f682b910be 0x2bb2614cc290f41 0x226c27b82cf15a2)))) (q (q (q (w 0x183437b8897121e 0x227c2f6882f0572 0x19a475e87a1108e 0xae42d88c290c1a) (w 0x49444f88470bda 0x29ac44b490f905e 0x226461484830b62 0xae42d6889d121e)) (q (w 0x227c2f68125105e 0x142c185490f908e 0x2b462418ba694d7 0x243e09285a7121d) (w 0x17b427b87eb0c1d 0x2a061b48a808fd7 0x37cc614c959121d 0x19c447986769d7f))) (q (q (w 0x3b0628b86cf0d92 0x30341f383630eae 0x22541e48aa50886 0x1ecc5f54ec390be) (w 0x22642608ec308ee 0x20bc15c85350a7e 0x3afc296889f108e 0x225c2d6889d0906)) (q (w 0x1ece0928c290b62 0x7dc30786071d79 0x12ca303cda90e5e 0x2bb45398479074a) (w 0x181c2a381650dbe 0x120c296889f12e6 0x225c3d989831136 0x49441785ad0b62)))))) (q (q (q (q (q (w 0x3afc48785e3108e 0x30ac28d46079852 0x25a409b877c8dbf 0x225436e827b0eae) (w 0x225a36ec2b910be 0x49441786dd0b62 0x14b444f890f0bc6 0x211c3d9889b1d7e)) (q (w 0x243c4c186070ff2 0x12da303c1250b4e 0xf5c4b646dd8d26 0x1fe60a08e8e8f67) (w 0x181c487ce710f41 0x9dc3b84607908e 0x8c632a82309853 0x18da32ac1f114a5))) (q (q (w 0x141471a4c2b900a 0x49c49581dc9b53 0x38d603d81ea9257 0x10d2747c0030c2d) (w 0x17a75ec2e705d6 0x16c0b681d303d6 0x28c1184ebf83de 0x1e453f4231829e)) (q (w 0x436034810c94ff 0x18b2761c1b51c19 0x3b163cc805f19de 0x1dea763c07b03d9) (w 0x19c4024ec999ce 0x3b36031862c9d97 0xf3428482170ad1 0x36666cc87949d9f)))) (q (q (q (w 0x1d2651d87490e95 0x2ac651d8ab10e9d 0x109c70c80d70e85 0x14e60d885389da3) (w 0x354769c06d024d 0x80c0be81ea9dab 0x5ac0078dfe9daf 0x267e0b8899e9bff)) (q (w 0x233a76cc2770f19 0x1ce276dc8d30a6a 0xab276ec73b0a6a 0x3b7e121800d037e) (w 0x1c8a678c8bd19e1 0x2efa770c73f04ee 0x34025dfc0590a46 0x37fc1584ee3988a))) (q (q (w 0x3945104ee590d2 0x1fd43b94ee781ba 0x5c46ae8ce29dd3 0x3bae08487729abb) (w 0x2124776c1090f31 0x3bc608487309ddf 0x3bce41987bb0569 0x209a77ac1091091)) (q (w 0xa7415a4eef9dde 0x3be619f831e9def 0x3bee44987cf0569 0x388600480131c41) (w 0x257a77ec24d10d1 0x4244564eff8212 0x28fe51f88ce9e03 0x3bde3db88191ded))))) (q (q (q (q (w 0xa7445b87e10569 0x3c1606f8ea09e07 0x2daa783c1091de5 0x36a2784c5ed03e6) (w 0x286c1324da9842e 0x2c2e58585d89437 0x1a0a785c04b01f5 0x36f2786c0eb01ce)) (q (w 0x108407e4dbd82e2 0xc542744f0f8832 0x4400a86a89e23 0x30a6614878c9e27) (w 0x3c564098277111d 0x177278bc3150f09 0x4c3564f19891e 0x170278dc00f0012))) (q (q (w 0x42c2ff4f1d94c2 0x3c7e11382648217 0x11bc790ca1d0af9 0x3c9608488269e47) (w 0x2d22793cb2d1495 0x46c6254f298a7e 0x33d408489b08237 0x3cb60e28dfe9e57)) (q (w 0x5c46d74f2f8332 0x310c10a88689e63 0x4a45894f3392fa 0x3cde084879e9e6b) (w 0x3ce6465869b119d 0x20dc41d8e07107d 0x3cf60b28d049e77 0x1eb279fc1f50e31)))) (q (q (q (w 0x6944654d2d9a5a 0x59410f4f419076 0x38cc41e4f4382c2 0x20b403687969c67) (w 0x32b6656883a9e8b 0x3d1e44581f50e59 0x1dcc3fac7f50ed1 0x3d2e26c8dd69e93)) (q (w 0x20fa79fcf3f0f11 0x243ea4f4d9e02 0x20ea7a7c013001e 0x22e478d4f518212) (w 0x3d4e18a88c49e37 0x22a2778cef10e49 0x3d3a7aac83b0212 0x4244404f4f9146))) (q (q (w 0x21227acc82d1eaf 0xae43b94f259e4a 0x388639a8e209eb7 0x253a7aec13905c1) (w 0x1e0c6474f5f8502 0x3d8610682e2991f 0x3b227b1c3771821 0xc544ca4ec99c7e)) (q (w 0x301e0b28c069ecb 0x292c6ebc5351bad 0x382a7b3c5b1180e 0x25f434d8f69980e) (w 0xaac6678b829ed7 0x3ba25c1c48f08ee 0xb640874f6d822e 0x49c0308ef09edf)))))))))) (q (q (q (q (q (q (w 0x20b479b88809de3 0x3dc60dc852a9e6f 0x21a27b9c1091149 0x37d47b54f7592fa) (w 0x1b47ab8f449ed7 0x34127abce3f024e 0x13dc485447588ea 0x2af417889189eef)) (q (w 0x105423b4abd865e 0x9127bcc5db0b3e 0x3ddc3c24f7b849a 0x87a7bec78d0f12) (w 0x1a7c6254f7f8392 0x3e0e27b891c9f03 0xddc2d98de11821 0x7347214de18b62))) (q (q (w 0x38ee0a58e3a9c87 0x24ca768c2551da1 0x129467149338572 0x12862508d1a99c7) (w 0x301a68dc5ef1ce5 0xbec5b14e738d36 0x237618388dc96c7 0x35fa599c2fb1665)) (q (w 0x129471b4d7f85f2 0x24962f789249c6f 0x39f2307c5eb0c1d 0xaf44ff4e7d85f6) (w 0x27ce6e289f293ff 0x13127c2c4910bb5 0x10446e944c5899e 0x2fde0a68bf69ba7)))) (q (q (q (w 0x29ea675c4a719d5 0x4cc7374a7b8602 0x12962528ed49cdf 0x267a32ac2bd0ca9) (w 0x4bc27d499f858e 0x3b561638f0889f7 0x12225d8c4d11761 0x371449d4489941e)) (q (w 0x391615c8e449277 0x2daa720c49f1c81 0x59c2a14b6b8576 0x26a60b389a88a87) (w 0x286a673c4a919cd 0xb2c74d4a1b858e 0x760a6801c9d37 0x35fa46ec2fb11b9))) (q (q (w 0xb2471c4d7f8606 0x2e6615c8b989c73 0x2cf2492c2bd1249 0x16547c24b3d8592) (w 0x29ee17c8a7a8b2b 0x1952252c2cb0949 0x9f46f846558bda 0x127e24f8c3c9be3)) (q (w 0xe5a5b5c5ed16d5 0x8444d443979b8a 0x30f61658ce69353 0xaaa673c2c71ab9) (w 0x1364434426f84de 0x27d64fa85270552 0xff4209830517d1 0x183c4544be9958a))))) (q (q (q (q (w 0x3c260e38dfe9abb 0x366e2ed8a6d1b35 0x9c27c3c1691356 0x3d0c6d94f8982da) (w 0x3e3614082dc9f17 0x183a6b9c2131ae5 0x1a1c6714a85950a 0x1845ec4f8f8ab2)) (q (w 0x1d025ecc7190e82 0x1aec3d44f91889a 0x1cfc22687168d77 0x71c7998a8e9f27) (w 0x25f415682ab1e12 0x3cce5e68a8f9a02 0x5140a18bd90ef9 0x35ec71f8129027a))) (q (q (w 0x11a27cac2dd17b3 0x20ba7cbc4bb1682 0x4ac3ac4f999aca 0x1c627cdc7a30e62) (w 0xf9c25d4f9d8256 0x3e767ce87409f3f 0x12dc7d0c45d17a5 0x3e9618a88a49f47)) (q (w 0x33fc29e8f090c75 0x323a7d3c97d1a02 0x162c2ed8fa98932 0x33d422682b91202) (w 0x3eae6ea87d11bba 0x3eb625b8a730bb5 0x25b44b2897f16bd 0x11d27d7c4910906)))) (q (q (q (w 0x12442cf8fab17aa 0xa0c16f8fa71f5a 0x35c47ca82730502 0x3ea47d64f9597b2) (w 0x3e546b88f5f11ce 0x2b765ec8add17b2 0x2d7e25d8b5f1f2d 0x2d7a5ecc3b919c5)) (q (w 0x3af442e4adb95b6 0x3af624184b896bf 0x23f256ec5ad15b9 0x26ca37dc60f0df6) (w 0x8e40ab4f9582fa 0x27d60da89f49f57 0x3ec646281f50e6d 0x96e3d6825b0f51))) (q (q (w 0x14a47d9c1e1075d 0x3ed66b88c8e8a53 0x22b25a6cadd1699 0x2d326aec8a51aba) (w 0xa047d34b4d8b66 0x2d3416f8d7105ba 0x25f47b44b4d95d2 0x2d345748f699bea)) (q (w 0x2a3e6d98a8e969b 0x25f40fe82011c15 0x3e52547ca8f169a 0x2a3c5ea89f50402) (w 0x36d24facb4d1496 0x2a3e6fa82091932 0xeca4fac5ad13e9 0xbbc00882f100fa)))))) (q (q (q (q (q (w 0x167c23a4b4d8016 0x1fbc2d98adc9b6b 0x3e743b44add93ea 0x2a160f78a849c17) (w 0x79a7cec58b05b6 0x3e9e0be8087810e 0x1bea7c8cf910ef9 0x4f47ad46fb8a5a)) (q (w 0x23f41398f9c9eb7 0x27e47be878d0f0a 0x4f438785e911e6 0x27d47ad813d0f12) (w 0x3d6c7c8878c9eb7 0x3dda7adc13d0286 0x8041704f7d9626 0x33d415c8f7c9f23))) (q (q (w 0x3df64d38d711aea 0xa0c17081ef1239 0x113425d8ddd076a 0xae427b8f7d0886) (w 0x33d43e88dd51c46 0x35c44d38d751e36 0xa0e56e89f51eb6 0x1e8a48ec16d1469)) (q (w 0x4f43c449f59a46 0xa0e2d982829aeb 0x2b741048dc5151d 0x12643b942838506) (w 0x3d6e24c8fac95bb 0x3df62ee83951565 0x12e416f87150bb9 0x16c41414f9d8932)))) (q (q (q (w 0x3c400a8d908507 0x3eb610382e29b23 0x37fa6c8cd431b21 0x9ec5b74fb78356) (w 0x3eee6258d6e9f73 0x3ef6346870b0f81 0x5522efcda50bbd 0x3efe15682ab0472)) (q (w 0x11dc7e0c48f0f11 0x3f1646883f91f87 0x383a26fc4df0b1d 0x5f4009458f836a) (w 0x3f2618a888c9f8f 0x27fe15e8b0913fd 0x3552584c059183d 0xbc40ab4c1f87ca))) (q (q (w 0x163c0da82b10a56 0x215448288509aab 0x3f244634fcb909e 0xc2a7e4cc4b0866) (w 0x4243414ae795ce 0x301c6eb4fcd92be 0xc1c1c888ea9f9f 0x3f4654983ab05fe)) (q (w 0x79a55bc27b156d 0x3efa7e9c20502fa 0x34344224fd58d1a 0x3f6652083aa9faf) (w 0x43a7edc3a506f9 0x13046f14fdd8252 0xec27efc8451bc7 0x9cc7c44fe1879a))))) (q (q (q (q (w 0x3f8e1868fe09f13 0xec4046835316c1 0xd4e1e680710be6 0x3f963d584a71131) (w 0x38443d184a91101 0x3f9e0ca82249c23 0x4a409b866b0e85 0x9ec49c4fe9894e)) (q (w 0x37cc3a184430a5a 0x17742c586fa9273 0x2a0c30746fb8bb6 0x11dc6968f8b1912) (w 0x1b1432c86d9068e 0x2c65083630a3a 0x169c4f7898313ae 0x16c43d484c10c96))) (q (q (w 0x6943d685ad0f5e 0x37847f2864b0f2e 0x32264c184a70e22 0x2b9c32c8bfd1549) (w 0x275c00583c91522 0x4f47ce4feb9306 0x32247f6c77d1f3b 0x37842d885a71fd6)) (q (w 0x1bea644c9830e22 0x3fa47f5caa30886 0x1eb40f986590ed2 0x260c4f789d70016) (w 0x19dc3a14fe9894e 0x19c4479844307ce 0x1b3c3648aa50252 0x2b9c28e86591682)))) (q (q (w 0x2c741e48a9106c6 0x1ea40d284c11fd2 0x181c25387970f5e 0x37847f28c89086e) (w 0x27bc4eb800b0bce 0x25cc2d887110b4e 0x1b3e32589830b5a 0x1eb469686590df5)) (w 0x1913 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1805979736741134342),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(14,370243832365260899336543630073174924861454),(34,14832697374),(40,941344690761965702),(41,8597119583838906024081),(42,516126),(47,95663820357678),(55,193138595101796551330933891078),(67,8633913992795529773222),(84,534854176828936409132123234440),(90,801723206977347667),(96,990909026748571795),(100,1103480874954039442),(129,66495642990274712118476856),(133,14942272563558670942214),(134,222853085791537283609869303823),(140,990898033041604765),(141,103367400738063698075328543),(146,117660227911766),(164,80273610948643),(169,873790146729820294),(170,873792345753075846),(171,873796743799586950),(172,124804368777350),(173,26911473698),(174,873797843311214726),(181,107214464712872),(187,1324087980348203014),(188,1324114368627269638),(189,6125540270296251815459789973307426),(191,792729753027199111),(196,819750800968704134),(197,1035925232752582790),(198,1035927981128999046),(201,1026939475719635104),(207,14765400237),(211,2435231451799701569542),(212,163834346553387),(215,12550774923),(221,73450951463264431780536494),(222,1053944579064430763),(223,1053937981860438154),(224,1053944578930204810),(225,1053944579064422538),(241,100067437764751),(252,4132521059414798778384),(270,594274090083935937877033230478),(272,1080969475564880016),(273,8634112159971199967296),(276,93694038682141518159069203),(279,19949416089176351397003270),(280,513446645296685062),(286,8965991420966902775942),(287,837771247731761298),(288,1089973376620331187),(289,1089971177462849682),(290,1089973376486105234),(291,1089973376620322962),(301,886438216995910086038189817886),(311,12550856855),(321,1116998822741934174),(333,74960485208106160188899480),(346,6711361570),(347,14362878038),(348,516155),(352,105565600006207),(353,12416393279),(354,134154445922488),(379,14942313105852063088706),(398,30226318681666765529038854),(399,12027736546106405347334),(400,12027736550504451858438),(410,963883583378350214),(411,1035945026109628550),(412,69521130771167260737863874),(419,120960172171409),(420,1085469777194246313),(421,284758853980834210783664201807),(425,596756620066319930320139411590),(431,8597119597583875055758),(434,2028466291749516073564784185065478),(437,1486237360290627659),(438,1783483732595408971),(442,1085496717980950733),(446,981897982156300426),(447,1053955576194228362),(448,1053962173263995018),(450,12322848430735546228806),(459,8892326058356624605360),(477,247613398288011824690650169360),(480,8412670175645416308881),(482,1121528814205788361),(489,8892357580805304238225),(496,247615514129579597174357114886),(499,1026940025743884441),(502,12470512453668838203410),(509,981902380739747986),(510,1089988771796639890),(511,1089990970819895442),(512,1089990970954113170),(525,9150688561780017922200),(526,990911229328621725),(529,105565398171712),(539,12885680192),(541,8412706208840616001689),(551,75264524669132664907301058),(559,9187505488733100589209),(563,1026942225639678146),(570,134156526633137),(575,15839207605),(580,1026941125121343645),(581,16175030477),(582,134156593627341),(590,1026942224498704541),(591,34760233285634986286137366),(592,12322906976431257542726),(594,86441406191725022686732313),(606,16309256371),(609,194620672491619),(610,540489686490611746),(611,5030641767175432444328564204421298),(612,1859799),(613,16242262243),(623,930969599633459168234279731234),(629,8597119600884155211944),(631,128106460790951),(632,109413622153383),(636,14765727957),(637,316941062212147251161759662097),(638,932341339932188702),(639,1621361844068098120),(640,1117024664621220017),(646,1117024664621465800),(647,1117024664621465768),(648,1117020816129196200),(649,1117024664621220008),(660,71335294263840300300902575),(664,490950640211165218),(665,200118633341004),(668,1085496717980688557),(673,75264524556531677361733805),(675,1080994218401956012),(688,8892380109248801398926),(706,136355885244595),(711,1058448729051619475),(712,13726043988680449474610),(714,1990869),(719,1117027414004367540),(751,9003092100538456178859),(756,233105055793214),(760,1751936541212688390),(761,8486466158039661658246),(762,1769950939722170374),(763,3416435),(764,1787965338231652358),(765,1058448728514674830),(766,26039058466),(767,1823994135250616326),(768,1842008533760098310),(769,27448344610),(770,4340945713076962873257666510241806),(771,117660630597718),(772,136905372303390),(773,3547439),(774,227057741840446),(775,13577348635934797389872),(776,9150454355355390812312),(777,3547409),(780,3318037),(781,3449113),(782,3514649),(783,3547417),(784,132505849757903),(785,3383583),(789,3514655),(790,38689094494794762149871630),(791,26374602786),(792,26643038242),(793,237503102304318),(794,916111901088998416896095567906),(795,27112800290),(796,12550791341),(797,8412557571358731878568),(800,20066369570),(802,1026941124584145049),(805,117659421892654),(807,20106865603576428544311360690059599886),(808,16712040661),(810,96718529974000387191210001),(811,3383607),(812,14832812127),(813,132506722099376),(816,3547447),(818,132506923434160),(819,80273610948675),(821,2454451367624075745539355601797145),(822,15839494261),(823,2596381181641910286021285139103758),(824,3547457),(825,3187015),(826,247613398103517356855681761286),(827,62480206769714182103696266515259326489),(828,129757674537154),(829,15052993570294320398402),(830,3318087),(831,80273610948709),(833,80273610948638),(835,3023183),(838,12550791307),(839,7674777888649368436870),(841,1121521666105114818),(842,1526756559844163590),(843,129207382008015),(845,16712081601),(847,3514711),(850,3416411),(851,3514715),(852,1035908187906162790),(853,1035913679893553191),(854,1080944184179867760),(857,3383655),(859,2941263),(860,3481959),(861,1035941169831927838),(866,3383659),(867,2973999),(869,3481963),(871,542282421601358992885467373663),(873,91277699689437103546294314),(875,85771705991302),(878,9187505490382368030880),(879,109415461452963107158966287),(881,3383667),(882,8486484121854260568154),(883,35063092006408789468790858),(890,1116972981198831736),(893,8117112390116434444336),(894,1053922586415644778),(897,15705358563),(898,2040035),(899,3416427),(900,73148904475794366233428169),(901,12550856851),(902,228707009282110),(903,230906032537662),(904,1859767),(905,316947410474810426097557692478),(906,130307833077937),(911,911181903773496907051444265040),(912,477436539975327778),(931,684627416971264024),(932,1116992773347090489),(950,4722762847470307696671),(951,16309256373),(968,1777877),(969,2810159),(985,1026942225102684305),(986,4340945744509329376183600873127950),(988,819735405792378934),(990,12483739711),(992,864771402066083904),(995,122408203798455938494070850),(996,2454458798286921186300601679102022),(998,927821796849270862),(1000,963869287847886934),(1002,981864992377716826),(1003,14765744341),(1005,8892357585203887792322),(1007,100949254004974105169363023),(1009,12802463769505168965646),(1011,119858445148206),(1013,931042135182645058132356423745),(1015,102266259095598),(1018,14631010363),(1019,73450656099157882072006791),(1020,1026941674339901585),(1021,15975159621799385546774),(1022,14765744203),(1023,15089733922307694649350),(1024,1933525),(1025,596757225045801650684908077250),(1026,14942272563556993196038),(1028,8412688189493700214941),(1076,1026919683100868776),(1131,864786795631353905),(1132,196819561537603),(1133,196819561537571),(1134,1085496718383546573),(1135,113813011112078),(1136,133605428519125),(1137,91276186993368266130579473),(1138,1035947773545725983),(1139,132504104575136),(1140,32644945066125572801159182),(1141,74962293209726508034818248),(1142,1116994970223075359),(1143,783720353071489158),(1144,1058459725644046478),(1145,3449209),(1146,13909421554458692288560),(1147,96718234961208694821617681),(1148,105565331505215),(1149,131957100322997),(1150,13872496542763753201752),(1151,316949223900415307494430392345),(1152,38690090862203211029659704),(1153,14429241374),(1154,316947410622438425180156444710),(1155,131956026589296),(1156,8486150848330982481935),(1157,38690090808160015501213752),(1158,36574286196931022201487422),(1159,117653516066849),(1160,1058466323519676623),(1161,129205167079599),(1162,15839617219),(1163,1026940026280878283),(1164,68916778559838786648817806),(1165,1058448728581857422),(1166,8633913992243559088167),(1167,120960977592459),(1168,3547423),(1169,1531947),(1170,11806425149669892284448),(1171,16308986003),(1172,235304079048766),(1173,1906700021514556485133593624100878),(1174,114363101405199),(1175,12886392895),(1176,13872496542763753201720),(1177,11142315338119512449038),(1178,113812742217870),(1179,11437526296992653131814),(1180,36392018043868526466828016306199330846),(1181,72846340956976084891861126),(1182,16375980203),(1183,121508920508480),(1184,132506923630800),(1185,10588710347877613125646),(1186,132506923581642),(1187,869297544836251801),(1188,132505648357536),(1189,963850593868234838),(1190,3481935),(1191,1085473625417785504),(1192,132505648308384),(1193,3514703),(1194,2744623),(1195,3449143),(1196,14631485535),(1197,958494),(1198,12953297044),(1199,837749804301860922),(1200,8412710713539755106498),(1201,1026942225102790850),(1202,1026939476189397152),(1203,14765744211),(1204,1026934527514378393),(1205,252563344724350999822212415494),(1206,125359158264002),(1207,120959232483488),(1208,120960977592525),(1209,14698537165),(1210,981872689965383758),(1211,125359023997088),(1212,3481903),(1213,2089323417430697127716597451071502),(1214,229),(1215,1026937277300465858),(1216,954878032853188672),(1217,14362984543),(1218,8855306449626147848336),(1219,14765744323),(1220,129206173704365),(1221,2810167),(1222,10588710352276196474902),(1223,1876188),(1224,3449175),(1225,2810143),(1226,217903743633626957657296543758),(1227,3383639),(1228,824254950485901447),(1229,2547999),(1230,166584602312766),(1231,38689426680315922522431502),(1232,12654745684133082873870),(1233,2810191),(1234,1053905541636317214),(1235,106114617548960),(1236,9187564032778806075537),(1237,1026942225773822146),(1238,819743103379947574),(1239,120960977485984),(1240,98967590600734),(1241,1058448728581857446),(1242,12215238719),(1243,132504104665263),(1244,1026934527514353817),(1245,3383631),(1246,121510061539358),(1247,2842967),(1248,136352327802910),(1249,968388282987126926),(1250,1117010363989803073),(1251,132505983918158),(1252,136352327802993),(1253,1035945575462789254),(1254,2744607),(1255,16711393433),(1256,16308986037),(1257,1085489020191482032),(1258,12953518233),(1259,15369683039),(1260,68916594074383651178070176),(1261,111838994747974886638837858),(1262,16174817343),(1263,16309387477),(1264,1089999759597133854),(1265,14362894431),(1266,8929260079443331440723),(1267,12886327359),(1268,136354072559711),(1269,13208413754460270542886),(1270,136353267253343),(1271,136353804124255),(1272,232747236229651964539936358414),(1273,9150670557827942449320),(1274,119857236893726),(1275,132505715417264),(1276,3481969),(1277,102816552321087),(1278,1116994424628682904),(1279,38689094508318756245340177),(1280,972895730300797011),(1281,3449203),(1282,16309387445),(1283,118761685803158),(1284,8486484158686758821927),(1285,12550750259),(1286,12549775403),(1287,1794243),(1288,2454451367623817491130021256298518),(1289,113808983597127),(1290,7651246166),(1291,12550873269),(1292,153521491862228812826698629134),(1293,16624574905800796888285198),(1294,1531955),(1295,9150454355355659141272),(1296,450396248902615046),(1297,113643749955256794804297784),(1298,106114684625049),(1299,91277847263391892178780174),(1300,3039591),(1301,9150639008432972570679),(1302,16711041110),(1303,8053997654),(1304,7651115062),(1305,936862532081139847),(1306,8633913992245169733770),(1307,264948790594866604011866636302),(1308,12550594707),(1309,1116976274834137143),(1310,284758853980834193189330411567),(1311,9150639005139001606187),(1312,8892357580805304344770),(1313,91277699838055891182370830),(1314,113257751429198),(1315,14161502355),(1316,13208332681418425950255),(1317,16242229475),(1318,129207783759915),(1319,1058466322848465038),(1320,581900735574761486513669161099),(1321,792320315233275877971072516128),(1322,121510733398094),(1323,120410617790542),(1324,113643491664804369251631160),(1325,132506923581610),(1326,13577380163331547791408),(1327,14765629643),(1328,1802357),(1329,134156593750236),(1330,864757652734271518),(1331,1116999922856960055),(1332,13651108582383788974135),(1333,72846377841457033391915177),(1334,16175038669),(1335,8412701701392228221122),(1336,120410953302163),(1337,1117027414004408500),(1338,14698561693),(1339,14765433011),(1340,3689646082556168495127),(1341,1121528813668868272),(1342,120958024523918),(1343,932341341543014539),(1344,109411771653779054783848495),(1345,16376365165),(1346,13577902613874208546919),(1347,163354646046384696539016463816118745096239),(1348,990912328639324365),(1349,14765695187),(1350,1103514963975757970),(1351,74962293182703808409952431),(1352,1085481323139809415),(1353,8634058125577939419334),(1354,1802349),(1355,1085497268072218825),(1356,136905305702581),(1357,12953452601),(1358,132505110683753),(1359,1117027414004564148),(1360,1612416766616289350),(1361,8412701704691098599584),(1362,132505916866767),(1363,16711909589),(1364,1080959577744744497),(1365,113643491624267574021652505),(1366,1080943079768596527),(1367,12550815787),(1368,1116998270905163831),(1369,1026940026482163906),(1370,864792845427933242),(1371,113643749955257344492838937),(1372,1914089222441615402),(1373,3449191),(1374,69823878775441777262977166),(1375,8412710712439907877058),(1376,1085492868750647490),(1377,14698520778),(1378,1053962723422486666),(1379,8855301946026721869968),(1380,8412710712440109154446),(1381,1116998273120706712),(1382,133605428519127),(1383,1794258),(1384,16175161563),(1385,132505044336838),(1386,106115221422129),(1387,900821639964467334),(1388,14497194144),(1389,614088989689740372977409851544),(1390,14832582714),(1391,14765596832),(1392,15839469781),(1393,125359091310752),(1394,8855486591412219510928),(1395,614091105752709608941368705218),(1396,16308986039),(1397,1058466322915647686),(1398,1999067),(1399,6715263390866586460175),(1400,6715398548333900587023),(1401,120960037953681),(1402,9187564037178396377293),(1403,2028466290842674116885172300431366),(1404,232749654376493142173167042574),(1405,1080982672120594589),(1406,916185041101089603360561643579),(1407,1085497268072095913),(1408,1121528813870252208),(1409,106115221397657),(1410,129207784562893),(1411,2332702436106670082195404007612430),(1412,114363102224523),(1413,1099007516929908914),(1414,100067235586094),(1415,120960977551443),(1416,1026934527514648729),(1417,12953321529),(1418,38689094494807957900247062),(1419,316949223531480426020239458329),(1420,114363102478471),(1421,106114684551225),(1422,132505044336775),(1423,14765654049),(1424,132505916383377),(1425,136903963369680),(1426,16617195862012337906097615151594356742),(1427,1058471270986350786),(1428,15906570445),(1429,13208413754460270772294),(1430,16712098028),(1431,136905507045596),(1432,2028456387322359838346025126608914),(1433,8671005660219488985293),(1434,581901340111435754874072531138),(1435,129207314825421),(1436,12618090908207934595091),(1437,7302553858654636807934968194465862),(1438,11437373169657520209951),(1439,15680723324947468714064),(1440,14295892128),(1441,132506990280809),(1442,1099008066752938178),(1443,963853886832238615),(1444,1121528814205984976),(1445,1974477),(1446,113812541128848),(1447,96718234826095207838384153),(1448,12953321521),(1449,15772377293),(1450,2028466291749552967052931537059858),(1451,450396249506594822),(1452,120410483171473),(1453,200118633341009),(1454,13758603409),(1455,1540348726613663766),(1456,69521130771167260804972683),(1457,8486488679886492393677),(1458,16309256405),(1459,4746653365566915466453483746058440),(1460,1053937981860438159),(1461,4464535439940503601184),(1462,11843386222601269084216),(1463,299615645461891771489036132384),(1464,4888645085047202400040100240490528),(1465,810743601982406702),(1466,14765662413),(1467,16712098012),(1468,4746653365566915466453483746033858),(1469,9187505488733436240066),(1470,120960977674453),(1471,911194901644447085988177117259),(1472,1089990969074270239),(1473,1089991520709730461),(1474,299607786669183913019509448718),(1475,1625835751646314502),(1476,2028466290842674116885172300537862),(1477,12655457293009133510712),(1478,120960977658069),(1479,1085496717980852429),(1480,133603213615274),(1481,15772115119),(1482,136905037152469),(1483,2596428235151315392007591835336736),(1484,11437499272096421175318),(1485,106115154288793),(1486,128457260727661745998151750),(1487,119856968753176),(1488,1062978719844114637),(1489,1630361895557636170),(1490,38689574245281106435366974),(1491,16175161564),(1492,13355960682703672369226),(1493,109412029912708484048838735),(1494,819754099772031030),(1495,72846488535441069952966801),(1496,61579966644258),(1497,16443203765),(1498,132504104468625),(1499,132506990485703),(1500,132506990485680),(1501,1085495067505336465),(1502,134156593733809),(1503,130305953980587),(1504,10551929453568162258958),(1505,24227119138),(1506,16376537323),(1507,1026941125658214594),(1508,14698561611),(1509,130307900137659),(1510,12550856885),(1511,132506923507913),(1512,124524082079557739037982752),(1513,8892357585203552075936),(1514,136355684114605),(1515,103367400792108542938767439),(1516,100949475365900790123339790),(1517,15772115117),(1518,8892357585203753402528),(1519,8892389116999087325378),(1520,8412706208840280506562),(1521,132506923376800),(1522,2974031),(1523,14765744333),(1524,73148646149317541103812746),(1525,599233709292125307270466224332),(1526,1794165),(1527,8194979881215310306588647251050566),(1528,16711909557),(1529,1765467132109578246),(1530,15772385485),(1531,54979474079787),(1532,38689906390261073732845630),(1533,7084346957107501006992),(1534,14698619093),(1535,14765236257),(1536,8892393620597372199057),(1537,1878064824006230066),(1538,1062974870412394690),(1539,136355684163757),(1540,8633913996085943459883),(1541,102816753819818),(1542,8486479672687237652682),(1543,100061665517622),(1544,8670987639222433071242),(1545,112443752355270242096283730),(1546,9187582055974079889602),(1547,16712040629),(1548,9187505490382368080066),(1549,75264340161154582289383618),(1550,60453412252694212653424774),(1551,111829881547431942942285874),(1552,1040445877025063113),(1553,1117022464725639347),(1554,132506923434089),(1555,16175161461),(1556,1116992773615525945),(1557,3689758678594166710278),(1558,1026942225639629000),(1559,133605361270931),(1560,1058460275534569670),(1561,8892389114799325806786),(1562,70730204196260227071967433),(1563,1666430276136091730),(1564,120960977641619),(1565,133605428519059),(1566,4722722293080878473238),(1567,981904030141407378),(1568,15385575469796029194338),(1569,9150675063626861543596),(1570,15906332845),(1571,1080994218401956027),(1572,936862535436583047),(1573,12618090910408166268950),(1574,990909026748571801),(1575,12618090910408166268998),(1576,111225898316026437949849648),(1577,1094481374629412998),(1578,27808651550416138681237526),(1579,329429557023886424276479991291152797139087),(1580,8486322025257252274310),(1581,9187505489833484697794),(1582,1085492868280811714),(1583,9039994588188481601682),(1584,1085487371528036553),(1585,1121521665501053088),(1586,16711901397),(1587,232749654376493142173167067150),(1588,981884778284761119),(1589,981886985562406943),(1590,896312544523829383),(1591,100066363908150),(1592,132504104591520),(1593,70730204160228680669446282),(1594,71032730812578761746538634),(1595,120960171901073),(1596,106114214731921),(1597,106115020095641),(1598,106114483224721),(1599,113810192179345),(1600,932341891634348177),(1601,1049465169229701263),(1602,1040428282691272873),(1603,8412526042313250930856),(1604,4868308186739009126620479462170654),(1605,222109201481812),(1606,968388282986668167),(1607,98967590600860),(1608,8412701704141745488066),(1609,1085481323207401670),(1610,35063091988392191936053318),(1611,1103514961828012178),(1612,1117025214175502509),(1613,15975159617400802197518),(1614,873796744135131270),(1615,1026941125591122120),(1616,8412701699742960730254),(1617,7158124910807975280774),(1618,11437499272096421175334),(1619,267427389981714203185978359822),(1620,1058470171944542378),(1621,3800479675433942835218),(1622,8855274904080005603375),(1623,111829918476942290041921591),(1624,1878064824006098994),(1625,38689094494803559316799526),(1626,70729023428980979902242951),(1627,6643924998),(1628,132504104665261),(1629,2974055),(1630,32342566145363964701524006),(1631,12550529163),(1632,14698496157),(1633,8080637785668266156178),(1634,120410819158218),(1635,1089991520709853330),(1636,7895891077217273782329),(1637,120960440311955),(1638,8117522254519789093010),(1639,1794261),(1640,8412688188943541469341),(1641,9187505488733301915808),(1642,8523422704278781354178),(1643,1049465171377447046),(1644,1035947225669755014),(1645,13651113095330943262770),(1646,1121528814205796553),(1647,129207784546474),(1648,113259361722383),(1649,12322888959833724805134),(1650,111225898279992691517685777),(1651,2089320948200596116642836349575182),(1652,12617969311018801094687),(1653,26296202859679909463449614),(1654,6774919088359350094984720541106190),(1655,927847080649941007),(1656,1089970077414260850),(1657,8412584591307564245134),(1658,837768498281513018),(1659,12953452697),(1660,103367622207080622914215958),(1661,1117025760575889581),(1662,12215091263),(1663,9150675063626861543601),(1664,136355684122804),(1665,864790096045736000),(1666,134156526633132),(1667,8080646800015084404883),(1668,58035339234529919429312576),(1669,102816753836202),(1670,8486466149785069477952),(1671,71032804599555056316268682),(1672,101716571013289),(1673,995415378779332754),(1674,6862977020473640075402),(1675,129207784300717),(1676,8892375604000108069040),(1677,13577312602188029632529),(1678,101716973584541),(1679,9187532497135450030186),(1680,8670996655769617359042),(1681,10469728315),(1682,1089973926577488018),(1683,7600878270131204579382),(1684,8486321992267675230262),(1685,9003092074696912765099),(1686,1080943078694838302),(1687,99516541018265),(1688,1058470170803527855),(1689,5030641769895663112414069523923122),(1690,614091408057942482793086238886),(1691,14765260889),(1692,121506236194840),(1693,1121502421899878560),(1694,16443662523),(1695,8855306452925152616608),(1696,1026937277300359313),(1697,96768768532615),(1698,1085466478122491934),(1699,111225640025577860217970735),(1700,26599578134329822517215302),(1701,8412710712440646025373),(1702,981843547941068830),(1703,1089999768119959582),(1704,136902151110825),(1705,9187564041576644223170),(1706,71032730672954528108724358),(1707,8892357585203820658882),(1708,1117024664621359272),(1709,13355929156955920621615),(1710,911198831170329092483483123760),(1711,1058466322915647630),(1712,113813010899089),(1713,34760011924705551143452694),(1714,9150422813659485626426),(1715,83568655515672),(1716,9150404799260976144438),(1717,1116941641694035993),(1718,1117024664621293736),(1719,9150675058121249792105),(1720,106115154485408),(1721,869295344739156113),(1722,131954348662896),(1723,1080981022584717456),(1724,824239005419749462),(1725,12953329694),(1726,106115221545133),(1727,132504641339545),(1728,1085473625149415454),(1729,132505177284623),(1730,1121502422503882782),(1731,15503081502),(1732,128104850071694),(1733,8634058125027780444298),(1734,16711688345),(1735,12550840467),(1736,7896048733446774915223),(1737,1026941124584145053),(1738,68916889262825625693470880),(1739,8412683685894341279904),(1740,927841582420713487),(1741,8892357585202746769589),(1742,14630510679),(1743,106115020071065),(1744,16309248213),(1745,8707921672962785788108),(1746,1080994218401956011),(1747,72846340947968885301567633),(1748,1085494517682217105),(1749,1794250),(1750,106114617442449),(1751,13208386729564038815782),(1752,8670996655768946098318),(1753,106115154485424),(1754,74962330121231251912687793),(1755,8744810635517526139046),(1756,130305752514731),(1757,68915892994512862968119416),(1758,108202698242195238399959087),(1759,96768767614991),(1760,129207985979598),(1761,12953518225),(1762,16175112368),(1763,614091105974070521880817033383),(1764,69521130766643865874161798),(1765,74961518347386323484606616),(1766,4624869764775942602002249773301894),(1767,106113676853264),(1768,7121168354119737008158),(1769,1080981022718935184),(1770,1116991675178483832),(1771,8892389113697733558444),(1772,1765440743830511622),(1773,936862533691826311),(1774,810742502202212376),(1775,124806650757288),(1777,109412029908202684592807978),(1778,19797934114),(1779,3689592034413173293062),(1780,106115087212598),(1781,8412557571359201657000),(1782,8707921672962181816463),(1783,8929151952371149840465),(1784,7121285486199667286183),(1785,1933531),(1786,132504104657065),(1787,13651113095330339184727),(1788,136902151102633),(1789,1053941280395296874),(1790,103367400738063698075312153),(1791,1026919682631098536),(1792,9150548930945954291766),(1793,100067639099455),(1794,927840490828922958),(1795,113643749955257346237980728),(1796,8486430115490425069607),(1797,85772108693537),(1798,788223404419457159),(1799,102816619511955),(1800,14631419999),(1801,12483526747),(1802,4746653355894328173782950527434919),(1803,963872585039691799),(1804,963870386016215063),(1805,69518842685763405895426071),(1806,8043438017558255984671),(1807,14832697538),(1808,810742502202146832),(1809,1035926881885814886),(1810,1597596),(1811,125359158263964),(1812,15302631624),(1813,702640709861367823),(1814,38219077783379907297194162266996858912),(1815,106115355648058),(1816,9150620988537844391975),(1817,133053390143579),(1818,932341891634348167),(1819,100949106358957323512569887),(1820,11437373169657520111647),(1821,27112939559),(1822,532543),(1823,516143),(1824,827014676888993628745944915982),(1825,1080969473349263407),(1826,747786514375139103323181146126),(1827,8855301948225745174700),(1828,136355549028417),(1829,121510598746198),(1830,1035911484024561697),(1831,12953444497),(1832,9187406391946964574286),(1833,120960641663062),(1834,963849490866233359),(1835,747805852612919974604967370790),(1836,1324114368627269655),(1837,9187564041576644100256),(1838,963866537256673375),(1839,1914089222441812010),(1840,70729798237268071574225031),(1841,1085496717511090311),(1842,8892294512816187367510),(1843,8412706196192943644817),(1844,129206979223647),(1845,118761148645521),(1846,8412688181794434162833),(1847,1026927378205712529),(1848,963817603619627039),(1849,133057081778349),(1850,96768768655375),(1851,1026941124584415389),(1852,1085497268072161425),(1853,106114684526745),(1854,1035948325181448397),(1855,68916852324295433814286489),(1856,12953452701),(1857,14351864157160289329175),(1858,8412692693643553161369),(1859,1085473625216540847),(1860,7342509607433160083541756932866082),(1861,87971467567251),(1862,8412706208291061620930),(1863,1247533382947192838),(1864,1933469),(1865,9187469458284666486870),(1866,14765465781),(1867,12953493657),(1868,108816532174566936611143718),(1869,767614100285683728870908674079),(1870,445886602833879058),(1871,14351864159359312584710),(1872,3689646084755191750662),(1873,136902151151776),(1874,75264524628587072846315680),(1875,9187505483785298264224),(1876,75264044981717607803781277),(1877,9187505483784626897053),(1878,122406174417886809864421391),(1879,200118633341003),(1880,963870386016665623),(1881,1085494517279621265),(1882,316947410622438425180424880170),(1883,123323642009942486707617830),(1884,886401340035455313957731221538),(1885,227057741840443),(1886,14698545312),(1887,423372453121941519),(1888,2687522931458982510789492874215575209289973785),(1889,8670811983992216232071),(1890,4178651799920325636451487279480854),(1891,932341341542989959),(1892,510078449015331490871541751830),(1893,122407096840666035289055247),(1894,316941062728683098577054122001),(1895,1121528812259319953),(1896,83568722632727),(1897,708130115142863273691581767702),(1898,36574175430877293685628960),(1899,824254950418817166),(1900,1116978473857392695),(1901,1117023007769755754),(1902,1067432284041068560),(1903,599233708074473546525510582444),(1904,9150404794861318774800),(1905,1117025761045676205),(1906,1026923531458674856),(1907,3689740664197066539031),(1908,119859250954271),(1909,102265051111455),(1910,105559223697467),(1911,119859653853248),(1912,47524322875161557932398246693529968662),(1913,1523770),(1914,981890276178485279),(1915,12550848566),(1916,12027736552154121953286),(1917,14362001466),(1918,1103507265045233832),(1919,6862846396840844943391),(1920,1117012562408857631),(1921,16107659376),(1922,30225580726326075895046167),(1923,12482994207),(1924,1067478468093370536),(1925,55616823422429918951276689),(1926,824242854582894622),(1927,8154420235271450837128),(1928,13208332681419566997542),(1929,126456924520550),(1930,9150512902143969075257),(1931,1035913682041299015),(1932,15839486109),(1933,1080962878159519856),(1934,13872942405724469526584),(1935,11437787504121773080598),(1936,1666434674182602834),(1937,13651432850903882489931),(1938,981890284365807647),(1939,136905037234403),(1940,1121528813870252237),(1941,837768498281513051),(1942,1026919682966642856),(1943,1049464069583937707),(1944,108203104088588605979025455),(1945,9150675060325575254199),(1946,12952477729),(1947,119860593377358),(1948,1053948423730757738),(1949,7626800101776549144912080545464376),(1950,134156526633141),(1951,1080949682139963439),(1952,8855491099955487432747),(1953,1080963428250927248),(1954,927843781712404495),(1955,8855364976073895190575),(1956,14631256220),(1957,8671001163215454716076),(1958,1117012566838542367),(1959,981883686357368922),(1960,1080966172667240479),(1961,8855473044873370263623),(1962,1080983769819512863),(1963,5801308950768048489361797980348438),(1964,981897980947316767),(1965,1117025760575750301),(1966,869295894964707473),(1967,1085473625350676640),(1968,869295894763405457),(1969,71032730817082911062605962),(1970,2089306092920087722017550950932494),(1971,74962330125735399551066286),(1972,9150675064173865951415),(1973,1090003613928349879),(1974,990911777272397855),(1975,869296444787630228),(1976,1058470170803527819),(1977,1035947767908229151),(1978,98968060395688),(1979,316949224232528776009641082936),(1980,1117025763260588212),(1981,1103514962096447634),(1982,8412706208841018777794),(1983,8855504605810728960144),(1984,15827824379233628250134),(1985,316949224232528776009104212016),(1986,1999061),(1987,1085487920142893237),(1988,824256598410469415),(1989,8855306450726129352848),(1990,106115154387104),(1991,2596428235152164041324071425015822),(1992,869295894897696928),(1993,9150269686874108518416),(1994,8670811988390934077609),(1995,9150548945242827260056),(1996,9150548933144977547322),(1997,981868291314892833),(1998,15705055389),(1999,8412652158497255063705),(2000,72846193337990247385137305),(2001,8892357585202343837849),(2002,8486484108109022879815),(2003,70729023460506727251017897),(2004,121508115873960),(2005,7158178974346951868550),(2006,869295894897623185),(2007,70730573158162749070000288),(2008,8855473062466562695215),(2009,7674777890848593273003),(2010,7121267465752971313308),(2011,8412557569709665771688),(2012,299615645461891771488432029721),(2013,56829527456619355599091873626943315990),(2014,7084391998051845193792),(2015,873801144329126022),(2016,131956228186224),(2017,131956093894768),(2018,1080984316958097520),(2019,68915524037108992392355987),(2020,6937183316948720518830955654995990),(2021,40213893525851410879625655606084878374),(2022,837749804301860955),(2023,74962330125735402235445422),(2024,614091105900292572028834799814),(2025,1085468127255675049),(2026,873801144329429126),(2027,8486466157489234174016),(2028,72846193301955953345216706),(2029,8043721780623295242378),(2030,10537304097),(2031,7342742365850772844723108072390698),(2032,1085481322938507406),(2033,1085481319381712967),(2034,128657222615135),(2035,8855301948225745158288),(2036,41210936189919688180350532171501936687),(2037,37887460552263212021470730146603130928),(2038,128657223327830)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577967,get4 s2577967 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577967 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15a427a8a9b1555 0x28dc36481ef11e6 0x2c741e483630a3a 0x694260844d1912) (w 0x1e5c3d787a90e86 0x16c42d389ef094e 0x1b3c03a805b0c96 0x25cc4eb800b1cfe)) (q (w 0x12e254dc9830b5a 0x3fb2644c485027a 0x28da54dcfe51536 0x3fa40f88b1d06c6) (w 0x1ea438d81a50982 0x181c25387970f5e 0x3d8c7f28a9b086e 0x192c367805b00ea))) (q (q (w 0x1c444c185a7000a 0x28d2367c5b10b5a 0x1b3c0c1807b1b62 0x260c4eb800b000a) (w 0x2c641e18c9e8d9f 0xf9c6648b6e946f 0x10ac37d4a9b8886 0x1c7c36c86b31656)) (q (w 0x5041f384b3076a 0x129c094866b0e86 0x19647f5842b886e 0x7cc4f7898313ae) (w 0x278421b864b0f5a 0x129c79987a9094e 0x16b436785a70016 0x19ae4c185b11cfa)))) (q (q (q (w 0x7640ed801d0df5 0x9ec030860b0c26 0x1c7c5cb872f0dc2 0x2a6c25983b50796) (w 0x3ccc21b8e7103e6 0x2c2f385e30cb2 0x39f42d686cf13ae 0x1e84449864b1306)) (q (w 0x27bc2d8889709ee 0x76335889b0b4e 0x1d0c309c52d1d81 0x110c1f385dd0252) (w 0x3da455284b9086e 0x275c00585e70cb2 0xd8c1e485a713de 0x1ea44f08983163a))) (q (q (w 0x16c42d68fe5094e 0x4a430987568cd7 0x10dc22183e70bba 0x19647b48aa50972) (w 0x27bc4eb800b0bce 0x2c741b183c90b4e 0x28c444b84c11306 0x1b3c12a801d0cd6)) (q (w 0x16c473e85ad1fca 0x19642ee401d9306 0x16c473e86139b4a 0x260c00e81831d8e) (w 0x8147c380088cd7 0x7ac0d5866b1522 0x740c1807b1d8e 0x1b3c4c189d70016))))) (q (q (q (q (w 0x741bb8a36803b 0x398200ec9d71306 0x12a4442466b8306 0x12a444346cf8f4e) (w 0x4b43aa4a378f52 0x762d9801c9537 0x327e3d684a91115 0x7ac0f681951f6d)) (q (w 0x1d0c25487549993 0x7600e89589bc3 0x398645284a30f51 0x39c63d384a31145) (w 0x3b0626a81671e95 0x1f3200ec5b30039 0x1f52799c6830952 0x1eb27a5c6830946))) (q (q (w 0x12ca7b4c8a90946 0x23dc38c4f8792da 0x252c253868291ef 0x225c25387a89fd3) (w 0x226c25387ac9fd7 0x25640588ace9fdf 0x2a8a7f8c01d1fd2 0x196421586451272)) (q (w 0x278c2f189ef09ee 0x25644c1897313ae 0x129c325843703e6 0x34b422686fa8857) (w 0xd1c7f684a70e86 0x25cc4eb89e31cfe 0x27bc7f789591306 0x1bee32c864b0b4e)))) (q (q (q (w 0x3fbc25389e10855 0x10ac38586068857 0x169c00e8fe90df6 0x96a215cfeb0b5a) (w 0x1ad40598aab1f12 0x1ebc62084770df2 0x36da12dc5ad094e 0x151c6be81fd04d2)) (q (w 0x16747e346b58bba 0x2fc2128a3514fa 0x12cc4bf83a507e6 0x278c12d874307ce) (w 0x3f944c1897313ae 0x3fbc2d389ef09ee 0x27844ac865908f2 0x10ac2d68feb094e))) (q (q (w 0x2fe00e8fe91fe2 0x25cc11c86130561 0x181a12dc9591306 0x196412d86b5017e) (w 0x3fa44ac898312e6 0x11e205fc42b003a 0x256405f83770cb2 0xde466340bf9306)) (q (w 0x260c05f825b801a 0x1eaa05fc5ad12b2 0x1cc2212c8a70946 0x5947bc442b8946) (w 0x2dd424185dd0a8e 0x13c1b046138966 0x128c3d746598a1e 0x16cc05f46b59156)))))) (q (q (q (q (q (w 0xbbc17883aa817f 0x4400a8f4a8df3 0x7d42158d2c8df7 0x29cc576442b9ed2) (w 0x1a5c2a3493982ca 0x25cc24185dd1272 0xde460686209273 0x2fc1e4801d1fd2)) (q (w 0x2ff45734a7d92b2 0xec4347808913ee 0x31066658a749557 0x2aac72e8a8f028e) (w 0x1a4c1f38cd90762 0x742418aa50972 0xf245b189d713c6 0x7653e8959017e))) (q (q (w 0x2fe229845515cd 0x2fa00ec5b30039 0x158a05fc3c908ae 0x260a4f1c4d709b2) (w 0x762d885b3003a 0x11da53ecbe71565 0x9ec4924a8f87ee 0x4400a8f329557)) (q (w 0x34b4253872e96c7 0x1e5a5f3cfef03ea 0x204a665c82f094e 0x12a600e87950952) (w 0x10da5b1c00b16c5 0x50c21b4e5d828a 0x9e413b8de11cff 0x2b0430944a98952)))) (q (q (q (w 0x29f4259847707de 0x260c2d28b630d9e 0x1b6c4798f1c8c27 0x14b427b86db8aa6) (w 0xfbc56085dd193e 0x12dc1da84a908ee 0x28dc3098d210966 0x2d8c2d285af13da)) (q (w 0x12a62f189830d9e 0x184e178836f1565 0x12cc254898f08f2 0x1e5425388148d9f) (w 0x39a423c4815803a 0xec40f18d3493db 0x11a41ad834f13ee 0x132c49c84770822))) (q (q (w 0x741f3869313da 0x1b3c4b989d7130e 0x25fa367c4b30952 0x1b3c4c3898f171a) (w 0x129c38d49398952 0x1f5c4bf4a378e5e 0x24e44eb89870d9e 0x128c40b44a98952)) (q (w 0x1e5a00ec01d0f2a 0x2e7a251c8310946 0x7413c82771cfe 0x2fc1778fd08d9f) (w 0x156419e831c8faf 0x13440d181e703de 0xeac1b185170a3a 0x5c40ba830d0fce))))) (q (q (q (q (w 0x236c2728b2b02da 0x1bfc35986c513f2 0x3da452c84f70dee 0x16bc73084c10fae) (w 0x12cc25c84430d9e 0x39c44ac8d9d0bc6 0x7470883990d6a 0xc7625489e9084a)) (q (w 0xc72212c00b0df5 0xc7625489591646 0x162c2e08b3f0dfd 0x1b3c1da85e30bb6) (w 0x10941de8ab312ca 0x16bc73084f71ce2 0xf247b489e912b2 0x16942548e11063a))) (q (q (w 0x2c9a18ec4a912b2 0x1ace259845308aa 0x1bee25485af12b1 0x178c292852d0db5) (w 0x3df44b286cf076a 0x1bec73084f71496 0x1acc1e48f6913d2 0x25647388425063a)) (q (w 0x1f9a36dc4a91c22 0x128c0b881ef1236 0x27e45cc82630ab2 0x1c0437f80cd0cc2) (w 0x162c20a85c10882 0x1b6c1d283a30bb6 0x1b3c37d8e6109ee 0x1ad42f385e313d2)))) (q (q (q (w 0x3da44bf83b5003a 0x1acc7be89650792 0x39c42128959063a 0x25642d284a91c22) (w 0xe8e566831d8952 0x50c3a184a70ead 0x205413c8277086e 0x129e7688eb0874b)) (q (w 0x332c10a87f70551 0x6fc4bd88e9086e 0x20544c1864b0d1e 0x28dc0f781291fca) (w 0x1ec61d8fe88953 0x14b402d84a90d67 0x158c48c819f0112 0x2b9c1ad834f13ee))) (q (q (w 0x247c4f784b9074a 0x16a423c83631fd6 0x261c4c783a31306 0x193a254c4b3063a) (w 0x193e7f7881517ce 0xc7432786b30c95 0x193e1d2805b1306 0x1dc21b8b6f0c95)) (q (w 0x3fbc48c864f028a 0x2ff418584a9069e 0x16a448f8feb1cfa 0x12e42218129074a) (w 0xc744c789870966 0xe961d189ef1306 0xe94254c59512fd 0x261c4c783a31306))))))) (q (q (q (q (q (q (w 0xe9618e85a1063a 0xe8e1d283a313d9 0xc741d185ab12b1 0x37fa1d1c483063b) (w 0x11cc1d643a5841e 0x25b424a8c348c97 0x39c47088959063a 0x3eba327c3a3084a)) (q (w 0xc7432783bd095e 0xe8c2128e711c22 0x39c44b6831c8c9f 0x315a359c3a3084a) (w 0x199452d81e10112 0x1acc18083230762 0xf245c78ab31292 0x13242128e711c22))) (q (q (w 0x128a36dc3a312b2 0x329412f81a31416 0x742f381711486 0x1bee330860b0746) (w 0x2e642bd80cd1401 0xe8c00e89590456 0x1bfc5c984a28dff 0x198437186fb0fce)) (q (w 0x178c2e087010dee 0x178e27b83a30d6a 0x76c4928e5d0855 0x197432b89790cd2) (w 0x179c0b88ca50857 0x4a41d18f69003a 0x1b8e68882da8caf 0x196437185230bb1)))) (q (q (q (w 0x10947388b11150a 0x1ec1d585e30b16 0x16c32b87e700ee 0x1b8470883230762) (w 0x115425d86cf1ed2 0x1ad432786db0d66 0x25642d78e6113d2 0x180c35146598746)) (q (w 0x19640a380f508a2 0x1af438088db14b2 0xc7424c833b1b3a 0x13dc2f1858d09a6) (w 0x195c3f380771ed2 0x115425d86cf00b6 0x1b6c35983230762 0x1ad42d78e610c9e))) (q (q (w 0xe8c708895913d2 0x34e406989f488a3 0x23dc5cc84371622 0x1dc22886710cc2) (w 0x39c425186570fce 0x1b3c0948425003a 0xec402d84550976 0x1acc24c8e110646)) (q (w 0x1b6c2d78e611ed2 0x27a435a89590c9e 0x97a21bc31d0746 0x1af427285710856) (w 0x742f381710df6 0x7609483a31ed2 0x10dc00e8b930fcd 0xec4367805b0bc6))))) (q (q (q (q (w 0x1acc22a83230976 0x3da427b86b51c22 0x16bc730864f0db6 0x258c1d189e912b2) (w 0x10947388e11063a 0xe8c4ac85ab0746 0x761d189590b4a 0xc7624287831355)) (q (w 0x3f3a1d1c4f908d1 0xcac22044258556 0xd840cb804e8857 0x8fc16e404f8ad2) (w 0x58c0b38fa8847f 0x2acc4b2443782d2 0x128e0d98c5888a3 0xc2a2b8c38d06fd))) (q (q (w 0x23822f1c8b910ea 0xf0c60c45e79356 0x293a32bc3bd0c9f 0x93c06546598666) (w 0x368a351c0fd0202 0x25f44b246b38a6a 0x1af6558880c8d6b 0x1c62367cdb70acd)) (q (w 0x18c39846db825e 0x3d6400e81090c5a 0x1b8e09687408dc3 0x34ea37dc12d1085) (w 0x26740ee46ff842a 0x274a3ebc01d02e2 0x1f9e1c789890726 0x3aaa3fbc3d70975)))) (q (q (q (w 0x80469d4815827a 0x23861478f9091b7 0x12ea47bc4990fe9 0x223a48dc3d70282) (w 0x1e3249cc8450bda 0x258e3ba89598bda 0x25ee45685ed1091 0x214a4c1c49912c5)) (q (w 0x20324c4c9c91c92 0x267600e86bd162a 0x272605d80e901f9 0x222a4e9c5351771) (w 0x232a4ebc88f0bd6 0x323a4f4c8cf0bd6 0x17ac3d649ed841e 0x5143fb49ef8f62))) (q (q (w 0x23242f588c48fef 0x17ac1dc873e9403 0x14d460288ea9417 0x290e22a896c946f) (w 0x127252cc74905ad 0x1b8c3b44a7d92fa 0x5c43914a858eea 0x1f5c4064b238e6e)) (q (w 0x2cfe71f8cef109e 0xab411b81ab10d1 0x1a346294b638556 0x2e7e22c84ba96df) (w 0x5525f3cd890a25 0x5c44104bfd8366 0x18c3924c35918a 0xd9e1b3867498a7)))))) (q (q (q (q (q (w 0x263600e898d1da5 0x7403181f70cdd 0x327e069898c98af 0x232665c6db0ed1) (w 0x5c464f4d3586ba 0x327e3d588c30ec2 0x1eaa4c2c985143d 0x8541d24d399a9a)) (q (w 0x28de4be8a36874b 0x741b487e308e1 0x12ec1ed8cca8fc7 0x740934d3b8252) (w 0x10be00e842e824f 0x10ca238c01d08e1 0x7421a4433803a 0x10c600e8430886b))) (q (q (w 0xe7a1cec01d0739 0x741cd439f803a 0xe8600e83a08737 0x27c2316c01d0c59) (w 0x7433749f1803a 0x2be600e8af88cdf 0x2c5a58ac01d1629 0x743064b17803a)) (q (w 0x1f2600e87c88c1b 0x18ca480c01d1201 0x743874633803a 0x1c3600e870c8e1f) (w 0x17a2494c01d1251 0x741c245e9803a 0x353600e8eba870b 0x33b202fc01d00bd)))) (q (q (q (w 0x744824ced803a 0x2fe600e8bf8920b 0x1fba486c01d1219 0x7471647ef803a) (w 0x2dae00e8b6a9b3b 0x32ca6f0c01d1d69 0x744cf4cb3803a 0x339e00e8ce6933f)) (q (w 0x3b12708c01d1d7d 0x7427d4e2d803a 0x392600e8ecc89f7 0x319a72ec01d1da9) (w 0x747bb4c67803a 0x24ae00e892a9cc3 0x242a734c01d1de1 0x74764490b803a))) (q (q (w 0x39fe00e8f569ce3 0xa0a5afc01d16bd 0x744ff4283803a 0x3ac600e8fca93ff) (w 0x3e0a75ac01d1f91 0x747694ebb803a 0x7600e81029d7f 0x1e2a081c0331331)) (q (w 0xe445b349998932 0x3b161e485670672 0x12ca764c49d0f15 0x3b4e2308ecd9332) (w 0x113e43c88bd089d 0x22f443c896d0bba 0x113c2eb4ed39da6 0x22f424e8ac10b32))))) (q (q (q (q (w 0x3b4c3c583d510f2 0x3b4e34f8432889f 0x3b5670c84a70f29 0x2b026cecd9d1015) (w 0x286a26ac2f509aa 0x26842194ef182e2 0x26862f280d702e2 0x10d278ec5a1089d)) (q (w 0x33ac3cf4f339326 0x20727a5c87f1026 0x3d5e44b87a919d6 0x3da63a18ceb0e95) (w 0x1fec3504f778eae 0x1aec3ca843502e2 0xe723fdc5e50f52 0x24ac3148e09129a))) (q (q (w 0x6327bcc5e5024e 0x321a0c6c1e9006a 0x7a27c1c2910516 0x2262641c1e71906) (w 0x1fd27c8c3691c82 0x327c40f4fa9827a 0x24ac7bc8e0906d2 0x1843d14c9f8bca)) (q (w 0x25f47db4f798e62 0xb6c6a882ad0516 0x3ede03181269f5f 0x1e2a7e3c061024d) (w 0x4f43c541398272 0x3ca61e78f289f93 0x1e2a7e5c13b0f15 0x1c41d84fe5826e)))) (q (q (q (w 0x3fa61cb84ba80e3 0xe7a7f5cb030f15 0x27341cf4fed80da 0x3fbe0fb873c939b) (w 0x1844a1c943024d 0x1400680f09fe3 0x2740138a209fe7 0x2484305812703b6)) (q (w 0x33c04c80f69feb 0xa3c1448cf08133 0x3c2e7858cf09fef 0x12e27fcc9210c65) (w 0x3ff60948ffb8932 0x2ffa7ffc41d12fd 0x22f443c8ffd08ce 0x400624c84b69ffb))) (q (q (w 0x3ff63c581291ffa 0x21e445e8ec90971 0x401609687aea007 0x72a7edc38d1fb5) (w 0x22f476441cb8a7a 0xd3c575500790f2 0x7d4471500986aa 0x4cc07e48e39c7e)) (q (w 0x253409183a0a017 0x48e09084350d3a 0x403618a83690f32 0x3322807c1830bf5) (w 0x312c4245011942e 0x10404d8366a027 0x3dc28e8a230086 0x187c36586f701f2)))))))) (q (q (q (q (q (q (q (w 0x127c350869d132e 0x4ac06a85e51896 0x332415c8ab48137 0x279c15c8827109a) (w 0x288e2d88d0c86cf 0x1c9a55ac12b0e9d 0x80c4298d0d8772 0x21440da8f951fa6)) (q (w 0x209c1d0839f06d2 0x405649789e70572 0x1a2c4c881210869 0x21541f28799202a) (w 0x48a090c92f0b5a 0x16c2fd885106d2 0xf943cc8a230242 0x5f42d68855108e))) (q (q (w 0xae4413892f13ce 0x48e6f384e88243 0x3642639cc730765 0x1f0411c827101ce) (w 0x6cc639807b03c2 0x5f42358121108a 0xae4413892f13ce 0x29fc70787c09b23)) (q (w 0x24bc4f3817d1d8e 0x364453fc2b9104e 0x36461868121108a 0x17dc27185bb0aed) (w 0x1a64226809b0d72 0x215c21a874f0d3a 0x13042d380cd01ce 0x16c411c884f04e2)))) (q (q (q (w 0x1dc03d87270f82 0x1e6442087bf1096 0x24bc2d6885507ca 0x6d442881b30346) (w 0x26e15c882713ce 0x215c2be8a291655 0x130413885a7044e 0x272c42788530076)) (q (w 0x362c63985b1040a 0x21446c8809b03d6 0x211453f81b3036a 0x215423583e50242) (w 0x24bc4f3817d0b5a 0x26e42382b9104e 0x214c28e8cbb1655 0x5fc650820506c6))) (q (q (w 0x8e40ab885700f6 0x16c413885a7109e 0x24bc0be8843109a 0xae441381b30346) (w 0x24fc23b40e793ce 0x212401d87c10162 0x130442741218136 0x4842d880e71453)) (q (w 0x24bc2d68855061a 0x209c0d9809b1092 0x209a073c9e70572 0x48649782b904de) (w 0x1ec0bf8197007d 0x484138823902ae 0x5f4428884301ce 0xae441381b3125e))))) (q (q (q (q (w 0x8e45f440e793ce 0x18c1dc87b497d3 0x1d3c3938853089a 0x350c0758ed7040a) (w 0x24bc4f387990066 0x32ee0668845108e 0x1f026c8c0b11589 0x169c42b8d911976)) (q (w 0x21145118be904e2 0x5f42d681b301ce 0xae4413892f13ce 0x2f6204dc09b1092) (w 0x16c59587270d6e 0x7b442b84c10406 0x16c42d3884f03ce 0x29fc42988451446))) (q (q (w 0x2154428809b1fa6 0x24bc4f3817d0b5a 0x1c44293409b908e 0x26ec36c85570a5a) (w 0x288c39383b9073e 0x7bc1018853108a 0x3e547e98a7f00b6 0x179404d81b50bf6)) (q (w 0x279c0be82b9104e 0x26e49785b3125e 0x209c0028fbd125d 0x209a073c9e70572) (w 0x40320bec2b9054e 0x211c42886b787ca 0x26ee52585b318ea 0xae44138185109e)))) (q (q (q (w 0x39c1cc892f13ce 0x213a0c2c85508d6 0x214435b8a238b62 0xae441380330bf6) (w 0x29fe42a892f13ce 0x213c35b8d5510a1 0x211c53f87110b62 0x16b442a81850b66)) (q (w 0x24bc4f382b9104e 0x16b40c246b781ce 0x61635b892f04e2 0x61411d89bb10a9) (w 0x209c23585b1109e 0xe6449789e70572 0x33ec0f3418581ce 0x169c1198deb1a12))) (q (q (w 0x209c04d884d04e2 0x1ade49789e70572 0x210c35b81831fa9 0x24bc4f382b9104e) (w 0x364235bc92f0b5a 0x18c671458f8b1e 0x82c2b18727076a 0x146442984f50a5a)) (q (w 0x1ae43658b2b09c6 0x1134219869d129a 0x3f5c42b81a30982 0x169c0818d43109e) (w 0x17ec3a788510b62 0x1f040c1803301d6 0x16cc42a88470b1e 0x212435b80cd0b5a)))))) (q (q (q (q (q (w 0x209c1cc80e7030a 0x24bc4f387990572 0x163e1e48224830b 0x163c1e68c5110a5) (w 0x147442b86c50db2 0xd8c42784c10b4e 0xecc2d883b503de 0x376c6a181a30356)) (q (w 0x60c763807b0076 0x614422809b0bca 0x24bc2d6885110aa 0x163e15c882713ce) (w 0x210c2c78c9d0555 0x1f022c7c2b9104e 0x163c0da8e0f0206 0x24bc4f382b9104e))) (q (q (w 0x7b4135817c8207 0x209c08181b300f2 0x211449789e70572 0x9b40be4103830a) (w 0x211403c81ed125e 0x279c15c88270366 0x9b4763417d830a 0x2114158823902ae)) (q (w 0x209c4f3817d030a 0x8e649788430572 0xec44b08c391301 0xd8c65e830d18e6) (w 0x60c0f281530be6 0x37ac260827102da 0x68c0da81ab10a2 0x16cc2d688550472)))) (q (q (q (w 0x40c2d8884f02fa 0x213404d8185108a 0x279c15c88271086 0x2dc05a409b925e) (w 0x187c4cb80f70862 0x13dc2e387010dee 0x340c0ce865b10a6 0x1dc393812b142e)) (q (w 0x35456582730bca 0x169c42b844d0f32 0xd9c0f082c30e9e 0x26c13485b3108e) (w 0x213c15c882713ce 0x15a205ac92f0b62 0x1a741da86b91542 0x284421987b510a6))) (q (q (w 0x2d405bc8451fae 0x6d40f088510982 0x9cc4f382b9104e 0x3542d68855109e) (w 0x169c42b844d0f32 0xd9c02d82c30e9e 0x9a42d885b3108e 0x169c14d809b125e)) (q (w 0x279c04d82c3125e 0x2da05ac2b9104e 0x130405a87c100f6 0xa6c0da81e110a2) (w 0x3541b3844d00b6 0x213c423885710aa 0x16cc2d385ad04d2 0x1e6415c88270b62))))) (q (q (q (q (w 0x1d3c139892f13ce 0x26c133809b0586 0x26e09080e7125e 0x19e205aca471589) (w 0x10ca05bc53513a6 0x141457340e79316 0xbfc18283cf11ba 0x4865358bde8207)) (q (w 0x1ec20a9c4990ee9 0x1304467417d8c12 0xc3402d8994830b 0x2fea11ccad3075e) (w 0xe3c1be426983c2 0xa6e3c9843484d7 0x37321b3c1db00bd 0xe6a1bec00f0012))) (q (q (w 0x27347db458f8ffa 0x51a33cc5e500c6 0x1f235bc089051a 0x22435b801303fe) (w 0x274c13485268d8b 0xec47e885350242 0x124424a896d0646 0x1be405f8aa50906)) (q (w 0x16944c483c913c6 0x2322134c4c90b5e 0x132646788d51752 0x1c0642a85ed11a9) (w 0x1e4e4c489831549 0x2c241c08fb3037d 0x17bc2f147b5838a 0xf241e188dd9302)))) (q (q (q (w 0xe6424884950f6a 0x174c2cc88dc9303 0xef40f08d89032a 0xf2411082250786) (w 0xe640e289810966 0x12442ef49bb8f26 0xf0c1de88dd0b32 0x1e46e445df8732)) (q (w 0x6f60de81c1000a 0x6fc5b480051b91 0x279e2a085e0939b 0x177e3c983c90bbd) (w 0x14fc28383810671 0x159c2b486f91612 0x17bc42a4a119602 0xa540a34a7f91a2))) (q (q (w 0x174c47d893d0026 0x12cc24c84bb0f26 0xc0c5848b1902aa 0xa5637c82690672) (w 0x211c550c3e5127d 0x226c1f288a89597 0x2e1a565cacb0bde 0x13a459d8435004e)) (q (w 0x1ba437586b90d3e 0x232c46284c10aee 0x226c3f08873116e 0x1ba42a58e5e8dd7) (w 0x213c2608577192a 0x2b2c37585ef10a2 0x168453f82950b16 0x335c0aa833b012e))))))) (q (q (q (q (q (q (w 0xe041868b190672 0x16dc37c8b091526 0x284425984950346 0x9a43c989bb0bbe) (w 0x152e2f78788852b 0x177e37c8cd51525 0xa563c985a30529 0x1ba624c854b02a5)) (q (w 0x16647c246eb8966 0xf0c1de88dd1377 0x28463c983990dd6 0x29041858b491665) (w 0x1e4c3288acb878a 0x284429a891504d2 0xf244f14295852a 0xa5650882950ca3))) (q (q (w 0x15a20c6c18d03cd 0x2de2508c509032a 0x2c042b4853f0a0e 0x2b9e37c86650ace) (w 0x2eb44af822b19d5 0x1b147728d451cca 0x316402d80790d6e 0x2a4c2d183270b4e)) (q (w 0xf142a085350436 0x126424a896d0252 0x28445528f1d1292 0x1be4328829504e6) (w 0x9a43c983c915ce 0x1b162ea84b28d6f 0x1772580c55d0ba6 0x2d8452d8381071e)))) (q (q (q (w 0xf145a483391496 0x2b9c35b85a11602 0x1e4c13483c90df2 0x152c3ba4295852a) (w 0x1ade14a86ea8a97 0x1e4a375c1530965 0xc2417e84911832 0x1adc1e183bd11ba)) (q (w 0x193a14ac2950732 0x12cc73e8987131e 0x9a414a85a30906 0xa342e942958f26) (w 0x193e230898885fb 0x120c1aa81470971 0x214235bc29508c6 0x3332580c8cf0bda))) (q (q (w 0x86c03e8161000e 0x37542f68d029613 0x2d84620815c96c3 0x1adc584820500f6) (w 0x27dc230848308c6 0xbe418183011232 0x158c2a08379069e 0xa54327835506b6)) (q (w 0xd3c3278fd918c2 0xa5417c83010606 0x1bd42f687c08607 0x1d9c2f6874e8d6f) (w 0xa545368be08deb 0x194418186f912da 0x264c2184b098792 0x23761de88dc9327))))) (q (q (q (q (w 0x210c1854b698732 0x178e2f185ef109a 0xc0c22d8b691819 0x2c244c4829504d2) (w 0x2c2658489890b46 0xa5246ec3c911b9 0x30b452f4b698f22 0x2624234865107ce)) (q (w 0xbc4181829504d2 0x209a134cb691612 0x22a25bcc83b0bde 0x1e625c3c8490bde) (w 0x23725d4c7ad0bde 0x23765b483030732 0x30b424a89e30bc5 0x263c52f869297c3))) (q (q (w 0x2da413488dd17c2 0xa541818b0905e2 0x1d8c2f7874e84d3 0x211c2f7889a852b) (w 0x1a4c794854a8607 0x9a425c813b0966 0x22455e48dd8df2 0xc1429f856708d2)) (q (w 0x22448c4abd85fe 0xc2c759834f1233 0x23744c48abd09f2 0x504259898f0df2) (w 0x12ca46ec2690972 0x24644fb4abd89f2 0x2fc55e8469069e 0x12cc4c789890df2)))) (q (q (q (w 0x237413484b90282 0x2bd437c8692817f 0x12e409d80bf0a96 0x2fe4c782690966) (w 0xec246ec3cb04d1 0x24662b38bb70112 0x19444b68c610f25 0x237405f84830df2)) (q (w 0x20c413a8a868f27 0x1d644528817114e 0x358c42488611142 0x3c7430485a71c32) (w 0x11f430387930b6e 0xc8c186891b0a92 0x12446d3805f064a 0x2241d783630bca))) (q (q (w 0x14d454983510cb6 0x254448c8541092a 0x19444b6848318c2 0x9a446e80bf0df2) (w 0x27164e288468f27 0x196c4c082ad0f25 0x246429a8a9306a2 0x1be44b68c6112a2)) (q (w 0x125424182690ca2 0x12642a588dd017e 0x2a4a05fc8dd017e 0x2e7434e426986a2) (w 0xc541a58bd70a5a 0x1b4429946518982 0x304c20686e68a67 0x145c3648a0308da)))))) (q (q (q (q (q (w 0x2cec0a58bc2881b 0x2c02236c6b909d2 0x24e2368c8710d26 0x1b9e05f885b0d26) (w 0x1a4a227c44f0e01 0x213c2f688c910da 0x4400a86b68e03 0x12ac2ee46b78016)) (q (w 0xd2c2d187008f27 0x4400a84770faa 0x1a4c42f800b05e6 0x12ac2218f1d08ae) (w 0x14d436886e70a5a 0x23761e7879309b2 0x12c435b84f917a5 0x1e4c26c88dd0956))) (q (q (w 0x16243888d328963 0x1d3c06b880c89f3 0x1d9c06b88248f27 0x1af23c9c7930bda) (w 0x120c5f546bd8e92 0x177423e847091bb 0xf9434c852d0d4a 0x25ec1b48bd70696)) (q (w 0x2acc38089c511ba 0x1adc05f89390886 0x59c5b049819602 0x2032543c16902c6) (w 0x98c55ec8250bda 0x1e4c62586a10cc2 0x25ec2d8816d0d7a 0xd3c4e288dd09e6)))) (q (q (q (w 0x2acc1f384cb06b6 0x2d2c61989810616 0x2fc2f286b7150e 0x1e4e22787910886) (w 0x168c43186511e25 0x1a4c368800b10be 0x113c25884430dce 0x2f5a328c79308ae)) (q (w 0xf944588471137e 0x228c5a4847d06d2 0x22144c78895116a 0x2fc46e865109b2) (w 0x113c3c884b10886 0x19465a5879308ae 0x135c2e8896d14c5 0x194429a8941122a))) (q (q (w 0x12c63c984610962 0x194646485ed109d 0x1c02368c3151341 0x24e422186d10b52) (w 0x2acc4e28abd017e 0x15b478e86b7150e 0x1b44e046d18962 0x27da373c0bf1272)) (q (w 0xc2c368870183de 0x2a1c1f387670f22 0x15b478e86e70d6e 0x177429f85ad0962) (w 0x1b9e2f2805f0962 0x17b43a785ad0da1 0x1adc54383e70dce 0x179402f856d1e3a))))) (q (q (q (q (w 0x1c0425885dd0a7e 0x17c37385ed19de 0x1e4418580bf0bca 0x1adc54385dd0a7e) (w 0x1b46258856d1e3a 0x27dc102876f16c1 0x150429f830b0da2 0x2a1c35b87910bba)) (q (w 0x260c258856d1e3a 0x12c6258856d1e3a 0x1b4625885a11311 0x1b9e25885a31311) (w 0x3f5c380c5ef1189 0x110c05f8d490fbe 0x12c44c484570606 0x28c0d3479186d2))) (q (q (w 0x127c28e8afd0046 0x33b4260831509d2 0x1ae44a68873118a 0x1a642fb869d0d96) (w 0x69e1b483e50862 0x17bc2a7834b109d 0x25343738791034e 0x110c05f84310d3a)) (q (w 0x1b4453f83e5039a 0x12c44c484570606 0xd2e380884e834f 0x69c24fc0d51751) (w 0x119414a84570606 0xa520d3c4b11312 0x115c1818465093e 0x2de224fc4b11312)))) (q (q (q (w 0x17c0d181a5055a 0x1a6625885e5034e 0x17bc2a78cef0739 0x4b4252454f817e) (w 0x153c4298ba90dcf 0x253436586990a36 0x10c4350869d1242 0xc0c22183e5093e)) (q (w 0x2624232829508ae 0x69c02f83690962 0x1b4453f41a78bca 0x178a0d3c4b1034e) (w 0x262422d864f1586 0x69c5c38a5f0962 0x116c32785e3092a 0x222a0d3c4b11312))) (q (q (w 0x127e05f88450bde 0x12542f78bf51195 0x193c4c4845b0bc6 0x153e258849f034e) (w 0x69c2a78bf510a1 0x116c2f18495093e 0x69e25889890c9e 0x12c624c813b096d)) (q (w 0xe722a7c1a70a96 0x26444a6843106ca 0x189c3148317061e 0x18c2f281270cf2) (w 0x4a437484b6861f 0x153c39383b9061e 0x214c3df884b034e 0x38c2d3880c861f))))))))) (q (q (q (q (q (q (q (q (w 0xe72187c989061e 0x18a418b894d1712 0x112c22381270cf2 0x152c09b829501aa) (w 0x69c2f284b70252 0xee418787bf1096 0x153c393806310a6 0x169418142958dd2)) (q (w 0x10d214ac989052a 0xc0c071839b1346 0x168c2d2880d1fae 0x11e41ef83630b4e) (w 0x2e1c4c480bf08ee 0xa5449f84b3076a 0x19e214acba9034e 0xc1460c430f81aa))) (q (q (w 0x17bc45c88750602 0x19e21b2c989052a 0x350439d8ba901c6 0xd2c181831506ca) (w 0x169c2d185a51042 0x12cc25b83b50252 0x22e443a8989034e 0x3f214ac2950bde)) (q (w 0x1ba414a43038196 0xd2e4a88192852b 0x2b046ab85d50ac5 0x37fa1b2c5990b92) (w 0xaac2e981950492 0x25b42838a7b055a 0xc642f844478a82 0xed43ef84a110ba)))) (q (q (q (w 0x103423e86ed0966 0x15f4238814f0146 0x280c4a986a70b4a 0x130428b86c90d9a) (w 0x21c2206c3690b6e 0x2a5c4b6454b922a 0x25ea2a7c4b30baa 0x11dc26485e386d2)) (q (w 0x14b42ad84f30e0e 0x17741868625082a 0x1cfc33c8fb70bb6 0x12cc6ab83b507b6) (w 0xd2c09489c10bca 0xa540d38a870d6e 0x1e32264c4cb1602 0x98c0b684c90932))) (q (q (w 0x1bd406986bd0bca 0x1c22264c9c1157a 0x193e241896d095e 0x132433cc5350bba) (w 0x2a1c35b834b017e 0xe72264c295034e 0x253423b8b010bc6 0x177431484150a6a)) (q (w 0x1c9c0318fb70bb6 0x12cc6ab83b507b6 0x16ac26485ed02a6 0x1adc1a581290bca) (w 0x34c0d38295150e 0x13264e08abd0dea 0x54c39383db0965 0x1e320a9c295034e))))) (q (q (q (q (w 0x4a47db873f0962 0xa5454386b70696 0x2af437a80d3034e 0x54a2f1c5e51382) (w 0x18ac7db85e30bda 0x1bd406984c90cbe 0xd2c09489c10bca 0x69c14a8a870d6e)) (q (w 0x4dc3ba4153957a 0x2a1c35b834b0993 0x4dc4ac81a7052a 0xa5454386b70696) (w 0x16cc0a945e3834e 0x17b439341538bc6 0x16c432845e38e7e 0x2f044ed8abd0982))) (q (q (w 0x1a2449087070bee 0x11e41b1839d0d22 0xfc4531844f1602 0x4a44e08bc7082a) (w 0xf541da8153138a 0x2b040d3834b095e 0x194654386b7052a 0x35437a813712c5)) (q (w 0x1a6609485e5024e 0x162c25f8df7089d 0x14d453186b313be 0x25341ce83691602) (w 0x1a6431286290bee 0x12bc560865112f6 0x270405f83b5079e 0xa5454386b70696)))) (q (q (q (w 0x54e0a989c5034e 0x69c0a989830965 0x15a41af896c82a7 0x178c1ed820b0966) (w 0x16c036806300be 0x1adc54389c102a6 0x54e14a81a70bca 0x25b42838da70e31)) (q (w 0x54c4f184990922 0x12bc24c8e25052a 0x1794036806300be 0x25b42a08cdc86bf) (w 0xd7c3ce87a702fa 0x54c2db8295095e 0xc2c2cc89e686bf 0x16dc3ce87a702fa))) (q (q (w 0x10d2227c3d5079e 0x1f7c3458991023e 0x168c39b45e3862a 0x18c39883e50bc6) (w 0x12cc1da83db089e 0x54c78e81a706be 0x3054531435f852a 0x1cd439c8edd122a)) (q (w 0xf541ed844f00c6 0x178e2a484b3079e 0x1ce476e89150c9d 0x21c44b646518a92) (w 0x19441058a7b0cca 0x1b4031805f13c6 0x193c3d54651895e 0x178c328879d0f4e)))))) (q (q (q (q (q (w 0x69c05f85e506be 0xa540a98f1d0ada 0x1cd4395834a86bf 0x12dc1ed89bd00c6) (w 0x15240d3835f0976 0x1694397435f852a 0xf6c4de85e380c6 0x178c30446518a92)) (q (w 0x217a34cccdd0a82 0x369c02f46b78b4a 0x25b403685070d32 0x12442d289e30f42) (w 0x194635b85e50ca2 0x12cc1ed85e3089d 0xa540d3835f0ca2 0x263c6a9435f82a6))) (q (q (w 0x113e24184b3130e 0xd7a2f1c5070ad1 0x54c14a81a7089e 0x19463fe839c86bf) (w 0x113a34cc3630741 0x113e0a98295034e 0x18a4531894d1c81 0x355c5e083b50b32)) (q (w 0x21b444b881d0966 0x58c227835f114a 0x57c30481a70b4e 0x12da364c153052a) (w 0x49c5e08ed518de 0x69c2d3835f0bca 0x54c14a815f0c12 0x338c1da84b28d9b)))) (q (q (q (w 0x69c3668629129a 0x2a9c6ab46cd86be 0x58c0d386b70da3 0x1b22374c153052a) (w 0x54c2d186e90d9a 0x3462364c1530b4a 0x14240b181950922 0x1b3614a81530d92)) (q (w 0x58c36683650ba5 0x69c14a81530a12 0x21c41b48d628d9b 0x1ee4359831501c6) (w 0x21e442f886310da 0x2c008801505f6 0x1b2423e85a50d9a 0x18242d3844f017e))) (q (q (w 0x16842d18a4b02be 0x34ea364c153052a 0xa540d388430932 0x4a425b834b0d9b) (w 0xa540d381630d92 0x69c36684b68d93 0x34ec42646cd8252 0x69c25b834b0932)) (q (w 0x1b363668129052a 0x54c28383d50ac5 0x1772374c2950a82 0xa542a081671c52) (w 0x2e546ab46e98dd2 0x37ea37ac54b0ddb 0x1bd2380c53517e2 0x22d237ac701131e))))) (q (q (q (q (w 0x135626a8ac11b46 0x1c0626b89411169 0x13543808cdd0615 0x1bd424a84910a96) (w 0x135429a878689ab 0x1dca26ac6f50932 0x12642ea8109088e 0x54a223c4d91aae)) (q (w 0xf9420646f59376 0x111c2d186b710da 0x182426a852d0dea 0x113c3648f1d0dd2) (w 0x2fc0d3829502a6 0x15dc23e866c881b 0x1a2435285f708e2 0xda426083150742))) (q (q (w 0x305c711444787ca 0x103436486e90b46 0xed41ce457782a6 0x111c2d28e928d13) (w 0x1ba426a840d0aee 0x3c7405f844f0d92 0x69c0a9835f052a 0x135660b8c8e888f)) (q (w 0x103426a8499088d 0x10360a986c90dd2 0x49c18a846d0c51 0x169414684a71122) (w 0x169c2e984c1102e 0x193c19d8507114e 0x168c4528bf112da 0x152405f85e50b36)))) (q (q (q (w 0x15b4366835f0b6e 0x22843d181531e3a 0x103443188a30696 0xcee0d38295089e) (w 0xd2c4b684af19b9 0xcec7a785411146 0xa540a988630d92 0x1bb4227840d034e)) (q (w 0x228c19d8f4f0a82 0x113c364840d10c6 0x54e0d3829502a6 0x216c44286d11271) (w 0x69c0a9849f017e 0x174c7288146852b 0x82c0ff8cdd0baa 0x141c25785690932))) (q (q (w 0x216c1a5829512da 0x2fc49c8885034e 0x20b219dc153093e 0x65451e8e05142e) (w 0x174c296854104e6 0x221442d836519ba 0xcec02f88890a0e 0x12bc2b485e51026)) (q (w 0xa54327896d0a0e 0xd2c49c8f1d0ada 0x127c44281a710b6 0x169c05f8153110e) (w 0x168c0a980bf1272 0x2fe05f81531272 0x202a0a9c60d17a1 0x69e7228837133e))))))) (q (q (q (q (q (q (w 0x18b214ac9090f51 0x358c418433b80b6 0x17245de435f907a 0x3bd2206c5a515ce) (w 0x86c1a9812902a6 0xe041d4800503da 0x18b21a9c1ef017e 0x4a44b24447817e)) (q (w 0xd8c1a9835e889f 0x113c223805b075e 0x16844f186091daa 0x584278830d0a82) (w 0xb0414682731526 0x1ed460586070b4e 0x2b9c4a085630a7e 0x174c2ed847d0b4a))) (q (q (w 0x39a2160c59b081a 0x3b3c158805f1ff2 0x340078c590486 0x169c1d78381000a) (w 0xf9421a43538b42 0x113c19d8352888f 0x2fc49786091daa 0x1ed42a085a713c6)) (q (w 0x158c29f85a515ce 0x168c160840d1282 0x3d3c07184468677 0x113e6788bad0fa2) (w 0x81402f82ad034d 0x17a44c88979089e 0x7bc2d3805b0e1e 0x2b9c3da85410b42)))) (q (q (q (w 0x14fc549830d0b4a 0x38c57881a6889f 0x4a42f4835312f2 0xac402f81010c0e) (w 0x90c7678a11032e 0x340078c5901e6 0x113c1d78381000a 0x278c05f892f0c12)) (q (w 0x15042d081ef0b4e 0x1694573853f0f6a 0x25042b182c10676 0x11da0d3c5a3081a) (w 0x18840d342c187fa 0x38f404d41a78df2 0x69e1e481a68677 0xd4e29a89151809))) (q (q (w 0x368a206c8f900bd 0x1772227c525071a 0x1c3a236c5410fce 0x129e2bc849f9406) (w 0x29141f28a571101 0x16dc115857d07be 0x204c15d870f1406 0x2fc0d385a7108a)) (q (w 0x22045c1877a89ab 0x16dc522888d07ca 0x280c79085a5034e 0x211440982bb0e1e) (w 0x135441680bf0b4e 0x223426081a7111a 0x168c0d388870b42 0x177452a826a89ab))))) (q (q (q (q (w 0x14d452d852500b2 0x3c9c0d384d51112 0x69c26a88890a6a 0x183436c41a78b46) (w 0x66428744d58ab2 0x15de78a884489e3 0x172622680d50861 0x10d2352c1f70aad)) (q (w 0xb7405f46b78d3e 0x1b360f981528d93 0x1b4624c813d12dd 0x1c32374cf910739) (w 0x54428e46ed9962 0x4f46b846f5829a 0x1d0406a8fb68e03 0x4a40a281430e32))) (q (q (w 0x1e461e685668e13 0x2ed23c9c37708f5 0x32fc04847e78252 0x1f9c48788468123) (w 0xb7468e877c8fcf 0x84c16f48858252 0x4a463e88850fa2 0x225e55c85e8910b)) (q (w 0x252a47ccfdd0ef9 0x1e8409687571d16 0x4a43be8885108e 0x65c65f808c9213) (w 0x30c6a087d10122 0x24240d788f9018a 0x181c094889510be 0x1e8409687570efa)))) (q (q (q (w 0x394a048c885108e 0x71472340c38252 0x30c7258101055a 0x23404a80730066) (w 0x11c30387e70252 0x1d5c0628d410122 0x221442387a1025a 0x43c44a885f0efa)) (q (w 0xab2048c77d0252 0x494581828f1e5a 0x211c6cf8e7b1736 0x1cbc44a87a1025e) (w 0x1e8204ac77d0122 0x1cbc04a87570256 0x12747d140918122 0x249444d40959afe))) (q (q (w 0x49414e8efa8187 0x4962828568821f 0xc0a065c4210195 0xcd20d7c30106aa) (w 0x1b2c2f44303806e 0x9e450e8c66866b 0x1f46708826286ab 0x25b43f3c4631235)) (q (w 0x195c259485f8ff2 0x310c6fc8dfe8caf 0x22160d58d05049a 0x22562c5852d0fd5) (w 0x7ac2b483a709e5 0x23e60da8a5a874f 0x346223fc47f1a01 0x24264b684910a06)))))) (q (q (q (q (q (w 0x7ac279834d0605 0xc0e2828181024a 0x25222fc45f0ba5 0x95c74c4095826e) (w 0x246e4a98928921f 0x78e27981e30761 0x2e9a44bc369112d 0x1dc47ce892f8932)) (q (w 0x2fc41285eb1042 0x109652584249273 0x9a24acc4990ee1 0x10e47e8426985fe) (w 0x27ec40544398b5e 0xe3c5b349638572 0x2cac427497b8672 0x258c0a1833a9303))) (q (q (w 0x1f7e48d87de9307 0x19de33486f70ced 0xb7c16e81951e59 0x26865598aa49313) (w 0x26ee2d484cb09e5 0xd824dec20502fd 0xd86257896d095a 0x24a24dfc3970971)) (q (w 0x271618a89c19da6 0x3e404c801b1441 0xf544d549db824e 0x1af476a866e93cf) (w 0xec41a78c2c93f7 0x35d405f4a11875e 0x9440ca8f1a943b 0x1b442ed82dd05be)))) (q (q (q (w 0x1b463c480bf0932 0x176c23b85850555 0x287436845858906 0x60c43a8fd48da3) (w 0x29166858270943b 0x33fa52ac9b31885 0x29560af8a551726 0x79c0e4852719fd)) (q (w 0x169c52a8f1b0356 0x28742d685b11496 0x287452281e78466 0x295647d8c42948b) (w 0x169c52281b50356 0x28742d681e704e2 0xcec38641e784de 0xcd428e426f817e))) (q (q (w 0x20fc13b8826866b 0x2fc0a98798943b 0x3ff45e04a458676 0xa0a52bc8230f5e) (w 0x173449e4a638b4e 0x57c2a089f294f7 0x75e0f981d693e7 0x34b2196c32d09e5)) (q (w 0x182c49081d9024e 0x1c5c13c873e94ff 0x10cc4c58b98950f 0x2a9e22680d71317) (w 0x2ae616f8d3f1e85 0x11fc15681951e11 0x2ae616f82dd1572 0x15fc2c38b0b0e05))))) (q (q (q (q (w 0x30cc0d3457f8b52 0x2026404878a8b0f 0x2dc255ec5371595 0x16bc44e4ac38a6a) (w 0x2b9e0348ea09597 0xb3405f8f050c59 0x2c062d188d495eb 0x1cf2573cae715e9)) (q (w 0xb2402a4af58272 0x29461bb8a509607 0x2352584c38d0119 0x3405a4b0b8c1e) (w 0x83c10a8cf0816b 0x19940cc89409677 0x2d860f6805e9693 0x237a5b3c13715bd))) (q (q (w 0x34c3374b6986ee 0x4dc25c4b7184ea 0x9244c44b798932 0x4b46334b8385ba) (w 0x2e2632181a8970f 0x2afa5c3c275170d 0x2afe07d80ff06ba 0x2c9a5cac0571fb5)) (q (w 0xe82593c45d08c6 0x14ec22f4b9b80da 0xa361468c170b36 0x2f0222fc12f1f8d) (w 0xe5a5cec0e31e66 0x7fc434439788ce 0x2eb629a854a9753 0x1c6a253c4c1094d)))) (q (q (q (w 0x21fa5dec7ad19ca 0x22344448887183e 0x4ec36e487f9102 0x111a36ec49d16ba) (w 0x334c4b24bc7862a 0x120c24a838097a3 0x2f86809884697af 0x2fa64558cdb114d)) (q (w 0x26a5faccdb0f0d 0x2fc4948c13857a 0x2fa261cced3182b 0x1cda2bdc57b07ca) (w 0x9ba5f4c7a91fe2 0x1ebc3d489e11806 0x300e20b83fc93c3 0x27c2637c0d5024d))) (q (q (w 0x1be442d4c9599c2 0x32ee1dc839e9963 0x37fa1a2c3450989 0x3aaa262c191142e) (w 0x3eb265ec13b0796 0x14844dd4cbf828a 0x6042828c8509e6 0x35c2194c8595fe)) (q (w 0x334e1868d62999b 0x854155823716e5 0x312459a4b73841e 0xf46394b3592fe) (w 0x17ec5d98f3c807b 0xa6266ac1eb19e6 0xb0c7c188fb0322 0xab40ef81b505b6)))))))) (q (q (q (q (q (q (w 0x77e19d863913ba 0x34140f58bb319e5 0x310a161c639036a 0xb6c7c188fb124e) (w 0xb0c03d81e10f72 0x77c15681b3036a 0xcec31c881b13ba 0xae440582cb0fda)) (q (w 0x15416488130592 0x77e2f2833b14c6 0xeca161cfa7190d 0x11d23f6c2ef05e2) (w 0x18463748fb8b26 0x1da438c87410efa 0x31be09e877a8efb 0x375264acc950f3d))) (q (q (w 0x31f466dcf1b0bd6 0x33760a28d731ae2 0x32560948f471929 0x33b609e8d711eb5) (w 0x16b467685eb0f19 0x298c2d68ced0f12 0x395267dc5a714c7 0x3d9a681c0611f26)) (q (w 0x1442684c69b0b5a 0x342e1d883510b62 0x2f5c1d483470d1d 0xea42758ad28753) (w 0x1504004800f1a16 0x278c34d865b0ace 0xea6140827d0792 0x2d0421c8c6108d1)))) (q (q (q (w 0xea416c89651d7a 0xf244f18b110d36 0x12e4630896c8753 0xf244f189651d7a) (w 0x13ae2d983a28873 0x2c444b68aa50d36 0x317a685c3c913c6 0xd3c34785db000e)) (q (w 0xf242568c6108aa 0x113411c4c5f828a 0x22b444887590f46 0x3e6458342398792) (w 0x348c3a68797105e 0x15c11c8e3318c3 0x424453405780b6 0x3de211cc8e90f56))) (q (q (w 0x20ba11cc2391a46 0xd8c11c8e1706be 0x9c40ab8057075e 0x15e1e4805f01e2) (w 0x15c006807d1b15 0x15a4296818b03de 0x2edc19283270646 0x11f4549830d06a2)) (q (w 0xbfc62f8aa50c42 0x10e409481451a16 0x32c44f18b110752 0x1a6c68483c919da) (w 0x15e67d81df0b5a 0x35c4702418b98de 0x33ec0c58f5f11ce 0x33ec4db805780ae))))) (q (q (q (q (w 0x321c2d889f28317 0x62c13e82850502 0x33ec02b82091b8a 0x37c40f08cd480af) (w 0x8046f58dd5055e 0x17ac31c88c105b6 0x18e46dd828303ce 0x169c14185eb1182)) (q (w 0x11fa0c5c05703ce 0x336c15681c715d2 0xa0c66e8f8b0502 0x1e342f587888473) (w 0xb74142c13d0503 0xa0c0c58239055f 0x15a0c5c5a700ae 0x15c574818b1ed6))) (q (q (w 0x62e38f87b080af 0x212211cca9b0f3d 0x213c4238855183e 0x129c42a435f90a2) (w 0xea605f8851109e 0x29b423b841517d5 0x129e5358d1888ff 0x1c7e18589f71aad)) (q (w 0x176a417cab31aad 0x120c417447f88fe 0x27de1188264905f 0x3242535c20b0ad1) (w 0x14242b44a6d8602 0x2a6e5c68d408a13 0x3c225c6c0751521 0x1c43474c5f89b2)))) (q (q (q (w 0x1a3e0f98f4080e3 0x2b8a66ec92500bd 0x1dd2571c483131e 0x277419d4ced9996) (w 0x2c36586805e93bb 0x2fa0d3c69b034d 0xb2c75f4cfb8d36 0x1b4e16386d29a13)) (q (w 0x117a134c35704d1 0x5044b4445f857e 0x2dc60968b709a17 0xe5a0ebc2bd03ad) (w 0xc2453643979b8a 0x29b64f188ea8613 0x301219cc6f90671 0xb2c4954c0592fa))) (q (q (w 0x34761658e689257 0x315a699c09b1d61 0x58c0904c578bde 0x40e18381028243) (w 0x250a183c2cb1fe1 0x5ac1be42cb8596 0x250e13c8aa686fb 0x161a0d7c359035d)) (q (w 0x5a414645878d36 0x1c60028070851b 0x3aea553c5ef172d 0xb244c64b978bd6) (w 0x24661e68918931b 0x1fba181c2050605 0x382c3be47ef96e6 0xea604d83a896e7)))))) (q (q (q (q (q (w 0x267269dc09b1c59 0x136c2a7499d817e 0x29fe71f8a7e8a9f 0x2cd25f4ce3f17d1) (w 0xafc7fa4b358016 0x22160da8884857f 0x398200ec5ed0039 0x2fc69945ed8bd6)) (q (w 0x1f5e16387d69a67 0x40a62bc12f18ad 0x44528410385f6 0x1fbe10487ee85f7) (w 0x3df2528c0bf1a75 0x2fc59f44ab8956 0x267604d899c967f 0x162269dc1651dc5))) (q (q (w 0x1ec0bf4d3d9a7a 0x2e2c4b384309a7f 0x13e417a85889a87 0x16265c5843089f3) (w 0x5c45c5c4f711fd 0x299653287949a8b 0x13926a4c1ef1ce9 0x4d44c44d53899e)) (q (w 0x4f425b4d559b3e 0xe64241847e9ac7 0xfbc417447f80ae 0x263c23b847f105f) (w 0x11fe2458483130e 0x7ee318865303f5 0x1cea329ca0b0da1 0xa0a368c73f0bd6)))) (q (q (q (w 0x11fa505c13d0502 0x11fe2d68a0b15a2 0x261c4c78b7d17a5 0x282c7c68cda9417) (w 0xa0c4b784b71ae2 0x1e5a23fc47f0906 0x348c3cb4b7d91d2 0x35ce70889ea9ae3)) (q (w 0x362609e85ad0f15 0x19e26bac5eb1ae9 0x35d429a8dc1122a 0x15b423f80570732) (w 0x3e9444846799b12 0x229a374c6e9073e 0x25e43b98c611266 0x179402f877d0c52))) (q (q (w 0x36cc4db81ef179a 0x37d42d98c8f04fa 0x50c094847f1ce6 0x36242b68145027a) (w 0x4f42f587890cf2 0x9f6141813d0f1a 0x9f4031813d0e31 0x15e0a28d7b00ae)) (q (w 0x9f671080631361 0x1eb43d486bb13d5 0x239a141c7a10f62 0x3d7c7da467980ae) (w 0x3b923bec0570cf2 0x3cac7a74bcd92fa 0x11fc3be870118c3 0x2f3433c80571ebe))))) (q (q (q (q (w 0x3d7c33c877d0e02 0x2f64452405780ae 0x11fe44887311152 0x25bc2488db505bd) (w 0x20ec2f5883e8cf3 0x169c02b8a628e03 0x1df648d8bd880af 0x279234cc3150d31)) (q (w 0x15ee37685f70af6 0x158a4b7ca7710d1 0x14dc22785671e5e 0x34c40b49e599be) (w 0x9ec41f4a638eb2 0x4d44d34cdf8e9a 0x362613c89009aeb 0x1fa6c8c1ad0319))) (q (q (w 0x1ec26d3c007001a 0x28744054db394ca 0x214c13b88d2943b 0x15c3de4db59042) (w 0xe726ddc33b0f7b 0x370628b8be597ca 0x37263d681f70e35 0x1b44454dcd8f32)) (q (w 0x4a416f4dd58f5a 0x37d64e983529be3 0x2ea2707c2151692 0xc542174ba9840a) (w 0x161c1a888ea9c53 0x2fec0f08b8f0762 0x250433285351692 0xe64426884314b6)))) (q (q (q (w 0x149462f852a91d7 0xeb418684e697f7 0x1b4c0b8805b0aa2 0x3b4a2a8c3b50fae) (w 0x25262fc65f061a 0x3d4c4454e2d93c6 0x207407187a89c7b 0x5b40b88b609c7f)) (q (w 0x13602680a896c3 0x106620c84671005 0x142215bc2b70c0d 0x349c71f4467840a) (w 0x1aec218842f19d2 0x9ec3d84509885e 0x1e9c42f46078e86 0x11344e247a78f3a))) (q (q (w 0x1b72401c7a11daa 0x2a12693ceab07ae 0x1f9c6164e419b5a 0x30b66b08e6b0ff2) (w 0x200e3a180551005 0xf2c6a083db15f5 0x39165ae8d971566 0x36cc13c89d50e85)) (q (w 0x391e3d8879504e6 0x25a2725c4f71f1d 0x39467058e250f06 0x390424c877910bd) (w 0x21bc4370932 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1805979736741134342),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(14,8117112376369988747320),(30,70730204160208885702017159),(34,14832697374),(38,4381525421720729461004257048363161),(39,4888635183947949998675866315522182),(40,941344690761965702),(41,8597119583838906024081),(42,516126),(43,1581239),(47,11677450286),(55,193138595101796551330933891078),(56,936862535235518603),(67,8633913992795529773222),(72,14362001441),(74,1085492867542261913),(76,84628054252200188509888531),(77,12885426239),(84,534854176828936409132123234440),(90,1053962723153895571),(91,1085496718114963632),(95,1572993),(96,990909026748571795),(97,792354168587414062539450212384),(100,1103480874954039442),(101,995394484165582994),(115,1400667868462891030),(129,1117025214511292585),(133,14942272563558670942214),(134,222853085791537283609869303823),(135,14362787926),(140,990898033041604765),(141,103367400738063698075328543),(144,8892389106002360287401),(145,7261357683982152167595585436925958),(146,1085494517749383337),(147,10551816850933027094542),(156,1089977223501455474),(164,80273610948643),(169,4722659250934043246624),(170,873792345753075846),(171,873796743799586950),(172,124804368777350),(173,26911473698),(174,873797843311214726),(181,107214464712872),(187,1324087980348203014),(188,1324114368627269638),(189,6125540270296251815459789973307426),(190,132502694854686),(191,792729753027199111),(194,9150638968851158327395),(196,819750800968704134),(197,7464540810438159721649265409916958),(198,8486322025807343861928),(201,1026939475719635104),(207,14765400237),(211,136905372663886),(212,163834346553387),(215,517519691585273118271856623762),(221,73450951463264431780536494),(222,70730646913613845308473515),(223,1053937981860438154),(224,1053944578930204810),(225,1053944579064422538),(229,129204428841130),(235,11142342363015744405542),(239,639039),(241,574474002033364376239985836209),(243,1080966727188471920),(252,4132521059414798778384),(253,4132521067661337313296),(270,594274090083935937877033230478),(272,1080969475564880016),(273,8634112159971199967296),(276,93694038682141518159069203),(279,19949416089176351397003270),(280,513446645296685062),(284,927825091357057057),(286,8965991420966902775942),(287,7121280982050149761170),(288,1089973376620331187),(289,1089971177462849682),(290,1089973376486105234),(291,1089973376620322962),(301,1089991520709894283),(308,1053970420540760265),(309,995415378242396298),(311,3408064),(318,6641602578039987363855),(320,136355549249665),(321,886440030384621484793053626398),(322,1117024661936545921),(326,9187537022176158195865),(330,1035907085977903119),(333,1364638521352568854),(343,1117024661936734337),(346,6711361570),(347,14362820694),(348,516155),(351,71946493676246668789299004826024402958),(352,8929215044004330766482),(353,579424854020289055635369484460),(354,134154445922488),(357,14508844018487257410486286),(379,14942313105852063088706),(381,8670996659618042208395),(382,9187577554574280925337),(385,72846304045474638944657577),(387,14508844018487257410486289),(388,120410953392322),(391,2616646264619332433982825649348625),(398,121510733349058),(399,12027736546106405347334),(400,12027736550504451858438),(406,8560329705973458714759),(410,4722848421910810181674),(411,1035945026109628550),(412,8486466158589753508040),(413,1572927),(418,540489686490685474),(419,120960172171409),(420,1085469777194246313),(421,1085492869018960032),(425,1085496718115086536),(426,56521746426765325401006094),(431,7505090787060779112545626662371378),(432,70126110248350486008963208),(434,9187582063122516213954),(435,11142617080943813640206),(437,1486237360290627659),(438,1783483732595408971),(442,1085496717980950733),(446,8412526041763293757582),(447,1053955576194228362),(448,1053962173263995018),(450,1504253408134668358),(459,1085489020795371696),(461,1504246261309063238),(462,1504246261309063182),(463,1504246261309030414),(464,1504245711217672206),(465,9150575971789333659800),(466,8892357570357997478059),(467,596757225156504630374375481510),(468,73148646198845036336513074),(477,247613398288011824690650169360),(480,8412670175645416308881),(482,1121528814205788361),(489,8892357580805304238225),(496,247615514129579597174357114886),(499,1026940025743884441),(502,12470512453668838203410),(509,981902380739747986),(510,1089988771796639890),(511,1089990970819895442),(512,1089990970954113170),(518,105565331505198),(524,72846340947973834647601346),(525,9150688561780017922200),(526,990911229328621725),(529,105565398171712),(530,74962330125735402503815342),(533,7969961829224621981831),(535,1540279456911474758),(536,1540279456911474710),(537,1540279456911376406),(538,1540278906820018198),(539,995391735654916129),(540,132505044271264),(541,8412706208840616001689),(547,12618090910408099020822),(551,8707921672962785812686),(552,8412683685344585466016),(559,10551830369978246414353),(563,1121528812326477993),(566,132506923409581),(568,1558296054712647754),(570,134156526633137),(575,6774919088359793276237139554197518),(580,1026941125121343645),(581,16175030477),(582,134156593627341),(590,1026942224498704541),(591,24898437182),(592,12322906976431257542726),(593,69520134529876093897367686),(594,86441406191725022686732313),(595,72846193301954303540723881),(596,1094500067804045506),(597,1026940026482204866),(600,14496800913),(606,16309256371),(609,194620672491619),(610,8412557572458243514535),(611,5030641767175432444328564204421298),(612,105563922047040),(613,16242262243),(618,4722875446807511941168),(623,930969599633459168234279731234),(629,9150575971788393996440),(631,128106460790951),(632,1117024664621465777),(636,74962403921718345767469234),(637,38688024556625135568863249),(638,932341339932188702),(639,1621361844068098120),(640,1117024664621220017),(644,103371644007166285533864018),(646,1117024664621465800),(647,1117024664621465768),(648,1117020816129196200),(649,1117024664621220008),(660,71335294263840300300902575),(664,490950640211165218),(665,213312772874316),(668,1085496717980688557),(673,75264524556531677361733805),(675,1080994218401956012),(677,15839289450),(679,9039990090635966808258),(680,487334531986583714675317283691045404925994),(688,8892380109248801398926),(696,1053957225595887754),(699,9150512907648506642489),(701,567631201917651216325806397450817454456882),(703,16309313723),(706,16644792507),(707,75264524660125464578768974),(708,544730190538629478712951111702),(711,12323415953557894586438),(712,13726043988680449474610),(714,1990869),(719,1117027414004367540),(740,12618117929806504124441),(751,579425762264351426477561602252),(753,1121528812326690992),(755,8966144560948701626562),(756,28455206974),(758,4464621029226359275576),(760,1751936541212688390),(761,8486466158039661658246),(762,1769950939722170374),(763,3416435),(764,1787965338231652358),(765,1058448728514674830),(766,26039058466),(767,1823994135250616326),(768,1842008533760098310),(769,27448344610),(770,4340945713076962873257666510241806),(771,1116976274834137118),(772,136905372303390),(773,3547439),(774,27717009470),(775,13577348635934797389872),(776,9150454355355390812312),(777,8412701705241391390923),(780,3318037),(781,3449113),(782,3514649),(783,3547417),(784,132505849757903),(785,3383583),(789,3514655),(790,4722645723640808783886),(791,26374602786),(792,26643038242),(793,28992077886),(794,916111901088998416896095567906),(795,27112800290),(796,12550791341),(797,8412557571358731878568),(800,20066369570),(802,1026941124584145049),(805,66801232157986431163744398),(807,599235825465752491327342788769),(808,12323415953557894586382),(809,9150666003644001427535),(810,96718529974000387191210001),(811,9187505490383173443778),(812,8671010166567827783815),(813,132506722099376),(816,3547447),(818,132506923434160),(819,80273610948675),(821,70729798237272470224715911),(822,15839494261),(823,316932297167877614730114940942),(824,3547457),(825,3187015),(826,247613398103517356855681761286),(827,8356949506672030896337829201444889),(828,614091408353126405223377903776),(829,15052993570294320398402),(830,3318087),(831,80273610948709),(833,80273610948638),(835,3023183),(836,1504317179809054734),(838,12550791307),(839,72544183090809514660061227),(841,1121521666105114818),(842,1526756559844163590),(843,129207382008015),(844,12323339328593024638990),(845,16712081601),(847,3514711),(849,534854175943384603354314457224),(850,111225898279994890608189457),(851,3514715),(852,1035908187906162790),(853,1035913679893553191),(854,1080944184179867760),(857,8892389113699881304268),(858,118761148924064),(859,1932092074401251350),(860,3481959),(861,1035941169831927838),(862,1116998272919207993),(866,134706080973008),(867,2973999),(868,12349341825),(869,3481963),(870,38689795484596856347287584),(871,72846414644858892733243558),(872,1117024658647949328),(873,11142297321521979711530),(875,85771705991302),(877,702640711069343775),(878,9187505479386580361361),(879,109415461452963107158966287),(880,36225641522074530447049402923450884118),(881,702645109115854879),(882,8486484121854260568154),(883,86441406191734919298015257),(884,827014676889565655717609332750),(885,118761216016448),(886,4722888963653842223154),(890,199018785882147),(892,13960339651),(893,878307482668359705),(894,1053922586415644778),(895,1121528811319795872),(896,1117024661466521658),(897,15705358563),(898,2040035),(899,3416427),(900,708160039082588124210381963295),(901,12550856851),(902,27918336062),(903,28186771518),(904,1859767),(905,316947410474810426097557692478),(906,130307833077937),(911,72846193337987499277435056),(912,477436539975327778),(931,684627416971264024),(932,1116992773347090489),(950,4722762847470307696671),(951,16309256373),(958,316946806011882599434980302862),(968,1085497266461343889),(969,129207314825423),(979,10268844062),(985,1026942225102684305),(986,70730204164734479723012267),(988,819735405792378934),(990,12953534527),(992,864771402066083904),(995,122408203798455938494070850),(996,299616552525258930575983132742),(998,927821796849270862),(1000,93694038668630720015155215),(1002,981864992377716826),(1003,4722830383870988599310),(1005,8892357585203887792322),(1007,316944992623171196288982704190),(1009,32342160285473544417697806),(1011,13490135185),(1013,931042135182645058132356423745),(1014,13893132430),(1015,1094507213555638318),(1018,14631010363),(1019,118760746262673),(1020,1026941674339901585),(1021,38219483505843848957755572755376619542),(1022,14765744203),(1023,15089733922307694649350),(1024,1933525),(1025,529893348547321948971647754270),(1026,14942272563556993196038),(1028,73148424774874558769938546),(1034,9187505483784627167389),(1047,72846193333485549387350210),(1071,125357345939601),(1076,1026919683100868776),(1087,7505090787060779112545627602010162),(1090,599235522975885525957647655083),(1098,931042139757982528365619109953),(1099,38689611206323248063561770),(1131,864786795631353905),(1132,196819561537603),(1133,1121502421832769696),(1134,73148646149317541506957516),(1135,113813011112078),(1136,869290946692645017),(1137,11142342353119804121105),(1138,1035947773545725983),(1139,132504104575136),(1140,32644945066125572801159182),(1141,4888642615820090193925519243870272),(1142,1116994970223075359),(1143,783720353071489158),(1144,1058459725644046478),(1145,3449209),(1146,13909421554458692288560),(1147,14832844859),(1148,1085496717980688559),(1149,1121529913986072753),(1150,13872496542763753201752),(1151,316949223900415307494430392345),(1152,4722911482202137542712),(1153,14429241374),(1154,38689869460746876463071270),(1155,131956026589296),(1156,8892371100401084678320),(1157,4722911475605067776056),(1158,4464634545523806371902),(1159,7302553858654636807933865931235379),(1160,1058466323519676623),(1161,129205167079599),(1162,15839617219),(1163,1026940026280878283),(1164,8892393606853006991505),(1165,22482518078),(1166,8633913992243559088167),(1167,120960977592459),(1168,3547423),(1169,1531947),(1170,11806425149669892284448),(1171,16308986003),(1172,28723642430),(1173,14206428078128464511811598),(1174,114363101405199),(1175,16175161501),(1176,13872496542763753201720),(1177,11142315338119512449038),(1178,113812742217870),(1179,11437526296992653131814),(1180,136351656714294),(1181,72846340956976084891861126),(1182,16375980203),(1183,121508920508480),(1184,132506923630800),(1185,36574249186331140179812377),(1186,132506923581642),(1187,869297544836251801),(1188,132505648357536),(1189,963850593868234838),(1190,3481935),(1191,1085473625417785504),(1192,132505648308384),(1193,3514703),(1194,2744623),(1195,3449143),(1196,14832549942),(1197,958494),(1198,12953297044),(1199,837749804301860922),(1200,8412710713539755106498),(1201,100066296062006),(1202,1026939476189397152),(1203,14765744211),(1204,1026934527514378393),(1205,252563344724350999822212415494),(1206,125359158264002),(1207,1026941673333424296),(1208,120960977592525),(1209,14698537165),(1210,981872689965383758),(1211,125359023997088),(1212,3481903),(1213,4746653366473757432139193024839874),(1214,229),(1215,1026937277300465858),(1216,886434588447054839993682411584),(1217,100065826299958),(1218,614090802155988457352766619792),(1219,14765744323),(1220,1026926829993549984),(1221,284752808613717738307371589654),(1222,195611453197918226425913270294),(1223,1876188),(1224,3449175),(1225,1292581477406097430),(1226,217903743633626957657296543758),(1227,3383639),(1228,16242155634),(1229,2547999),(1230,74960485185570012660121622),(1231,4722830383871055749134),(1232,72846193337989148746285250),(1233,2810191),(1234,1053905541636317214),(1235,106114617548960),(1236,9187564032778806075537),(1237,1026942225773822146),(1238,819743103379947574),(1239,120960977485984),(1240,98967590600734),(1241,1058448728581857446),(1242,12215238719),(1243,132504104665263),(1244,1026934527514353817),(1245,1053969871657287846),(1246,1085463728806281351),(1247,8892308039009373126816),(1248,4722762847470307754006),(1249,968388282987126926),(1250,38689426653311919024750614),(1251,132505983918158),(1252,65289927079803932852248712),(1253,1035945575462789254),(1254,70730646913613844503167147),(1255,16711393433),(1256,16308986037),(1257,132506923376816),(1258,12953518233),(1259,1117024662808698958),(1260,68916594074383651178070176),(1261,3189387696257965523102082052906634163328851990),(1262,1974335),(1263,16309387477),(1264,73148646198845036336398366),(1265,16175112400),(1266,596758131740188882953326665908),(1267,8892357585753777774786),(1268,1117024664687747178),(1269,13208413754460270542886),(1270,8892199937224012529820),(1271,136355549028382),(1272,14508844000472858901004302),(1273,1117025214175510701),(1274,119857236893726),(1275,6287829247410538579271863773609990),(1276,3481969),(1277,337595668729131502274592191828256583049230),(1278,1116994424628682904),(1279,4722659247634904252433),(1280,1117024664419311718),(1281,3449203),(1282,16309387445),(1283,118761685803158),(1284,8486484158686758821927),(1285,1085488471173963936),(1286,12549775403),(1287,1794243),(1288,8412710712440176369806),(1289,113808983597127),(1290,7651246166),(1291,12550873269),(1292,153521491862228812826698629134),(1293,16624574905800796888285198),(1294,9150449853955188408377),(1295,9150454355355659141272),(1296,450396248902615046),(1297,105565398024256),(1298,106114684625049),(1299,91277847263391892178780174),(1300,8486367028263948935232),(1301,9150639008432972570679),(1302,16711041110),(1303,8053997654),(1304,7651115062),(1305,936862532081139847),(1306,8633913992245169733770),(1307,9150670557278186832066),(1308,12550594707),(1309,1116976274834137143),(1310,284758853980834193189330411567),(1311,9150639005139001606187),(1312,8892357580805304344770),(1313,1026942225639727298),(1314,864721918002200606),(1315,14161502355),(1316,13208332681418425950255),(1317,16242229475),(1318,129207783759915),(1319,1058466322848465038),(1320,7600923345158597246998),(1321,792320315233275877971072516128),(1322,9150675063626861584556),(1323,10552627581334896435214),(1324,6490985146439753263439996122431520),(1325,132506923581610),(1326,13577380163331547791408),(1327,14765629643),(1328,1802357),(1329,8043600154838469697559),(1330,864791192133902366),(1331,1116999922856960055),(1332,13651108582383788974135),(1333,1085495067505189009),(1334,9150670557827942711496),(1335,8412701701392228221122),(1336,120410953302163),(1337,1117027414004408500),(1338,14698561693),(1339,14765433011),(1340,3689646082556168495127),(1341,136901614215339),(1342,121509458231453),(1343,1072128614883190181315853074446),(1344,109411771653779054783848495),(1345,16376365165),(1346,105563586494497),(1347,9150269686871960772624),(1348,990912328639324365),(1349,14765695187),(1350,1103514963975757970),(1351,120960977658003),(1352,1085481323139809415),(1353,8634058125577939419334),(1354,1802349),(1355,1085497268072218825),(1356,136905305702581),(1357,68916889271832825082429585),(1358,132505110683753),(1359,1117027414004564148),(1360,8154325634935834697792),(1361,8412701704691098599584),(1362,132505916866767),(1363,279805883901577742343670726688),(1364,1080959577744744497),(1365,96718530190178666863132697),(1366,1080943079768596527),(1367,12550815787),(1368,1116998270905163831),(1369,1026940026482163906),(1370,7084234306634415071249),(1371,113643749955257344492838937),(1372,614091408353099383626083336336),(1373,3449191),(1374,5050916749441006070399324900663490),(1375,4624936620792319960538468557439124),(1376,1085492868750647490),(1377,4888642609167123829279550442242080),(1378,1053962723422486666),(1379,8855301946026721869968),(1380,8412710712440109154446),(1381,133056410042454),(1382,133605428519127),(1383,1794258),(1384,16175161563),(1385,132505044336838),(1386,106115221422129),(1387,900821639964467334),(1388,14497194144),(1389,614088989689740372977409851544),(1390,14832582714),(1391,14765596832),(1392,15839469781),(1393,1794208),(1394,8855486591412219510928),(1395,16616952421097869411162021853980262431),(1396,16308986039),(1397,1058466322915647686),(1398,1999067),(1399,6715263390866586460175),(1400,6715398548333900587023),(1401,120960037953681),(1402,1089977223501201424),(1403,2028466290842674116885172300431366),(1404,16926990841650492131688462),(1405,1080982672120594589),(1406,916185041101089603360561643579),(1407,1085497268072095913),(1408,133056410091634),(1409,516151),(1410,129207784562893),(1411,2332702436106670082195404007612430),(1412,7564079388915934544008),(1413,911198831243593593497186000944),(1414,12215238702),(1415,120960977551443),(1416,1026934527514648729),(1417,12953321529),(1418,4722645736836559159318),(1419,38690090731581227435180057),(1420,114363102478471),(1421,106114684551225),(1422,132505044336775),(1423,14765654049),(1424,132505916383377),(1425,8486322008206566809616),(1426,16617195862012337906097615151594356742),(1427,1058471271321845913),(1428,15906570445),(1429,13208413754460270772294),(1430,16712098028),(1431,136905507045596),(1432,2028456387322359838346025126608914),(1433,8671005660219488985293),(1434,581901340111435754874072055943),(1435,129207314825421),(1436,12618090908207934595091),(1437,8929309605300572397682),(1438,11437373169657520209951),(1439,69520835551190734189486122),(1440,14295892128),(1441,132506990280809),(1442,1099008066752938178),(1443,963853886832238615),(1444,132506923434153),(1445,1974477),(1446,113812541128848),(1447,96718234826095207838384153),(1448,12953321521),(1449,15772377293),(1450,2028466291749552967052931537059858),(1451,450396249506594822),(1452,120410483171473),(1453,200118633341009),(1454,13758603409),(1455,188030850195478),(1456,6272532552837344190503),(1457,1094500066327388328),(1458,16309256405),(1459,120959769223321),(1460,1058466322848489614),(1461,544971292731113504),(1462,11843386222601269084216),(1463,1094481374629716102),(1464,38688024552122085697331214),(1465,86446092011554648097275951),(1466,14765662413),(1467,16712098012),(1468,13959930009),(1469,9187505488733436240066),(1470,460546339559227581787894169614),(1471,911194901644447085988177117259),(1472,1089990969074270239),(1473,1026926829926441120),(1474,299607786669183913019509448718),(1475,2398324455051618361358),(1476,222108462825515),(1477,2596448044912875701531488238747673),(1478,1085481323139833991),(1479,1085496717980852429),(1480,133603213615274),(1481,15772115119),(1482,119860794843279),(1483,4464621029225822404656),(1484,11437499272096421175318),(1485,12322780866295170981919),(1486,26297162157928485549760526),(1487,118211459940505),(1488,1062978719844114637),(1489,1630361895557636170),(1490,38689574245281106435366974),(1491,16175161564),(1492,8892357563211104788655),(1493,109412029912708484048838735),(1494,132506923327594),(1495,72846488535441069952966801),(1496,61579966644258),(1497,16443203765),(1498,132504104468625),(1499,132506990485703),(1500,132506990485680),(1501,1085495067505336465),(1502,911196409776455571236798726174),(1503,130305953980587),(1504,10551929453568162258958),(1505,24227119138),(1506,16376537323),(1507,103367400792108542871592982),(1508,14698561611),(1509,130307900137659),(1510,102816418201768),(1511,132506923507913),(1512,1121521665433944224),(1513,8892357585203552075936),(1514,136355684114605),(1515,128657693171850),(1516,100949475365900790123339790),(1517,15772115117),(1518,8892357585203753402528),(1519,8892389116999087325378),(1520,846816881224440323224990384150),(1521,132506923376800),(1522,1634850650502807566),(1523,9150666052577034363022),(1524,569495943164133042764090966038),(1525,599233709292125307270466224332),(1526,1794165),(1527,8194979881215310306588647251050566),(1528,16711909557),(1529,1765467132109578246),(1530,111834272093205015993049138),(1531,54979474079787),(1532,4722888963654916128830),(1533,1058470170803470504),(1534,7158178969948368552070),(1535,14765236257),(1536,8892393620597372199057),(1537,1089988771729023122),(1538,129756399468738),(1539,136355684163757),(1540,8633913996085943459883),(1541,102816753819818),(1542,8486479672687237652682),(1543,100061665517622),(1544,8670987639222433071242),(1545,12885418031),(1546,28724166703),(1547,16712040629),(1548,9187505490382368080066),(1549,75264340161154582289383618),(1550,60453412252694212653424774),(1551,111829881547431942942285874),(1552,1040445877025063113),(1553,1117022464725639347),(1554,132506923434089),(1555,16175161461),(1556,1116992773615525945),(1557,3689758678594166710278),(1558,68916409543874924428599441),(1559,133605361270931),(1560,1058460275534569670),(1561,8892389114799325806786),(1562,8855473083357954695207),(1563,1666430276136091730),(1564,7083946088905130237974),(1565,133605428519059),(1566,4722722293080878473238),(1567,981904030141407378),(1568,120960977182867),(1569,9150675063626861543596),(1570,15906332845),(1571,1080994218401956027),(1572,936862535436583047),(1573,12618090910408166268950),(1574,990909026748571801),(1575,12618090910408166268998),(1576,111225898316026437949849648),(1577,6862837357200896417807),(1578,27808651550416138681237526),(1579,34155069282441684479819793),(1580,8486322025257252274310),(1581,9187505489833484697794),(1582,1085492868280811714),(1583,1400728891425480726),(1584,981886985429156008),(1585,1121521665501053088),(1586,16711901397),(1587,16926990841650492131713038),(1588,981884778284761119),(1589,981886985562406943),(1590,896312544523829383),(1591,113262650990670),(1592,132504104591520),(1593,8634058125027579117706),(1594,71032730812578761746538634),(1595,120960171901073),(1596,106114214731921),(1597,106115020095641),(1598,106114483224721),(1599,113810192179345),(1600,932341891634348177),(1601,8597218666330316988586),(1602,72846303919362302492926121),(1603,8412526042313250930856),(1604,120410483466397),(1605,222109201481812),(1606,968388282986668167),(1607,98967590600860),(1608,8412701704141745488066),(1609,1085481323207401670),(1610,594273484477192838319001878550),(1611,1103514961828012178),(1612,1117025214175502509),(1613,15975159617400802197518),(1614,873796744135131270),(1615,1434587951502147213912616577176890856406151727008868122638),(1616,8412701699742960730254),(1617,7158124910807975280774),(1618,11437499272096421175334),(1619,267427389981714203185978359822),(1620,1058470171944542378),(1621,3800479675433942835218),(1622,8855274904080005603375),(1623,111829918476942290041921591),(1624,13960241230),(1625,4722645732437975711782),(1626,70729023428980979902242951),(1627,6643924998),(1628,132504104665261),(1629,12322933991431280402446),(1630,9187505483234871058577),(1631,106115221545105),(1632,14698496157),(1633,8080637785668266156178),(1634,120410819158218),(1635,1089991520709853330),(1636,68915671633582329186009230),(1637,85771571175457),(1638,12617969311017995788313),(1639,1794261),(1640,8412688188943541469341),(1641,60148302691345953974730774),(1642,72543961761472906203021454),(1643,1049465171377447046),(1644,1035947225669755014),(1645,9150666023438097121409),(1646,96720485545050481082433568),(1647,9150422813657874776121),(1648,113259361722383),(1649,12322888959833724805134),(1650,111225898279992691517685777),(1651,255041945181199821217651351566),(1652,12617969311018801094687),(1653,26296202859679909463449614),(1654,105563586428961),(1655,927847080649941007),(1656,1089970077414260850),(1657,8412584591307564245134),(1658,837768498281513018),(1659,12953452697),(1660,103367622207080622914215958),(1661,16712081537),(1662,12215091263),(1663,9150675063626861543601),(1664,136355684122804),(1665,614082942625356764696279244815),(1666,134156526633132),(1667,8080646800015084404883),(1668,10551893420373096783894),(1669,1026934527514321041),(1670,7084198304778652606528),(1671,71032804599555056316268682),(1672,101716571013289),(1673,995415378779332754),(1674,6862977020473640075402),(1675,129207784300717),(1676,8892375604000108069040),(1677,13577312602188029632529),(1678,708167595791243854139286085654),(1679,9187532497135450030186),(1680,8670996655769617359042),(1681,10469728315),(1682,1089973926577488018),(1683,9187505476085763776657),(1684,8486321992267675230262),(1685,9003092074696912765099),(1686,1080943078694838302),(1687,99516541018265),(1688,1058470170803527855),(1689,73148646198845033249505318),(1690,8006823787224095662222),(1691,14765260889),(1692,1053962164874338334),(1693,136355683721389),(1694,1094498968359362738),(1695,932341891634372743),(1696,1026937277300359313),(1697,544759810438699652340968259606),(1698,2596448044912875701531488238821401),(1699,111225640025577860217970735),(1700,96218407903247),(1701,8412710712440646025373),(1702,27717009467),(1703,1089999768119959582),(1704,136902151110825),(1705,1612345298226266150),(1706,1026926829389455513),(1707,8892357585203820658882),(1708,1117024664621359272),(1709,13355929156955920621615),(1710,911198831170329092483483123760),(1711,1058466322915647630),(1712,113813010899089),(1713,120960776151197),(1714,9150422813659485626426),(1715,83568655515672),(1716,9150404799260976144438),(1717,1116941641694035993),(1718,1117024664621293736),(1719,9150675058121249792105),(1720,102265051111454),(1721,886401642303803689267353755663),(1722,869290946961055897),(1723,1080981022584717456),(1724,824239005419749462),(1725,12953329694),(1726,106115221545133),(1727,132504641339545),(1728,1085473625149415454),(1729,132505177284623),(1730,1121502422503882782),(1731,15503081502),(1732,38690090862199910749888537),(1733,8634058125027780444298),(1734,16711688345),(1735,12550840467),(1736,71032878224385271357874344),(1737,1026941124584145053),(1738,68916889262825625693470880),(1739,8412683685894341279904),(1740,927841582420713487),(1741,8892357585202746769589),(1742,4665414777546231610184400822984736),(1743,106115020071065),(1744,16309248213),(1745,8707921672962785788108),(1746,1080994218401956011),(1747,113259563843727),(1748,1085494517682217105),(1749,1794250),(1750,106114617442449),(1751,13208386729564038815782),(1752,8670996655768946098318),(1753,1116998272918429726),(1754,9150666030035837517881),(1755,8744810635517526139046),(1756,130305752514731),(1757,1523775),(1758,108202698242195238399959087),(1759,96768767614991),(1760,32644945174223510810738702),(1761,12953518225),(1762,16175112368),(1763,614091105974070521880817033383),(1764,1080943079768596510),(1765,74961518347386323484606616),(1766,1080969473349263390),(1767,106113676853264),(1768,7121168354119737008158),(1769,1080981022718935184),(1770,1080977167783157775),(1771,8892389113697733558444),(1772,1765440743830511622),(1773,936862533691826311),(1774,810742502202212376),(1775,124806650757288),(1776,38689869460746876731506730),(1777,109412029908202684592807978),(1778,19797934114),(1779,3689592034413173293062),(1780,106115087212598),(1781,8412557571359201657000),(1782,8707921672962181816463),(1783,8929151952371149840465),(1784,12953452577),(1785,1933531),(1786,1085496718115086512),(1787,13651113095330339184727),(1788,136902151102633),(1789,1053941280395296874),(1790,103367400738063698075312153),(1791,1026919682631098536),(1792,9150548930945954291766),(1793,100067639099455),(1794,927840490828922958),(1795,113643749955257346237980728),(1796,8486430115490425069607),(1797,85772108693537),(1798,788223404419457159),(1799,1085496718114955433),(1800,34088149114895),(1801,12483526747),(1802,4746653355894328173782950527434919),(1803,963872585039691799),(1804,963870386016215063),(1805,69518842685763405895426071),(1806,8043438017558255984671),(1807,14832697538),(1808,810742502202146832),(1809,1035926881885814886),(1810,1597596),(1811,125359158263964),(1812,12618036865563303231567),(1813,702640709861367823),(1814,1085481872425984153),(1815,106115355648058),(1816,9150620988537844391975),(1817,133053390143579),(1818,932341891634348167),(1819,100949106358957323512569887),(1820,11437373169657520111647),(1821,27112939559),(1822,8855473096552094556231),(1823,1035927976699158551),(1825,1080969473349263407),(1826,8412683678194806792337),(1827,136351656124446),(1828,38688541092472550863323153),(1829,2596448044912875701541385454092302),(1830,1035911484024561697),(1831,12953444497),(1832,932333094266077217),(1834,963849490866233359),(1835,747805852612919974604967370790),(1836,1324114368627269655),(1837,9187564041576644100256),(1838,4464621008333423632416),(1839,1914089222441812010),(1841,1085496717511090311),(1843,8412706196192943644817),(1845,118761148645521),(1846,8412688181794434162833),(1847,1026927378205712529),(1848,62265435670790992851886102),(1849,133057081778349),(1851,1026941124584415389),(1852,1085497268072161425),(1854,1035948325181448397),(1855,708167596529302768272017711126),(1856,12953452701),(1857,14351864157160289329175),(1858,8412692693643553161369),(1859,1085473625216540847),(1860,7342509607433160083541756932866082),(1861,87971467567251),(1862,8412706208291061620930),(1863,1247533382947192838),(1864,1933469),(1866,14765465781),(1867,12953493657),(1868,108816532174566936611143718),(1869,767614100285683728870908674079),(1870,445886602833879058),(1871,14351864159359312584710),(1872,3689646084755191750662),(1873,136902151151776),(1874,75264524628587072846315680),(1875,9187505483785298264224),(1876,75264044981717607803781277),(1877,9187505483784626897053),(1878,122406174417886809864421391),(1879,200118633341003),(1882,846824135369716858559388114966),(1883,123323642009942486707617830),(1884,886401340035455313957731221538),(1886,14698545312),(1888,129207985717422),(1889,8670811983992216232071),(1890,4888640139939716502281388394299568),(1891,932341341542989959),(1892,8929251073899921686642),(1893,122407096840666035289055247),(1894,133055404179570),(1895,1121528812259319953),(1896,83568722632727),(1898,117659959230487),(1900,1116978473857392695),(1901,1117023007769755754),(1903,599233708074473546525510582444),(1904,9150404794861318774800),(1907,3689740664197066539031),(1908,119859250954271),(1909,102265051111455),(1910,105559223697467),(1911,119859653853248),(1912,31131869222130632009891854),(1913,1523770),(1915,12550848566),(1916,12027736552154121953286),(1918,1103507265045233832),(1919,6862846396840844943391),(1920,1117012562408857631),(1921,16107659376),(1923,12482994207),(1925,40212879281571180919325734689263722610),(1926,824242854582894622),(1927,8154420235271450837128),(1928,13208332681419566997542),(1931,1035913682041299015),(1932,15839486109),(1933,1080962878159519856),(1934,16712081522),(1935,11437787504121773080598),(1937,13651432850903882489931),(1938,981890284365807647),(1942,1026919682966642856),(1944,108203104088588605979025455),(1946,12952477729),(1947,119860593377358),(1948,1053948423730757738),(1949,7626800101776549144912080545464376),(1950,134156526633141),(1951,1080949682139963439),(1952,8855491099955487432747),(1953,1080963428250927248),(1954,927843781712404495),(1956,14631256220),(1957,529900603208819065450215505934),(1958,1117012566838542367),(1959,981883686357368922),(1960,1080966172667240479),(1962,1080983769819512863),(1963,569517102317698549896393785358),(1964,981897980947316767),(1966,869295894964707473),(1968,869295894763405457),(1969,71032730817082911062605962),(1970,2089306092920087722017550950932494),(1972,450656116691009473866453155854),(1974,990911777272397855),(1975,869296444787630228),(1976,1058470170803527819),(1977,1035947767908229151),(1978,98968060395688),(1979,529893348546997650761049112590),(1981,1103514962096447634),(1983,8855504605810728960144),(1984,15827824379233628250134),(1985,75264044855604722401665196),(1987,1026939476256555202),(1988,824256598410469415),(1995,9150548945242827260056),(1996,9150548933144977547322),(1997,981868291314892833),(1998,15705055389),(1999,8412652158497255063705),(2000,72846193337990247385137305),(2001,8892357585202343837849),(2004,119859720757307),(2005,7158178974346951868550),(2007,1121502422638133423),(2008,8855473062466562695215),(2011,86441110967250403264217105),(2012,299615645461891771488432029721),(2013,56829527456619355599091873626943315990),(2015,873801144329126022),(2016,131956228186224),(2017,131956093894768),(2018,1080984316958097520),(2020,133053860290674),(2021,133051712675954),(2022,837749804301860955),(2023,74962330125735402235445422),(2024,614091105900292572028834799814),(2025,1085468127255675049),(2027,8486466157489234174016),(2031,7342742365850772844723108072390698),(2032,1085481322938507406),(2033,1085481319381712967),(2034,133051712741490),(2035,8855301948225745158288),(2036,8892326053407882608800),(2037,1089977225045024882),(2038,12322785372643577421855),(2039,8928872712701510950961),(2041,117657945956491),(2043,8929093428119875035250),(2045,13959954589),(2046,16241279009),(2047,564567156841040504083149226141),(2048,14496825501),(2049,1089985472456032370),(2050,1089933786348789785),(2051,133055739658354),(2052,1058466323519627465),(2053,65287787225962336526409864),(2055,8670811988390866698375),(2056,8412557572458444800142)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577967 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x39064708e97191d 0x10dc7058ced134e 0xa2417144378932 0x33b4705821f191e) (w 0xf9c026896c85c7 0x12640b08163051e 0x19e2026c4950922 0x19e60b285ab17aa)) (q (w 0x1e141408e4b0f19 0x392e670877b0f12 0x392a729c3b50975 0x19e40488e531e7e) (w 0x59c1f382dd0526 0x26d402f804d05c6 0x38947288ced00ae 0x10dc24a84991c16))) (q (q (w 0x1940fa8ce685c7 0x207c52988ce886f 0x314442b4a5390a2 0x314605f8853109e) (w 0x67c47bc48311ed 0x126415687729c97 0x67e72581c5033e 0xe72725c4991e91)) (q (w 0x13045954e5186d2 0x93c07e4e53862a 0x25f426241018202 0x12643c18e26849f) (w 0x384e7098830898b 0x3372713c19f05bd 0x33763a787631726 0x287a730c44d0ced)))) (q (q (q (w 0x277c0904e6580ae 0x4dc08a41218a6a 0x2124097873093bf 0x234468d873c9cd3) (w 0x1aec2234e7590aa 0xafa223c7a30f5e 0x21cc721873b025e 0x39ee42987e1116e)) (q (w 0xb6c16e8145043d 0x22b455b87589d27 0x2ade05f88911092 0xda42f486cb0a2d) (w 0x3ac605f884910a2 0x1a92732c13d1cc9 0x7cc2ab46a58772 0x31142d38d009d67))) (q (q (w 0x3aee5748c4582ca 0x12ea046c08d0441 0x1d0a6accd591ada 0x35fa6b6c7b1089a) (w 0x3a3c05c4ebf8286 0x3dc769c4091d1f 0x2e1430d8317014e 0x18c313899518ce)) (q (w 0x4a43b587770e12 0x34c0a2871919fa 0x1dc413c844d0ed2 0x19cc30a470980ae) (w 0x102402180b9063e 0x29c30d80f701f2 0x11340938b850c4e 0x2c341e48cd48c2b))))) (q (q (q (q (w 0x185402d80610762 0x4a43c1816d0056 0x34c0a2871919fa 0x15c3b882790ed2) (w 0x19ce384877b061a 0x10c420480411d1d 0x187434f80f701f2 0x19cc131865f0146)) (q (w 0x33f4094876b0eee 0x1da406981450e32 0x15c3b88279089a 0x264021896a8083) (w 0x197c02e861d01f2 0x1ddc020826115f2 0x1c6467e81290ed6 0x11343b480d3028a))) (q (q (w 0x1c2402b877104f2 0x26476984308083 0x197c30e869f01ee 0x4a43b5877704c2) (w 0x1dc413c844d01a6 0x171c70888f48ce7 0x1e2414084f711fe 0x16c1d883b50792)) (q (w 0x9e422685b719fa 0x1c243bd80570ee2 0x18642b98c8a91eb 0x102427080b90b8a) (w 0x186c4ab80f704c6 0x2e1431380a711e6 0xc6c33988f5024e 0x51438c8cfd0252)))) (q (q (q (w 0x9e4226876901a6 0x29e18680570ee2 0x189c00f861b01f1 0x34c63381270c2a) (w 0x1e2a00fc279089a 0x15c3b8822b0b52 0x10c18f45c58ee6 0x1ffc30e868101f2)) (q (w 0x1742e282610cbe 0x1e140208773003e 0x4a43b58777014e 0x34c0a2871919fa) (w 0x1dc413c844d0ed2 0x1e2200fc70900ae 0x824204840f0f92 0x185c0f581790172))) (q (q (w 0x17fc001816d0c7e 0x2c3407b809904c6 0x174030861f0cc2 0x10cc4ca86a100b6) (w 0x1ddc2268279003e 0x1c6467e81290ed6 0x1dc43b480d3028a 0x15c3ba400380ae)) (q (w 0x7e13c827b0ee2 0x1d02020c2391089 0x8dc4c4401f803e 0x8a2021c2ab055a) (w 0xe2c28b409981ba 0xc1455e40a78706 0x3de24d8b648173 0x20da114c37513c9)))))) (q (q (q (q (q (w 0x207a11bc8390982 0x69436942399a52 0x2444804830a863f 0x103e4a983a08813) (w 0x126e3328b490435 0x1aca2e2c7e71355 0x19d230ac5351742 0xcf41f583e30632)) (q (w 0x2e9426083a1014e 0x1b2c4a683691ca2 0x13dc79840a78bd2 0xfae5bf839c87c7) (w 0x126a30bc9531ca1 0x1eb230cc5351bda 0x186e429873b025e 0x210c39380951569))) (q (q (w 0x1cd404a461d909a 0x4b409787170e56 0xf0c25a461d8c3a 0x36c442444b588c6) (w 0x1f0403a89348c7f 0x2a7428b467380ae 0x17a435c86cb09c6 0x1c2602b80bf0982)) (q (w 0x1d3c3ba80c52015 0x313c21a844301aa 0x21241f289290d3e 0x23c46af830b0e6b) (w 0x2c641b1870910a2 0x210c42680bf079a 0x1d44278855108e 0x1c261cc81df00ae)))) (q (q (q (w 0xe640ef8d5f0e69 0xf2c42a8075017e 0x210c42688f10616 0xec02b8075108e) (w 0x1cd618683270062 0x17a435c8b2b0845 0x214c39a88510982 0xc401d884f0e12)) (q (w 0x19cc1868333064e 0x1f0405f839903be 0x15c3cc805710aa 0xd8c66346738b5a) (w 0x3132384c84f1bc2 0x238c3cc47358926 0x69458c83c910a6 0x25e442888270e4e))) (q (q (w 0x2fc1cc81df0bd2 0x19ac02f477780ae 0xe640ef87770f93 0x16c451488548eef) (w 0x69419a80570b5a 0x77c1b180bf104e 0x1f2402b88510732 0x1f041cc81df0eee)) (q (w 0x15c776477780ae 0x210c426863f0f93 0x209c3e0807b00ae 0x3d8a31fc77700ae) (w 0x1f2442448f18e22 0x18fc4788057104e 0x2934307463f8eee 0x1c9c4298e4311c6))))) (q (q (q (q (w 0x1ddc29c86188eef 0x1b641cc81df00be 0x18342f489790846 0x2ba405f884f1496) (w 0x16c402b839903be 0x108e02b863f0f32 0x14b459a8ae10dd5 0x215c628860f076a)) (q (w 0x21344298e430b4e 0x2fc427860d0db2 0x1bae1cc81df00ae 0x292c02b83c911d5) (w 0x108c2d886eb15d2 0x1f041cc81df00be 0x108e02b86730c7e 0x330a375c07b201d))) (q (q (w 0x1bac211477786ee 0x15c339863f0f82 0x10b465589048847 0x2fc420884b0c5a) (w 0x121467647c987d2 0xe640ef87990f92 0x11dc3cc806100ae 0xaac113857d07be)) (q (w 0x2fc38685f70e4e 0x21542d8884f0982 0x18fc0ef805f15d2 0x21441cc88470ce6) (w 0x8ba3e4c0570846 0x1f241af884d8146 0x2ba438685f70b62 0x2fc12a839903be)))) (q (q (q (w 0x1f0400c87bf1082 0x108c339863f053a 0x95442647c980ae 0xa7400c87bf1082) (w 0x127c1af484d80ae 0x77c4268ae90b62 0x127e02b80bf0732 0x2ba442a85b10e11)) (q (w 0x60c76381a3093e 0x18fc21188510f92 0xe640ef87c10ce6 0x376a211c057017e) (w 0x8cc11282710792 0x3b1c0d5805702c2 0x127e0c1807b03d6 0xdf410285a719fd))) (q (q (w 0x7ac76381ab093e 0x60c57486eb00f6 0x127e03d81832022 0x22d46f083631985) (w 0x2fc0ef88bd1162 0x60c76381a300ae 0xe6457486eb0b62 0x18415f449f893e)) (q (w 0x21dc3d7873d0c7f 0xaa41f48c368ce7 0x13046f081a316ae 0x5ec339870d0bee) (w 0xcd472a84d105da 0xab40d181d90a36 0x18cc305805f04aa 0x2fc2f486cb0dea))))))) (q (q (q (q (q (q (w 0x300c08846f580ae 0x4a4676848508ee 0x6466383630dea 0x15c0ef8423093e) (w 0x1392088c39915d2 0x145c0e7852d1686 0x130466383631bc2 0x2ab40f8873d0e6e)) (q (w 0x1b2c35c811103de 0x127c02f85b10bd2 0x15c05f81df0846 0x18fa088c39915d2) (w 0x1eac09784e583e2 0x21bc45987dd0e72 0x15c05f86330222 0x77c211849f00be))) (q (q (w 0xddc66341118732 0x17b2088cae90222 0x263c4b7449f84f6 0x151c5c684ea8c7f) (w 0x12cc4c786930bba 0x120c75e8ebb0282 0x1c3bb83cb0016 0x1c002811112e6)) (q (w 0x1bd60f781528223 0x14b42aa8e7b0f59 0x1b640ec81a30a4e 0x18cc306805b0c16) (w 0x17c55483b11526 0x34fc17f832706ae 0x169c287850d09e2 0x292c02b80bf03be)))) (q (q (q (w 0x13c627a839915d2 0x21ac3ec88af09c9 0x37dc449450d8e6e 0x134c26688a11176) (w 0x14440cc8ec48a1f 0x13c42d3800b1b16 0x1400384230b62 0xf247e847098222)) (q (w 0x13c42d38709006e 0x1400384230b62 0x2a441a947098222 0x135c02b86190936) (w 0x292c08884f10a72 0x1c243758ae90b62 0xd4e00280070846 0x12da24dce690f45))) (q (q (w 0x12da26bcea916f6 0xb8c4be8b1f1ffe 0x390c0a9812919da 0x2c02b80bf03be) (w 0xe6400280070846 0x3f9a278c2730b62 0x60c76381eb0356 0x77c278805f00f6)) (q (w 0x1c32278c0570732 0x58467f457b8af6 0x7ac2d381ab044a 0x1ec0c18ec70dd6) (w 0x1e82112cae900ae 0x24442e87cf09ca 0x1400384230e5e 0x17dc287863300be))))) (q (q (q (q (w 0x2fc0ef82250e1a 0xe64574811100ae 0x1cdc60f87388c33 0x1bac0978d4e8dd7) (w 0x1c2624d83e50afa 0x1ea43d18c1f0f55 0x21bc3ee82be8e5f 0x14343758c1f00c2)) (q (w 0x218427287308a1b 0x1c24397850d0fa6 0x108c554805f0c32 0x143c3198005000e) (w 0x77c112870d0bee 0x4442d88057017e 0x19ca286c39915d2 0x17c28687e51ffa))) (q (q (w 0x1400384231552 0x1c342fb850f0c66 0x15c05f81df044a 0x1436088839915d2) (w 0x5b415481a31965 0x186602b80bf04e2 0x14019803b18e5 0x9c401a803c8dd7)) (q (w 0x1428682270dd6 0x17a01ac4f10222 0xe640ef8aa90c32 0xecc01881a08a1b) (w 0x148c680461997f6 0x68c0ec805b0c32 0xe640ef86330c16 0x17c2788353055a)))) (q (q (q (w 0x2fc0ef82211552 0x9b411985a700ae 0x16c45258225006a 0x1c211839915d2) (w 0x148c1544221800a 0x1cec03087ac8c33 0x62e0c587a88dd7 0x117c6818fbb0e61)) (q (w 0x395437584d50316 0x186429381a303b2 0xec1d883b3076a 0x1434066803301d6) (w 0x1b6401a85a70442 0x1834315869f0c16 0x17c55489290c66 0x2fc0ef84f1044a))) (q (q (w 0x14003842300ae 0x2ba42d88a4b0222 0x62e1e480358732 0x158c1c88bcb0701) (w 0x444002818b1632 0x301201ac03506a6 0xf2c01a418b8e2a 0x2314555875e8443)) (q (w 0x124459a42259192 0x31142c5801d1a0a 0x9ec7dc85c31172 0x183437b803500ea) (w 0x2fc3198671044a 0x108c1cc81df00ae 0x1ec21a9c005000e 0x235445687671bfa)))))) (q (q (q (q (q (w 0x16341dd44f1913e 0x351c47e83130716 0xc4e62781f3172e 0x1d5c3a887650ec6) (w 0x20427883530eb2 0x1bdc36c8c150d3e 0x1c342fb850f0c1a 0x18cc3388225006a)) (q (w 0x77c02b80bf0222 0x1400384230732 0x351c1c583ba86a7 0x112422281f3172e) (w 0x77c3ab87510ec6 0x113413d80c28777 0x30ac3d840c38776 0x30c43d88ad0fd2))) (q (q (w 0x108c00c822506a6 0x19c40408005000e 0x143c30686d90c66 0xe640ef870d0bee) (w 0xd40888057017e 0x1d9c09687b08033 0x9ec2f687ac8187 0xc4a112c12d089a)) (q (w 0x1d643a887630776 0x3ff472680c3044a 0x17dc28780190122 0x1c3434f86d90dee) (w 0x15c05f8c150c1a 0x20400280070846 0xe640ef805f006a 0x18ea00cc11115d2)))) (q (q (q (w 0x23c29c8523042e 0x29b401883910702 0x2c7454883b113c6 0xd403a8111000a) (w 0x2ba452582210032 0xe4429a83808033 0x145488b1914da 0xd41e680750222)) (q (w 0x50404680928063 0xe2c298408d8796 0x11c018808c811f 0xd403a80570032) (w 0xc146e540198b62 0x362c1e587b512f6 0x7ac763800b000a 0x640c18ec30b62))) (q (q (w 0xc6088803500ea 0x5046b08b090f69 0x7ac01880470796 0x640c18ec71d86) (w 0x169c01a80750222 0xc61c78b188033 0xc201ac4e50c65 0x3a7c3d640318726)) (q (w 0x23634f843080eb 0x912049c0331465 0x2df43d541118b5a 0x8865208fd0842f) (w 0x19aa088c11104e1 0x2db44924225800a 0x128a122c27b089a 0x2762189c00500f2))))) (q (q (q (q (w 0x2d043f384bb19b2 0x1b8a1a9c3cb0b62 0x1de43c18ccb10be 0x58456343818ed2) (w 0xe061c08774871f 0xe4e25c8e85096d 0xeee50f8a1705b9 0x2a72251c6a708e1)) (q (w 0x269c67a44f1876a 0x14c63438ce48a1b 0xae4093805d1d3d 0x163609d8e4480bb) (w 0x18665ee89e71b2d 0x215231dc4991ccd 0x19ae09e813b1fde 0x1a1e15c82ab1079))) (q (q (w 0x208c44282c7100d 0x152445e833b00ae 0xab434382b9107a 0x2342343c2b9107a) (w 0xc1a343c68713ba 0xab43b281a301a6 0x208c43c88bd1622 0x1d92371c1f500ae)) (q (w 0xb841398ff718ce 0x1b8c4688b3b11ce 0x3ff403080571046 0x1d946aa82ac8dc7) (w 0x1c2645e812b0f16 0x15c4118b1318cd 0x3fc1ae8c1c8ea3 0x185c45540fb81f6)))) (q (q (q (w 0x2d42f58def1252 0x2f6c46a88d1119a 0x3ec7fb829311ce 0x223438487510eca) (w 0x1cf40308fc90dc6 0x1ebc11388070d0e 0x2ac11a80af000e 0x4fc63e8ff6816b)) (q (w 0x3ec7b08f0a81f7 0x3d743c540fb827e 0xd767b08cf10426 0x15c6788291143d) (w 0x3ec09c835d18fa 0x2bc11a80ab016a 0x5c42d188c6815f 0x1a1c313895704ca))) (q (q (w 0x2d602b8823100e 0x319c07dc06115e9 0x4e609480571046 0x1a1c05a80fb024d) (w 0x9e446a812901a6 0x89c3d782dd0272 0x90c1248823100e 0x1d9205ac057015e)) (q (w 0x92405a80fb9fd6 0xaac02b80af0486 0x12dc5798692815f 0x4e60fa8306816b) (w 0x38ca148c6870c65 0x3e8a057c8ab015e 0x25da1aecd7f1356 0x26aa30bc879117a)))))))) (q (q (q (q (q (q (q (w 0x1b8e72d84811d4a 0x2be7e48617015d 0x1b7a17dc2fb1ec5 0x185e2f4862d0d96) (w 0x208a36fc0d31a11 0x7bc33247098b4e 0x2fc4ff88068ea3 0x2bc42a87650262)) (q (w 0x169c46a47578e7a 0x9d413d88230eef 0x21543b287570f6b 0x1ed43b24757815e) (w 0x23423e4c0af10aa 0x113456147cf8d9a 0x9542d388d51462 0x1d9405788550d0e))) (q (q (w 0x1eba426c75707b6 0x188c42688230dbe 0x2fc34382d70cd2 0x201c3b280af10aa) (w 0x3542d9889c8c47 0x16c5b8866f1046 0xf6c4a484b91422 0x1ebc05f8855200a)) (q (w 0x188c4468fcb117a 0x2bc42a8765200a 0x26fc4a446238eae 0x21367f484b88cdf) (w 0x1d5c1ed87510c45 0x2fc40386870f9e 0x2bc42a8765200a 0x2bc42a87650f6a)))) (q (q (q (w 0x22742c6878a8c47 0x21e445e86e70ea3 0x1ebc272873d1242 0xa443f288771176) (w 0x21543b29005017e 0x185a373c807015e 0x1d423abc62d03a2 0x1e44296875701aa)) (q (w 0x1b340a988d103de 0x1b9c44683cb0f92 0xa443d784e50e7a 0x1d948028623119a) (w 0x22f445d88770fca 0x2fc403868710f2 0x1cf2148c0af10aa 0x21e445e81f110be))) (q (q (w 0xa440578855100e 0x1b9e04a878a8c47 0x22ec3f2885f0ce5 0x21544038879117a) (w 0x18cc3118291015e 0x3ff405780bf0d0e 0xa4634a83ec815f 0x296c0f781a30595)) (q (w 0xa8411843ed8cca 0x6e07c82610036 0xf7c5c987931701 0x295a07cc0af19d2) (w 0x248430f86610036 0x38c7fe868710ee 0x25a200dc7af1046 0x188e43c88bd1fca))))) (q (q (q (q (w 0x223442f8e490e79 0x21e445e80e30c46 0x23542f58ffd0d0e 0x16c441146238b46) (w 0x2b2c3d788d10c46 0x12c4221801c8c47 0x7dc3c5873d0932 0x19a47fe827b05ae)) (q (w 0x19ce2f586870c1a 0x285413c844d0035 0x19cc42a80571046 0x1d942f586870c66) (w 0x13742d188d50c46 0x3304455462391a2 0xb3c26f46738212 0x20f4339878a89bf))) (q (q (w 0x292c3d780af1a62 0x1f9426f46738c46 0x23c2ac44df9176 0x22ec3f284df0aaa) (w 0x177226fc51509ee 0xddc5b08695977e 0xa844558265091e 0x2e4c41e878b0212)) (q (w 0x208c0718a5700b6 0x235433985a7145e 0x1bdc490866109be 0x215430686330db2) (w 0x23440578687017e 0x19ce31188c70f5e 0x198406982a104c1 0x8141d347518c66)))) (q (q (q (w 0x98a0c0c5050302 0x113466643a784f2 0x1ed60a183928eaf 0x19923e4ca110975) (w 0x1f9645e87cf9bea 0x18ea403cd6f0ab1 0x1e2c43c88bd0cd6 0x1a1c0a981f70e7a)) (q (w 0x16463945ef8bde 0x57c0c640598766 0x33c22a3c5471b4a 0x13bc1d8483d97e2) (w 0x324a277c56903d6 0x38e43d74877864a 0x30cc1a5488582da 0x254424e48939696))) (q (q (w 0x224a458c397113f 0x224e43c8623117a 0x18c4cb80f91119 0x29644fd844d0cd2) (w 0x16c42d1882311aa 0x2b2c2138ffd0d0e 0x188c45e80950eca 0x4ec39e87af10f2)) (q (w 0x224c09e8855017e 0x7bc3e740f98f16 0x22f431180f91127 0x2fc1508b1481f3) (w 0x1f445b54623859a 0x208c52b80e304ee 0x19844908acb1ffa 0x1a1c16680bf0c66)))))) (q (q (q (q (q (w 0x1f463d785b11602 0x215445cce810f15 0x3f2416e48bb8fa2 0x221427948eb84e6) (w 0x2704319830d0cc2 0x23546ac844d0bd6 0x3a5c16e87650516 0x2b2c34380e31f92)) (q (w 0x33c402b88230996 0x824468820103fa 0x23ac07c88bb015e 0x1f4442a40f98f5e) (w 0x3f9425b40f981f2 0x9d43b28465200e 0x2fc46a81530fa3 0x3ff434382cd16d6))) (q (q (w 0x62e43c818a910b 0x22ee44680d71389 0x3ad20c5c18b1171 0x2274455876501ae) (w 0x2b045ee8a0b08ba 0x3e443c88bd0792 0x242a455c4b70886 0x117446a8d6f0d7a)) (q (w 0x2fc07c868708b6 0x7dc442445b8886 0x116c6a088858e7a 0x25b425b88ab11a2) (w 0x215412a8879117a 0x62c05f89290d3e 0x2214468445b8d0e 0x1eba442c18b10aa)))) (q (q (q (w 0x3ff4343888d1c92 0x22ac06987ae9157 0x22141e486e70eca 0x2fc22d8fcb0e7a) (w 0x62e43c88bd0316 0x1e2c06981370ec9 0x2fc7fe86871c92 0x116e16687af0e7a)) (q (w 0x9d446a84650ec9 0x3ff4343815316d6 0x2232373c2cd017e 0x1fe422c845b0672) (w 0xd8c8018879117a 0x3e464181a30a36 0x1b2c466856904aa 0x7bc2b3852d0bd2))) (q (q (w 0x2fc80384b30dce 0x62c0578687059a 0x227419c88ba88b7 0x1d9433b88d508ae) (w 0x68c28d836308b6 0x15a42b38c830a5a 0x12cc22186e703de 0x18342f486cb200e)) (q (w 0x3ff434382cd017e 0x233412a80f9118e 0x12e219cc0af0316 0x21e41cb845b9f92) (w 0x2bc19c88550412 0x21e445e8f870316 0x22f440443398316 0x116a404c18b10f2))))) (q (q (q (q (w 0x1e2a22dc18b200e 0x116c42a86e70cd6 0x62c40490070972 0x17ba0c5c33911a2) (w 0x3ff43f3876504ea 0x12645b343398316 0x54c13a87650f16 0x3ff419c873d03ee)) (q (w 0x227219cc6870316 0x9d422184550036 0x25424c87650966 0x1a1c31982550f16) (w 0xc0419c88d11582 0x6e45e88790316 0x1e2a19cc1431f3d 0x6e00d88551f3a))) (q (q (w 0x6e00d8fc9017d 0x62c00d899915bd 0x1d9418787ae8037 0x23545168d8d062a) (w 0x231c7fe80bf0bd6 0xf5446883b501f2 0xf5c39e83c3111a 0x1b644a983ea8317)) (q (w 0x292c343860d1252 0xf5446883b501f2 0x13dc0c583c3111a 0xf5446880f9118e) (w 0x1a1c3be8a2c861f 0x235446880f9118e 0xf543d78063061e 0xf5c39e83c3111a)))) (q (q (q (w 0x3f24339418b8316 0x62c00d430f8036 0x355c1d8864e8317 0x25045e781e106a2) (w 0xfae180866514b6 0x292c43c88bd061e 0x62c057801b01f2 0x365c23085b4861f)) (q (w 0x3e443c88bd12a2 0xc3c0c582ff04aa 0x1b6437b84de88b7 0x1a1c05f88550c1a) (w 0x6c22d88d1118e 0xc3c75388d501f2 0x22f443c82ff0316 0x110c13c85ec8cd7))) (q (q (w 0x19ac19c84bb0eca 0x116c4688ea711aa 0x22f417f818b061e 0x3e4463868710f2) (w 0x22f476484b68317 0xc3e0c58fc910f2 0x1bdc18784df10a9 0x17b430684430db2)) (q (w 0x3e446386870bd6 0x224c5b5430f8036 0x6c7fe88bd10aa 0x1f9222dc30f11a2) (w 0x234422d80af0412 0x2152187c01b061e 0x9cc13b827901f6 0x62c3e840fb861e))))))) (q (q (q (q (q (q (w 0xc3e42a80fb11aa 0x54c0f787cf0ce5 0x22f405f8855061e 0xc3e00d8ffd0d0e) (w 0x25b445c82011079 0x2bc43c88bd1a2e 0x62c00d80f91496 0x6e18780fb11aa)) (q (w 0x14d41f585a714d9 0x120c13440fb9496 0x158c2d385dd14da 0xf2421c80fb0792) (w 0x3e445e8879015e 0x1d920c5c01b1046 0x22f422183e70cee 0x21547fe868710f2))) (q (q (w 0x3b3400d882300ae 0x14fc2d388d5061f 0x1a1c1e4860d0316 0x6c4118057017e) (w 0x7a42918da48317 0x7dc39e80771ac2 0x169c46a860f03de 0x1b640578855092a)) (q (w 0x231c0c588d10c1a 0x1a1c02b80bf01f2 0x7a6296801b1046 0xf9c46a849f0ec9) (w 0x1a1c43c88bd0d26 0x15c42a80f9118e 0xfae221801b1046 0x1cf422b81f71615)))) (q (q (q (w 0xfac1c88d61181a 0x215429681e90966 0x234430686d9015e 0x2fc07c88c70316) (w 0x6c411868700ae 0x235433688fc815f 0x3e4463860d0dee 0x2bc3438057017e)) (q (w 0x62c46884b30886 0x208c2d3801b1046 0x201a057c9990036 0xf2c39e81f70b4e) (w 0x183436c80af076a 0x3e4343818b11a2 0x208c02b8855017e 0x113400e40af8036))) (q (q (w 0x18c3d7418b84f6 0x1a1c494895319c6 0x2bc4468057017e 0x28c41da80f9118e) (w 0xf6c39e801b1046 0x201c6b98ce283d3 0x1c3c36c89531576 0x7a4468860d1252)) (q (w 0x28c42d3831511aa 0x15c05f8687076a 0x2bc446801b1046 0x17ba0f4c0f9118e) (w 0x208c02b88551ffa 0x217c3b243918036 0x22f427b827b1cea 0x215407c88c710f2))))) (q (q (q (q (w 0x223400d882300ae 0x1c22057c549015e 0x2bc3bb43eb8036 0x2fc30686d90722) (w 0x1a1c00d882300ae 0xbfc29f8a6c815f 0xfac46a830f0723 0x18340f480af11a2)) (q (w 0x6c4118057017e 0x32ea00dc0f90d0e 0x113461c40af8a62 0x11e41b18afc81f3) (w 0x7a653a848f07be 0x36bc659854d1761 0xcd41c385e90d72 0xf242a7430f8982))) (q (q (w 0x116e530890c87d7 0x116a24fc13d0e81 0x1d4c22a844312da 0x115c3b387630eba) (w 0xcea22dc5af0ebe 0x137e581874b00ae 0x1d7462e445b88b6 0x1d4c559845b0ea6)) (q (w 0x128222dc4550eba 0x12643a044a19236 0x116c3a9875d1aae 0xda454a8dc08a63) (w 0x1d6435987610982 0xc142d58a4b0036 0x1d0c031875f076a 0x1d5425983db0e2e)))) (q (q (q (w 0x116c2988491154a 0xc043a9875d1922 0x3c7a298c5af0a62 0x34122a7c2b112ae) (w 0x1d84798805f0c72 0x162c2f486b909ee 0x137c38788f31c0e 0x2fc2138d671562)) (q (w 0x14c43b185af0ebe 0x16ac00d85a50ece 0x12dc2c682e28bdf 0x17bc66e8129150a) (w 0x1d4c3ae86330ce2 0x2ac405f84df08b6 0x16bc2138d670b4a 0x2fb43ac44df8a62))) (q (q (w 0x353437b81091c0e 0x1d9c55884df0e9a 0x16bc2d28d670ebe 0x2fc2988763084e) (w 0x400454244df8e86 0x127c55c45ef8252 0x16ac04084df0eba 0x1fdc0c9466b8a62)) (q (w 0x116c3a9875d028a 0x19ac38b419389be 0x137a0c9c5a50326 0x1b642ac81ef05be) (w 0x13dc0c9874d1a9a 0x17ac2d7875f076a 0x14c43b185a50ece 0x12ea335c4df093e)))))) (q (q (q (q (q (w 0x116c26f866b093e 0x2f3c570846888b7 0x16a400d449f8a6a 0x19b62d0801a8cd7) (w 0x1bb2339c5ab0035 0xc0a33bc22b12ce 0xa6462181810b5e 0x1a1e50b84cb1a76)) (q (w 0x3d5a2c1c5831a09 0x27746428995062a 0x3e0c6338d690b06 0x43c1138f6912fa) (w 0x9cc16f81290b56 0x1aea2c1c05705b6 0x197c34f84330b52 0x1e5402a844d04c2))) (q (q (w 0x3d2c7b485830f62 0x89c11e8e35006e 0x16c0f282ab16c6 0x2e4c16f812904e6) (w 0x3e0c08782ad0366 0x3b5416d897d0c72 0x93c0f585ab00ae 0xde16d8639055a)) (q (w 0x160e39180631025 0x1b9e39f8063111d 0xb6c31c8947006d 0x34445c88868806f) (w 0x319c3ce47098552 0x7ac155805b044e 0x251c3a98709049e 0x4a416d827312fa)))) (q (q (q (w 0xdc02b881105be 0xdc0af8b62806f 0x165c695403792fa 0x8040fe8bcd1722) (w 0x34c201bc0370412 0x3412127c2f505e2 0x2f345d982091726 0x1a1c2da47098402)) (q (w 0x3ebc15681b5128e 0xdc38482db00ae 0x1a1e6d38d24806f 0x340201bc639006d) (w 0xb6c0b281c714f6 0x1cc2384c2ad038a 0x4e63d188a90272 0x24f40e285930c21))) (q (q (w 0x164e38482ad00ae 0x1c244be81430085 0x334c09c45938b26 0x24541b1848306c2) (w 0x6c34d810f0a4a 0x17c76a870508fa 0x6642ea8037136a 0x354410981a3032e)) (q (w 0x26240948593179a 0x25f42d08057055a 0x3412141398b36 0xab409c82ab037e) (w 0x164c01b80570b36 0x12b42e941398b42 0x35440ca81991312 0x4e44be8bcd055a))))) (q (q (q (q (w 0x5147bf41978b26 0x58412482db05ba 0x4e42ec8037032e 0x1e5209cc2ab0d36) (w 0x2fa46708ef10596 0x2c343498e8d1daa 0x340df853b0b46 0xaac1138c97002a)) (q (w 0x68c09481ef0426 0x2f3415689891aa2 0x176c2ee8bf10b32 0x25f402b85a10272) (w 0x261209cc593006e 0x283457c419780ae 0x2e2c39b46118596 0x1c5c39f86d11646))) (q (q (w 0x1d7a384c6eb00c2 0x1844718817104f2 0x1ea2308c70913e2 0x1eb43d889ef1a8a) (w 0x38e239ec7430f2a 0xb6c0b8895704e6 0x49c0f78fb10c4e 0x15c39e87090c22)) (q (w 0x27e452e85be8c23 0x7d4313862911e6 0x207409384f70bd6 0x2bc441287231042) (w 0x3b5439e86111ad2 0x65c0948b0d136a 0x15c09c8037021e 0xaac5eb84bc832f)))) (q (q (q (w 0x16d4038857f07da 0xc5440983c915a6 0x1d2c40e8995061a 0x4e40878d6915e2) (w 0x26d45868129032e 0x1c602b8ed5006e 0x24ac31381a30a9d 0x98a1f6c171024e)) (q (w 0x18454383b118be 0x16c6818d8319c2 0xd521f6c17107da 0x232439b875f00c2) (w 0x4e4087807107da 0x26d45868129032e 0x1da402b8ed5006e 0x4e402b83bb027a))) (q (q (w 0x1c40a283ba80e3 0x2082038c13900ae 0x34120cbc76301ae 0xd561558c43049a) (w 0x2094087813d0005 0xeec02b874b0272 0x193a001c13900ae 0x2e9c5e2891507d6)) (q (w 0x4e44be849f0a6a 0x177a1f6c0710b52 0x391c13044bd8906 0x153e49086611782) (w 0xf943ac844d1159 0x13a2bfc433086a 0x12bc4b68361005e 0xbc0058188805f))))))))) (q (q (q (q (q (q (q (q (w 0x1a842bf830d1376 0x157425e8ce10a9e 0x12b424184af0bb2 0x285c16d896f049a) (w 0x4a44be810f02c2 0x2c340018b03028a 0x2d2c00d80571daa 0x89c09c80710b52)) (q (w 0xdc2c983ed0556 0x16a41f682ab1dbe 0x1c42c9803700ae 0x3da457c8d6a805f) (w 0xd542d48070809f 0xd5609c8593005e 0xc342bf8a7f0d41 0x664680852109e6))) (q (q (w 0x6c7a1821f031e 0x3e043d1418f8346 0x98457c804f0cbe 0x15c0c782db04e6) (w 0x2c5a027c2ad0036 0x38ac3a187b113de 0xd542d48585009e 0x4e42c9810f044e)) (q (w 0xbc0a2812900e2 0x2c340018b03027a 0xaac02b8ed5006e 0xe02b81390776) (w 0x164c001894713a9 0xbe715862c8007 0x4a43c38d93114d 0x22d443881270212)))) (q (q (q (w 0x318c21c89e8806f 0x222439c83cb028a 0x22d4438806d00c2 0x124c5608eaa809f) (w 0x2fc2db8f3880e3 0x2fc09e87868273 0x2e644cd8036831f 0x207c2f2804f01a6)) (q (w 0x2f7201bc0bf00ae 0x1eaa027c34b1486 0x15c40f8279006e 0x282c1a54037817e) (w 0x39c13141998906 0x16a44618171062a 0x2224221810f01ae 0x63c21c834b009e))) (q (q (w 0x179413c80370036 0x21c405f8057103e 0x25b47d040e7916a 0x50c1aacd7f0696) (w 0x4e451f80e70ec2 0x21c40e680bf1072 0x68c15688cb116a 0x1b247138d1e81cf)) (q (w 0x15244f4818f017e 0x16a441b40e781ce 0x98c67c81710036 0x1a4434586611322) (w 0x19413c80d71ca2 0xf6c22e87250e9a 0x179425c8bd3076a 0x43c21c882d0696))))) (q (q (q (q (w 0x20c405f8057009e 0x2b7441588350332 0x30240e68a3f0e02 0x39c0d280bf00ae) (w 0x43c1f287e28273 0x16842d280650036 0x12444188d410e4a 0x20d4415847d0906)) (q (w 0x268c625418f876a 0x6c23c88311ca2 0x43c3a68b2f01ae 0x119448b8065072a) (w 0x35dc1ee844308ae 0x2d456f84b70e4a 0x318c41683b5031e 0x20d409c869b17a2))) (q (q (w 0x2fc02b8c091056 0x68c15680e7034a 0x3b5406981928273 0x20842f58824831f) (w 0x38ba0c9c0bf00ae 0x39c0d280bf1246 0x1afc74c40e78272 0x1694216810e8273)) (q (w 0x15c260857d09d2 0x2aec32385f7017e 0x1b4c324895704ca 0x1de21b0c1710bca) (w 0x2fc0b5824b12ba 0x3ba40c789388497 0x1a6c0f780570596 0x2fc09e81430252)))) (q (q (q (w 0xec467043bb95da 0x240c76a43ed80b6 0x9e412f826102e2 0x1e543d8874312ae) (w 0xfb40ec83bb0c92 0x8640f780570bca 0xb6416281430d36 0xca47c3442d817e)) (q (w 0x5c476a87a91566 0x50c2f2825f04c2 0xca605f80570f2a 0xcbc2d48003048d) (w 0x7643698ce10f52 0x9e4194865d12f2 0x17943ca87b10e86 0x50c34d822700ae))) (q (q (w 0x38ac1dd4247817e 0xca605f813d0432 0x10b412382351ae1 0x83c1258169058a) (w 0xb640f782150432 0xca457687a3027a 0xca46c080bf044e 0x136c77e4247817e)) (q (w 0xb1624a848c8497 0x91c16e82491ee9 0x83c12580e7058a 0x116a123c0bf042a) (w 0x98408782c581a6 0x7643248957167a 0x2fc02b85e500c2 0xa2c6e18f428653)))))) (q (q (q (q (q (w 0x2fc02b88fb0482 0xa1614280be8777 0x8fc0558f6f0501 0x15c1dd828505ba) (w 0x2ae12381cd017e 0xb7450f819f128d 0x1b4211fc0bf00ae 0x50c0a2818f060e)) (q (w 0x27bc0c9823f0252 0x16940f780bf00ae 0x2ac0018475049a 0x2ae12380e7017e) (w 0xbfc29f8c050acd 0x90469d8ede831f 0x8fe12480bf00ae 0x8fc123c5a50005))) (q (q (w 0x92405f80570482 0x7d46338762847f 0x64c368832900c2 0x4a407385a113de) (w 0x2fc0a2814304e6 0xa162d58f768483 0x319c3d481711431 0x15c6f443298bca)) (q (w 0x1dc2216c0bf0777 0x196c67082850652 0x3c742d48299033a 0x51411f856d0482) (w 0x9cc1248143027a 0x15c16f82db0252 0x89c07381cd017e 0xf2433740ab8156)))) (q (q (q (w 0x906069874c847f 0x216a124c3c9075d 0xa1617782f115a6 0x131c36983df0535) (w 0x24ec0f78be91272 0xd4476a810f0baa 0xc341918bb7064e 0x2a4c0948145097a)) (q (w 0x2ac07380570872 0x25b424884830d36 0x1dec24a80bf0672 0x278c4e38499050a) (w 0xb2c10b429b938e 0xd3c56983ed06c6 0x176c559841b1daa 0x7bc296853f0556))) (q (q (w 0x2a9432d81290ac6 0x10e458883c9068e 0x1a6c05580e700ae 0x15a210bc0bf131e) (w 0x1e7c06982cb03de 0x50c0a2875519c2 0x15c40984b90252 0x11343024327817e)) (q (w 0x13cc18685af021e 0x1c1c2968519097e 0x18940b68e090aca 0xc1c093892b03de) (w 0x4a40a1875501a6 0x2fc02b88130bca 0xc79b43298f3e 0xca41f6c04f0332))))) (q (q (q (q (w 0x223c4c7828519c2 0x1cb41da80bf0d36 0x85c444832707b6 0x85e14d828501ce) (w 0xa1405f898f07d9 0xc9e14d80bf18de 0xe8c552898f0fb5 0xc9c5888aa506b6)) (q (w 0xa1414d898f042e 0xb6a10bc0bf0d36 0x88214dc5db04a2 0x886288830106a2) (w 0xc9e05f85ab0005 0xca62b38bb91809 0x146a1d1c56d1a01 0x1b1c28c43ed97ca))) (q (q (w 0x17940b884c103ba 0xa6e14d80be88bb 0xb6c249c1430531 0x131e05f805705be) (w 0x2814288c0bf0d36 0x1774502849913da 0x36ac7a74521817e 0xdfc03288e906d2)) (q (w 0x37ec0078e2119ea 0x16a43fd437f8732 0x382c76a82730596 0xce4056825319c2) (w 0x13e417983df07f6 0x124424c85ab021e 0xdfc2cb876f15da 0x7bc10c8715064e)))) (q (q (q (w 0x2fc34d80ab00ae 0x14fc2a0852d12fa 0x39c10b83990a42 0x1dcc0848a088597) (w 0x1fec094806d1256 0x94c1398ed505be 0x2b044848339015a 0x13e417983df07f6)) (q (w 0x12642d5810f0006 0x165c3b78aed0922 0x1a6c05580e700ae 0x25f410b8399017e) (w 0x148429f82cb098e 0x28f2056c0bf0d36 0x22b4452875904f2 0x15c6918817114e))) (q (q (w 0x94e29680bf0d36 0x202c41b8f4508b9 0xce412982ab1072 0x12643bc8ac11212) (w 0x15c14d84830922 0xe6405580e7017e 0x14fc29684d9042e 0x94e056801b0a22)) (q (w 0x624279845d0d51 0x4400a881110e2 0x2fc02b800b05de 0x132c00d80e7039a) (w 0x3b6c01b87608313 0xde05f869b0a92 0x1d643d18f9b0dbd 0xce401b8a81102e))))))) (q (q (q (q (q (q (w 0x1934383862b0312 0x179467081d90c8e 0xe6407380bf00ae 0x14b426c801b042e) (w 0x157438a80ad0a7e 0x2fc129821903de 0x2acc2ce88dc806f 0x120c4c38aed0966)) (q (w 0xda40328ca68313 0xdc41c88310e4a 0x1c54155837f0312 0x14fc12981ef0432) (w 0x179426c852d0a82 0xe6405580e7017e 0x177201bc0ad042e 0xdc05582ab15ba))) (q (q (w 0x120c77489f4815b 0x2ac15585dd1f3a 0xde01b80ad017e 0x1946c18dcf0971) (w 0x10b2056c0bf00da 0x3b5431585310dbe 0x17940ee892b0c9a 0x2fc0a1812900ae)) (q (w 0x1b7c22d8b728313 0x85421682de84a7 0xb7a14dc0bf006e 0x327a165c0bf042a) (w 0x29bc4dd8a091c36 0x176c1b1830d082a 0xf54257839d073e 0x15c2b48d19076a)))) (q (q (q (w 0x6240b681630732 0x18a44a6827301ce 0x1b416d819d04a6 0x4f40a28143042a) (w 0xa6c1658129017e 0x94e2f28217006e 0x2fc09e86ab0311 0x1b401b829b0596)) (q (w 0x26ea14dc0e7042e 0x67414d825305de 0xb2c0c4816d05b6 0x85410b80e700da) (w 0x34e20c4c0bf006e 0x176c1f6841508ee 0x242468c852d076a 0x58c2828aff024a))) (q (q (w 0x2fc10a87ab0f3a 0x1e8c2f3801a824b 0x129c540845d0602 0xca40c787970a5a) (w 0x1e740b180ab0556 0x77432387070f56 0x85c09287a902e2 0xdc10a81890f2a)) (q (w 0x39c2f280bf00ae 0x129c24880ac824b 0x58c10b818f024a 0x2fc10a81890f3a) (w 0x3e741404037806e 0x98479a8126815b 0x1d0400d80d30456 0x1dc43b48d8d11f6))))) (q (q (q (q (w 0x15c2f282810ee6 0x36341204125817e 0x15c380880b0f2e 0x9447494189817e) (w 0x2f4210bc0bf19b6 0x8ac1b0424192fa 0xa6e0cf821e84a7 0x4a46ce82530529)) (q (w 0xa6a14ac0bf00ae 0xb2e16e829b832a 0x6c0f780e7052a 0x2fc6c680ab0556) (w 0x73401b88fb0b46 0xb7409e8124852b 0x19344ab862b0536 0x179414a81d90c92))) (q (q (w 0xaac01b81ef01ce 0x49605f81cd0156 0x33d412985a31c45 0x83410982dd0516) (w 0x6c1558125028a 0x39c05f81ef11f6 0x94a055c0370156 0x1e243c2871903ea)) (q (w 0x51401b80e70b46 0x2fc05582df027a 0x32b40c48306824b 0xdc07387250f2e) (w 0xb7c0a28129024a 0x168400d80bf0156 0x1e1a055c0bf048e 0xc1a092c0ab0932)))) (q (q (q (w 0x2d20c4c1f50256 0x34c0c48739028a 0x36343b081250f56 0x2ac43888b51196) (w 0x2ae01b80e7017e 0x51463187b30169 0x49616582de81cf 0x39c0e68771027a)) (q (w 0x15c40d8811006e 0x336a055c0ab017e 0x6260b4816302ce 0x2fc01b80ab0159) (w 0x2ae2428114806f 0xbd401b81cd1821 0x2fc12382f10022 0x39c0e68124815b))) (q (q (w 0x2b64be80bf015a 0x136c26c84830bad 0x35dc48b8c5a824b 0x3af40738bd1096e) (w 0x49609280bf0906 0x2fa056ccfb0159 0x32b46ce4253848e 0x361214ac0bf00ae)) (q (w 0x325214dc27319d6 0xed43c2817119ce 0x172c16d84b303de 0x43c09e85db0b9a) (w 0x338467d80570b4a 0xb6a165c0bf028a 0x175414d85d315ca 0x120c2568da30a7a)))))) (q (q (q (q (q (w 0x73467082cb092a 0x15c2d28ed5021e 0x6c11580370e0a 0x168c12982950b42) (w 0x4a405f814519f6 0xbec3fa429b815a 0x73476087050536 0x94c14a8037027a)) (q (w 0x2fc0a28cfb0b46 0x15c3b880ad0252 0x2b605680bf027a 0x92c5ef85030849) (w 0x2454502880112da 0x73429a8ba7178a 0xdc0b48165015a 0xa5624c828084a7))) (q (q (w 0x21f42f58bad10e9 0xf6c426429b8a2a 0x198c15942cb8432 0x16bc00142b38c62) (w 0x176a1b0c0bf060f 0x73410b8295852a 0x85e056825302ca 0xa6466d819f05b5)) (q (w 0x2fc02b80ad042e 0x377c5e68dd684a7 0x1f3a1bfc037039a 0x94c1bf8167041e) (w 0x83e10b8037017e 0x5841408e65017d 0x383a056c0ad041e 0x2fc10780ad02c6)))) (q (q (q (w 0x2c9c25b40ad806e 0x2fc0a18163809a 0xdc14d80ad0312 0x85e67b80be841f) (w 0x87c6738679021d 0x85c0e6805703de 0x64c0a18a01041e 0x275c32986d100ca)) (q (w 0x62442f80bf1622 0x64e01b829b015a 0x87c7bf81bb17a9 0x62442f81cd042e) (w 0x64c1b0829b015a 0x50c0c48163006e 0xdc14d80bf015a 0x58e10a8a24806f))) (q (q (w 0x50c4738e9706fd 0x2fc056803702c6 0xde05f80ad1b1a 0x17c02b8e151b6d) (w 0x2b605f85e5006e 0x12cc62383c90d0d 0x167c53989b3060a 0x51402b83271992)) (q (w 0x6444be85dd05be 0xb6c2ed8251098e 0x2fc2f2803700be 0x131c1a482808313) (w 0x17c16f813d05b6 0x62405f85e5006e 0x62605f82db1d2a 0x285c36784ed0159))))) (q (q (q (q (w 0x15a42b3819d190e 0x50c4fe8dc50f9e 0xb7c25782db00ae 0x2fc2f2803700be) (w 0xb7c09e82810312 0x94415740ad817e 0x8240fe820119b6 0x179401b805f015a)) (q (w 0x2b41048295017e 0x2fc2f2803700be 0x6261628b46815b 0x341423a85450a8d) (w 0x15c2d185cd0bb2 0x1a6c2f2803700be 0x323a0c8c0bf015a 0x2a647ce81911afa))) (q (q (w 0x17c056869b1bf2 0x64605f85e5006e 0x14ac63181251729 0x5ac6798dff05b2) (w 0x37e41458f831bbe 0x17c05f80ad0d36 0x6444be85e5006e 0x4f40018f48824b)) (q (w 0x2fc05682dd0b4a 0x166c5764125824a 0xb020c9c125015a 0x64c00985a50906) (w 0x37e42d0812518ca 0xdc02f80bf015a 0x72a056c97d0bca 0x64405681fd035a)))) (q (q (q (w 0x2fc2f2803700be 0x2b60318bd8806f 0x18ea05fc3b9086d 0x496460878d0276) (w 0x6463cc8dc91489 0x125425e41939b66 0x35fc02287f8833b 0x361416e41bb8f3a)) (q (w 0x1cdc097884e8397 0x85e01b84d4841f 0x1c5a10fc24b0555 0x1d0a125c71b025a) (w 0x92e1258131025e 0x5340a7814b1435 0xa064c0885284a7 0xa2e41d8b2b106d))) (q (q (w 0x382214acb550739 0x216a14dcb2300ca 0x3382157c79d00da 0xfd400d42c1828a) (w 0xb662d6801a858b 0x132a11ec23d0035 0xdc16b43278ada 0x90e2b6824285af)) (q (w 0x170a1a4c56d07fd 0xdc2e34361806e 0xfb601b85c086ff 0xff21f8c3f10035) (w 0x15b420043f58ada 0xfe61fc801a87fb 0x154a1ffc0370aad 0xdc2aa4401806e)))))))) (q (q (q (q (q (w 0x10962b685b4882b 0x6a216c5810035 0xdc2ac423b8476 0x117601b862c886f) (w 0x292a23ac56d1519 0x15b453944ad8ada 0x131e01b8b14897b 0x1db2265c037162d)) (q (w 0x165400d44d5806e 0x136e01b860c89b3 0x18ca276c0371201 0xdc38744f9806e) (w 0x144601b870c8a0b 0x17a2290c0371251 0xdc5d24531806e 0x1516596801a8a7b))) (q (q (w 0x6a2a3c56d17d5 0xdc389454f985e 0x155601b8d4c8aa7 0x6a2abcda10035) (w 0x15b454f45599876 0x15a601b89048acb 0x2f522c0c9270035 0xdc5fc45858ada)) (q (w 0x16562b68c068b27 0x310a2cbc03711fd 0x2ddc00d459f8ada 0x16a601b8de08b43) (w 0x267a2d5c0371965 0xdc61e45ad806e 0x13ee01b84fa8b6b 0x3cea2dfc0371c91)))) (q (q (q (w 0x15b473945c1806e 0x171e01b890a8b87 0x27fa2e6c0371ce1 0x15b469945d5806e) (w 0x17962b68fce8bbf 0x6a12dc56d04b5 0xdc3eb45e796de 0x17ae574801a8bd3)) (q (w 0x2372302c0370dc1 0xdc0a9460d8ada 0x18462b68c9682a7 0x2712312c9d10035) (w 0xdc19a4627806e 0x18a601b8896866b 0x2702316c0370fbd 0x15b41af4631806e))) (q (q (w 0x18ce2b6887e86bf 0x2ef21d4c56d0751 0x15b44f04647806e 0x193601b86ec8c93) (w 0x1df2327cd3d0035 0x1fbc00d4653806e 0x197e2b68cc68cbb 0x6a331cacd0035)) (q (w 0xdc2a841218242 0x19be3b7801a8aa3 0x200a021c0430035 0xdc3524679806e) (w 0x1a2e01b8d888d0f 0x294a223c56d088d 0xdc37a4691806e 0x3de07b801a8d4b))))) (q (q (q (q (w 0xd2122c0370489 0xdc3664035806e 0x29e01b80a68d57 0x15ee2b680370af5) (w 0x3aca287c56d0a1d 0x15b47bd46c7806e 0x12a6254801a8d93 0x1d4230bc0370c2d)) (q (w 0x15b407d46cd806e 0x2be01b80ae81f7 0x1282187c037061d 0xdc33b44a1806e) (w 0x15b62b68a548cef 0x6a017c037005d 0x235c1b3401b940a 0xd9e7708726806f))) (q (q (w 0x26a2e2c5c50ff1 0x3f7c42442bb8576 0x5a46cd46d1909e 0x14c42608e5e82d3) (w 0x77c44388890dbf 0x18a437285188dc3 0x45a372c5310d96 0x15a441b40c7818e)) (q (w 0x26946ad46ed9072 0x62237ac7a90f56 0x13dc6d747018286 0xffc1a284148e0b) (w 0x1dfc6938730868b 0x218c45181290262 0x14c2098c7591092 0x3cc4405470992f2)))) (q (q (q (w 0xea2386c839106e 0x20321d4c80d0456 0x1bbc2c8470f9e62 0x213c38788508e27) (w 0x1c5611584c68e1f 0xc14027845115f5 0xcec6fc8e0288a3 0x1d46001833a8e7b)) (q (w 0x30c41d6837318e5 0x16c2c1897316f6 0x110c318845d061a 0x204436e86930f2a) (w 0x43c3b884611036 0x1d446dd437388ae 0x1c8c0958373075b 0x115c23086dd1c32))) (q (q (w 0x1dc43ca88111036 0x11dc40b43738e96 0x1a7c2e48c4b07be 0x43c70c83ad0a42) (w 0x1d2c24c87950886 0x18c63b88373104a 0x203419d86bd0039 0x110c25584b9027a)) (w 0x18c41b988250932 0xdce3b8881b1022 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,14362878139),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(12,963884132261617799),(13,15839174770),(14,8117112376369988747320),(15,85772108505145),(23,47153419906512783732367382),(24,121509928083591),(26,2028404388097684889281752218198033),(27,747773818587826706363290271758),(30,70730204160208885702017159),(32,927847086555775009),(33,1026926830463221874),(34,14832697374),(38,8154334685021546479769),(39,1085492868951851168),(40,941344690761965702),(41,8597119583838906024081),(42,516126),(43,1581239),(44,8634058125027579355278),(46,7890565457472423925014783756255249),(47,11677450286),(55,193138595101796551330933891078),(56,75264524628596418225111197),(58,117576890899117513933864966),(67,8633913992795529773222),(70,1932092624492707862),(71,490950640211206178),(72,14362001441),(73,114363102060679),(74,1085492867542261913),(76,93694961032858202682998803),(77,12885426239),(83,156547669297411121435583051938136097832974),(84,534854176828936409132123234440),(85,14698152093),(86,100949475365900790123454481),(87,34155991682703462462791694),(90,75264044977206861283721361),(91,1085496718114963632),(92,616566986015747811327707029698),(95,34155954825249060334985233),(96,990909026748571795),(97,1116976278525190177),(99,120960574726301),(100,1103480874954039442),(101,995394484165582994),(115,1121521664561520785),(123,14295474290),(124,58032903845419691739914262),(125,40047760308798783331489109219495649395),(128,7969808679346279465096),(129,1117025214511292585),(133,14942272563558670942214),(134,222853085791537283609869303823),(135,14362787926),(136,56221839838157080735432850),(140,990898033041604765),(141,103367400738063698075328543),(144,8892389101603642482802),(145,7261357683982152167595585436925958),(146,136352462151800),(147,10551816850933027094542),(152,9187460438989441024033),(156,117279012911869340834086950),(164,80273610948643),(169,292768064398032928),(170,873792345753075846),(171,873796743799586950),(172,124804368777350),(173,26911473698),(174,873797843311214726),(177,132504104542361),(180,1085488469898707125),(181,107214464712872),(187,1324087980348203014),(188,1324114368627269638),(189,6125540270296251815459789973307426),(190,132502694854686),(191,792729753027199111),(192,8892371099300633370793),(194,9150638968851158327395),(196,83566574952471),(197,8117112375820232933401),(198,8486322025807343861928),(199,132504910053552),(200,8855301925677635469342),(201,74962256118053583093760030),(203,8855256894083166822423),(204,1085492869220286624),(206,8634116683369151070415),(207,1450157),(211,136905372663886),(212,163834346553387),(215,517519691585273118271856623762),(221,8892357552214243418142),(222,70730646913613845308473515),(223,1053937981860438154),(224,1053944578930204810),(225,1053944579064422538),(229,1121502421631369246),(235,11142342363015744405542),(239,639039),(241,574474002033364376239985836209),(243,1080966727188471920),(244,916185044938237560021043658811),(252,4132521059414798778384),(253,4132521067661337313296),(263,8486367044206531452959),(267,508963937866727472),(270,594274090083935937877033230478),(271,134702725169320),(272,41210956509473238913669925440562151592),(273,8634112159971199967296),(274,8634008573885799587975),(276,72846451628441024945823924),(279,19949416089176351397003270),(280,513446645296685062),(283,8634112156672665083962),(284,8634112154473641828406),(285,102816619585650),(286,7158178972145177116786),(287,1085481322670325920),(288,136903090782368),(289,819754100241612915),(290,299615645498780756036223762457),(291,16711688379),(292,132505044336782),(293,83572547919905),(295,129205704024239),(297,247723820377620494),(301,986405980030984307),(308,1053970420540760265),(309,995415378242396298),(311,3408064),(318,6641602578039987363855),(320,886437612163876186140134916160),(321,886440030384621484793053626398),(322,16174833742),(325,886437612163849164542370693178),(326,9187537022176158195865),(328,282277532887434871271873200134),(330,454633859402235799525011484646539853447182),(333,69520835506133846053937167),(343,113262784274447),(345,54979876831266),(346,6711361570),(347,14362820694),(348,516155),(349,12885418039),(351,71946493676246668789299004826024402958),(352,927847636915314703),(353,579424854020289055635369484460),(354,120410953375858),(357,1085474175777505425),(363,11806208975238511067168),(364,1499250),(369,8855473104801653456929),(379,14942313105852063088706),(381,71032804635591001771557038),(382,9187577554574280925337),(385,72846304045474638944657577),(387,15503728827),(388,120410953392322),(391,2332747007691072294873394737102882),(393,8486434621845811880075),(398,121510733349058),(399,91277847448039477437923375),(400,12027736550504451858438),(403,15705333875),(404,132506990428336),(406,8560329705973458714759),(410,481939041164967978),(411,1035945026109628550),(412,8412652158497255334041),(413,1572927),(418,111225603132089712731619362),(419,120960172171409),(420,981901281160478835),(421,1085492869018960032),(425,564565343083259081233609662598),(426,1085492867542286489),(430,8892357584652588023961),(431,7505070978810781986962331767668786),(432,1693419988130136120),(434,9187582063122516213954),(435,9150449851753615007760),(437,1486237360290627659),(438,1783483732595408971),(441,977381184899014710),(442,1085496717980950733),(446,8412526041763293757582),(447,1693419987324829752),(448,12886179873),(450,1504253408134668358),(455,1080969475833340048),(456,1117025214175772877),(457,8412706203342050951321),(459,1085489020795371696),(461,1504246261309063238),(462,1504246261309063182),(463,1504246261309030414),(464,1504245711217672206),(465,136355281010803),(466,8892357570357997478059),(467,93696215411453014768295958),(468,579425458704555253046377447483),(470,1753151),(477,12953329718),(480,8412670175645416308881),(482,1121528814205788361),(489,8892357580805304238225),(496,247615514129579597174357114886),(497,886401642377635721902182293551),(499,1026940025743884441),(501,9039990090635966800066),(502,1693419988130267192),(504,120410819158130),(506,963886882650996851),(508,120410684416114),(509,981902380739747986),(510,981902380672106611),(511,1657386792527724592),(512,1657386792527921232),(516,71032804604064704868483266),(518,105565331505198),(519,1932087675817869326),(522,1657386792527921200),(524,72846340947973834647601346),(525,9150688561780017922200),(526,990911229328621725),(529,7896138809285666750528),(530,1117019165787865203),(533,7969961829224621981831),(534,16443400306),(535,1540279456911474758),(536,1540279456911474710),(537,1540279456911376406),(538,1540278906820018198),(539,1657386792259289136),(540,132505044271264),(541,8412706208840616001689),(547,846820508149536170096906715158),(551,8707921672962785812686),(552,68916741679864736377995421),(557,14429650968),(558,279240771163570190),(559,10551830369978246414353),(563,1121528812326477993),(566,132506923409581),(568,1558296054712647754),(570,1103499570611110003),(575,6774919088359793276237139554197518),(580,1026941125121343645),(581,16175030477),(582,134156593627341),(585,74960522092585459421348001),(589,981890281547448353),(590,1026942224498704541),(591,9150670557277314531480),(592,3948013103325702045758),(593,1932094823784398922),(594,86441406191725022686732313),(595,72846193301954303540723881),(596,1026935627898699890),(597,1026940026482204866),(598,15436898419),(600,14496800913),(602,990905730965176473),(606,1117027412326383731),(609,194620672491619),(610,1810632),(611,279253966913945622),(612,105563922047040),(613,4464503913093844582425),(618,396364600662482975),(619,75264044927674412275335325),(620,1745010),(621,3383358),(623,118210386133016),(626,8782530966338704681682979587874833),(629,9150575971788393996440),(630,544999332492329016),(631,72845455409661261185933454),(632,132498466873425),(636,3539006),(637,2398328957001978265617),(638,932341339932188702),(639,1621361844068098120),(640,1117024664621220017),(642,3440702),(644,103371644007166285533864018),(646,58337533795945429102493754),(647,1666451723256750181),(648,3407934),(649,1117024664621220008),(656,3506238),(660,71335294263840300300902575),(664,3473470),(665,213312772874316),(668,1085496717980688557),(670,3948017612972844769342),(673,75264524556531677361733805),(674,16712040562),(675,579422437386274564424498511987),(677,15839289450),(679,120410080436338),(680,59489078611643519304379446552884011050),(681,34760417753075723381891134),(682,3383355),(683,14698586226),(684,120960977100914),(688,8892380109248801398926),(690,1117027413601452147),(692,4243233078742872473638),(694,9150666053125783519347),(696,1053957225595887754),(699,9150512907648506642489),(701,579425459663488706752232800306),(703,846825948315481241548315213846),(704,12550561906),(705,7600878292668978028559),(706,136355213844595),(707,75264524660125464578768974),(708,544730190538629478712951111702),(710,1026938925560864913),(711,12323415953557894586438),(712,13726043988680449474610),(713,522480785270915134),(714,136355616497779),(715,36573843357957120254591001),(719,9150666053125447975027),(720,16711909490),(724,4243233078743140909098),(725,279249568330498086),(726,463901001410535438),(730,355810211233259542),(735,2914864804417272725521),(736,931005871798895159290219675704),(737,132504104575091),(738,1026941124584087697),(739,544992735422562360),(740,12618117929806504124441),(742,7600761145750876053526),(746,292764765259038737),(751,70730646814484068185931814),(753,1121528812326690992),(754,74962293205220706565341299),(755,873801143792222322),(756,463901001343385614),(757,12550856818),(758,4464621029226359275576),(759,118760141946913),(760,1751936541212688390),(761,8486466158039661658246),(762,1769950939722170374),(763,3416435),(764,1787965338231652358),(765,1058448728514674830),(766,26039058466),(767,1823994135250616326),(768,1842008533760098310),(769,27448344610),(770,4422075381112613282722858831962134),(771,1116976274834137118),(772,136905372303390),(773,3547439),(774,70730241085246973819846771),(775,13577348635934797389872),(776,1103481976277581939),(777,8412701705241391390923),(778,8892389113700082729166),(779,4219253737380756607687866854924310),(780,72846193333485548917506208),(781,1080969473349779489),(782,8892195420977785741343),(783,3547417),(784,132505849757903),(785,2398355985198490247190),(786,12550840434),(787,3800425643785434152982),(788,3984978655114472964138),(789,3514655),(790,32342566113845914806902846),(791,26374602786),(793,7505070978810781986970028349177906),(794,916111901088998416896095567906),(795,27112800290),(796,12550791341),(797,1026927378407071889),(799,120958292951208),(800,20066369570),(802,1026941124584145049),(803,111230030490276790905733150),(804,70730646814484620961529886),(805,66801232157986431163744398),(806,522480784197009458),(807,1017928977057464434),(808,12323415953557894586382),(809,34155954825249060804501518),(810,96718529974000387191210001),(811,9187505490383173443778),(812,8671010166567827783815),(813,132506722099376),(814,1085473624947572782),(815,986405979695497331),(816,3547447),(817,120960977657970),(818,132506923434160),(819,80273610948675),(821,1892466),(822,2039922),(823,14765432946),(824,3547457),(825,1761394),(826,247613398103517356855681761286),(827,66499000275189672247255095),(828,64684246648839161850224670),(829,15052993570294320398402),(830,3318087),(831,80273610948709),(833,80273610948638),(835,13577312604387052888081),(836,1504317179809054734),(837,4464634531777159290905),(838,12550791307),(839,72544183090809514660061227),(840,6490985162157264901172992024117280),(841,1121521666105114818),(842,120960105144491),(843,129207382008015),(844,12323339328593024638990),(845,16712081601),(847,3514711),(849,534854175943384603354314457224),(850,797172872333688864),(851,3514715),(852,1035908187906162790),(853,4169256928722756689952),(854,1080944184179867760),(857,8892389113699881304268),(858,118761148924064),(859,1932092074401251350),(860,3481959),(861,1035941169831927838),(862,1116998272919207993),(866,134706080973008),(867,13577312604387119996975),(868,1103484175300837491),(869,3481963),(870,2287662008308016078873),(871,72846414644858892733243558),(872,7342801794834034060705374474338346),(873,11142297321521979711530),(875,85771705991302),(877,702640711069343775),(879,4243237584543737692202),(880,70730646877534465519370282),(881,9187564041576576991392),(882,569518308771681508285745709098),(883,9150512881256066441231),(884,827014676889565655717609332750),(885,1080943082922696719),(886,579425458482892557694504747046),(890,896339319089083022074815307806),(892,13960339651),(893,878307482668359705),(894,1053922586415644778),(895,1121528811319795872),(896,869283242459783191),(897,15705358563),(898,108203325485551235583762470),(899,3416427),(900,2482238),(901,12550856851),(902,7261682063565781206096727329161263),(903,7261682063566002567025611843829807),(904,1859767),(905,14759061656808184365106),(906,4243030392569445408790),(911,72846193337987499277435056),(912,477436539975327778),(919,916146359718112981084990226462),(922,117108727062681),(926,1121496374854410303),(931,684627416971264024),(932,1116992773347090489),(939,12618117929805699014681),(968,1085497266461343889),(969,129207314825423),(979,10268844062),(986,8412706203342051221657),(988,819735405792378934),(990,12953534527),(992,864771402066083904),(995,122408203798455938494070850),(996,8412710707492306550926),(998,927821796849270862),(999,132506923598000),(1002,981864992377716826),(1011,13490135185),(1013,931042135182645058132356423745),(1014,13893132430),(1018,14631010363),(1019,118760746262673),(1020,1026941674339901585),(1022,14765744203),(1023,15089733922307694649350),(1026,14942272563556993196038),(1034,9187505483784627167389),(1047,72846193333485549387350210),(1062,1085481872426139808),(1071,125357345939601),(1083,1085494517682487497),(1098,931042139757982528365619109953),(1103,72846193342493297256693917),(1112,72846193342481201420828829),(1132,196819561537603),(1133,1121502421832769696),(1135,113813011112078),(1136,869290946692645017),(1137,11142342353119804121105),(1138,1035947773545725983),(1139,132504104575136),(1142,1116994970223075359),(1143,783720353071489158),(1145,3449209),(1147,1810491),(1148,1085496717980688559),(1155,131956026589296),(1158,4464634545523806371902),(1159,7302553858654636807933865931235379),(1161,129205167079599),(1162,15839617219),(1164,8892393606853006991505),(1166,8633913992243559088167),(1167,120960977592459),(1168,3547423),(1170,11806425149669892284448),(1174,114363101405199),(1175,16175161501),(1176,13872496542763753201720),(1177,11142315338119512449038),(1178,113812742217870),(1179,11437526296992653131814),(1183,121508920508480),(1184,132506923630800),(1185,36574249186331140179812377),(1186,132506923581642),(1188,132505648357536),(1189,963850593868234838),(1190,3481935),(1191,1085473625417785504),(1193,3514703),(1194,2744623),(1195,3449143),(1196,14832549942),(1197,958494),(1199,837749804301860922),(1200,8412710713539755106498),(1201,100066296062006),(1202,1026939476189397152),(1204,1026934527514378393),(1206,125359158264002),(1208,120960977592525),(1210,981872689965383758),(1212,3481903),(1214,229),(1215,1026937277300465858),(1217,100065826299958),(1221,284752808613717738307371589654),(1222,195611453197918226425913270294),(1224,3449175),(1225,1292581477406097430),(1226,217903743633626957657296543758),(1230,74960485185570012660121622),(1232,72846193337989148746285250),(1234,1053905541636317214),(1235,106114617548960),(1236,9187564032778806075537),(1238,819743103379947574),(1239,120960977485984),(1240,98967590600734),(1242,12215238719),(1243,132504104665263),(1244,1026934527514353817),(1245,1053969871657287846),(1246,1085463728806281351),(1249,968388282987126926),(1252,65289927079803932852248712),(1253,1035945575462789254),(1254,70730646913613844503167147),(1255,16711393433),(1257,132506923376816),(1261,3189387696257965523102082052906634163328851990),(1262,1974335),(1263,14765236377),(1269,13208413754460270542886),(1273,1117025214175510701),(1275,6287829247410538579271863773609990),(1281,3449203),(1283,118761685803158),(1284,8486484158686758821927),(1287,1794243),(1288,8412710712440176369806),(1289,113808983597127),(1291,12550873269),(1294,9150449853955188408377),(1295,9150454355355659141272),(1296,450396248902615046),(1297,105565398024256),(1299,91277847263391892178780174),(1301,9150639008432972570679),(1306,8633913992245169733770),(1307,9150670557278186832066),(1308,12550594707),(1309,1116976274834137143),(1312,8892357580805304344770),(1315,14161502355),(1316,13208332681418425950255),(1319,1058466322848465038),(1320,7600923345158597246998),(1325,132506923581610),(1327,14765629643),(1328,1802357),(1329,8043600154838469697559),(1330,864791192133902366),(1331,1116999922856960055),(1332,13651108582383788974135),(1333,1085495067505189009),(1334,9150670557827942711496),(1336,120410953302163),(1338,14698561693),(1339,14765433011),(1340,3689646082556168495127),(1342,121509458231453),(1345,16376365165),(1346,105563586494497),(1348,990912328639324365),(1349,14765695187),(1351,120960977658003),(1352,1085481323139809415),(1353,8634058125577939419334),(1354,1802349),(1355,1085497268072218825),(1356,136905305702581),(1357,68916889271832825082429585),(1360,8154325634935834697792),(1361,8412701704691098599584),(1362,132505916866767),(1363,279805883901577742343670726688),(1366,1080943079768596527),(1367,12550815787),(1368,1116998270905163831),(1369,1026940026482163906),(1371,931005870987166365753912754266),(1373,3449191),(1375,4624936620792319960538468557439124),(1376,1085492868750647490),(1378,1053962723422486666),(1380,8412710712440109154446),(1383,1794258),(1384,16175161563),(1385,132505044336838),(1386,106115221422129),(1387,900821639964467334),(1388,14497194144),(1389,614088989689740372977409851544),(1391,14765596832),(1393,1794208),(1395,16616952421097869411162021853980262431),(1397,1058466322915647686),(1398,1999067),(1399,6715263390866586460175),(1400,6715398548333900587023),(1401,120960037953681),(1403,2028466290842674116885172300431366),(1409,516151),(1410,129207784562893),(1411,2332702436106670082195404007612430),(1415,120960977551443),(1416,1026934527514648729),(1417,12953321529),(1421,106114684551225),(1424,132505916383377),(1425,8486322008206566809616),(1426,16617195862012337906097615151594356742),(1427,1058471271321845913),(1428,15906570445),(1429,13208413754460270772294),(1432,2028456387322359838346025126608914),(1433,8671005660219488985293),(1435,129207314825421),(1436,12618090908207934595091),(1438,11437373169657520209951),(1439,69520835551190734189486122),(1442,1099008066752938178),(1445,1974477),(1446,113812541128848),(1447,96718234826095207838384153),(1448,12953321521),(1449,15772377293),(1451,450396249506594822),(1452,120410483171473),(1453,200118633341009),(1454,13758603409),(1455,188030850195478),(1460,1058466322848489614),(1461,544971292731113504),(1466,14765662413),(1468,13959930009),(1473,1026926829926441120),(1475,2398324455051618361358),(1476,222108462825515),(1479,1085496717980852429),(1481,15772115119),(1483,4464621029225822404656),(1484,11437499272096421175318),(1485,12322780866295170981919),(1486,26297162157928485549760526),(1487,118211459940505),(1489,1630361895557636170),(1491,16175161564),(1492,8892357563211104788655),(1493,109412029912708484048838735),(1495,72846488535441069952966801),(1498,132504104468625),(1499,132506990485703),(1501,1085495067505336465),(1503,130305953980587),(1504,10551929453568162258958),(1505,24227119138),(1506,16376537323),(1507,103367400792108542871592982),(1508,14698561611),(1510,102816418201768),(1511,132506923507913),(1520,846816881224440323224990384150),(1521,132506923376800),(1523,9150666052577034363022),(1527,8194979881215310306588647251050566),(1528,16711909557),(1529,1765467132109578246),(1530,111834272093205015993049138),(1531,54979474079787),(1534,7158178969948368552070),(1535,14765236257),(1536,8892393620597372199057),(1538,129756399468738),(1540,8633913996085943459883),(1541,102816753819818),(1543,100061665517622),(1544,8670987639222433071242),(1545,12885418031),(1546,28724166703),(1547,16712040629),(1548,9187505490382368080066),(1549,75264340161154582289383618),(1551,111829881547431942942285874),(1552,1040445877025063113),(1553,1117022464725639347),(1554,132506923434089),(1555,16175161461),(1556,1116992773615525945),(1558,68916409543874924428599441),(1561,8892389114799325806786),(1562,8855473083357954695207),(1567,981904030141407378),(1568,120960977182867),(1571,1080994218401956027),(1572,936862535436583047),(1573,12618090910408166268950),(1577,6862837357200896417807),(1578,27808651550416138681237526),(1579,34155069282441684479819793),(1580,8486322025257252274310),(1584,981886985429156008),(1585,1121521665501053088),(1588,981884778284761119),(1589,981886985562406943),(1590,896312544523829383),(1592,132504104591520),(1593,8634058125027579117706),(1594,71032730812578761746538634),(1595,120960171901073),(1596,106114214731921),(1597,106115020095641),(1599,113810192179345),(1600,932341891634348177),(1601,8597218666330316988586),(1604,120410483466397),(1606,968388282986668167),(1612,1117025214175502509),(1613,15975159617400802197518),(1614,873796744135131270),(1616,8412701699742960730254),(1617,7158124910807975280774),(1618,11437499272096421175334),(1620,1058470171944542378),(1621,3800479675433942835218),(1623,111829918476942290041921591),(1624,13960241230),(1626,70729023428980979902242951),(1627,6643924998),(1628,132504104665261),(1629,12322933991431280402446),(1630,9187505483234871058577),(1631,106115221545105),(1632,14698496157),(1634,120410819158218),(1637,85771571175457),(1639,1794261),(1640,8412688188943541469341),(1643,1049465171377447046),(1644,1035947225669755014),(1647,9150422813657874776121),(1648,113259361722383),(1649,12322888959833724805134),(1652,12617969311018801094687),(1653,26296202859679909463449614),(1654,105563586428961),(1655,927847080649941007),(1658,837768498281513018),(1660,103367622207080622914215958),(1665,614082942625356764696279244815),(1666,134156526633132),(1667,8080646800015084404883),(1669,1026934527514321041),(1670,7084198304778652606528),(1671,71032804599555056316268682),(1673,995415378779332754),(1674,6862977020473640075402),(1677,13577312602188029632529),(1678,708167595791243854139286085654),(1680,8670996655769617359042),(1681,10469728315),(1683,9187505476085763776657),(1686,1080943078694838302),(1687,99516541018265),(1688,1058470170803527855),(1690,8006823787224095662222),(1691,14765260889),(1692,1053962164874338334),(1696,1026937277300359313),(1697,544759810438699652340968259606),(1700,96218407903247),(1701,8412710712440646025373),(1705,1612345298226266150),(1707,8892357585203820658882),(1709,13355929156955920621615),(1710,911198831170329092483483123760),(1711,1058466322915647630),(1712,113813010899089),(1713,120960776151197),(1714,9150422813659485626426),(1718,1116976276444995614),(1722,869290946961055897),(1723,1080981022584717456),(1724,824239005419749462),(1725,12953329694),(1726,106115221545133),(1729,132505177284623),(1731,15503081502),(1733,8634058125027780444298),(1735,12550840467),(1736,71032878224385271357874344),(1737,1026941124584145053),(1738,68916889262825625693470880),(1739,8412683685894341279904),(1740,927841582420713487),(1743,106115020071065),(1748,1085494517682217105),(1749,1794250),(1750,106114617442449),(1751,13208386729564038815782),(1752,8670996655768946098318),(1753,1116998272918429726),(1754,9150666030035837517881),(1756,130305752514731),(1758,108202698242195238399959087),(1759,96768767614991),(1763,614091105974070521880817033383),(1766,1080969473349263390),(1768,7121168354119737008158),(1769,1080981022718935184),(1770,1080977167783157775),(1771,8892389113697733558444),(1772,1765440743830511622),(1774,810742502202212376),(1777,109412029908202684592807978),(1778,19797934114),(1779,3689592034413173293062),(1781,8412557571359201657000),(1784,12953452577),(1785,1933531),(1789,1053941280395296874),(1791,1026919682631098536),(1792,9150548930945954291766),(1794,927840490828922958),(1797,85772108693537),(1798,788223404419457159),(1800,34088149114895),(1801,119859250954298),(1803,963872585039691799),(1804,963870386016215063),(1806,8043438017558255984671),(1807,14832697538),(1808,810742502202146832),(1809,1035926881885814886),(1810,1597596),(1812,12618036865563303231567),(1814,1085481872425984153),(1816,9150620988537844391975),(1818,932341891634348167),(1819,100949106358957323512569887),(1820,11437373169657520111647),(1821,27112939559),(1822,8855473096552094556231),(1823,1035927976699158551),(1824,7121231436955415445657),(1825,1080969473349263407),(1829,14832844986),(1830,1035911484024561697),(1831,12953444497),(1832,12322906976431257542670),(1833,886401642377635721902182555727),(1835,747805852612919974604967370790),(1836,1324114368627269655),(1837,9187564041576644100256),(1838,4464621008333423632416),(1840,8356949506672030891834229574074393),(1841,1085496717511090311),(1845,118761148645521),(1846,8412688181794434162833),(1847,1026927378205712529),(1851,1026941124584415389),(1852,1085497268072161425),(1853,1072128616654514500039738646542),(1854,1035948325181448397),(1855,708167596529302768272017711126),(1857,14351864157160289329175),(1859,1085473625216540847),(1860,7342509607433160083541756932866082),(1861,87971467567251),(1862,8412706208291061620930),(1864,1933469),(1866,14765465781),(1867,12953493657),(1868,108816532174566936611143718),(1869,767614100285683728870908674079),(1870,445886602833879058),(1871,14351864159359312584710),(1872,3689646084755191750662),(1873,136902151151776),(1875,9187505483785298264224),(1876,75264044981717607803781277),(1878,122406174417886809864421391),(1879,200118633341003),(1880,579421831926763132888407343166),(1883,123323642009942486707617830),(1884,886401340035455313957731221538),(1885,12550856877),(1886,14698545312),(1887,132504641609881),(1890,4888640139939716502281388394299568),(1893,122407096840666035289055247),(1895,1121528812259319953),(1896,83568722632727),(1898,117659959230487),(1900,1116978473857392695),(1904,9150404794861318774800),(1907,3689740664197066539031),(1908,119859250954271),(1909,102265051111455),(1911,119859653853248),(1913,1523770),(1915,12550848566),(1916,12027736552154121953286),(1919,6862846396840844943391),(1920,1117012562408857631),(1921,16107659376),(1923,12482994207),(1926,824242854582894622),(1927,8154420235271450837128),(1928,13208332681419566997542),(1931,1035913682041299015),(1932,15839486109),(1933,1080962878159519856),(1937,13651432850903882489931),(1938,981890284365807647),(1942,1026919682966642856),(1944,108203104088588605979025455),(1947,119860593377358),(1950,134156526633141),(1952,8855491099955487432747),(1953,1080963428250927248),(1954,927843781712404495),(1958,1117012566838542367),(1960,1080966172667240479),(1962,1080983769819512863),(1964,981897980947316767),(1969,71032730817082911062605962),(1970,2089306092920087722017550950932494),(1974,990911777272397855),(1976,1058470170803527819),(1977,1035947767908229151),(1988,824256598410469415),(1995,9150548945242827260056),(1996,9150548933144977547322),(1997,981868291314892833),(1998,15705055389),(2004,119859720757307),(2005,7158178974346951868550),(2008,8855473062466562695215),(2011,86441110967250403264217105),(2015,873801144329126022),(2016,131956228186224),(2017,131956093894768),(2018,1080984316958097520),(2022,837749804301860955),(2024,614091105900292572028834799814),(2025,1085468127255675049),(2027,8486466157489234174016),(2032,1085481322938507406),(2033,1085481319381712967),(2038,12322785372643577421855),(2041,117657945956491),(2045,13959954589),(2048,14496825501)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577967 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xed44a98e51102d 0x26b4322881f0b06 0x217c1c98b790a42 0xdcc4c18137164e) (w 0x204440d87950932 0x264428243738ee2 0x16bc15b46319896 0x1dc44ac8bfe8dbb)) (q (w 0xc142108abe8ea3 0x178e10585e28ebb 0x35023b2c13b1cd9 0x20443b2837301ee) (w 0x16c22e476d9036 0x4ec3b68ffa8edf 0xc341898c728edb 0x16c57884330cd6))) (q (q (w 0x1484318845d0d3e 0x11ac1cc81df0ea2 0x11745c98af08867 0x2b7c20d47778ea2) (w 0x202c3bb84328837 0x1db43ca8ed5181e 0x3804087839903be 0x1af476a85888867)) (q (w 0x11dc73b83df101a 0x38042198817090a 0x2094408881b021e 0x4f46ca8d628867) (w 0x125c1e18d968b13 0x125e09e8589093a 0x20722c4c3730ce5 0x7dc55384f70b5e)))) (q (q (q (w 0x12cc55283b51042 0x77c39187510b12 0x203435e84990732 0x204440d8433092e) (w 0x3b52219c8250eda 0x19cc23445898b5e 0x3d923bbc373060a 0x1e541d6810f0b06)) (q (w 0x204c3b6875108aa 0xeb44ca477d8886 0x110c08787510f2a 0x1ddc559810f062a) (w 0x204440d874b0efa 0x204c1b9866b103a 0x18c3ca47778866 0x1c8c21988130eee))) (q (q (w 0x4f419d47778eda 0x19cc76a477d92c6 0x1b6454a83fe8f17 0x20341da81f709b6) (w 0x12c46b184b30e46 0xdcc3be88210932 0xc2457b88168f5f 0x254c1ce839f0622)) (q (w 0x148476a80d1019e 0x204c2c1840308ba 0x12cc5528d57076a 0x206c3db88190932) (w 0x1df43ca87511022 0xdcc09b874b0eda 0x12da067c7af103a 0x206c3d780cf113e))))) (q (q (q (q (w 0x1622067c3731022 0x1db43918fb7012a 0x1e543a888111036 0x14843158813019e) (w 0x8bc2be43098efa 0x11bc40286af0986 0x39441ce809d0052 0x160c7db8cbb0212)) (q (w 0x1d4440787b70e46 0x14844a9862b1026 0x1c8c1dc85051406 0xc24410876d1026) (w 0x13743be8795102e 0xdcc2594309819e 0x19422c4c309090a 0x121440987950b06))) (q (q (w 0x1df429084b112a6 0x16241da830906e6 0x4dc2d184328613 0xf0c24e84b70b13) (w 0x33c1b988111036 0x162425d449d8612 0xc2424e80cf06e6 0x4f426b8814819f)) (q (w 0x33c24c85a08613 0x206c4dc8432893b 0xf9a219c49d1022 0x3e7450f85dd0a76) (w 0x135e24c813d1ac6 0x12dc25c843b0eed 0x127424c88111036 0x4dc76a85be8877)))) (q (q (q (w 0x1df43a884270876 0x10cc3b687231026 0x198c63444278f2a 0x33c24c87951016) (w 0x2de2213c427021e 0x3bdc213443396ea 0x10ee2a08df2884f 0x7fc20680650b59)) (q (w 0x300224ec25503de 0xf5426243d987b2 0x12ec22184ec8b13 0xaec24c878d0b12) (w 0x17742ec858b11ce 0xd522d0c1290a82 0x59c4738ab114ce 0x4c22d0c5a10252))) (q (q (w 0x1a6c094886306aa 0x396c2c48c628263 0x43a1aac1290ef2 0x168c142886d0aa6) (w 0x12dc72d844308ae 0x151409883550932 0x4a42d0869b0576 0x10ec2a0816704aa)) (q (w 0xd562a08e908263 0x16b22c4caaf0669 0x36f408745a180c2 0xf64447867309ea) (w 0x84612a82110f22 0x32e21ecc6b90a61 0x1a6c0af81650926 0x1e5a249c25511ce)))))) (q (q (q (q (q (w 0x1642328ce39194a 0x180c37786c3121e 0x1a9419446af82b6 0x20ac41987bb0d5e) (w 0x2aec09885410a92 0x124c15d85051406 0x1bbe0b88eb88d87 0x6360af81ab0319)) (q (w 0x10340b88d530ddd 0x9542a486a5031a 0x1a9615d85051576 0x1a9435782571aa5) (w 0x17642c58579029e 0x4c42a085490d86 0xaec2828a031576 0xe642c346a58926))) (q (q (w 0x145423686b30a96 0x1062236c54102ce 0x69c44485d1078a 0xf16438854102ce) (w 0xca44d4849d0e71 0xf1443884930a82 0x13042ee85d90b32 0x11b42db85410d4a)) (q (w 0xd543ba843b095a 0xd542ca87850926 0x162c2368bf4878b 0x1e142a085d90b2a) (w 0xf1411585051406 0x124c15d8355095a 0x168c2ca43c58876 0x10a413143c5878a)))) (q (q (q (w 0x1034087866102e2 0x326433984f909da 0xa1433586a90a7a 0x218c2a5887d14ce) (w 0x9540058011002a 0x151424982bb0876 0x162c2ee847d078a 0x1cfa214c5410bb2)) (q (w 0x215c46482110baa 0x84615d85051576 0xfb427a819f0ad5 0x4c428288f30422) (w 0x3264206858b0576 0x10a4560896d152e 0x59c2ee85d9083e 0x9541e285410a8a))) (q (q (w 0x42415941318926 0x3b6442587bf1092 0x10ec12a81311b66 0xf142a2849306aa) (w 0x2b5c78741318a82 0x97a0cfc42101fe 0x3ba2108c2611cb2 0xace2418a850006)) (q (w 0xacc3bc8d411b2d 0x382c24884950f06 0x20c2159c4990252 0xd5626386310456) (w 0x1da21e2c4991509 0x26ea159c4990566 0x1984328858502da 0xc27c82730526))))) (q (q (q (q (w 0xd642d780a90122 0xce41718357069a 0x59c473896d07ce 0x1244159812902ca) (w 0x1d445818e25092a 0x3182054cced00ae 0x16bc00182dd0512 0x1342418ebf05c6)) (q (w 0x33b415981291c4a 0x1312026c4c50152 0x13602682b30fce 0xdc65d84e11445) (w 0x148410b860b12a6 0x1524721809b09f2 0xde39383b90fe2 0x1dc204dc993024d))) (q (q (w 0x16bc08740a9884e 0x85e501850482cf 0x2e62144c1291a5d 0xee414a429385a2) (w 0xed420042e39976 0x10360fa85a087db 0x107e4be8a0f10bd 0x25f467683391c15)) (q (w 0x3c342d38d6c8843 0x3fcc09b89648853 0x26443b484310852 0x3341cc81df0a0a) (w 0x25f43d083df05e6 0x17ac12d83fc8853 0x10c4221842884b7 0xe640ef85051322)))) (q (q (q (w 0x10fc06683df0f42 0x10ee1da83fe8853 0x11b641d86ab104d 0x264421883cb1a05) (w 0x89402f845d0a0a 0xcc04982b7149e 0x77c07885a70032 0x2c41ef80cd0732)) (q (w 0x5a078c43f0852 0x117401a805b126a 0x19fc211839903be 0x328a249c6670292) (w 0x12561cc81df0ede 0x3ac24a849300bd 0x3341cc81df01e2 0x10fc21480b105e6))) (q (q (w 0x124e32584b281e3 0x3c405883fd05b1 0x2d6461f40f1887e 0x2a1412587650796) (w 0xff64be80b105e6 0xff40758353002d 0x108c0788129025e 0x10fc21480570162)) (q (w 0x3db421440f192fa 0x96c1fd84171a26 0xd4e058843f01e2 0xde416c8cc507e9) (w 0x10fc05880f106a6 0xd4e35b852081e3 0xf7c1bcc39903be 0x33412d82b7061a))))))) (q (q (q (q (q (q (w 0x96e078843d0162 0xc341ef83791295 0x3c421e803b04b6 0x25fa078c0cd0162) (w 0xbcc04989611516 0x25f407880b101e6 0x10e4be80428127 0x2c46898a8b07f5)) (q (w 0x7b2049c43f0126 0x25fc24940b180b2 0x3c64be82f307de 0x1ed425d841312fd) (w 0x3ce4be82f30286 0x1eb43cc8db30d55 0xde61a4867284b7 0x253a1f7c97d0b19))) (q (q (w 0x25f4114428f851e 0xa6c64d4229971e 0xc2a14dc5ab09f2 0x25f44b4430b92fa) (w 0xff64be8aa287f7 0x2aca209c97d12fd 0x25f4349442992fa 0xf9e4be83e6887b)) (q (w 0x3a009c97d0025 0x25f4004400f92fa 0x10fe4be8b448013 0x3062249c97d1835) (w 0x25f4619449592fa 0x14f64be8ac8893b 0x2c422a0c97d1941 0x25f46a0454592fa)))) (q (q (q (w 0x15ae4be8d568a97 0x29022c2c97d12c1 0x25f4687458d92fa 0x16864be8dea8b33) (w 0x19122e8c97d1b8d 0x25f45d7464592fa 0x199e4be8ea88c97 0x39ba349c97d0ff1)) (q (w 0x25f46ff46a592fa 0x12264be84888d67 0x12aa35bc97d1a41 0x25f430944ab92fa) (w 0x1b0e4be8d4a8c27 0xf4a1d2c97d0749 0x25f41be43d392fa 0x2de4be80b686fb))) (q (q (w 0xd921a5c97d0695 0x25f404a436592fa 0x1bbe4be8a10812b 0x217a3b6c97d1a15) (w 0x25f432b476f92fa 0x1dde4be8f2c8caf 0x161a1e0c97d0781 0x25f4253458792fa)) (q (w 0x1df64be8cbc894f 0xb0a3c1c97d1535 0x25f46c942c392fa 0x1ece4be8b268f5f) (w 0x10623e8c97d105d 0x25f4693441992fa 0x1f6e4be8ba88faf 0x2e23efc97d1859))))) (q (q (q (q (w 0x25f46d840b992fa 0x1f264be87c88fc7 0xe4a3f2c97d1d19 0x25f43da439392fa) (w 0xd764be835c8f6b 0x12a231dc97d0c75 0x25f417d44a992fa 0x1f9e4be8b8285f7)) (q (w 0x1022371c97d0dc5 0x25f430c440992fa 0x2d64be80b48c33 0x13a3f7c97d1cb5) (w 0x25f407d404f92fa 0x39e4be80e681f7 0x1c7a2e2c97d0b89 0x25f4110471f92fa))) (q (q (w 0x6ee4be81ba8443 0x22c20ccc97d0331 0x25f475347f192fa 0x1f3e4be87ce8ff3) (w 0x1c23fdc97d1ced 0x25f40ce407192fa 0xce64be8338833b 0x1d72228c97d08a1)) (q (w 0x25f43b2475d92fa 0x125e4be84968ecb 0xc22400c97d19a1 0x25f426b430992fa) (w 0x200e4be89a089af 0xa421d3c0d7074d 0x189c1a98405014a 0xa4622e8069062a)))) (q (q (q (w 0x1ea214ac295073d 0x33e42e384e10cd6 0x3b5413c83a70eae 0x13e433082550e86) (w 0x35b402a85210d3e 0x54a02ac5b70f42 0x38c5af439f84b2 0x424430440590ba)) (q (w 0x1d5e071835289c3 0x9dc16b81ef0f9d 0xbac1768a68900f 0xbac17387569013) (w 0x16bc42e42c98592 0x2022164c79b0592 0x13844144757842e 0x16c270c5fb0fc6))) (q (q (w 0xbac17282e7173a 0x1e6c17284e09013 0x2104104823e89c3 0x138403b8729025e) (w 0x38e40b688090252 0x38c5af86a10cc2 0x138642e82e50f36 0xed427a8a6b0e51)) (q (w 0xe841cd84e300c6 0x2d7c34e894d0d72 0xbb417482e701c6 0x1ca6164886b10ba) (w 0xe6c27183b51849 0xb9c34e894d0d72 0x1e6a404c2ed05d2 0x19cc27088590e52)))))) (q (q (q (q (q (w 0x20a2394c75709c3 0x1384256872911f2 0xf6427444e18592 0x5c417382ed07b3) (w 0xb2443584e10fe6 0x9dc4db884089c3 0x161c270827310f6 0x14a42b342e585ca)) (q (w 0xb941df853706e2 0x16945af42e590b2 0x141455d84e904b2 0xbb4173827710f6) (w 0xe8212cc2c910d6 0x2aec4a684e91b7e 0xba417385050a62 0x2104104837185da))) (q (q (w 0x21ac172880904b2 0x29b212cc4e10592 0x5c41ec42e5976e 0xb9c12c87f3077f) (w 0x966164886b05da 0xb1c4148b930fe5 0xdc212cc2590572 0x824164886b1606)) (q (w 0xe6c278851686e3 0x2aec4a686cb09c6 0xba417385050a62 0x21ac1b882bb05da) (w 0xaee12c886f0592 0x138c27a83c90ac5 0x14b417385051576 0x77c29886cb0a2e)))) (q (q (q (w 0x21ac12c886f05da 0xaec42c82e90592 0x1fcc16383be84b3 0xb9c164886b04b2) (w 0x2cac43d425985da 0xb9c335866d10d6 0xb9c52442bb85da 0x16bc43542c985da)) (q (w 0x264455d84050592 0x1fcc163879b0a0a 0xb2639086d2858f 0x101434e86b90575) (w 0x96443986730f36 0xae615c875684b3 0xba4489858910dd 0xaee1638b0305da))) (q (q (w 0x89c10bc2170af9 0x2c0c17582ed0576 0xaec15c88288577 0xb64407425984b2) (w 0x2f3c2b542b984b2 0x125215dc3010906 0x67425942c7890e 0x24e0498792833b)) (q (w 0x248416b8d49024d 0x16c440742e98ce2 0x16cc407437184b2 0x16e446c439b84b2) (w 0x141434f8abb085e 0x169c43d85210b26 0xdc4435839b10ba 0xbb417387f31826))))) (q (q (q (q (w 0x964407805705d6 0x2aec09142b98572 0x219417682e70a0a 0x73412c80010f86) (w 0x15c435833b0572 0x61b88259101e 0x175c6e98db91c19 0x11e42d9847507ea)) (q (w 0x48e0038483159e 0x10cc25c809507b9 0x126456f876f07f6 0x45c09b80c884b3) (w 0x4bc0a940c9822a 0x79c41d411783ee 0xae653b824283cf 0x27da0afc15f1b21))) (q (q (w 0x1e62173c0010cc2 0x92c3a787270256 0x1e7437d875285d7 0x1e745e0881085db) (w 0xe6e6e6864686e3 0xc3419784d5021d 0x13043fe8334865f 0x10a20efc39903be)) (q (w 0x15dc35543bf95e6 0x206415f43d99116 0x1b40ed814b073e 0x14c44bc84f90b6a) (w 0x7cc6d984058002 0x10be16683d90d56 0x1ae000806b0be1 0x20ea219c0011d05)))) (q (q (q (w 0x7740d1829f054e 0x89c04f85fd00d6 0x30d46da826304be 0x10bc45b87e11042) (w 0x25e4282895707b2 0x96a035c2cd0a62 0x255c13185fd1d06 0x1f8445b8c350a0a)) (q (w 0x41668db51042 0x20845e08166854f 0x98a1ecc5210c56 0x255c1ec81d314f2) (w 0x1f8445b850516d6 0xb346da88d31042 0xb9a153c001054e 0x13e40a9806703a6))) (q (q (w 0xaf607182bd08ba 0xf660008ecb024d 0x87a217c0571369 0x35f416d8d050402) (w 0x80621789dd1726 0x34142b682510e79 0x277402b82ad0356 0x1ef42178b930402)) (q (w 0x80433983ac8403 0x87e30a8ba68403 0x150a100c2010675 0x21416b433b83fe) (w 0xda425083a10106 0x13e43388531129a 0xe1433a40838402 0x11242228af708e2)))))))) (q (q (q (q (q (q (q (w 0x1f62042c00107ca 0xe160a581511e22 0x2cc21d6c20109f1 0x123c620442f8002) (w 0x3fb44a98c148893 0x27240cd80fe890f 0x66e05d8459026e 0x1f9224ac0b31f85)) (q (w 0x125415544a18886 0x2bac1e3807c892b 0x13560068007064a 0x150426a84890f11) (w 0x15f2244c01508e6 0x25e42fb8a271d3a 0x122446585310a22 0xf7c239854100b6))) (q (q (w 0x20ec1158097002a 0x1356100805f1f8a 0x162c1b18a830a35 0xf7c26a864d08f2) (w 0x3d0429886cb1f86 0x3f1441d822b1196 0x1e4a26ac20100be 0x122626a86970912)) (q (w 0x186a26ac4f31189 0x128404d44e18f6a 0x80444d87630256 0x11ce23985408137) (w 0x13040b6835709a9 0xc342be82650762 0x14141a985f712ae 0x226c1ef80e30a22)))) (q (q (q (w 0xc9c46587ad07ee 0x8047e280150fc6 0x2314260821686af 0xf7c1ab88210b62) (w 0xc2c7e287e31196 0x8041f9801506de 0x231414f85a8842f 0x1f8c46585b103ce)) (q (w 0x85c1b18fc5002a 0xec21abc20100b6 0x16a446283250826 0x20ec15884a18346) (w 0x85c1ab88210456 0xfcc1b1836f0616 0x16c3f188cb0166 0x11e41008fc5002a))) (q (q (w 0xd5e00a805b08e6 0x54239821708f1 0xd8c250830a842f 0x20ec23c89710562) (w 0x11cc05983f30456 0x3f1400a87e31196 0x77a158c201042e 0x16c40f388c5054a)) (q (w 0x232c10b82b11042 0x3f1400a87e308e6 0x1b2c2fb81e883bf 0x130429885110f12) (w 0x1a5a0f4c201118a 0x79c0f488cb1f82 0x26a0f3cfc50b62 0x547e0845d09c2))))) (q (q (q (q (w 0x1cec1ab83f307be 0x208407181df00ee 0xfdc44d87ad03ce 0x1bac02f409b8402) (w 0x24ca0efc2010136 0x80402f88cb0e12 0x79c03e87e283cf 0x3400a80071c86)) (q (w 0x291c41d809b00be 0x12b20f3c20103be 0x3f140068f630912 0x1d20f4ca470136) (w 0x17f44bc8a2702de 0x20840f488cb0a62 0x1f840ef81e700ae 0x20ec04d805f116e))) (q (q (w 0x1d61008001148e 0x1d41e08b590f11 0x1d67e1801507e6 0x80432683df1f85) (w 0x4dc24281128137 0x2fba0efc7890176 0x1a42ba81e78bfe 0xd4c225844d0d72)) (q (w 0x38f4313853108ba 0x222c45b87e1118a 0x7a6100800101aa 0x1ae4034856f03cd) (w 0xd4c04d844b089a 0x7a4313853108ba 0x1f8404b88c51c7a 0x3f1403a888b116e)))) (q (q (q (w 0x1d8c096889b01aa 0x402b88530f5a 0x25e0ef85b10402 0x214c39d8063170d) (w 0x222c3d7813d0276 0x1d8c3c488210456 0x1d400a809703be 0x1eb47e284951076)) (q (w 0x1d41fb8fc280eb 0x20042318a7c80eb 0x254c14a40978726 0xe9a04dc2010a42) (w 0x3d420efc20102e2 0x1eb403a88a90b02 0x1eb403a8f5483cf 0x25e09b809683d3))) (q (q (w 0x3a2a0f4c70b03d1 0x16fc4454217826e 0x1b0c25c83bd0563 0xd5e100812b0852) (w 0x541ab88010561 0x4ac0f488210312 0x1eb410b87630e76 0x30420942b18402)) (q (w 0x2c1c031888b0972 0x226c24c84b70886 0x5439d812b0562 0x1d8c0f380751152) (w 0x30610087ad042e 0x1eb40c484430c61 0x79c10b81e91042 0x1d9410080751152)))))) (q (q (q (q (q (w 0x226a158c0c1002a 0x5406082b107de 0x2e4c5948c468183 0x12f2158c4990bba) (w 0xac42ed84571b1e 0x1cec27d805f0932 0x214c13a8f550276 0x6240608763027a)) (q (w 0x79c0f48821042e 0xd5e10080750f5a 0x1a84490861f13b5 0xef600082011896) (w 0x226c1de84430561 0x13ec02f8f5506ae 0x4ec429873b04ea 0x6240608129027a))) (q (q (w 0x7a441082170ec6 0x22a445b87e103ce 0x1e2410087ad00ea 0x76e10081da8183) (w 0x7720ecc20103b1 0x80416b41dd8402 0x49e100812683cf 0x98a0f4c20104c1)) (q (w 0x80412f42178402 0x986100826484bf 0x2d5a131c20108b9 0x80426342658002) (w 0xb5e10084ca8563 0x13b21abc20109b5 0x80428243bd8402 0x112e100851087e7)))) (q (q (q (w 0x14c222ec2010a41 0x43e344738402 0x125600085f88913 0x1802250c0010bfd) (w 0x417b44c78002 0x132e000867a85ef 0x17d226ac0010be1 0x8042a944db8002)) (q (w 0x17e100805e89c3 0x1ffa276c0011009 0x465544f18002 0x13ee100856889f3) (w 0x2432282c2010b25 0x8042cb45118402 0x14861008e568a37 0x3ab2294c0011441))) (q (q (w 0x474f45318002 0x150e10085aa8a6f 0x8c22a9c2011c21 0x408642318002) (w 0x159e10085be821b 0x17b2085c0010215 0x8040bd45698402 0x15b610085c682f7)) (q (w 0x722b7c201172d 0x804302401d8402 0xafe00082be8b03 0x54a2c4c2011f6d) (w 0x475041538402 0x165e10086268b27 0x16a6000820115cd 0x18a219ac2010669))))) (q (q (q (q (w 0x80431645ab8402 0x1be000806e8b73 0x194a2dfc2010c99 0x477345c78402) (w 0x17b61008eb08baf 0x2622f8c2010d15 0x80434840998402 0x80400080348beb)) (q (w 0x17e610086aa806b 0x29e1008001014d 0x13922bdc2010af5 0x411744e58002) (w 0x176000805c845f 0x1b322ffc2010c2d 0x8040c546018402 0xbe100802e8317))) (q (q (w 0x188a187c201061d 0x80433b46058402 0x185e1008e608c2b 0xa6a12dc20104b5) (w 0x8041a9429b8402 0x186e100871486a7 0x1b7a1aac20106a9 0x804372461f8402)) (q (w 0x189e10086ec8c47 0x11b2108c2010421 0x8041d3446d8402 0x41008290874f) (w 0xa46100839e8003 0xba21cfc201100d 0x80408b42e98402 0xb9e10082e6822f)))) (q (q (q (w 0x1012314c2010c61 0x80403544058402 0xa9e10082a680d7 0x85a100c20107b1) (w 0x17c61a83ad0cc2 0x179c02f43d99042 0x18b6346805e8bcf 0x344a0ccca0f0331)) (q (w 0x283c15d437986f2 0x18c650786448577 0x1fba322ca0f0fa1 0x32d4043407180e2) (w 0x13ae2d384ea8c9b 0x7622c0c29d0b01 0xeb430586538546 0x187630e8cec8ceb))) (q (q (w 0x2a1233bc5b3056d 0x19ee0948ced0fbe 0x12142c284810841 0x1a36241891e8d17) (w 0x982348c0e304c5 0x14b41ff469d845a 0xc4430184ca8d43 0x132e51a805e8623)) (q (w 0x1960f8806503b1 0x1aae6d786b908e5 0x26ba366cb9300bd 0x23229ec3fd0a7a) (w 0x17c4158845d0ae6 0x7a2046c27901ae 0x35e13b83610ae6 0x1c920f4c69f08b9))))))) (q (q (q (q (q (q (w 0x2b43934361822e 0x15ce42788530f32 0x31d2223c4470f41 0x17c603d80050e22) (w 0x64236fce4b0c7d 0x176c17584991dd2 0x9c4139825104fe 0x1cc00480570dbe)) (q (w 0x1ec0028599035a 0x262f880330306 0x7dc13180d50e2d 0x241c77781530322) (w 0x444139828705d6 0x16c02b800902c2 0x60c2d982b700e6 0x87c2f880070066))) (q (q (w 0xb642d8807b095a 0x60c03d81228013 0x2bb2019c2d90012 0x2543a741238d92) (w 0x1874131877501aa 0x1a6432f41ad8f32 0x98c06a875f0eaa 0x1ec20fbc45d12a6)) (q (w 0xbac0fb87430316 0x2c0038485012a 0x1dec78b83a083ef 0x254c0fb865f06c6) (w 0xadc0d6800708ba 0x16cc01980090016 0x1ec16c85b10b4e 0x2e4c02b805b00e6)))) (q (q (q (w 0x4440ca837c8013 0x944576403383d6 0x1c0028d150066 0x48c16c40738306) (w 0x1c2fd807304e2 0x35b2039c1830012 0x15fc2708e170212 0xc346ae87850ef6)) (q (w 0x117401f86d90d3e 0x36e446f804906ae 0x176470f84990a5a 0x1b2415b876f0c7e) (w 0x9c42d385b305b2 0x5840f781ed0016 0x1468a8033071e 0x16c40f58057000e))) (q (q (w 0x60c00485fb00e6 0x12640a98774807f 0x9fc1398e950566 0x7ac0f78057007e) (w 0x17ec0028d150066 0xce00381830012 0xfe1e4855f089d 0x924548852314d9)) (q (w 0x7ac0f6803f043e 0xb642d385b1095a 0x2b440c180090066 0x1d9439340338066) (w 0x165c2c487750886 0x21143cc85b1109e 0x1c00280570846 0x13aa01fc2b70016))))) (q (q (q (q (w 0x4a41e285ef15be 0x11e455b404980ae 0x1774084858b1b72 0x54c66f86070bb6) (w 0xeb437b8921007e 0xfe02b849906ae 0x117434f8ee9088d 0x176c23a847700e7)) (q (w 0x12401f85b1000e 0x33407780eb0b4e 0xcc0f681eb03de 0x4460c180090bf6) (w 0x16c4088848300e5 0x3ac2d38049007e 0x7bc01980cd01de 0x242fd81ed03d6))) (q (q (w 0x148c602403f8306 0xfc1d883b30786 0xcc01d81ed0016 0x2616c80090306) (w 0xce44782790ea9 0x367c4d388e11c41 0x13cc2d18be68077 0xfcc4ab8292807f)) (q (w 0x1ce071879c8093 0x982075c6610759 0x8ac0b680eb00e6 0x157429240ef82aa) (w 0xfc2798a3503d6 0x3bc17882ef05f2 0x1ee4335815502b2 0xbc44a2403f92be)))) (q (q (q (w 0x31e403f40ef82b2 0x2e6416b8a670ea6 0x168c43e822b01d6 0x3ae5078e1c80ff) (w 0x144c039807f09fa 0x1ce2d1895f05f2 0x1cc07781310381 0x56401f81e509e6)) (q (w 0xfe12a815505de 0x1b72039cc110385 0xbc40ac8073007e 0x16c4408403f82aa) (w 0xfe3358155007e 0xa7433f81490569 0x187a01fc03f00e7 0xabc02f407f861e))) (q (q (w 0x4462d2887c81df 0x3be02f80ef0bd1 0x3bc2f4805b0765 0x1aa417781a30f72) (w 0x554178805f007e 0x1cac1e68cb081df 0x7640f981f110ea 0x11cc4bc87ed00b6)) (q (w 0x15c3e0805f0732 0xed409b84ba8247 0x138424386d70886 0x15c6bc83150faa) (w 0xbb42528d788307 0x11740c1862b0e8e 0x1f3402b8683141e 0x1aa402f80ef0246)))))) (q (q (q (q (q (w 0x3be0d18155007e 0xb643dc81a30bd1 0x17c01f86a901de 0x55402f82af01df) (w 0x19cc4a541238732 0x1fb402d80ee8307 0x3be0aa812310b6 0xbcc084847b10c5)) (q (w 0xb7c421412385e2 0x6563958129025e 0x117431583710305 0x78403b82d9032a) (w 0x216c34187ed00b6 0xcd20cac0ef02aa 0x93c37e84c11e46 0x4241f9882b1406))) (q (q (w 0x65434181a30faa 0x554077803f0d52 0x3bfa0cac155141e 0x1b2c6f18871036a) (w 0x3bc0aa81a308e6 0x1f5401f86a9032a 0xd0c1f08352835b 0x16e418a85970716)) (q (w 0x19cc37e894b0b56 0x47c084882b049e 0x55433f81490346 0x1a401f86a901de) (w 0x1e740d687d5032a 0x5260aa8a0f02aa 0x5520d6c11f0001 0x103c22e41c3941e)))) (q (q (q (w 0x11bc1a941eb862a 0x378c0f5818283db 0x68c12786fd06d2 0x11cc36587d50292) (w 0x6540aa80ef0386 0x1f547e6803f0d52 0x13b431b403f8386 0x60e15f83ac8293)) (q (w 0x15b20cac0d30b69 0x2b542d641c384f2 0x93e0948dac83ef 0x15e426a84d30bf9) (w 0x452128c14d0456 0x9e42b441158d86 0x1e74095872a84e3 0xb74605882a84ff))) (q (q (w 0xfc06982790c36 0x1e74088816b0ce6 0xfbc0058011002a 0x4a46f88213041a) (w 0x44622d80570ea2 0x1154214804515e5 0x1fdc022416b8f3a 0x1fda0b5c16b096e)) (q (w 0xefc25b420d88aa 0x83409487791c3e 0x126470541118222 0x12ac25c420d8222) (w 0x44413f820d096e 0x4002088c12908b6 0x13425b420d88b2 0x4a4088820d08b2))))) (q (q (q (q (w 0x4a425d41118ce6 0x2a1213fc4590427 0x4a4109827f022a 0x12da08ac00b0222) (w 0xbac676845914fa 0xd6400581110252 0xfbc542427f822a 0x44413f8047050f)) (q (w 0x114c22840478016 0x4a454282eb0a96 0x45608a800b0222 0x121453e83790855) (w 0x2c00380c5096e 0x45422c80ed01fa 0x12da062c0470252 0x40407e80c50196))) (q (q (w 0x4a408a80ed08b2 0x2ffa023c047000e 0x107c67640c5890a 0x444062c0c5150a) (w 0x4442588a848197 0x3b61e880110852 0x3b42a581290e69 0x3b608883810022)) (q (w 0x1a841eb84c50bb9 0xd5c36c83b505a6 0x40606086ac81fb 0x32c08880fd1ddd) (w 0x3b402383db0202 0x27240cd80508197 0x1164023812901d2 0x5c09787c080a3)))) (q (q (q (w 0x4a480040178d06 0x32c1758ced08b2 0x2e7c17540cb8222 0x84a076c1110252) (w 0x1dc02f40fd8196 0x3f622c80fc822b 0x3b407e82ed050d 0x17a065c0cb0222)) (q (w 0x17a076c05b0b5a 0xfbc17540fd8416 0x82e176819b950a 0x84e09490010701) (w 0x2f407f8a170195 0xa243bc815d01d2 0x2f622c80470252 0x54074875d0a95))) (q (q (w 0x12dc25d829700e6 0x44409485b30b4a 0x2f422c80cb008e 0x3a4787854a817b) (w 0x12dc25d8073002a 0x2f402580cb008e 0x12ea025c12908b2 0x12c676801700a2)) (q (w 0x11c088812908b2 0x66a023c1110416 0x444023801101ea 0x11c008876e8097) (w 0x146088804b09be 0x137c028825919d9 0x4408881290096 0x1dbc6764047808e))))))))) (q (q (q (q (q (q (q (q (w 0x4bc6d9404b84b2 0x18043d6405186ce 0x19a413a8b4f08da 0x7cc0c1407386ae) (w 0x32e24a836c817b 0x198402d891d04c1 0x18d2074c3ad04c6 0x9427d40ff8456)) (q (w 0x8ac13041118046 0x66e31c805e8307 0x3c020d5c1ab00bd 0x312c456420b889a) (w 0x264406b843084ff 0x1e8a06bc8f312ae 0x1e843d4879f09c2 0xa2626d8bf2850f))) (q (q (w 0x7f40af429384c2 0x34c402f415f80ae 0x1984115829283fb 0x16243924293875a) (w 0x264406b827e852f 0x60a06bc99117c2 0x1d4356418381c6 0xbc401f852a80eb)) (q (w 0x7fc0c6403f802a 0x7fe17b8e3a831b 0x15ea13fc58b0a09 0x1afa159c58b044e) (w 0xafc01b42d389aa 0xeb402f8e431cf6 0x5340a581dc806f 0xbce221862885af)))) (q (q (q (w 0x84217bc0e30151 0x1a3c0ed42119bca 0x58410d42f983ba 0x1f3c5e2864b0aca) (w 0x86e43e85350b2a 0x1c941a1c3ef056d 0x1d342b38cf906d3 0x3ba441580950312)) (q (w 0x117434f85b11016 0x1dbc0c4436d907e 0xdb6084836c86e3 0x12ec34f84430235) (w 0x24430e83db08ba 0x19ac1b68129008e 0x1dfc04a8a628237 0x205c11582770562))) (q (q (w 0xdb6424883110c6 0x1dfc09680950eb1 0xdb21bcc84910c6 0x46c456866b0b62) (w 0xdb633982b68237 0x387c259437d81c6 0xf2424e8a970717 0xe7c409438f9696)) (q (w 0x24541c78845111e 0xeb4338811b0a6a 0x2d2c549438f8b62 0x6742218373065e) (w 0x16c41c78f590792 0x2d32197c66b0236 0x1dea1c7c6f9079a 0x106020885b012a))))) (q (q (q (q (w 0x1be41dfc1290871 0x187408d8041079a 0x10cc2fe411b865e 0xf1609d863a865f) (w 0x62467c83431dd5 0xf46415876f0e9a 0x12c43b783ef0835 0x14b434387310276)) (q (w 0x3ba424c85dd0bb6 0xd5c36c88a910c6 0xf5e08d8f071102 0x31da1f0c11b1ea9) (w 0x3154774847d0276 0xc3415b83e501c6 0x35841d885af06c6 0x45c39283cb00ee))) (q (q (w 0x202c50e8e5d00be 0xf5c2d883e111da 0x103e067877087c3 0x22a21f0c10907c1) (w 0x25d43ac441b822e 0xc343bf89430276 0x1dc2d78935056e 0x397402f841b0e62)) (q (w 0x22b4454881704ee 0xe642d883e11062 0x1d3208dc11b07ae 0xf5e41587250ede) (w 0x46c097812d0212 0x126c3b7875887c3 0x4b41f0841b90c6 0x46e3358f250236)))) (q (q (q (w 0xf8626784d10829 0x2092211c4a10c85 0x10ae45f87e90b52 0x20fa223cad10235) (w 0x350a215c88f0856 0x107e071841f1aca 0x1c92086c22d0219 0x38c2418c57083e)) (q (w 0x20b441d880b143a 0x38c13b8604889f 0xadc227840f08a3 0x16c4223842b0b5e) (w 0x36aa215c66b0236 0x1614610444786ee 0x114e1bb8697063a 0x10ae08d8a0f0856))) (q (q (w 0xc8406a8b790e9d 0xcf401484f10d02 0xd8c1ce8b9b076a 0x1174242895308f2) (w 0x137467785b50eea 0x211441387bf0236 0x1a414943218856 0xadc0718263020a)) (q (w 0xc842d8880d0b5e 0x211441387bf09ba 0x283c229866b0856 0xf1c1d542938236) (w 0x17145424321864a 0x1214349433d99da 0x14430d8724873b 0x18c43a643ab8ea2)))))) (q (q (q (q (q (w 0xa4c08d812d0252 0x10ae35e861a878f 0x114e3a881290c62 0xeac1e3839d0855) (w 0x2442d8875101c6 0x11c507833d025e 0xe76335811b0526 0x16c43a880e308a5)) (q (w 0x11c1ce8091104e 0xa4e335811b0526 0x11dc54585af0a8d 0xe76149811b0916) (w 0x49a1d5c5b10ea1 0x75c3f043c781be 0x2f2419a442b8296 0xa96152826088a7))) (q (q (w 0xe7608d84830739 0x1dd222ac06d0179 0x3af222dc8430f5e 0x43441644758952) (w 0x186c15882630f76 0x12ca086c6bd0312 0xadc39284430f06 0x28742278687003a)) (q (w 0x1e341ab86d9105a 0x177429687890b62 0x46c2418a0f073a 0x1dac3c085a8873b) (w 0x16c41ce877b0ee2 0x33c09b810c873b 0x46c2358ae3073a 0x2672067c66b0b62)))) (q (q (q (w 0x116a086c80d0312 0x46c115810d0992 0x33c2d8880d104e 0x7441f40cf8cd6) (w 0x262c4968cea873b 0x1af40c4839d0456 0xdcc22183e7056e 0xf2424586211006)) (q (w 0x46c5078483019e 0x107c1b0439d8b62 0x20fc4058a1d1076 0xadc2d8811b0906) (w 0x30a21b0c39d0b5e 0x38c3028749012e 0x16bc15b83610152 0x16c408d8a0f019e))) (q (q (w 0x51c1b783e686c3 0xd84335439d88f2 0x1be051806e86c3 0x43420fc0970ee9) (w 0x209c1158843019e 0x19ac2d88361101a 0x4a4571811a819f 0x31dc17540cf819e)) (q (w 0x1b82086c129012e 0x22fc2fe411b8c46 0x22842fe436189aa 0x113e06f81090a6e) (w 0x8ac13b8e5d0421 0x231445787d9103a 0x223a22dc3f312ae 0x2a9425986e70d12))))) (q (q (q (q (w 0x254c3c684990962 0x149424e836308ba 0x21f425685351696 0x1464757833488f7) (w 0x1b543798591053e 0x13041f98a030c06 0x233c1378707090f 0x1fa445f854908f6)) (q (w 0x11ee41f80cf1192 0x1cfc15b80d500b9 0x17f409d84290ece 0xed425c84b316f2) (w 0x1774296853b07fe 0x22fc167878d0932 0x1b6441f887d0fd2 0x35622e862b06ae))) (q (q (w 0x35408b81250e7d 0xa842c840d590fa 0xfcc50186030de6 0x233c150c4c1024b) (w 0x20fc23d88d301aa 0x33c45f87e91192 0x1e1404a875e81ab 0x2edc1d8826a88f7)) (q (w 0x17740f082bb07aa 0x14d448a80b7146e 0x179452d8945036e 0x164a05bc0cf095a) (w 0x17f40fc805d01a2 0x3460c48b9880bb 0x120c66783e70ad5 0x6de04a8ee90916)))) (q (q (q (w 0x165a0fcc86d08f5 0x138c0bb85bd004e 0x9e260831509f6 0x3f44224868d02b9) (w 0x2a947e98cd91bba 0x1d541e48225037a 0x126415b863d004e 0x1d0426f874b0c5e)) (q (w 0x1d4c3b0875b0e8a 0x7340fc83f31576 0x1de40db40279932 0x57424c89de82bb) (w 0x9e067802702bb 0x1d5438b813b0871 0x1c620dbc2850e82 0x6dc5bc81bd8ede))) (q (q (w 0x1b46c18061050a 0xb3c013805f0cea 0x1d02013c27704f6 0x6de3b5878100ba) (w 0x14fc24c80c70e3d 0x4400a80ea818f 0x193404385d1018e 0x3440db84270586)) (q (w 0x255c22e862b0a92 0x7340a981ef07e6 0x3a22075c15d1932 0x1e040aec4c1034a) (w 0x6de3c387850ed6 0x1cdc38e873302b9 0x6dc24c8b210e72 0x54c075805f03e2))))))) (q (q (q (q (q (q (w 0x2dc2a480d5004e 0x3bcc067826f0e0e 0x3ae1ef8ace804f 0xb3c307808f086d) (w 0x12c4774408f89ee 0x162c221872515da 0x23c2e08569022e 0x20cc1ab86f70db2)) (q (w 0x354013883b0f76 0x57628a80cf106e 0x1dbc39280351bcd 0x20cc4158cdf04ee) (w 0xf440bb41b78f76 0x18bc576863d1062 0x170408b858b0e4a 0xa2c01581b708da))) (q (q (w 0x57441c82370e0a 0x20cc3dd88371076 0xd5c37b802701aa 0xfcc55d845d0d3e) (w 0x23c3af415d819e 0x9ec3b1875b0e8a 0x1ecc09b9000836f 0x23a0fcc86d0f0a)) (q (w 0x8963c4876b0f02 0x162c29687eb10e9 0x40042ed85dd0f66 0x7e41128499026e) (w 0xd0a0dbc515036e 0x45c24c87370316 0x231443687850ebe 0x15a4226867683f3)))) (q (q (q (w 0x8963c487410ee2 0x1d8c02ecaad00b9 0x24c425887e1116e 0x176c00e858b0886) (w 0x3440fc82250932 0x117431583570dee 0x7e60a983f312ae 0x1e243bc81170379)) (q (w 0x4dc69b801c837b 0x6dc0fc81bd0932 0x7e61ab86f70db2 0x352112c52d07d9) (w 0x574067802703f2 0x12242c5851083f3 0x1264296852f0bc2 0x7c30782b70c6e))) (q (q (w 0x137c3ad87450ebe 0x5da00fc7610ec6 0xac38c863d006a 0x1c143b7862f1656) (w 0x1de43b587810982 0x2aec3c487850f0e 0xb3c00f827707e6 0x5de1ab86d904f6)) (q (w 0x3dcc7aa84f7086d 0x4dc5bc8ae3076a 0x9ec167801f02ee 0x376200fc3570db2) (w 0x130431784e30056 0x1e0427b89250e0a 0x1e243c287870ed6 0x1d8c1e2805c8057))))) (q (q (q (q (w 0x17643a87e1116e 0x5de43683c50e6d 0x162c25982250bc1 0x13dc2b489310886) (w 0x126402e811702ee 0x1b6433480d10056 0x117431583570dee 0x54c1f98abb12ae)) (q (w 0x15a47aa402b803e 0x2b8c25b8f730886 0xac0de8499026e 0x3540ae81f9003e) (w 0x187a00fc0cf004e 0x11e479240278546 0x1dd2015cf250906 0x213a02ecf251e32))) (q (q (w 0x172013c851004e 0x209c013805d8a5a 0x7c05b80cf004f 0x2d646868844816f) (w 0x3c94015877506ee 0x214c27b8401076a 0xd5c36c884f10ae 0x17400f80cf016e)) (q (w 0x33c00f8027003e 0x9e0818120803f 0x337c00e86731f31 0x126441f882b012a) (w 0x9dc2278604803b 0x3e5a015c1090fa6 0xfbc09d854b15be 0x31aa02ec4990ede)))) (q (q (q (w 0x424456802b05b2 0x20b2015c01f1de6 0x1d34714876f073a 0xadc2b5818b0886) (w 0x6641ef82c507e2 0x283c00e8acf0906 0x1a7c41b883f003e 0x2bb200ec0cf08ba)) (q (w 0x20ec24185dd112a 0xd5c36c86f7003a 0x76067883f106e 0xc34447858d0761) (w 0x2f04000835300b6 0x11ac16c882501c6 0x117431588c90fd2 0x45c16c8748816f))) (q (q (w 0x1ebc02e81370e7e 0xfc415b80b711a6 0x123c53a866307be 0x181205bca0f0f1a) (w 0x30a43b880d181c6 0x40e00f82d881ab 0x40c06a8451084d 0x2dc56782c5056e)) (q (w 0x33c00f802b003a 0xae0d681ea803b 0xc2a05bc4b50615 0x1cda06ac3c11386) (w 0x29b2081c75f0ede 0x48629a894106a2 0x57641083710e75 0x338c1d083830195)))))) (q (q (q (q (q (w 0x16c3f140cb81c2 0x62e00e8f2482ef 0x11e415b83630055 0x1efc3ba84850cc6) (w 0xae427884508d6 0x1d3c1b78137016d 0xfc424285c908f2 0x210c567877507be)) (q (w 0x1a7c0158673056e 0x7442b818b08ba 0x21200ec0cf003e 0xc540838bc701c2) (w 0x1a9c34f895309c2 0x4bc1eb401f88ba 0x42420d402b825a 0xae00e812d0056))) (q (q (w 0x10d2042c76d0c39 0x2de18a81eb08de 0xed42b482d5086d 0x126480084b90886) (w 0xcf20c5c4f70252 0x31400e41ad8f5e 0xa02015cf250056 0x31401541bd8446)) (q (w 0xb5c15f401d803a 0x1a41e3402b8c16 0x3884395833a80d3 0x12b410f40c588ce) (w 0x375c0e287ce83f3 0x10cc09c41c594b6 0x89653085788273 0x32fa135cd631dd1)))) (q (q (q (w 0x255c2c08b9904e6 0xbcc3b2428187e6 0xa0441588310e4a 0x3ba479b805f0b12) (w 0x16bc15b80e31cfe 0x15c207845d0c56 0x52c144428b8cd6 0x1c92151c261020a)) (q (w 0x171401942bb9c9e 0x5e415785b519c2 0x52c01184db0c7a 0x98c4ab81050306) (w 0x38c11582b107e6 0x1d346b2808c8067 0x98c03187250b8a 0x20b441f882b01c6))) (q (q (w 0x13742d782b70066 0x1fdc18e40338516 0xcc2074179896e 0x1fec2e6403380ae) (w 0x5140bc428b941e 0x168c019866a82f3 0xabe07186dc8067 0xee38b81350075)) (q (w 0x2343a6822b0545 0x20042bf8443004a 0x117434f813d012e 0x3d3477483f312ae) (w 0x15fc1868934804b 0xadc01280971a3a 0x16c77487ed0b5e 0x1174131862b0d3e))))) (q (q (q (q (w 0x96157803309ba 0x50c1c985850f91 0x5b441f83a70e9a 0x1f8c0748a350456) (w 0x98c4ab805b0fda 0xcc15b868d07e6 0xa8e15780250b5e 0x5e41fe81431a05)) (q (w 0x3ac67442c58886 0x1a7c02d87ed058a 0xadc019845d04c6 0x17c15780250b5e) (w 0xff2012c5a30546 0x9405440338286 0xd72012c66b00ae 0x4f456d42a38286))) (q (q (w 0x135a157c3c9012a 0x3ba409e84990232 0x466084805710c6 0x2e62162c0971dd1) (w 0x38c09482f39626 0x11c04883f312ae 0x4a4571433b8ea2 0x9a4280433d804a)) (q (w 0x5b413984f305c2 0xc9c07181831732 0xbbc162857e84d3 0x117434f80e3061a) (w 0x15c3a880470122 0x3ba42218800858b 0xbbe41588310c52 0x255c19e82c504d2)))) (q (q (q (w 0x1d44071812907e6 0x94023809100ae 0x2d4c20483fc84d3 0xbec17a82c58252) (w 0x92134c269004a 0xbbc19dc0570676 0x15c3a880e30252 0x9a401280470122)) (q (w 0x1344d742698b46 0x9409480ab141e 0xd1c1e587c88157 0x3e6a03bc07705df) (w 0x1dca1aec8630a8a 0x1c94095874d012e 0x4241ae436f9056 0x9a403b836f0156))) (q (q (w 0xc22055c0250252 0x9a6774810910c6 0x76449984c304a1 0xeb430583f31406) (w 0x5bc27886b115aa 0x255c13982530306 0xfcc158811d020a 0x38c09484dd0456)) (q (w 0x11c04880570ea2 0x162c2df4105804a 0x236046874c84a3 0x2440bc85c50886) (w 0x20ac02b8751008e 0x111417183d68707 0x20c43148cf9020e 0x11744a9869f067a)))))))) (q (q (q (q (q (q (w 0x24402b875101c6 0x1eec4198025008e 0x2ac7a2883b105a 0xc72055c105107e) (w 0x2d60bc80b508c2 0xf72055c5a30155 0x1432082c4b915be 0x1d343b988e11b3e)) (q (w 0x20fa171c1290256 0x20ac0948383016a 0x110c3b28ee8816b 0x32fc13980b506aa) (w 0xcec41582e30e4a 0x1d4407180ab00be 0x94023809100ae 0x2b5408e86528157))) (q (q (w 0x9cc1d6860b0252 0x24411580e30562 0x2d602b8751008e 0x1c943b983db16b1) (w 0x20ac151874d0256 0x18a4221834a8257 0x15c3a880e30252 0x2ac09588311056)) (q (w 0x9402380910676 0x2c6c15840258cd6 0x4ae2218e6a8157 0x316219dc1091f35) (w 0x388a19ec3b318da 0x367c6ba813511c2 0x176c1ef8250826b 0x946115848f14ea)))) (q (q (q (w 0x7da1aac42d0bb5 0x47c5318273027e 0x10341308ca50e62 0x4244728f551412) (w 0xfcc4ab805f00ae 0x17a09fc22b004a 0xa942f441f7816a 0x38c08e82a582e2)) (q (w 0x9821c1c0470122 0xfcc4ab82631b7e 0x4a410480aa8727 0x1d44023809101c6) (w 0x1d4411581f700ae 0x8b413240ab80ae 0x255c131826100ce 0x169415b41f787e6))) (q (q (w 0x98403382308743 0x1fc18d82648463 0x5c41308627045a 0x202c41b87bb1066) (w 0xf061f989571072 0x2e22118c1710461 0x37c08f85e90942 0xf4602f83c781b2)) (q (w 0x24843308231024d 0x8c66df805e824f 0x6220cfc331033d 0x15c405882b0a8a) (w 0x3e64138874c87ab 0xc2424b8097107e 0x98c02d87e31dd2 0x202c41b882b07aa))))) (q (q (q (q (w 0x33d21eac02500ae 0x94470815f1d2e 0x15c40581890e02 0x20dc3dd851507a2) (w 0xf4602b880b004a 0x16d42c482bb00bd 0x18ac1ea882d07a2 0x110215dc83b08ba)) (q (w 0x281c1e18413033e 0x116425d84b701e6 0x62438082b700ee 0x462079c0cd01c6) (w 0x46622382bb04d2 0x3d343ac820b04e1 0x67e0848f5511ca 0x62415b84590065))) (q (q (w 0x341c351403381c6 0x35dc1ee8359069a 0x116410684bb15b2 0x62438082b70b8a) (w 0x103c105c0cd01c6 0x6ba134c057141e 0x3a5c24c8e1f0026 0x33450388e102be)) (q (w 0x1c040c484590976 0xadc22c826b027e 0x9a415d80e30312 0x15c2078119004a) (w 0x6be17b836c8027 0x1c62009c0570026 0x4f4134c77b0b12 0x2e64103827305ba)))) (q (q (q (w 0x1174315822b0726 0x103c103c3f312ae 0x9ae02b828b00be 0x1e143bd876b0001) (w 0x9433982b70ff6 0x9ae1358a0f08d6 0x15c6358281027d 0xaec08c801304d6)) (q (w 0x600082b68503 0x3cdc43187d307de 0x4242c08ee911ca 0x9ac14082f7804a) (w 0x4e15d81190026 0x135a08cc057035d 0x6be02b84990cde 0xd4403e82090cb5))) (q (q (w 0x120418e84090fee 0x398c6af8aeb0d2e 0x2eea140c3c90d1a 0x1c941ed814500a6) (w 0x98c02f80630412 0x1d344168189032a 0x283c14082a31016 0x1862029c01300ae)) (q (w 0x15c76a81890776 0xdd4029826b0546 0x283c1408025095a 0x9ac02941958026) (w 0x283c14081950232 0x4f421c40538026 0x4c1cc82851dd2 0x940fc411980a6)))))) (q (q (q (q (q (w 0x656009811900a6 0xfe0058011007d 0x1c9410487f11641 0x3ba42c4805f027a) (w 0xeb41be862b024e 0x9441b882d08ba 0x7e41be82f683f3 0x65408c80530026)) (q (w 0xfa009c0570152 0x4e009803f85ea 0x20c41b7812b0c51 0x14e02380910252) (w 0x42409f807706b9 0x24407180530252 0x4c02b8751008e 0x1c92029c013058a))) (q (q (w 0x165c056844302f2 0x38c41b883b105a 0x11744a987510122 0x2b60128057008e) (w 0x244071812905e6 0x14c1d686610ea2 0x46602b8013008e 0x20dc4188bc71059)) (q (w 0x42423f8f368257 0x9cc02f8cbf023a 0x4640958b99016a 0xeb44a9869f0cc2) (w 0x38c012805308ba 0x4c3a880470122 0xefc009405380ae 0x4a437184248233)))) (q (q (q (w 0x9402b8013008e 0x7a4095413f80a6 0x46409f80ab0257 0x244071802500a6) (w 0x15c0098751008e 0xff473e840880a7 0x1d341d3883e8157 0x2ccc19c87f902e2)) (q (w 0x1dc1e5866100be 0x4a441b836f075a 0x4c02387510122 0x1dfa08cc02500ae) (w 0x1dc0848f9b012e 0x4fe09480470156 0x1d4408483831149 0x198409f805f00ae))) (q (q (w 0x4a402380ab075a 0x2ae01280130232 0x12dc2428e411c15 0x121470541098252) (w 0xf7c59b810507ce 0x93c08484430862 0x244071812902be 0x2ac22e869f0ea2)) (q (w 0x9402b8013008e 0xe0c3fd87848233 0xeb433080ad0ea2 0x17a056c02500ae) (w 0x2ac00980ad0232 0xb2c3fd8e0a8157 0x4c09480ab0546 0x2ae17187248027))))) (q (q (q (q (w 0x14c774866d035d 0x48c41540138026 0x1c92009c01300a7 0x2fe41b882d017e) (w 0x12dc08cc41d0825 0x48e09e84850972 0x82c2c4859706d1 0x12dc2218123105a)) (q (w 0x1174315813d090a 0x15c4058025106e 0x51403b413f8ee6 0x98c02d853c80ef) (w 0x57e02b877101e6 0xadc3c6816d074d 0x1d04339866d146a 0x3a4131822b00b6))) (q (q (w 0x4c1d6866101e6 0x57c0a187710d1a 0x3a63fd813f00ae 0x1dec3b586730001) (w 0x11ac10582070f0a 0x3a43fd813f004a 0x602b87fb0ee2 0xf9c25c81191c15)) (q (w 0x1dc1fe8e7d0d16 0x41203bc0470252 0x33a41ef8dad1512 0x1a7c25b84b90886) (w 0x269c08440e988ba 0x12146d68e0b07ce 0x1d4403b80e90902 0x409480470122)))) (q (q (w 0xbba000c02500ae 0x1de131802f00b6 0x1dc074c0330ee1 0x1c8a03bc12300ae) (w 0xcc4108c0911c6 0x48c03b8145005e 0x15c00983ad0c16 0x11d2019c00100be)) (w 0x1de094836f016a 0x4a403b83cb1d79 0xce000805f0066 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,72543629724586478331617311),(1,14362878139),(4,129204898619527),(7,98967590600843),(9,129205569798175),(11,7084207329024163233825),(12,963884132261617799),(13,15839174770),(14,136352328269855),(15,2454456319384417372527687511588895),(18,127006546542623),(19,9150670557275770658930),(21,1072086299564922611997035716622),(23,5756032695184392445974),(24,121509928083591),(25,72543629783133823713099807),(26,30225543778783187941187601),(27,326702977428111567032735525166412699262990),(29,7121231428708003414032),(30,70730204160208885702017159),(31,1925315),(32,1085480772779491361),(33,106115422748786),(34,14832697374),(35,1761313),(36,4243043903368260231190),(37,873803891564814369),(38,121506504794145),(39,132505581142176),(40,74960485185565614680776737),(41,13087752223),(42,7895891077217609244702),(43,1581239),(44,8634058125027579355278),(46,1117009268840833169),(47,1425454),(50,11142189240628413808657),(52,10551893424771143294983),(53,614090803521155609590000640032),(55,23575935257565062911614982),(56,1121528811386831005),(57,594269254158805593787421949977),(58,1080984316354281584),(63,34760565381048965578145826),(65,32342123337935603393560593),(66,72845418457631814624485407),(67,8633913992795529773222),(70,460559638259936846350322712631),(71,7464226349789387355821756234801186),(72,14362001441),(73,129207314800791),(74,132504171552921),(75,113812473880729),(76,11437373171306787553299),(77,2028466291749552971558727704526862),(83,2332742054721878788405404268511246),(84,1490998),(85,58337533773410381152395295),(86,4868320584880445814458733746724895),(87,34155991682703462462791694),(88,70730204160225930347069582),(91,103366958016205378753314830),(92,75264524660117768198791362),(94,279804674422274725315143262222),(95,4665464296356433557509201751105583),(96,16107331696),(97,1116976278525190177),(98,616566985167107493250674589712),(99,8892398103304466727069),(100,1103502867065708690),(101,3724368744993824620565539639631365104235331598),(103,1117019714067316767),(104,3210026235240592629791),(106,64987585156130857062375566),(107,69955653855569445169670854628402978838),(115,136902218358929),(116,4442360269016003502569819847516183),(117,1794131),(118,783704957156515888),(119,783720353205665926),(120,66196658585730722096005262),(123,14295474290),(124,58032903845419691739914262),(125,4888642615819426048075275636580467),(126,132503030603822),(127,7504788693721075031212815496437794),(128,131950657454192),(129,1035934573768409104),(130,8855428060561995464848),(133,1824007880823816198),(134,8117499744220582486049),(135,14362787926),(136,517972787932028935),(138,113809185431598),(139,508942495779119121),(141,579425459663894030720105799722),(144,9150670557278186897607),(145,986402130868314269),(146,4427736546629598535714),(147,8782565639842110285384908540207126),(149,569518312129340214870402351126),(152,16174653495),(154,8486371564852281024614),(156,59485386977857125768486055215932629015),(164,450409992798068742),(169,35737886392352),(170,873792345753075846),(171,873796743799586950),(172,124804368777350),(173,26911473698),(174,72542707333295056701546512),(177,132504104542361),(179,15503638614),(180,1085488469898707125),(181,968380033495343134),(187,1058466322848432143),(189,747746615026361894596247896098),(190,132502694854686),(191,792729753027199111),(192,8892371099300633370793),(193,93695994163116321102151711),(194,9150638968851158327395),(196,83566574952471),(197,111226968227182713103720481),(198,8892366574258851537069),(199,132504910053552),(200,8855301925677635469342),(201,74962256118053583093760030),(203,8855256894083166822423),(204,16175030432),(205,12550774830),(206,1053969320894922959),(207,41210936217155579852237080348647153695),(211,136905372663886),(212,163834346553387),(213,102815948431406),(214,986394983908245537),(219,931042139573506140353189126201),(221,1085455481395355678),(222,7261696920056801808792437280784448),(223,1053937981860438154),(224,1053944578930204810),(225,544992735422504985),(226,1085496717980680366),(229,1121502421631369246),(235,11142342363015744405542),(236,1360113478899417102),(237,1360113478899384334),(238,1360112928808026126),(239,93696215596118192817561625),(241,574474002033364376239985836209),(243,1441187618644951072),(245,463918595677175822),(246,409875399880261654),(251,2332724709052263382128670418395158),(253,4132521067661337313296),(254,1058470170803527726),(255,4316988519395361357863),(256,1002817873374779577945752330262),(261,4868320584880445814458734283579415),(262,118208238690457),(263,8486367044206531452959),(264,767553655654936990042380681250),(265,14497087521),(267,1396146674501730326),(269,5030634339837464981339734027468915),(270,594274090083935937877033230478),(271,1085496717980942542),(272,5030634339535307484573350023938216),(273,8634112159971199967296),(274,1666452816124461106),(276,1085496717980836020),(279,2140065534970014351366),(280,96760110571535),(283,8634112156672665083962),(284,8634112154473641828406),(285,102816619585650),(286,7158178972145177116786),(287,1085481322670325920),(288,136903090782368),(289,819754100241612915),(290,299615645498780756036223762457),(291,16711688379),(292,132505044336782),(293,83572547919905),(296,986374637774921783),(297,247723820377620494),(300,106663366598809),(301,74962256118053576584200222),(303,1396146674501828646),(304,1396146124410372118),(305,17594266599438),(306,54978467217414),(308,86445796863645063181492246),(311,3408064),(312,4464621029226359218201),(318,6641602578039987363855),(319,134697892724818),(321,886440030384621484793053626398),(323,69521278372140892583297054),(324,3763342978062366162950),(325,66196289551679884403925014),(326,9187537022176158195865),(327,1085473624411078809),(328,2398324453952643661847),(329,9150643533478849101855),(330,55497297290311987246705503494408912910),(331,708157922834867706985820971030),(333,69520835506133846121111594),(336,36272017821517620126900258),(337,1085487919740231833),(338,93695551315155562946281486),(339,614090801749844775826272550943),(343,5030634339534754010187496513085597),(344,30790016974870),(345,74055340563570306096980055),(346,6711361570),(347,14362820694),(348,990891985593319539),(350,2312410116030310727779912348074015),(351,8782530966035846037480816169443342),(352,927847636915314703),(353,70729023460508926341406892),(355,9187464954137431048386),(356,6125550174724662433780809840582690),(357,1085474175777505425),(361,198464130662406),(363,166029410197518),(364,1499250),(370,9150670557827942711495),(371,130870426092171431447281670),(372,1072108970650359255324858507286),(373,105563317993505),(374,107215269855265),(380,747788327911460495553596801038),(381,8670987648569691291822),(382,9187577554574280925337),(385,72846304045474638944657577),(387,15503728827),(388,1121510119689429149),(389,116561924391106),(391,284759156212289090248614658082),(392,31133529582237247668281378),(393,8486434621845811880075),(398,121510733349058),(399,91277847448039477437923375),(400,1040445326933696657),(403,15705333875),(404,132506990428336),(406,8560329705973458714759),(407,450390201588768791),(410,58830449360938),(411,1035945026109628550),(413,8043465042449521713183),(414,69520872489714885332385934),(417,873800592828538966),(418,111225603132089712731619362),(419,120960172171409),(420,981901281160478835),(421,132505648251040),(425,47834259308566),(426,14765678706),(427,413),(431,7505070978810781986962331767668786),(432,1116958680567398406),(434,1121531013564661954),(435,9150449851753615007760),(437,1486237360290627659),(440,873778045994131479),(441,119309226369078),(442,1085496717980950733),(444,8892312533805926981663),(447,1693419987324829752),(448,12886179873),(450,1612415116274950179),(453,118761216082114),(455,132505044279470),(456,1117025214175772877),(459,1085489020795371696),(461,111230030706471564930048030),(462,4462672396132438029772841213460624),(463,96722957958226299228446752),(464,16711630934),(465,136355281010803),(466,1085473625149415595),(468,579425458704555253046377447483),(469,15502589985),(470,432),(477,12953329718),(478,66528238829624),(480,4746653355894327899014987094810646),(482,13020405905),(483,262474420308425731350481592343),(489,1085484072456175761),(491,102258473893904),(492,72544035498902454085812246),(496,202317723639856),(497,886401642377635721902182293551),(501,9039990090635966800066),(503,118210520391825),(505,420),(506,963886882650996851),(508,120410684416114),(509,113812473905305),(511,1657386792527724592),(512,1657386792527921232),(514,55009039670789640770813983),(518,4169428061659701960721),(519,12214755382),(521,116562259992770),(522,1657386792527921200),(524,8892375600152152965314),(527,932351788379742272),(528,7674764375650255110177),(529,164379270201350),(530,1117019165787865203),(531,12215099446),(532,119311441690818),(533,11142914320168420458531),(535,247614305093061503704348508178),(536,1540279456911474710),(537,1751930493898842135),(540,132505044271264),(541,1657439569421631536),(542,136903761952962),(543,134156257919170),(547,15772377295),(548,14698127507),(549,416),(553,986403774296506410),(554,279804674938864631319263182879),(557,4868347812305061599175295669592096),(558,428),(559,10551830369978246414353),(568,1558296054712647754),(569,424),(573,1085493967053439000),(579,7342529416892083051269772156559394),(581,16175030477),(582,134156593627341),(585,9187541518629631230146),(586,218255339962374),(587,968387732358832285),(590,1085496717376848066),(591,9150670557277314531480),(592,222653386473478),(593,1932094823784398922),(594,86441406191725022686732313),(595,8892285518812213018793),(596,114912858226802),(598,15436898419),(600,14496800913),(606,1117027412326383731),(611,224852409729030),(613,8633913987295756763182),(618,213857293451270),(620,1745010),(626,1072086299564918101250582765585),(631,72845455409661261185933454),(636,463925740354986002),(637,517972787932479526),(638,932341339932188702),(639,1621361844068098120),(644,103371644007166285533864018),(647,1666451723256750181),(653,4464580488031405129753),(656,91284894117785883143168038),(660,54977863237638),(664,14942074387581001416719),(665,213312772874316),(668,1085496717980688557),(672,986402131405193358),(673,26391433527334),(674,113812474175641),(679,120410080436338),(680,59489078611643519304379446552884011050),(681,3288653839),(682,3383355),(683,14698586226),(684,120960977100914),(688,8892380109248801398926),(692,544997684231733304),(695,544997684231667760),(696,1053957225595887754),(697,827016490278177945588622549056),(699,9150512907648506642489),(704,65894057876106442438860822),(705,7600878292668978028559),(707,9187564045423861055566),(711,12323415953557894586438),(712,13726043988680449474610),(713,450392400612024326),(719,9150666053125447975027),(720,842273747646120104),(724,247611886540355916105133588511),(726,463901001410535438),(730,355810211233259542),(732,3948067152569081397327),(735,63779392602162),(737,132504104575091),(739,4169428079254035374094),(740,12618117929806504124441),(742,7600761145750876053526),(744,74962293209700666021634215),(746,292764765259038737),(747,450407795184123927),(751,70730646814484068185931814),(753,9187564030580252598417),(755,873801141040594990),(756,463901001343385614),(757,12550856818),(758,70730204092622452745166912),(761,8486466158039661658246),(762,792356587177400500631468638240),(763,3416435),(764,508942495779250208),(766,26039058466),(767,515045622238861879591110434838),(769,27448344610),(771,1116976274834137118),(772,136905372303390),(773,3547439),(774,70730241085246973819846771),(775,13577348635934797389872),(776,1103481976277581939),(777,986407629835854027),(778,8117553744529989263415),(779,1020135437826175645975857856537),(782,1085473072976502815),(783,517973337956999210),(784,132505849757903),(786,12550840434),(787,70730646787462470421659686),(788,517963990832963606),(789,3514655),(790,12550496302),(793,7505070978810781986970028349177906),(794,916111901088998416896095567906),(795,27112800290),(799,120958292951208),(800,20066369570),(802,1085487921149665484),(803,111230030490276790905733150),(804,70730646814484620961529886),(807,1017928977057464434),(808,93698613726890970654892070),(810,96718529974000387191210001),(811,1121517267991519426),(812,8671010166567827783815),(813,132506722099376),(814,1085473624947572782),(815,986405979695497331),(816,3547447),(818,132506923434160),(819,9187473958037479489693),(821,1892466),(822,2039922),(823,14765432946),(824,3547457),(825,1761394),(827,12483747926),(828,64684246648839161850224670),(829,7637825850408325840929),(830,3318087),(836,1504317179809054734),(837,8154447282710489727009),(838,14698537099),(840,391843406298734606),(842,120960105144491),(843,129207382008015),(845,16712081601),(846,11437499269896189689875),(847,3514711),(850,106663165239441),(851,3514715),(853,517972787999858726),(855,503677388429974213412066381604505143140386),(857,98967590625448),(858,118761148924064),(859,1058466323519692994),(860,3481959),(861,1035941169831927838),(862,1116998272919207993),(866,134706080973008),(867,13577312604387119996975),(869,3481963),(870,15772114990),(871,72846414644858892733243558),(872,7342801794834034060705374474338346),(873,11142297321521979711530),(877,702640711069343775),(883,9150512881256066441231),(884,827014676889565655717609332750),(887,995414828620832910),(890,896339319089083022074815307806),(895,1121528811319795872),(896,869283242459783191),(897,15705358563),(898,108203325485551235583762470),(899,3416427),(901,12550856851),(902,7261682063565781206096727329161263),(903,7261682063566002567025611843829807),(905,14759061656808184365106),(911,8892321552007949729968),(919,916146359718112981084990226462),(932,1116992773347090489),(936,12214255649),(946,118760276205713),(951,13020373137),(955,98967926169768),(958,1121510119689134225),(965,100065759608855),(968,1085497266461343889),(979,10268844062),(996,995409880751014030),(999,16175161520),(1003,1121502970581852305),(1005,1085466478256726191),(1009,1058466322848432270),(1010,990910679506084034),(1011,106114885968032),(1018,14631010363),(1021,120409543942301),(1022,14765744203),(1024,972891331985932445),(1025,8892321553657418580162),(1062,1085481872426139808),(1083,1085494517682487497),(1133,1121502421832769696),(1136,869290946692645017),(1137,11142342353119804121105),(1138,1035947773545725983),(1139,132504104575136),(1143,783720353071489158),(1147,1810491),(1164,8892393606853006991505),(1168,3547423),(1170,11806425149669892284448),(1175,16175161501),(1179,11437526296992653131814),(1183,121508920508480),(1186,132506923581642),(1188,132505648357536),(1193,3514703),(1194,2744623),(1195,3449143),(1197,958494),(1212,3481903),(1222,195611453197918226425913270294),(1234,1053905541636317214),(1235,106114617548960),(1240,98967590600734),(1246,1085463728806281351),(1253,1035945575462789254),(1254,70730646913613844503167147),(1255,16711393433),(1257,132506923376816),(1269,13208413754460270542886),(1273,1117025214175510701),(1281,3449203),(1284,8486484158686758821927),(1287,1794243),(1289,113808983597127),(1291,12550873269),(1301,9150639008432972570679),(1308,12550594707),(1309,1116976274834137143),(1320,7600923345158597246998),(1325,132506923581610),(1327,14765629643),(1330,864791192133902366),(1331,1116999922856960055),(1334,9150670557827942711496),(1336,120410953302163),(1338,14698561693),(1342,121509458231453),(1346,105563586494497),(1351,120960977658003),(1353,8634058125577939419334),(1355,1085497268072218825),(1356,136905305702581),(1360,8154325634935834697792),(1362,132505916866767),(1373,3449191),(1378,1053962723422486666),(1383,1794258),(1384,16175161563),(1385,132505044336838),(1391,14765596832),(1393,1794208),(1399,6715263390866586460175),(1410,129207784562893),(1415,120960977551443),(1424,132505916383377),(1425,8486322008206566809616),(1426,16617195862012337906097615151594356742),(1429,13208413754460270772294),(1436,12618090908207934595091),(1438,11437373169657520209951),(1439,69520835551190734189486122),(1445,1974477),(1447,96718234826095207838384153),(1448,12953321521),(1453,200118633341009),(1454,13758603409),(1460,1058466322848489614),(1461,544971292731113504),(1468,13959930009),(1484,11437499272096421175318),(1489,1630361895557636170),(1493,109412029912708484048838735),(1498,132504104468625),(1503,130305953980587),(1504,10551929453568162258958),(1505,24227119138),(1506,16376537323),(1510,102816418201768),(1521,132506923376800),(1528,16711909557),(1531,54979474079787),(1534,7158178969948368552070),(1540,8633913996085943459883),(1546,28724166703),(1547,16712040629),(1551,111829881547431942942285874),(1553,1117022464725639347),(1555,16175161461),(1556,1116992773615525945),(1562,8855473083357954695207),(1572,936862535436583047),(1577,6862837357200896417807),(1589,981886985562406943),(1592,132504104591520),(1593,8634058125027579117706),(1597,106115020095641),(1599,113810192179345),(1600,932341891634348177),(1601,8597218666330316988586),(1604,120410483466397),(1606,968388282986668167),(1612,1117025214175502509),(1614,873796744135131270),(1618,11437499272096421175334),(1620,1058470171944542378),(1623,111829918476942290041921591),(1627,6643924998),(1628,132504104665261),(1632,14698496157),(1637,85771571175457),(1643,1049465171377447046),(1648,113259361722383),(1652,12617969311018801094687),(1654,105563586428961),(1655,927847080649941007),(1660,103367622207080622914215958),(1666,134156526633132),(1677,13577312602188029632529),(1681,10469728315),(1686,1080943078694838302),(1690,8006823787224095662222),(1692,1053962164874338334),(1709,13355929156955920621615),(1712,113813010899089),(1718,1116976276444995614),(1725,12953329694),(1731,15503081502),(1733,8634058125027780444298),(1735,12550840467),(1740,927841582420713487),(1743,106115020071065),(1748,1085494517682217105),(1749,1794250),(1751,13208386729564038815782),(1753,1116998272918429726),(1754,9150666030035837517881),(1766,1080969473349263390),(1768,7121168354119737008158),(1770,1080977167783157775),(1777,109412029908202684592807978),(1789,1053941280395296874),(1794,927840490828922958),(1797,85772108693537),(1801,119859250954298),(1804,963870386016215063),(1807,14832697538),(1808,810742502202146832),(1809,1035926881885814886),(1814,1085481872425984153),(1816,9150620988537844391975),(1818,932341891634348167),(1819,100949106358957323512569887),(1820,11437373169657520111647),(1822,8855473096552094556231),(1823,1035927976699158551),(1825,1080969473349263407),(1830,1035911484024561697),(1833,886401642377635721902182555727),(1838,4464621008333423632416),(1845,118761148645521),(1852,1085497268072161425),(1854,1035948325181448397),(1859,1085473625216540847),(1867,12953493657),(1868,108816532174566936611143718),(1869,767614100285683728870908674079),(1873,136902151151776),(1883,123323642009942486707617830),(1885,12550856877),(1890,4888640139939716502281388394299568),(1895,1121528812259319953),(1896,83568722632727),(1898,117659959230487),(1904,9150404794861318774800),(1908,119859250954271),(1911,119859653853248),(1913,1523770),(1916,12027736552154121953286),(1921,16107659376),(1932,15839486109),(1933,1080962878159519856),(1938,981890284365807647),(1944,108203104088588605979025455),(1947,119860593377358),(1950,134156526633141),(1953,1080963428250927248),(1976,1058470170803527819),(1988,824256598410469415),(1995,9150548945242827260056),(1996,9150548933144977547322),(1997,981868291314892833),(2004,119859720757307),(2005,7158178974346951868550),(2008,8855473062466562695215),(2015,873801144329126022),(2024,614091105900292572028834799814),(2025,1085468127255675049),(2027,8486466157489234174016),(2032,1085481322938507406),(2033,1085481319381712967)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577967 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x402f820b0515 0x2b402b80a90066 0x6000805f0066 0x39ac1a38d350639) (w 0xbc02d81450796 0xbe074812304c6 0x110c1c68b0f0a11 0x15c25b84b9020a)) (q (w 0x13bc0f28c828067 0x15c10486cf0cb6 0x1de1e48013004a 0x17c1e48c89005d) (w 0x382c02b800100ee 0xf246448199028a 0x1dc2017c0010546 0x31c402f85cd0312))) (q (q (w 0x15c01780010546 0x18ac13440778ff6 0x1c041dd40ad88ba 0xbc03b8145015a) (w 0x2ed4705402f8ff6 0xa8c3fd802f0252 0x9c441f40018002 0x67c41b883b0e9a)) (q (w 0x125c017c443056e 0x4f418480971002 0x940008057084e 0x1d9203bc0011dd2) (w 0xfbc35287d7005e 0x15c213813d0002 0x83415b402f804a 0x15c213818901c6)))) (q (q (q (w 0xa5c79b40ad827a 0x401780ad0b02 0x2b622e862b00ee 0x20ec05580bf00bd) (w 0x2ae0238091004a 0x3c6c702827d0b8d 0x238401d81351b3e 0x239201dc0f5134e)) (q (w 0x198402f8ce1054a 0xec19d40b5875a 0x38c01780ab016a 0x4f405680470122) (w 0x940008057084e 0xbe0008ee900ee 0xaba01dc13d1769 0x1c609e8071092e))) (q (q (w 0x3cdc131858118a5 0x239405b8f3680ef 0x3e6c0238091023a 0x1c422e869f00ee) (w 0x109c04a81890076 0x402b8013004a 0x14c0008ee9005e 0x1bd40b8830e8003)) (q (w 0x1e3c22587070f52 0x309c2bc4013834a 0x31ec4d84025897e 0x1ec43d48679051e) (w 0x1a6c00080570f3e 0x176c2c58614805f 0x36bc2dd8ca48077 0x15e4104808702da))))) (q (q (q (q (w 0x4c4d2822b00be 0xeb433087a90f2e 0x5f41f98a031576 0x114a009c0010262) (w 0xfcc501857d07be 0x1d0c22181c280e3 0x43ce85450d6a 0x2ae5a8864680ef)) (q (w 0x1eb427b879d0ede 0x5ac05540ad8f62 0x155436c80ad0cf2 0x1dc3cf879700ae) (w 0x1ec43d687a909ee 0x19cc33c40778002 0x46bd80768157 0x120c35b84b680ef))) (q (q (w 0x13dc28d40ad941e 0x2b401982b6816b 0x43ce80e70482 0x33842d640338906) (w 0x1aec2c740ad9a5a 0x1e7c6e885a5056e 0x254c24180330d2e 0x43d6845d0d3e)) (q (w 0x17c4d381ca8067 0x39c3d48241015a 0x1e5c0198fa90f3a 0x8ac11240338002) (w 0x1e5c241866d134a 0xc243fa40ad8002 0x1ea405687970f3a 0x401983f31406)))) (q (q (q (w 0xee42dc83a0816f 0x2b43d180b70f3e 0x1ea43d580e70e36 0x280c000879d0f5a) (w 0xce03b803307e6 0xec40f7820901d9 0x1ea41e481210cca 0x6c4d840778002)) (q (w 0x2b4410f84ad004e 0x14d4098800100ee 0x12741e78a6c8037 0x1974367402797c6) (w 0x85c0b6817100be 0x4c3a1878b04f2 0x1ec43d485450792 0x41d686610f56))) (q (q (w 0xba03bc0570036 0x4c3d5402f809e 0x50c33c86730002 0x1ec403b879f005e) (w 0x15c09880010f52 0x43ce80330036 0x20fa009c0330d36 0xadc00dcf99011a)) (q (w 0xce0da805e805f 0x17a027c07b00bd 0x73403e4077830e 0x1f60e688ee80f7) (w 0x6fa046c20500bd 0x6cc02f40ad839a 0x1e603c805e816f 0x17a05fc1e100bd)))))) (q (q (q (q (q (w 0x158402f40e78406 0x3b664c805e81d3 0x17a079cd6100bd 0x174402f40f589fa) (w 0x4660bf805e8213 0x17a08ec1cd0439 0x73452841219d0e 0x4d60e68f428247)) (q (w 0x17a09ec1cd05f5 0x7340e2413f9fa6 0x57e0e689cc8287 0x17a0b5c30300bd) (w 0x26f402f41799902 0x61e161805e82ff 0x17a0c4c7db00bd 0xc4c02f41818302))) (q (q (w 0x67e71a805e832b 0x17a07dc0fb00bd 0x63402f41af97fa 0x6ce2f1805e831b) (w 0x17a043c08700bd 0x7341ec41b585d2 0x70e33d805e837f 0x3ba01bc1cd006d)) (q (w 0x2402f40ef839a 0x7160e6821a8013 0x17a0e5c1cd071d 0xcf402f40b18162) (w 0x316062805e839b 0x24202fc8db00bd 0xec3354091808e 0x4c00084830f2e)))) (q (q (q (w 0x43c4ad8cae8077 0x15c3cb87a30b5e 0x19ac1f98a030002 0x14a2000c03b0026) (w 0x4054401381ba 0xd5c334400180ae 0x12c43b4403b873e 0x1eb42b481910886)) (q (w 0x1e643d4803b03c3 0x400e82551b66 0x1eb429a802683cb 0x1e7410984430ad2) (w 0x9546d981290f52 0x9e000801d03ca 0x1ec20f2c7c90971 0x9e000801d004e))) (q (q (w 0x45e081771e49 0x2cf40ba806e83d3 0x20dc41d81171782 0xeb433089210f2e) (w 0x5e46e6406f8296 0x5b4037822b167a 0x40a981ef0ca2 0x1be1cc83ad0cc2)) (q (w 0x1e620bac5a5004d 0x14a20bcc00103d2 0x98404c814d01ca 0x20da04cc1710da6) (w 0x18d20f4c7bb0592 0x7a411580990fb2 0xeb4330860b03e6 0x43a04cc3f31406))))) (q (q (q (q (w 0x13342bc41e98b4a 0x27c21141f989a6 0x85c010814d0352 0x16b43698ca504be) (w 0x1f6407f402182e2 0xb440f98021106e 0x860f9802081ff 0x5e20d4c66d004d)) (q (w 0x5e61d68921007e 0x1d3409b84471c25 0xfc120806f04ea 0x9c2d2810f02f2) (w 0x23dc32b406f84aa 0x9c582806f087a 0x3c92037c4ad007e 0x4071835301d6))) (q (q (w 0x16940878fd70f32 0x1bc01382550002 0x4ac075835282f3 0x20dc416831501c6) (w 0x5d4087806f0f2e 0x1dbc768406f84aa 0x19840688b990322 0x52c2c940d1875a)) (q (w 0x8e5e081830046 0x8c3b489cf0e85 0x198449080d104ea 0x280c11581f9075a) (w 0x43c03780eb87e6 0x954000817902ea 0x2a12037c03f004e 0x119421e82eb16ba)))) (q (q (q (w 0x403781758426 0x9c336803f004e 0x1cc01a83d680df 0x1eec41988270f2e) (w 0xdc439340738002 0x1e640b8840d04c2 0x1984421884f10a6 0x2640f44179875a)) (q (w 0x16dc28a82550133 0x9c1f98a0303f2 0xd443a815c8307 0x1f8461a87ad04c2) (w 0x8ac0fc81790306 0x198412a800100e6 0x1bc1f98a03075a 0x84c23282ec80df))) (q (q (w 0x7e407f407382ea 0x1cc03740ff8456 0x9c33680270002 0x57609d87d680df) (w 0x1c943a68275022d 0x1c9208bc77d012e 0x1e5c3b9812f0fae 0x4320bac1291056)) (q (w 0x209a0bcc1290cce 0xe020bac00102ea 0x2c142c3418382f2 0x12b4101c03f0732) (w 0x8160d4802700de 0x2f12103c4a308b9 0x274c04687770b36 0xdd429a8a5b0926))))))) (q (q (q (q (q (q (w 0x1bc01384ad007e 0x81403784ad043e 0x12b40a141a98352 0x9c33681a900de) (w 0x1be1498796804f 0x1e620d4c5af004d 0x1ec4532879701a2 0x43c00080270526)) (q (w 0x842068c2550352 0xeb43308ca50296 0x8ac1f98a0303f2 0x344533882b0353) (w 0x346000802709ba 0x39406e82890ca1 0x8ac1d682b10cc2 0x2994068809109ba))) (q (q (w 0x1e3c3cb82550f62 0x34600080270526 0x9c149892f0ed1 0x242068c0d10002) (w 0x17e411582b10bae 0x1e5c3cc878f0f4a 0x43d88a650f5a 0x4013829304aa)) (q (w 0x940a1420581a2 0x9611583f31406 0x8140688001104e 0x7160e2878c8287) (w 0x1be000806f004d 0x19a40e2c39f0389 0x4013806f0aaa 0x1be0a1820501a2)))) (q (q (q (w 0x50e072816f04c1 0x1dca012c02501a1 0x11c102802f012a 0x94102402f80de) (w 0x361a012c03f005e 0x9401380010526 0xbe0f98414804b 0x9601285a3004d)) (q (w 0x5a013c1790385 0x4400a82f101e6 0xb1a005c0270016 0x16dc15040118602) (w 0xfcc501822b03f2 0x5e22d88c8802b 0x176a013c6f10b21 0x120c56783df04fe))) (q (q (w 0x7a2037c025046e 0x43d5801d01d6 0x1e12068c02504aa 0x6a413a875f012e) (w 0x88c06884c101d7 0x22220bcc0250002 0x1d7a0e1c7ab0b52 0x6a43c28275026e)) (q (w 0x8ac0fc81c30982 0x88c0a883f31406 0x8940bc80250002 0x280c5718a0f0906) (w 0x1be037822b07e6 0x1e72075c86d01d5 0x307c0f4405380a6 0x7408b8ee882a3))))) (q (q (q (q (w 0x20ec00088271056 0x378a08bc06f0f2e 0x1c1c08b882d17ee 0x20e441b88330896) (w 0x45e012806f1062 0x212442881510039 0x954000884f0f32 0x5e601283f31406)) (q (w 0x8ac0bc805301a1 0x31fa068c06f022e 0x64c3b4813b8276 0x70e12a8001003a) (w 0x70c0a887d30029 0x9540bc80eb01a2 0x8ac03783f31406 0xc445954015822e))) (q (q (w 0x14bc20385a510ae 0xea42f6835f0afa 0x214c42288510446 0x2aec12a87bf109e) (w 0xfcc501822b03f2 0x1ec46d981e081a3 0x3ae12a8001003a 0x18cc39783850b51)) (q (w 0x7e455d8255021e 0x5461f98a030456 0x5e12a80eb002d 0x34400b85a502a1) (w 0x940378117002a 0xfec00d40158002 0x11c094882b02ea 0x1cc00e40178122)))) (q (q (q (w 0x400b822b0e5e 0x280c0948ae30122 0x189a00bc02507e6 0x20b418a8c1f04ba) (w 0x20dc41c88310256 0x74397401b804a 0xfcc50180910002 0x6c039822b004a)) (q (w 0x280c0008ae3002e 0x54048812907e6 0x56c1168712802b 0xbe40eb811104ca) (w 0x209c41d817109ee 0x20dc11b870d1072 0x95400087bb1066 0x280c55d83ad0c16))) (q (q (w 0x5e00a802507e6 0x1c3c18f854d1ab5 0x213c42988510446 0x264465401b84aa) (w 0x280c11581f904aa 0x1c1c00a80170036 0x182c1f98abb0896 0x16dc0008025075a)) (q (w 0x6c4658e5d119e 0x112c3838015002e 0xeb430583f31576 0x3292037c001004a) (w 0x2660b8831f059e 0x14b40858f191411 0x75c1a2863702de 0x231422d878503e6)))))) (q (q (q (q (q (w 0x1bc0d2842b0132 0x5c11581f90036 0xd5c36c82550002 0x2aec1d686610c16) (w 0x112c38383f31406 0x209a00bc015004a 0xeb430580010036 0x112c38383f31576)) (q (w 0x75a00dc015004a 0x5c407280dd04ca 0x20cc41b883b0782 0x941d6860b04aa) (w 0x82037c01b002a 0x232c46180ff04ee 0x280c1d686610c16 0x6c00a802507e6))) (q (q (w 0x34600b809100de 0x34404c8e3f0091 0x95400b809100de 0x541d686610c16) (w 0x33c3cb40158036 0x542d180150002 0x40678db2802f 0x6e26e81a904aa)) (q (w 0x1be00a80170b46 0x43cb81750039 0x3bbc12887748133 0x96a068c001104e) (w 0x542d18001019e 0x10aa00ac06f04aa 0x7cc2fa40cf829a 0x2ec1fa40e59196)))) (q (q (q (w 0x123c53a8113082e 0x7e400980488177 0x8ac0a183f31406 0x5c04883ad0cc2) (w 0xeb430580d1019e 0x19b4009c01500de 0x400e87ac802b 0x400e8798802f)) (q (w 0x1e7402e87688093 0x1364000801d0326 0x1be00a82550026 0x4142c58395087d) (w 0xef40868adf0972 0x1e74221849900ba 0x84c1c08db30f62 0x4c26c806f0252))) (q (q (w 0x400a801d04aa 0x122c32284768027 0x7bc04340158906 0x9449b8b6b02da) (w 0x1fa424388c880df 0x4c42a4806f119e 0x1c1c1d686610092 0xfcc50181f90896)) (q (w 0x4c0128ef30456 0x1da200dcef30036 0x1e8c02a806f812a 0x6c09480470332) (w 0x400e87b10f3a 0x3dc38f401b8026 0x7bc0c787690932 0x746d9879d02a6))))) (q (q (q (q (w 0x95400d80490002 0x25402a401b8026 0x1ec43ce83810f46 0x6c0948199008e) (w 0x6e0098001003a 0x1da402ac4991641 0x3ae32a80d18e36 0x10e43cf806501a1)) (q (w 0x19a430580eb0252 0x1eac0d28357075a 0x943cb87b10f3a 0x1240098001003a) (w 0x2f0c27f401b8036 0x1cdc02a8784804b 0x198449080228093 0x280c11581f9075a))) (q (q (w 0x1694087860907e6 0x3bcc009813104aa 0x4e00d866d0036 0x4c00d800100e5) (w 0xbfc20c848c8027 0xf6c07e884c8037 0x4c2d887948047 0x346000801d00cb)) (q (w 0xeaa008c3050021 0x4c05440eb8026 0x181c6b6837e81fb 0xddc3d18d23012e) (w 0x242d982b70be6 0x13dc3ce87970f32 0x1bdc3d487ad0f62 0x3f4000801d06ae)))) (q (q (q (w 0x4540db81908013 0xd5c36c86f70012 0x400e87b10f32 0x348a004c0fd0b4e) (w 0x1ec41bb87a30316 0x1ea42aa86d90f32 0x33b207fc001003a 0x3fc07981058316)) (q (w 0x1ea43d685550db2 0x2c00e87b10f32 0x2600480010132 0x266265868d0161) (w 0x64430380970ed1 0x5b41868099022a 0x130455d8daf09c6 0x1e743d683f309ee))) (q (q (w 0x1ec43cc87ab0f52 0x169c0048001003a 0x2607e82d901fa 0x25e6398d8b1395) (w 0x2663d681050f31 0x2641e5811503c9 0x1ec43d483570db2 0x24094800b003a)) (q (w 0x16c407e40098002 0xdcc0d340098012 0x400e80130017 0x241cc801d0cda) (w 0x26600987950002 0x1e741e480fb0871 0x2640048001003a 0xb92058c0990b4e)))))))) (q (q (q (q (q (q (q (w 0xec41b185170a5a 0xe72079c3c90492 0x431084830892 0x16ec32440fb8872) (w 0x14b40f3861f053e 0x196c2b184e303de 0x3ec7e88221061a 0x1ec407681c1027e)) (q (w 0x19a41e4879d0f32 0xfcc55d87970aaa 0x3cc07a8079022a 0x1ea4260844b0e0e) (w 0x2404c80b10f56 0x2642d38001003a 0x26203cc09905b2 0x79203cc0790b62))) (q (q (w 0x118c02240998792 0x8c4a484b90496 0x243cc879d0792 0x400e80790252) (w 0x4c03c87510b4e 0xd5c36c808e8013 0x62c1c040238bf2 0x1eb43d887990f52)) (q (w 0xed45bc8768808b 0x7cc2fc856f0c0e 0x1eb43d887990f52 0x1e60048001003a) (w 0x2c62fc8f8903ad 0x1e41ab86d90089 0x1c6a022c001003a 0x1d0c2ea86170686)))) (q (q (q (w 0x1e643d880950c0e 0x1da41ab8001003a 0x7400481cb0792 0x1b1203cc0450002) (w 0x72c21c40ed897a 0x1e409480450012 0x116000801d00ca 0x7cc1d6860b02f5)) (q (w 0xbac09d8a8480cb 0x31aa03cc12907f6 0x4c3ca84ad027a 0x168c022866d0012) (w 0x8e409240f3808a 0x16dc33688190f6e 0x3d6009880b008a 0x302407a84dd00c9))) (q (q (w 0x20643db880d01e6 0x2400988210002 0x19b41cc800a8013 0x260048013008a) (w 0xc745b4832100f5 0xfc34683770d2e 0x1142d380088017 0x14c411780268013)) (q (w 0x1a3403a402780ce 0xe6405c8586807f 0x19602d802a808b 0x36aa03ac013081d) (w 0x2e62a981eb06c6 0xa0c05c808f02a5 0x1ec428a85b3056e 0x1e7c3cc87a50f1e))))) (q (q (q (q (w 0x1ea42aa86d90f5a 0x1ae4000801d0f2e 0x2e6004807508e6 0x2e43d58e530ced) (w 0x1eb43d487b10f3e 0x11cc35c8001003a 0x35b205cc00900ea 0x16cc15b82870ede)) (q (w 0x1c6c03a879d0172 0x1e7c3d884f71a36 0x1e5c3d485550db2 0x743cc87ad0012) (w 0x169c07e40758002 0x3f203ac0750173 0x15a203ac07505b2 0x1dbc3d886071ada))) (q (q (w 0x2e4068807481e7 0x2be057871a80eb 0x1ea43cc80f30121 0x3ce03a8001003a) (w 0x155407986d90735 0x13dc004879f0f2e 0x400e87b10f52 0x1e7c67080ae8013)) (q (w 0x240758074815f 0x1d43a885a7002e 0x254004c0530026 0x1d602a8008802f) (w 0x21c0c380c70211 0x54c0f789f30f9e 0x1e5400480170c0e 0x400e87990026)))) (q (q (q (w 0x25430385d48027 0x1c6c3cc80090026 0x344000801d00ea 0x5e0a081ba8027) (w 0x400e80130ed1 0x25400b8cca8027 0x400e87990012 0x154542401d8026)) (q (w 0x4c004801d05d6 0x1d3a000c0b90002 0x2004c84919f2 0x4e14e800180a6) (w 0x200ec6cd0001 0x183c42b4053855a 0x19cc001405590a6 0x13c0ac40758002))) (q (q (w 0xddc0e6854f03fa 0x17ac0008033032a 0x41bb81fd095a 0x29d45df8c22810f) (w 0x466082ab091e 0x31e0d180528173 0x2068c2470001 0x8d400040eb8466)) (q (w 0x3d60d8800081e7 0x207dc1b90001 0x8f400040338066 0x3fe154800081fb) (w 0x2082c2ab0001 0x6ac00041098476 0x2de05b80008217 0x2086c70b0001)))))) (q (q (q (q (q (w 0x66c00041118c5a 0x45650b80008227 0x148208bc5a10001 0x4c15a41258026) (w 0x4ee7df80008257 0x209ec5e70001 0x2f34000413f9ee2 0x50e51c80008283)) (q (w 0x20a8c6250001 0x193c00041598a72 0x5b675d800082b7 0x2021c0430001) (w 0xc00040198032 0x5d60d780008007 0x20bcc18d0001 0x3eac000417b860e))) (q (q (w 0x62e6c78000830f 0xaf20c6c01305cd 0x3c0c000418f8026 0x64600983c68003) (w 0x9a093c013024d 0x123c34a40138026 0x8e42be40279982 0x27e06c809f0142)) (q (w 0x5d407e83f902b5 0x3f62d980188143 0x10920adc1851191 0x45c0824185808e) (w 0x666079859e832b 0x74085819b820a 0x13c01e819e834b 0x67e3088d04807b)))) (q (q (q (w 0x1e6201ec03d0279 0x4120d4c79516d6 0x68c07f41ab844e 0xc8c0a18440835f) (w 0x29c45478613063a 0x14c0ba842507ee 0x184c19880f08363 0x15040278acf084a)) (q (w 0x11e2078c1b1009e 0x3c402984830d2a 0x104c624830a81e3 0x28473e804f0363) (w 0x21c02987030ce6 0x4f2043c5570d1a 0x120c1aa40a181e2 0x15c425941b7958a))) (q (q (w 0x140db41b988f2 0x3c4043801d0142 0x2a4c1918e1e800b 0x21e1e48b4b1006) (w 0x5d4027833100b1 0x742128087034a 0x1b444284059800a 0x110419b84a6810f)) (q (w 0x2cc64e86b30312 0x1094214810501e6 0x740ba819b1696 0x412050c0b70216) (w 0x28ac0da40b3833e 0x207c3d580cd0072 0xcac1a4811b0882 0x387c24880870a5a))))) (q (q (q (q (w 0x184415c81210bb2 0x109421481050486 0x28400380b31696 0x1641d684730d96) (w 0x42c0d18005003a 0x16603a803980a6 0xcc05b80050079 0x387c52f403d8072)) (q (w 0x362c04b83af0362 0x2dc002803d017e 0x19cc01984a909b2 0x2f04054403d8072) (w 0x464087805b010f 0x25e22e862b0ce6 0x43c22e862b010d 0x15dc13b8572810f))) (q (q (w 0x21c2c186e7167a 0xeb4330845d12a6 0x25c09e40a1821e 0x42c01c81510d66) (w 0x1e7c3b780aa812f 0x2ae3d487b10326 0x39c33981ab0141 0xf402c80ab012e)) (q (w 0x42c01c81510d66 0x1660d487b0807b 0x38e40c680690aed 0x2f0411880e30cc2) (w 0x196c2858ec480d3 0x18ac03480a8812f 0xc087845d075a 0x1c6a034c08d0ce6)))) (q (q (q (w 0x1aec33c80830ede 0x29943cc879f0f46 0x1a43d487b10f56 0x544359808d012e) (w 0x42c01980050006 0xe401e8673021e 0xc03c400580a6 0x4a40214039808e)) (q (w 0x10e0c28004807b 0xbaa034cfd70379 0x1e60948259078a 0x10c002803d0702) (w 0x3a8c02f86b2800b 0x344002403d8216 0x4424187e48087 0x142d28e7d087a))) (q (q (w 0x115c284810e8023 0x120c0dc405f8886 0x4456283df00be 0x1400e845d0d3e) (w 0xacc68240118222 0x142d2810f020a 0x460898011003a 0x10f42e785cb0035)) (q (w 0x31417e81468037 0x124425781b30a0e 0x18c2ed84991c3e 0x69c1a58365010e) (w 0x1430485a50036 0x19b400881790086 0xf40294011800a 0x14008812900e6))))))) (q (q (q (q (q (q (w 0x460d582b0800b 0x414075859f0211 0x14c085801d000a 0x6c2d380048037) (w 0x176c2ad80ec8037 0x5fc01684910342 0x99c1368329094e 0x3ac0c48117030e)) (q (w 0x6c16c8b4b020a 0x14c05b810b000a 0x215a002c0050b4e 0x42c0cf401b80d2) (w 0xcc08581990066 0x14c002866b020a 0x13cc07483b0803b 0xb603b8333009e))) (q (q (w 0x1acc016818b02e9 0x42c00e80050302 0xcb2016c033064e 0x5d403b8e1f0a06) (w 0x5ac359863f01e6 0x42c00e80050b5e 0x4140168033064e 0x19ac002401d80a6)) (q (w 0x168c00285b1003a 0x13dc39f4005800a 0xffc20081f51f62 0x51403e83af076a) (w 0xd5c36c80070182 0x238c5914007800a 0xa6c0ee8d2d186a 0x76239897919c2)))) (q (q (q (w 0x2b42918007028a 0x141d1852d038e 0x90c2d2800d0346 0x14c08280030fce) (w 0x2cfc0bb85e8800f 0xb6002884f101a 0x192019c00500d6 0x1b640f987e307c2)) (q (w 0xeb4016825b0066 0x1d3a019c00506ae 0x1544200403d8ede 0x215c4068b3f09ee) (w 0x8c40e4043909e 0x17e41f08e3104ee 0x1b640f981d7019e 0x8e239897906ae))) (q (q (w 0xc341d985230745 0x5c42f489eb00b6 0x213c42b880d167e 0x1ae428a81a30046) (w 0x13e002800708e6 0x13c02fc2a710a5 0x13e003800504b6 0x7641da805b0239)) (q (w 0x148c02181f30d8e 0x3d40d183a30a5a 0x1ae44bc83570db2 0x1c094800508e6) (w 0x36d471c4043809e 0x10c031c7ad186a 0x255c02780910ea2 0x10e003800507e6))))) (q (q (q (q (w 0x13e1d181c70b3d 0x13a032c0cf0255 0xe412d40438086 0x25e461a8b2311c6) (w 0x390c239801d0a86 0x68c0038043000a 0xe60358b3e803b 0x96c01982a70059)) (q (w 0x6444064033800a 0x32a40358123109e 0x96c28a8033029a 0x284c2004033800a) (w 0x13dc0b8805b09ce 0x213c42b880d0bd2 0x1ae41ab86d90046 0x8e296805f08e6))) (q (q (w 0x152021c19104c5 0x10c0e885270a5a 0x96c28a884f101a 0x13e0a683570db2) (w 0x214200ec01d00a5 0x213c42b880d07c6 0x77c01e872680ab 0x1e644278857081a)) (q (w 0x17e00283f312ae 0x8435e876f00a1 0x14097812d0206 0x299401040518ea2) (w 0x17c02887a90f62 0x11cc1f9897912ae 0x863a88091000a 0x1c00e815d0ee9)))) (q (q (q (w 0x1a607181e880a3 0x203420680510e4d 0x140038799109e 0x7cc369810280a3) (w 0x19a45a780c7000a 0x11cc4bc80cf006a 0xd5c36c81f307c2 0x802035c00500a2)) (q (w 0x75c31b84f901b6 0x7cc1f0847312f2 0x43c06383570db2 0x204c3f185a5102e) (w 0xafc02d806b103a 0x18ac1d6801d080a 0x25e40678007182a 0x1440f983e108e6))) (q (q (w 0x1de00283570db2 0x5c403ec6410249 0x145403b87a90f2a 0xf842398979019e) (w 0xd5c36c805103e6 0x28c0384077800a 0x41c02988170346 0x1ac11c881f0026)) (q (w 0xeb400e85b7057e 0x33c003826f0bee 0x7cc1f0847312f2 0x141ab86d900a2) (w 0x31c369401380ee 0x7cc00987a90f2a 0x14239897900a2 0x89c0d740018002)))))) (q (q (q (q (q (w 0x1c03980008027 0x340564001803a 0x170c1d282430f9e 0xe8a003c053020a) (w 0x76000800d8a6a 0x7dc04f80df04c9 0x212c428817100fe 0x1e64427880d0f7e)) (q (w 0x1462028c3f31406 0x98c296809f196e 0x230c0e981cf0746 0x38c40b8816f16d6) (w 0xfcc50184730d96 0x8b4298406b800a 0x233c4598637126e 0xecc3e540718fba))) (q (q (w 0xcd4186836300fe 0x1b403884c109f6 0xfcc4ab85e900b6 0x1aac267826480e3) (w 0x98c021809f01be 0x1de0a683f31406 0x2dac45f815b0d5d 0x53403b81d102a6)) (q (w 0x11cc35c854900e2 0x772038c3f31406 0x18dc06f82650a62 0x9dc49b8217045a) (w 0x1c43ec88af1192 0x255c239897900d6 0xe8a035c00507e6 0xaa041c61f0a5a)))) (q (q (q (w 0x992015c1d5039e 0x98c04f80878052 0x13a41f98a0303a2 0x8e41d688190056) (w 0x23640e84730d72 0xafc409805b1fc1 0x13a4186808d080a 0x139439180830056)) (q (w 0x206440e8239103e 0x1ae41d6806b0f6e 0x97a035c00508e6 0x29940b880830026) (w 0x1ea43ca87b10f56 0xfcc4ab805100d6 0x140008007003a 0x10140f789d28027))) (q (q (w 0x68c2c38493005a 0x8a429a821f0c12 0x14101815914b6 0x1fc09c81f6803b) (w 0x212c428822302e2 0x1e64427880d0f7e 0xb623986b90a92 0x1ce46fd8ecf1111)) (q (w 0x1f2c3c8871c80d7 0x1ac30f807f0a5a 0x1b4c036806103de 0x1aba046c1710bd2) (w 0x54c2608f31099e 0x1b403081d100d6 0x5c4046814d00ee 0x1ae44bc85b70a92))))) (q (q (q (q (w 0x1ae1f98a0308e6 0x3b3c44380690b69 0x22bc71184e50e6e 0xeb4098806b0fb2) (w 0xe1c26a853280d7 0x77430f833502e6 0xb4a03bc47312f2 0x73c27d8e990632)) (q (w 0x1b4202809d00ee 0x8e440f81a70b6a 0x1ac3db881d06e6 0x11cc35c85b70a92) (w 0x1e54098817c80d7 0x16dc00e802d00d6 0x12b400280070026 0xcbc10b40078002))) (q (q (w 0x25e416b80428027 0x1f2c009401d88e6 0xfcc4ab85771106 0x131c75b401380da) (w 0x280c131809f01be 0x11cc35c817107e6 0xd9c7f185de805b 0x1a4130404384ee)) (q (w 0x141f9895702e2 0x2360b88e9880d7 0xb204bc35303d1 0x25e416b801d0982) (w 0x3f8c04b402d88e6 0x23426085750e72 0x53c11685310d82 0x16dc2a4806900d6)))) (q (q (q (w 0x18402d84730d72 0x212c0fd4069800a 0x17a2046c5ad05aa 0x1b42c34097835e) (w 0x89c0c28229012e 0x5c41f9895704c2 0x2443a880e3000a 0x25e00084ad000e)) (q (w 0x286427812d08f5 0x388c05086ff0849 0x42568159012e 0x25e00380470252) (w 0xb8430e80810119 0x4a42a485ad03de 0x10c74c408184e6 0x152451585770982))) (q (q (w 0x86410a8e208087 0x10a046ccb905c2 0x1b04046804100d2 0x16c03680610a62) (w 0x9cc0a7822d0102 0x4a40b8821704c2 0x1ae4048875101c6 0x141f9895708e6)) (q (w 0x10c00180a08087 0x1c0238001012e 0x564304800c8087 0x99403f400d895a) (w 0x1e3c532821701ba 0xc6c1f989570f4a 0xc012817109f6 0x1eac79884fb0682))))))))) (q (q (q (q (q (q (q (w 0x5c423986b9001a 0x10c3c787a50f52 0x1c02380910ea2 0x60008549000a) (w 0x7640458c8d0581 0xb6c0f7813505ba 0x55c003c1a30006 0x45408280fb01e6)) (q (w 0x11cc4bc800100a6 0x8c2ec400d800a 0xe458280d50b3a 0x14540028e4303a2) (w 0x524456402380b6 0x13c1538b6b07c2 0x150c0a681a30066 0xd5c36c84ad0046))) (q (q (w 0x19c0b88001001a 0x8e0028515003a 0x98405180cf06c1 0x18c071805f1cba) (w 0x5c40338023021e 0x255c2398979003a 0x3428a800507e6 0x213c72e88c8803b)) (q (w 0x34002801d118a 0x8e0d5806a803b 0xbc3af84f50519 0x8c462884f169e) (w 0x400e8c170a5a 0x141ab86d90cd2 0x7cc03e401d801a 0x1eb43cc81710047)))) (q (q (q (w 0x743c787a50f52 0x142398979001a 0x1c077400d8a2a 0x45408280fb01e6) (w 0x1e239897900a6 0x14b42e984f50829 0x23c4128c170b36 0x249413988190f6e)) (q (w 0x2084003880d03e6 0x1454006881d06e6 0xd5c36c86690002 0x93479e4007800a) (w 0x1e0008007020a 0x2f12006c1710a85 0x1c0008105049a 0x9606c869c803b))) (q (q (w 0xb6c10c8aef03b1 0xce02981150346 0x98a01cc11505b5 0x10cc1314043865e) (w 0x74c0128530809f 0x2fc437781a680bf 0x213c10c803880d3 0xf3403488c916d6)) (q (w 0x1b403088870e6e 0x22bc3ec804300b6 0x17f402f804e8087 0x22bc3d480430c6e) (w 0x255c00380010fb2 0x32021c00507e6 0xe5c0d3400d818e 0x18245f8802d00da))))) (q (q (q (q (w 0x15240b280050b6e 0x8b4043402d83de 0x13ec49b821700fe 0x1e943d5817d1b66) (w 0xb402880710f1e 0x5c400681ef0072 0x1c00081650086 0x1400e83f312ae)) (q (w 0x98c04f84f8801b 0x280c239897903b6 0xac27d402d87e6 0xec41b1830d0a3a) (w 0x2bbc40683cd075e 0xb4019805b1b32 0x11cc3658979075a 0x8e43ca881d1032))) (q (q (w 0xa4274402d903e 0x98c04f84a109f2 0xfcc50184730d72 0x74c0e8807e8053) (w 0xb431b80290067 0x20743ca8239103e 0x7400687b71032 0x1e0008005000e)) (q (w 0x132006c11505b9 0x2b7c0b4401d8932 0x1c0948001003a 0x213c3b78e4c803b) (w 0x11c00187a9041e 0x24401080628053 0x11c00185150ea2 0x741f98957000e)))) (q (q (q (w 0x11c0018073000a 0x94250402d800e 0x133c31b831b0f62 0x3cc427d8705019e) (w 0x5c4031802100aa 0x255c00180291532 0x11cc1f989790d72 0x2443a8801d005a)) (q (w 0x140008007008e 0x53421587be8003 0x7cc1f08528800f 0x18da010c3570db2) (w 0x9429880211096 0x182c003866100ce 0xc340f64021875a 0xd8c1c383b306d6))) (q (q (w 0x112c38383350a32 0x1b6421d85fe804b 0x32dc012402986ae 0x19c02d84950d0a) (w 0x140ea811f00da 0x102c19f81fe804b 0x29459c84310b7e 0xa429780250146)) (q (w 0x840e981d507c2 0x117434f83570db2 0x141d6860b000e 0x168c1534021823e) (w 0x16bc087802110a6 0x1dea010c0050002 0x8044408053004e 0x248403688830c6e)))))) (q (q (q (q (q (w 0x47c1d6860b000e 0x21442d180e4804f 0x1400080270042 0x5a2010c3570cd2) (w 0xc9408783531542 0x5041d885af061a 0x16c3938da9079a 0x47c002813100c2)) (q (w 0x9dc45f8636804f 0x940874029842e 0x198429880290b5e 0x47c00285a3075a) (w 0x2ec4564025804e 0x28ec77081330b5e 0x41c1588c2904ee 0x47c01380250146))) (q (q (w 0x9600285a300c2 0x5340a7814b1d35 0x19843058005004a 0x74c5b54025875a) (w 0x1b4422888f0026 0x28ac0e982168027 0x4c012811f0bea 0x19a433080210b46)) (q (w 0x40028357075a 0x59a010c00102f6 0x76a012c26301c6 0x8401240278522) (w 0x168c12d40218002 0x14010800102f6 0x16bc00b8ed48053 0x4c40be86550e36)))) (q (q (q (w 0x1e6400283570cd2 0xa4000802102f6 0x5ec2d18db30022 0x3862008c0010042) (w 0x1c8c13185af0ede 0x40bd880d006a 0x4440c87b70f2a 0x5ec4064017800a)) (q (w 0x1440c87b7017a 0xf340ce40219042 0x5c6cc879515de 0x1400883730002) (w 0x17e43b787488053 0x20842d1802d800a 0x2bbc0bd880d0052 0x140088795002e))) (q (q (w 0xec0be40118002 0x440bd87990262 0x95c31a40178002 0xfcc3058a030046) (w 0x7cc5b58153075a 0x5ec3cc80170f5a 0x4428a878f0f4a 0x5e002800109ba)) (q (w 0x2005c6590015 0x9400040238b5e 0x5ec0098025802e 0x168c00280170002) (w 0x168c00040138002 0x2ce477c8ce88053 0x18dc33e853107d2 0x182c36c800707c2))))) (q (q (q (q (w 0x11741d683570d3e 0x2201cc06703e6 0x1c9c22e869f0ede 0x1a4402d80610016) (w 0x5ec42b80e3000a 0xa400980010022 0x2e00b8023021e 0x140128039054d)) (q (w 0x5c000817b09ba 0x43c01480130732 0x712009c00b0046 0x4c0bd83ad0ce2) (w 0x4400280290016 0x7bc202400b8002 0x204c6cc80210f9e 0x5ec4068795000a))) (q (q (w 0x4e00580010022 0x1edc3ca80bd0009 0x40bd880d1032 0xfac5e240178016) (w 0x4c00880171042 0x5e00583730002 0x14d41e68e790715 0x5c577802d1042)) (q (w 0x1e5440680290026 0x440bd800b06e6 0x14a005c001000a 0x16c400540118172) (w 0x5e2d9800a8027 0x86443808f111d 0x82011c5a70015 0x17e40f983e108aa)))) (q (q (q (w 0xf2010c3570db2 0x212c4238037094a 0x1174315884519de 0x15c1d6860b000e) (w 0x38da012c0050016 0x36c06540298ffa 0x2314131801f1c7a 0x375444588d31136)) (q (w 0x182c0038021116e 0x11741d6802512a6 0x1454002800b00ae 0x7e0118013002e) (w 0x1b640f983e108a9 0x1e9c057402186ae 0x1e8412286bb0e86 0x169c3d885b309ee))) (q (q (w 0x1eb40f980130f52 0x9600580570f32 0x65200fc01f000a 0x5842cf402d82da) (w 0x1d52016c16d005a 0xe6396827b0ede 0x2aec02b85b30035 0xd401c401b87e6)) (q (w 0x17e401083e1111e 0x1b64003801b03e6 0x4c1d683570c16 0x1400580570046) (w 0x129444d401b803e 0x143b787630b66 0x222c22e80370c56 0x6c45b87e11baa))))))) (q (q (q (q (q (q (w 0x94002800b00ae 0x25540ec401b800a 0x1f3c42381ef1c6e 0x296c2d983630346) (w 0x15c4228005128a 0x120c0148846803f 0x1b42010c845002a 0x254c3838021018e)) (q (w 0x7c428845d0896 0x15c4278005095a 0x6c005805719de 0xe8a00fc013000a) (w 0x56429a819502c2 0x12b4011801b0016 0x1a2425940218026 0x183432f841106c6))) (q (q (w 0x2d2c00a8acf0906 0x22bc01a8048802b 0xeb4305806d05ae 0x22645d58890804b) (w 0xa407084a08053 0x18dc30186d516b6 0x1b416b844b0e0e 0x16d404e83ad0c16)) (q (w 0x16cc374850f000a 0x254c0868015004a 0x1b41f98a0308ba 0x13ea00ac0050a92) (w 0x27403b81cf010e 0x13041d68263057e 0x16ec0158dae804b 0x89c07585790106)))) (q (q (q (w 0x940198153020a 0x1f2c44788890982 0x280c00a88871106 0x841d683f31576) (w 0x1400d85490016 0x5600f80230026 0x5401180110ed1 0x34e45d180a68023)) (q (w 0x1e943c780110f46 0x112c38389a50f56 0x4c3d4879f0042 0x7546d74011802a) (w 0x3ac32480830b76 0xcc0a98105044e 0x15c3cc878f0022 0x1eac01187b10016))) (q (q (w 0x1401083f31576 0x4600a80130f52 0x133c268802f116d 0x6e346813a802b) (w 0x24fa00fc41f0e9d 0x1a5c0c381a30162 0x1a34654803f0126 0x8602b800508d6)) (q (w 0x7a012c37b027d 0x211c42483e50b92 0x117434f805710ae 0x5540a180b0803f) (w 0x61c00280ff0346 0x16cc00f81010053 0x941d6860b0042 0x4c01680fd095a))))) (q (q (q (q (w 0x7e00580110046 0x9452d810d02a9 0x7c25685b30032 0x8600580110026) (w 0x158c0e4815f00a5 0xf247e88cd70cb6 0x8400b80190036 0x2c002801f0026)) (q (w 0xa200bc0230022 0x1bc3a1401f81fa 0x16cc3d083c90c2e 0x7c3d685a70f62) (w 0x941d683570c16 0x1e640088013095a 0x7e0058057002e 0x89c0b6815f01fd))) (q (q (w 0x1e8400c801b0e5e 0x4c1f98a030b66 0x2c0088017003e 0xc0d6400b800a) (w 0x4600580470252 0x4a408287e700a5 0xd4c1db842e8027 0x11141f281070136)) (q (w 0x215c42980d71092 0x38c4228cef0f7e 0xc1f98a030a1e 0x2443a880470022) (w 0xe2d180050016 0x541d6860b00c9 0x1400183570db2 0x215c35280088007)))) (q (q (q (w 0x117434f87750b46 0x4404880e30c3a 0x2600587510006 0x382c0b18e970281) (w 0xa6200ac12911ce 0x25416e8215001a 0x168c165801505be 0xc00581290012)) (q (w 0xa541c484708013 0x3618b842f164a 0xf4c0618e2d0f19 0x168c0068403088a) (w 0x280c08383530a1e 0xf9431489530d4e 0x441bc845d07e6 0x1874020806d04a6))) (q (q (w 0x140018009059a 0x2443a880e3008e 0x1ca000c0010016 0x9643a7400380ae) (w 0x1dd400188570b92 0x1a7c094884907ca 0x244000805708ba 0x2a12001c00b0022)) (q (w 0x2600586db0ede 0x15c004805700f1 0x600580010006 0x4aa001c0130015) (w 0x182c50180070a1e 0x1402383ad07e6 0xe00180110016 0x2b4c1f28363040d)))))) (q (q (q (q (q (w 0x11f4242834f06f2 0x60c25c8a851f2e 0x18741e680851292 0x2c04880470252) (w 0x1ea003c0010006 0x382c0188e97001e 0x4a425c80050842 0x2a5c28f81e28013)) (q (w 0x11c2d182af10ee 0xd6c1a7823f00ae 0x25241e484b914fa 0x1a2c004801d0252) (w 0x26416584b9042a 0x15c473823f0792 0x4a40008003000e 0x1e3c09540018016))) (q (q (w 0x19b4000c0010f4a 0x1e00082d88007 0x19aa004c0010ce5 0x5c44c6400b8002) (w 0x2034422884f01a6 0x172006c74f0f32 0x41c082eb01ee 0x1d5413a8812801f)) (q (w 0x3433686bc8023 0x3600080050016 0x63a009c5b50009 0x3400988130022) (w 0x3b5408780050002 0x1f5c007400d8012 0x3e094838105d6 0x19e43d4400d801a)))) (q (q (q (w 0x2433687b10cd6 0x1c006879f0002 0x17e40cb81be800f 0x215c0b880b4801b) (w 0x1d3c4068853109e 0x43c00186bd001a 0x416c80050012 0x12640a3400d8016)) (q (w 0x10e45528a6d1232 0x24022849f0792 0x1c005800d0a6a 0x34c09383ac8023) (w 0x1e643a7880d109e 0x4e00082d9000a 0x56000818f0009 0x51c33780c90bb5))) (q (q (w 0x15641a783b10112 0x155c24184690e3e 0xe4421c80090c42 0x2c00380010952) (w 0x209200bc00d0006 0x1ec200cc74b01f2 0x6400a874301f2 0x5c7e8830d0026)) (q (w 0x2c00186bd0952 0x240878ed5001a 0x1c16c80050022 0x1d2003c00f0002) (w 0x1e00380098002 0x162005c4e50e45 0xe38d81f10006 0x36003813704b1))))) (q (q (w 0x2e3db88190015 0x1840f8802708bd 0x1dd423989790e32 0x2c0028c150c56) (w 0x1dbc00283ad0eea 0x1e62005c00d000e 0x143b7800b0006 0x4a40254003800e)) (q (w 0x416c80070006 0xe3e280018012 0x4aa000c8670001 0x10006) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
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
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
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
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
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
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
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
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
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
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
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
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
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
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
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
  intro h6 h13 h20 h22 h26 h30 h55 h59 h61 h62 h79 h95 h112 h123 h125 h126 h128
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u13 (R u6 (R u1 Z199 1) 6) 13)
  have u70 := (R u6 Z247 6)
  have u77 := (R u13 Z618 13)
  have u14 := (R u30 (R u13 (R u6 Z679 6) 13) 30)
  have u18 := Z883
  have u82 := Z884
  have u94 := (R u30 Z1500 30)
  have u34 := Z1712
  have u98 := Z1713
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577967 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z4028,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1213,Z2116,Z3327⟩,⟨⟨Z353,Z4104,Z353,Z353⟩,Z1425,(R u112 Z2357 112),Z3651⟩,⟨Z616,(R u98 Z1736 98),Z2678,Z3864⟩,⟨Z950,Z1903,(R u123 Z2941 123),(R Z3953 u14 14)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4046,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1232,(R u98 Z2161 98),Z3446⟩,⟨⟨(R u1 Z421 1),Z4125,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u30 (R u13 Z1453 13) 30),(R u63 Z2396 63),Z3724⟩,⟨(R u13 Z736 13),Z1770,Z2733,Z3900⟩,⟨Z1021,(R Z1984 u55 55),(R u127 (R u123 Z3045 123) 127),(R Z3970 u79 79)⟩⟩,⟨⟨⟨Z146,Z4065,Z146,Z146⟩,Z1283,(R Z2218 u111 111),Z3517⟩,⟨⟨Z492,Z4150,Z492,Z492⟩,(R u63 Z1566 63),Z2499,Z3799⟩,⟨(R u112 Z821 112),(R u34 Z1802 34),(R u126 Z2794 126),(R Z3918 u14 14)⟩,⟨Z1074,Z2041,(R Z3093 u59 59),Z3988⟩⟩,⟨⟨⟨Z308,Z4083,Z308,Z308⟩,(R Z1364 u59 59),(R u112 Z2266 112),Z3579⟩,⟨Z530,(R (R Z1657 u95 95) u128 128),Z2604,Z3832⟩,⟨(R u82 Z907 82),Z1850,Z2904,Z3935⟩,⟨Z1158,Z2065,(R (R u126 (R Z3229 u94 94) 126) u128 128),Z4009⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4032,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1217,(R u34 Z2126 34),Z3337⟩,⟨⟨Z387,Z4109,Z387,Z387⟩,Z1432,Z2362,Z3682⟩,⟨(R u13 Z634 13),(R u98 Z1742 98),Z2691,Z3880⟩,⟨Z964,(R u34 Z1916 34),(R Z2963 u125 125),(R Z3957 u14 14)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4051,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1247,Z2174,Z3464⟩,⟨⟨(R u65 Z434 65),Z4129,(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R (R Z1495 u94 94) u95 95) u125 125),(R u63 Z2402 63),Z3756⟩,⟨Z777,Z1780,(R (R Z2750 u119 119) u125 125),Z3904⟩,⟨(R (R Z1048 u5 5) u22 22),Z1997,(R u127 (R u123 Z3055 123) 127),(R Z3975 u79 79)⟩⟩,⟨⟨⟨Z174,Z4069,Z174,Z174⟩,(R u82 Z1316 82),Z2231,Z3539⟩,⟨⟨(R Z509 u66 66),Z4156,(R Z509 u66 66),(R Z509 u66 66)⟩,(R u63 Z1572 63),Z2538,Z3805⟩,⟨Z830,(R u34 Z1814 34),Z2859,Z3922⟩,⟨(R u82 Z1115 82),(R u112 Z2045 112),(R u123 Z3099 123),Z3992⟩⟩,⟨⟨⟨Z318,Z4090,Z318,Z318⟩,(R u123 Z1376 123),Z2273,Z3614⟩,⟨Z542,(R u34 (R u1 Z1666 1) 34),(R (R Z2620 u55 55) u59 59),Z3839⟩,⟨(R u82 Z914 82),Z1866,(R (R Z2910 u119 119) u128 128),(R (R Z3940 u14 14) u79 79)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2080,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),Z4013⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4037,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1224,(R u98 Z2145 98),Z3385⟩,⟨⟨(R Z403 u70 70),Z4114,(R Z403 u70 70),(R Z403 u70 70)⟩,Z1438,(R u126 (R u112 Z2367 112) 126),Z3688⟩,⟨(R (R Z719 u70 70) u77 77),Z1752,Z2697,Z3884⟩,⟨(R u82 Z998 82),(R u98 Z1937 98),(R (R Z2991 u26 26) u62 62),(R Z3962 u79 79)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4055,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1260 u26 26),(R Z2193 u59 59),Z3489⟩,⟨⟨(R u65 Z447 65),Z4142,(R u65 Z447 65),(R u65 Z447 65)⟩,(R (R (R Z1499 u77 77) u95 95) u125 125),(R u112 Z2479 112),Z3774⟩,⟨Z794,Z1790,(R (R Z2778 u22 22) u62 62),Z3908⟩,⟨Z1058,(R (R Z2009 u111 111) u119 119),(R u127 (R u123 Z3062 123) 127),(R Z3979 u79 79)⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4074,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z1329 82),(R Z2245 u48 48),Z3546⟩,⟨⟨Z517,Z4162,Z517,Z517⟩,(R u30 Z1618 30),(R u34 (R u18 Z2560 18) 34),Z3810⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1828 98),Z2878,Z3926⟩,⟨Z1132,(R u112 Z2052 112),Z3111,Z3996⟩⟩,⟨⟨⟨Z330,Z4094,Z330,Z330⟩,(R Z1388 u95 95),(R Z2297 u61 61),Z3619⟩,⟨(R Z560 u79 79),(R u98 (R u65 Z1692 65) 98),(R u123 Z2640 123),Z3848⟩,⟨Z935,Z1881,Z2921,(R Z3944 u14 14)⟩,⟨Z1190,Z2096,Z3317,Z4019⟩⟩⟩,⟨⟨⟨⟨Z88,Z4042,Z88,Z88⟩,Z1228,(R u98 Z2154 98),Z3418⟩,⟨⟨(R u13 (R u1 Z411 1) 13),Z4119,(R u13 (R u1 Z411 1) 13),(R u13 (R u1 Z411 1) 13)⟩,Z1444,(R u126 (R u112 Z2371 112) 126),Z3718⟩,⟨(R (R Z723 u70 70) u94 94),Z1765,(R (R Z2722 u55 55) u61 61),(R Z3896 u14 14)⟩,⟨(R u82 Z1009 82),Z1958,(R u126 Z3003 126),(R Z3966 u79 79)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4060,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1273,(R u123 Z2204 123),Z3496⟩,⟨⟨(R (R (R Z484 u2 2) u14 14) u26 26),Z4146,(R (R (R Z484 u2 2) u14 14) u26 26),(R (R (R Z484 u2 2) u14 14) u26 26)⟩,(R u63 Z1557 63),(R (R u112 (R Z2485 u111 111) 112) u128 128),Z3789⟩,⟨Z817,Z1796,Z2783,Z3913⟩,⟨Z1069,Z2021,Z3085,Z3984⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4079,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1349,(R u112 Z2256 112),Z3574⟩,⟨Z524,Z1649,(R u98 (R u82 Z2586 82) 98),Z3826⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1838 98),(R Z2884 u55 55),Z3930⟩,⟨(R Z1153 u55 55),Z2056,(R (R u126 (R (R Z3225 u94 94) u125 125) 126) u128 128),Z4005⟩⟩,⟨⟨⟨Z342,Z4098,Z342,Z342⟩,Z1404,(R (R (R Z2326 u77 77) u111 111) u125 125),Z3639⟩,⟨Z590,(R u98 Z1730 98),Z2655,Z3859⟩,⟨(R Z940 u20 20),Z1893,(R (R Z2934 u59 59) u61 61),(R Z3948 u14 14)⟩,⟨(R (R Z1205 u20 20) u22 22),Z2109,Z3321,Z4023⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z4029,(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,Z1214,Z2117,Z3328⟩,⟨⟨Z362,Z4106,Z362,Z362⟩,Z1426,(R u126 (R u112 Z2358 112) 126),Z3654⟩,⟨Z617,(R u98 Z1737 98),Z2679,Z3866⟩,⟨Z960,(R u34 Z1906 34),(R u123 Z2942 123),(R Z3954 u14 14)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4047,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1233,(R u98 Z2163 98),Z3460⟩,⟨⟨(R u13 (R u1 Z423 1) 13),Z4126,(R u13 (R u1 Z423 1) 13),(R u13 (R u1 Z423 1) 13)⟩,(R u30 (R u13 Z1455 13) 30),(R u63 Z2398 63),Z3732⟩,⟨(R u13 Z738 13),Z1777,Z2736,Z3901⟩,⟨Z1023,Z1985,(R u127 (R u123 Z3049 123) 127),(R Z3971 u79 79)⟩⟩,⟨⟨⟨Z159,Z4066,Z159,Z159⟩,Z1285,Z2223,Z3524⟩,⟨⟨Z497,Z4153,Z497,Z497⟩,(R u63 Z1568 63),Z2511,Z3800⟩,⟨(R u112 Z822 112),(R u34 Z1810 34),Z2795,(R Z3919 u79 79)⟩,⟨Z1075,(R u112 Z2042 112),(R Z3094 u59 59),Z3989⟩⟩,⟨⟨⟨Z309,Z4084,Z309,Z309⟩,(R Z1366 u59 59),(R u112 Z2267 112),Z3601⟩,⟨Z531,(R (R Z1658 u94 94) u128 128),(R (R Z2615 u55 55) u59 59),Z3833⟩,⟨(R u82 Z909 82),Z1852,(R (R Z2906 u119 119) u128 128),Z3936⟩,⟨Z1161,Z2070,(R u63 Z3235 63),Z4010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4034,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1218,(R u34 Z2131 34),Z3339⟩,⟨⟨Z399,Z4110,Z399,Z399⟩,Z1433,(R u126 Z2363 126),Z3683⟩,⟨(R u13 Z637 13),(R u98 (R Z1745 u66 66) 98),Z2692,Z3881⟩,⟨Z966,(R u34 Z1917 34),Z2965,(R Z3958 u14 14)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4052,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1248,Z2175,Z3465⟩,⟨⟨(R u65 Z440 65),Z4130,(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R (R (R Z1496 u77 77) u94 94) u95 95) u125 125),(R u112 Z2472 112),Z3763⟩,⟨Z782,Z1781,(R (R Z2752 u119 119) u125 125),Z3905⟩,⟨Z1051,(R (R Z2005 u111 111) u119 119),(R u127 (R u123 Z3056 123) 127),(R Z3976 u79 79)⟩⟩,⟨⟨⟨Z184,Z4071,Z184,Z184⟩,(R u82 Z1322 82),Z2232,Z3540⟩,⟨⟨(R Z510 u66 66),Z4158,(R Z510 u66 66),(R Z510 u66 66)⟩,(R u63 Z1573 63),Z2539,Z3806⟩,⟨(R u18 (R u1 Z833 1) 18),Z1824,Z2870,Z3923⟩,⟨(R (R Z1126 u70 70) u94 94),(R u112 Z2046 112),(R u123 Z3100 123),Z3993⟩⟩,⟨⟨⟨Z319,Z4091,Z319,Z319⟩,Z1381,Z2276,Z3616⟩,⟨Z546,(R u34 (R u1 Z1668 1) 34),(R u123 Z2628 123),Z3840⟩,⟨(R u82 (R Z916 u66 66) 82),(R Z1874 u5 5),(R Z2911 u128 128),(R Z3941 u14 14)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2083,(R u63 Z3269 63),Z4014⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4038,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1225,(R u98 Z2148 98),Z3399⟩,⟨⟨Z404,Z4116,Z404,Z404⟩,Z1439,(R u112 Z2368 112),Z3691⟩,⟨(R (R Z720 u77 77) u94 94),Z1754,Z2699,Z3885⟩,⟨(R u82 Z1000 82),(R u98 Z1942 98),(R u126 Z2992 126),(R Z3963 u79 79)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4057,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1262,(R Z2195 u59 59),Z3491⟩,⟨⟨(R u65 Z452 65),Z4143,(R u65 Z452 65),(R u65 Z452 65)⟩,(R (R u30 (R (R Z1522 u22 22) u26 26) 30) u62 62),(R (R u112 (R Z2482 u111 111) 112) u128 128),Z3784⟩,⟨Z814,Z1791,(R (R Z2779 u22 22) u62 62),Z3910⟩,⟨Z1063,(R (R Z2010 u111 111) u119 119),(R u127 (R u123 Z3063 123) 127),Z3981⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4075,(R Z191 u66 66),(R Z191 u66 66)⟩,(R Z1337 u94 94),(R u112 Z2250 112),Z3547⟩,⟨⟨Z518,Z4163,Z518,Z518⟩,(R u30 Z1620 30),(R u34 (R u18 Z2561 18) 34),Z3813⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1829 98),(R Z2880 u55 55),Z3927⟩,⟨Z1135,Z2053,(R Z3123 u128 128),Z3997⟩⟩,⟨⟨⟨Z332,Z4095,Z332,Z332⟩,Z1394,Z2307,Z3620⟩,⟨(R Z564 u79 79),(R u98 (R u65 Z1694 65) 98),(R Z2643 u119 119),Z3849⟩,⟨Z936,Z1882,Z2922,(R Z3945 u14 14)⟩,⟨Z1191,Z2097,Z3318,Z4020⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4043,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1229,(R u98 Z2157 98),Z3434⟩,⟨⟨(R u1 Z414 1),Z4120,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1446,(R u126 Z2374 126),Z3719⟩,⟨(R u13 Z725 13),Z1766,(R (R Z2724 u55 55) u61 61),(R Z3897 u79 79)⟩,⟨(R u82 Z1010 82),(R Z1979 u55 55),(R u126 Z3004 126),(R Z3967 u79 79)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4061,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1274,(R u123 Z2210 123),Z3498⟩,⟨⟨Z486,Z4147,Z486,Z486⟩,(R u63 Z1560 63),(R (R u112 (R Z2486 u111 111) 112) u128 128),Z3791⟩,⟨(R u112 Z818 112),Z1799,(R u126 Z2787 126),Z3914⟩,⟨Z1070,(R Z2033 u48 48),Z3086,Z3985⟩⟩,⟨⟨⟨Z300,Z4080,Z300,Z300⟩,Z1352,(R u112 Z2261 112),Z3575⟩,⟨Z525,(R (R (R Z1654 u94 94) u95 95) u128 128),(R u98 (R u82 Z2587 82) 98),Z3828⟩,⟨(R (R (R (R u18 (R Z900 u2 2) 18) u20 20) u22 22) u26 26),(R u98 Z1839 98),Z2897,Z3932⟩,⟨(R Z1154 u55 55),(R u112 Z2057 112),(R (R u126 (R (R Z3226 u94 94) u125 125) 126) u128 128),Z4006⟩⟩,⟨⟨⟨Z345,Z4099,Z345,Z345⟩,Z1413,(R (R (R Z2328 u77 77) u111 111) u125 125),Z3641⟩,⟨Z612,(R u98 Z1731 98),(R Z2670 u20 20),Z3860⟩,⟨(R Z941 u20 20),Z1894,(R (R Z2935 u59 59) u61 61),(R Z3949 u14 14)⟩,⟨(R (R Z1208 u20 20) u22 22),Z2112,Z3322,Z4024⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4030,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1215,(R u34 Z2119 34),Z3333⟩,⟨⟨Z363,Z4107,Z363,Z363⟩,Z1427,(R u112 Z2359 112),Z3665⟩,⟨(R u13 Z630 13),(R u98 Z1739 98),Z2680,Z3868⟩,⟨Z961,(R u34 Z1910 34),Z2948,(R Z3955 u14 14)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4048,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1234,Z2166,Z3462⟩,⟨⟨(R u13 (R u1 Z424 1) 13),Z4127,(R u13 (R u1 Z424 1) 13),(R u13 (R u1 Z424 1) 13)⟩,(R u13 Z1464 13),(R u63 Z2399 63),Z3735⟩,⟨(R u13 Z739 13),Z1778,(R (R Z2747 u119 119) u125 125),Z3902⟩,⟨Z1038,Z1988,(R u127 (R u123 Z3050 123) 127),(R Z3973 u79 79)⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u20 20),Z4067,(R (R Z165 u2 2) u20 20),(R (R Z165 u2 2) u20 20)⟩,Z1286,Z2226,Z3536⟩,⟨⟨Z498,Z4154,Z498,Z498⟩,(R u63 Z1569 63),Z2525,Z3801⟩,⟨(R u112 Z823 112),(R u34 Z1811 34),(R u126 Z2799 126),Z3920⟩,⟨(R u82 Z1103 82),Z2043,(R Z3095 u59 59),Z3990⟩⟩,⟨⟨⟨Z310,Z4087,Z310,Z310⟩,(R Z1367 u59 59),(R u112 Z2268 112),Z3602⟩,⟨Z532,Z1659,(R (R Z2616 u55 55) u59 59),Z3835⟩,⟨(R u82 Z910 82),Z1854,(R (R Z2907 u119 119) u128 128),Z3937⟩,⟨Z1167,Z2076,(R u63 Z3236 63),Z4011⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4035,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1222,(R u34 Z2134 34),Z3341⟩,⟨⟨(R Z401 u70 70),Z4111,(R Z401 u70 70),(R Z401 u70 70)⟩,Z1436,Z2364,Z3684⟩,⟨(R (R u13 (R Z643 u5 5) 13) u14 14),Z1746,Z2694,Z3882⟩,⟨Z967,(R u98 Z1932 98),Z2968,(R Z3959 u14 14)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4053,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1251,Z2185,Z3467⟩,⟨⟨(R u65 Z441 65),Z4131,(R u65 Z441 65),(R u65 Z441 65)⟩,(R (R (R (R Z1497 u77 77) u94 94) u95 95) u125 125),(R u112 Z2474 112),Z3765⟩,⟨Z783,Z1782,Z2753,Z3906⟩,⟨Z1053,(R Z2006 u111 111),(R u127 (R u123 Z3057 123) 127),(R Z3977 u79 79)⟩⟩,⟨⟨⟨Z187,Z4072,Z187,Z187⟩,(R u82 Z1323 82),Z2233,Z3542⟩,⟨⟨Z512,Z4159,Z512,Z512⟩,Z1606,(R u34 (R u18 Z2551 18) 34),Z3808⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1826 98),Z2872,Z3924⟩,⟨Z1129,Z2047,(R u123 Z3101 123),Z3994⟩⟩,⟨⟨⟨Z320,Z4092,Z320,Z320⟩,(R u123 Z1382 123),(R u13 Z2283 13),Z3617⟩,⟨Z547,(R u34 (R u1 Z1669 1) 34),(R u123 Z2629 123),Z3842⟩,⟨Z917,(R Z1877 u5 5),Z2912,(R Z3942 u14 14)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2089,(R u63 Z3271 63),Z4017⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4039,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1226,(R u98 Z2151 98),Z3412⟩,⟨⟨(R Z405 u70 70),Z4117,(R Z405 u70 70),(R Z405 u70 70)⟩,Z1440,(R u126 (R u112 Z2369 112) 126),Z3706⟩,⟨(R (R (R Z721 u70 70) u77 77) u94 94),Z1763,Z2700,Z3886⟩,⟨(R u82 Z1007 82),(R u98 Z1943 98),(R u126 Z2997 126),(R Z3964 u79 79)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4058,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1267,(R Z2196 u59 59),Z3493⟩,⟨⟨(R Z455 u77 77),Z4144,(R Z455 u77 77),(R Z455 u77 77)⟩,(R (R u30 (R (R (R Z1525 u14 14) u22 22) u26 26) 30) u62 62),(R u112 (R Z2483 u111 111) 112),Z3786⟩,⟨Z815,Z1794,(R u126 Z2781 126),Z3911⟩,⟨Z1064,Z2011,(R u123 Z3068 123),Z3982⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4076,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1341,(R u112 Z2254 112),Z3560⟩,⟨⟨Z519,Z4165,Z519,Z519⟩,Z1623,(R u98 (R u82 Z2577 82) 98),Z3817⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1836 98),(R Z2881 u55 55),Z3928⟩,⟨Z1141,(R u112 Z2054 112),(R u126 Z3220 126),Z3998⟩⟩,⟨⟨⟨Z333,Z4096,Z333,Z333⟩,Z1400,(R (R Z2323 u111 111) u125 125),Z3632⟩,⟨Z565,(R u98 (R u65 Z1695 65) 98),Z2647,Z3854⟩,⟨Z937,Z1886,Z2932,(R Z3946 u14 14)⟩,⟨Z1192,Z2102,Z3319,Z4021⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4044,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1230,(R u98 Z2158 98),Z3437⟩,⟨⟨(R u13 (R u1 Z417 1) 13),Z4121,(R u13 (R u1 Z417 1) 13),(R u13 (R u1 Z417 1) 13)⟩,Z1447,(R u126 Z2375 126),Z3721⟩,⟨(R u13 Z726 13),Z1768,(R (R Z2726 u55 55) u61 61),Z3898⟩,⟨(R u82 Z1011 82),(R Z1982 u55 55),(R u126 Z3010 126),(R Z3968 u79 79)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4062,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1280,Z2211,Z3500⟩,⟨⟨Z488,Z4148,Z488,Z488⟩,(R u63 Z1562 63),(R (R u112 Z2487 112) u128 128),Z3792⟩,⟨(R u112 Z819 112),(R u34 Z1800 34),(R u126 Z2788 126),Z3915⟩,⟨Z1071,(R u112 Z2039 112),Z3091,Z3986⟩⟩,⟨⟨⟨Z305,Z4081,Z305,Z305⟩,Z1355,(R u112 Z2262 112),Z3577⟩,⟨Z528,(R (R (R Z1655 u94 94) u95 95) u128 128),Z2594,Z3829⟩,⟨(R u82 Z903 82),(R u98 Z1840 98),Z2898,Z3933⟩,⟨(R Z1155 u55 55),Z2060,(R (R u126 (R (R Z3227 u94 94) u125 125) 126) u128 128),Z4007⟩⟩,⟨⟨⟨(R Z347 u79 79),Z4100,(R Z347 u79 79),(R Z347 u79 79)⟩,Z1421,Z2329,Z3642⟩,⟨Z613,(R u98 Z1732 98),(R Z2671 u20 20),Z3861⟩,⟨Z948,Z1900,(R (R Z2938 u59 59) u61 61),(R Z3950 u14 14)⟩,⟨Z1210,Z2114,Z3323,Z4026⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4031,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1216,(R u34 Z2125 34),Z3335⟩,⟨⟨Z378,Z4108,Z378,Z378⟩,Z1428,(R u126 Z2361 126),Z3680⟩,⟨(R u13 Z631 13),(R u98 Z1740 98),Z2690,Z3875⟩,⟨Z962,(R u34 Z1911 34),(R u123 Z2953 123),(R Z3956 u14 14)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4050,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1235,Z2170,Z3463⟩,⟨⟨(R u1 Z426 1),Z4128,(R u1 Z426 1),(R u1 Z426 1)⟩,(R (R (R Z1494 u77 77) u94 94) u95 95),(R u63 Z2401 63),Z3739⟩,⟨Z749,Z1779,(R (R Z2748 u119 119) u125 125),Z3903⟩,⟨(R (R Z1044 u5 5) u22 22),Z1991,(R u127 (R u123 Z3051 123) 127),(R Z3974 u79 79)⟩⟩,⟨⟨⟨Z172,Z4068,Z172,Z172⟩,Z1287,Z2227,Z3538⟩,⟨⟨Z504,Z4155,Z504,Z504⟩,(R u63 Z1571 63),Z2537,Z3803⟩,⟨(R Z824 u79 79),(R u34 Z1813 34),Z2802,Z3921⟩,⟨(R u82 Z1109 82),Z2044,(R Z3096 u59 59),Z3991⟩⟩,⟨⟨⟨Z317,Z4089,Z317,Z317⟩,(R u123 Z1371 123),Z2269,Z3613⟩,⟨Z541,(R u34 (R u1 Z1663 1) 34),(R (R Z2619 u55 55) u59 59),Z3837⟩,⟨(R u82 Z912 82),Z1860,(R (R Z2909 u119 119) u128 128),Z3938⟩,⟨(R (R Z1177 u95 95) u119 119),Z2077,(R u63 Z3246 63),Z4012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4036,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1223,(R u34 Z2137 34),Z3357⟩,⟨⟨(R Z402 u70 70),Z4112,(R Z402 u70 70),(R Z402 u70 70)⟩,Z1437,(R u126 Z2365 126),Z3686⟩,⟨(R (R (R Z718 u70 70) u77 77) u94 94),Z1751,Z2695,Z3883⟩,⟨(R u82 Z997 82),(R u98 Z1936 98),(R (R Z2990 u26 26) u62 62),(R Z3961 u79 79)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4054,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1256 u26 26),(R Z2191 u59 59),Z3488⟩,⟨⟨(R u65 Z446 65),Z4141,(R u65 Z446 65),(R u65 Z446 65)⟩,(R (R (R Z1498 u77 77) u94 94) u125 125),(R u112 Z2476 112),Z3773⟩,⟨Z785,Z1789,Z2756,Z3907⟩,⟨Z1057,(R (R Z2008 u111 111) u119 119),(R u127 (R u123 Z3061 123) 127),(R Z3978 u79 79)⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4073,(R Z188 u66 66),(R Z188 u66 66)⟩,(R u82 Z1328 82),Z2243,Z3543⟩,⟨⟨Z513,Z4160,Z513,Z513⟩,(R u30 Z1617 30),(R u34 (R u18 Z2557 18) 34),Z3809⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1827 98),Z2873,Z3925⟩,⟨Z1130,(R u112 Z2051 112),(R u123 Z3105 123),Z3995⟩⟩,⟨⟨⟨(R Z323 u5 5),Z4093,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u123 Z1383 123),(R u13 Z2294 13),Z3618⟩,⟨Z558,(R u98 (R u65 Z1689 65) 98),Z2630,Z3847⟩,⟨Z934,Z1880,Z2920,(R Z3943 u14 14)⟩,⟨Z1182,Z2091,(R u63 Z3273 63),Z4018⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4040,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1227,(R u98 Z2152 98),Z3417⟩,⟨⟨Z406,Z4118,Z406,Z406⟩,Z1442,(R u112 Z2370 112),Z3716⟩,⟨(R (R (R Z722 u70 70) u77 77) u94 94),Z1764,(R (R Z2721 u55 55) u61 61),Z3895⟩,⟨(R u82 Z1008 82),(R u98 Z1948 98),(R u126 Z2998 126),(R Z3965 u79 79)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4059,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1268,Z2200,Z3495⟩,⟨⟨Z459,Z4145,Z459,Z459⟩,(R (R u30 (R (R (R Z1526 u14 14) u22 22) u26 26) 30) u62 62),(R (R u112 (R Z2484 u111 111) 112) u128 128),Z3787⟩,⟨(R u112 Z816 112),Z1795,Z2782,Z3912⟩,⟨Z1065,Z2014,Z3071,Z3983⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4077,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1343,(R u112 Z2255 112),Z3572⟩,⟨Z522,Z1631,(R u98 (R u82 Z2583 82) 98),Z3823⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1837 98),(R Z2883 u55 55),Z3929⟩,⟨(R Z1151 u55 55),(R u112 Z2055 112),(R (R u126 (R Z3224 u125 125) 126) u128 128),Z4003⟩⟩,⟨⟨⟨Z336,Z4097,Z336,Z336⟩,Z1401,(R (R (R Z2325 u77 77) u111 111) u125 125),Z3635⟩,⟨Z588,(R u34 (R Z1729 u2 2) 34),Z2652,Z3858⟩,⟨(R Z938 u20 20),Z1892,(R (R Z2933 u59 59) u61 61),(R Z3947 u14 14)⟩,⟨Z1202,Z2103,Z3320,Z4022⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4045,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1231,(R u98 Z2160 98),Z3439⟩,⟨⟨(R u1 Z420 1),Z4122,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u30 Z1452 30),(R u63 Z2394 63),Z3722⟩,⟨(R u13 Z735 13),Z1769,Z2732,Z3899⟩,⟨(R u82 Z1012 82),(R Z1983 u55 55),Z3015,(R Z3969 u79 79)⟩⟩,⟨⟨⟨Z139,Z4063,Z139,Z139⟩,Z1282,(R u123 Z2212 123),Z3505⟩,⟨⟨Z489,Z4149,Z489,Z489⟩,(R u63 Z1563 63),Z2488,Z3793⟩,⟨Z820,(R u34 Z1801 34),(R u126 Z2793 126),Z3916⟩,⟨Z1072,Z2040,(R Z3092 u59 59),Z3987⟩⟩,⟨⟨⟨Z307,Z4082,Z307,Z307⟩,(R Z1363 u59 59),Z2265,Z3578⟩,⟨Z529,(R (R (R Z1656 u94 94) u95 95) u128 128),Z2597,Z3830⟩,⟨(R u82 Z906 82),(R u98 Z1841 98),Z2901,Z3934⟩,⟨Z1156,Z2064,(R u126 (R (R Z3228 u94 94) u125 125) 126),Z4008⟩⟩,⟨⟨⟨(R Z348 u79 79),Z4103,(R Z348 u79 79),(R Z348 u79 79)⟩,Z1423,(R u112 Z2356 112),Z3649⟩,⟨Z614,(R u98 Z1735 98),(R Z2673 u20 20),Z3862⟩,⟨Z949,Z1901,(R u123 Z2940 123),(R Z3951 u14 14)⟩,⟨Z1212,Z2115,Z3325,Z4027⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
