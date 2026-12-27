import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s1337619 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 139103053766869) (lf 9518817198302440800262) (lf 9518817198302440800262)) (node (lf 1400995) (lf 68727597867123) (lf 1400995) (lf 1400995)) (node (lf 100617260679318) (lf 3383707) (lf 100617260679318) (lf 100617260679318)) (node (lf 1504246261309063182) (lf 138550948364346) (lf 1504246261309063182) (lf 1504246261309063182))) (node (node (lf 13624270987) (lf 123709823778976) (lf 13624270987) (lf 13624270987)) (node (lf 8486285992611741450374) (lf 136905573990584) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 103366643761306) (lf 119857237147676) (lf 103366643761306) (lf 103366643761306)) (node (lf 133605361344659) (lf 126458870415456) (lf 133605361344659) (lf 133605361344659))) (node (node (lf 14161436819) (lf 1630362445917470762) (lf 14161436819) (lf 14161436819)) (node (lf 15906218155) (lf 3408207) (lf 15906218155) (lf 15906218155)) (node (lf 450591) (lf 1966110) (lf 450591) (lf 450591)) (node (lf 118761685827734) (lf 136355146301546) (lf 118761685827734) (lf 118761685827734))) (node (node (lf 981870491076804746) (lf 1925295) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 102816619585683) (lf 3506535) (lf 102816619585683) (lf 102816619585683)) (node (lf 14564270279) (lf 14362722390) (lf 14564270279) (lf 14564270279)) (lf 1558296054712647706))) (node (node (node (lf 1204363) (lf 123709890928797) (lf 1204363) (lf 1204363)) (node (lf 1417385) (lf 139104664330421) (lf 1417385) (lf 1417385)) (node (lf 106115288719513) (lf 10939990040) (lf 106115288719513) (lf 106115288719513)) (node (lf 1712209) (lf 136353267253326) (lf 1712209) (lf 1712209))) (node (node (lf 1171471) (lf 1876195) (lf 1171471) (lf 1171471)) (node (lf 15637815465) (lf 139104664395965) (lf 15637815465) (lf 15637815465)) (node (lf 106115557187765) (lf 16107405340) (lf 106115557187765) (lf 106115557187765)) (node (lf 14564368595) (lf 136354475212896) (lf 14564368595) (lf 14564368595))) (node (node (lf 100615582834823) (lf 132507057873069) (lf 100615582834823) (lf 100615582834823)) (node (lf 11879702699) (lf 3424599) (lf 11879702699) (lf 11879702699)) (node (lf 106115490054320) (lf 1425571) (lf 106115490054320) (lf 106115490054320)) (node (lf 53332287348761) (lf 136355683172466) (lf 53332287348761) (lf 53332287348761))) (node (node (lf 1318945) (lf 1080992568866095278) (lf 1318945) (lf 1318945)) (node (lf 12416622771) (lf 3359091) (lf 12416622771) (lf 12416622771)) (node (lf 1663051) (lf 15436464230) (lf 1663051) (lf 1663051)) (lf 120960977617098))) (node (node (node (lf 1105927) (lf 9298154428528259072156) (lf 1105927) (lf 1105927)) (node (lf 1876141) (lf 9298276040562678857908) (lf 1876141) (lf 1876141)) (node (lf 136902151184553) (lf 123155503644696) (lf 136902151184553) (lf 136902151184553)) (node (lf 132506252353741) (lf 133055269191766) (lf 132506252353741) (lf 132506252353741))) (node (node (lf 113811198713999) (lf 1612345848116297798) (lf 113811198713999) (lf 113811198713999)) (node (lf 102816082665643) (lf 139104060407996) (lf 102816082665643) (lf 102816082665643)) (node (lf 139100906021045) (lf 1425438) (lf 139100906021045) (lf 139100906021045)) (node (lf 16443449557) (lf 16644874360) (lf 16443449557) (lf 16443449557))) (node (node (lf 963853893275631750) (lf 9298240007368016167116) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 106114751783081) (lf 3440987) (lf 106114751783081) (lf 106114751783081)) (node (lf 1679561) (lf 16241680498) (lf 1679561) (lf 1679561)) (lf 123709622509769)) (node (node (lf 106113677893777) (lf 1085497268139327664) (lf 106113677893777) (lf 106113677893777)) (node (lf 16443187381) (lf 3506547) (lf 16443187381) (lf 16443187381)) (node (lf 1053955576194228362) (lf 16644423800) (lf 1053955576194228362) (lf 1053955576194228362)) (lf 1810525))) (node (node (node (lf 11208417415) (lf 1585320401054597152) (lf 11208417415) (lf 11208417415)) (node (lf 96218610196615) (lf 1693419987324829752) (lf 96218610196615) (lf 96218610196615)) (node (lf 103916399648923) (lf 10469228572) (lf 103916399648923) (lf 103916399648923)) (node (lf 1728595) (lf 16107913306) (lf 1728595) (lf 1728595))) (node (node (lf 12013723795) (lf 136905372803241) (lf 12013723795) (lf 12013723795)) (node (lf 8633859947400709554314) (lf 3440927) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 9298010295745849426076) (lf 14630469662) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1540279456911376406) (lf 133056342933606) (lf 1540279456911376406) (lf 1540279456911376406))) (node (node (lf 102814874558611) (lf 1974503) (lf 102814874558611) (lf 102814874558611)) (node (lf 132504104607917) (lf 3408225) (lf 132504104607917) (lf 132504104607917)) (node (lf 125358554317000) (lf 12483674170) (lf 125358554317000) (lf 125358554317000)) (lf 136904298930377)) (node (node (lf 123708011454609) (lf 134706483585203) (lf 123708011454609) (lf 123708011454609)) (node (lf 828762948696850582) (lf 3449251) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 15906513101) (lf 16107618358) (lf 15906513101) (lf 15906513101)) (lf 68725987057693)))) (node (node (node (node (lf 1138823) (lf 139103053766861) (lf 1138823) (lf 1138823)) (node (lf 1466531) (lf 139104933028083) (lf 1466531) (lf 1466531)) (node (lf 1515577) (lf 11678122000) (lf 1515577) (lf 1515577)) (node (lf 1504246261309030414) (lf 16107700288) (lf 1504246261309030414) (lf 1504246261309030414))) (node (node (lf 11476885643) (lf 123709555343520) (lf 11476885643) (lf 11476885643)) (node (lf 12416524455) (lf 136904768684216) (lf 12416524455) (lf 12416524455)) (node (lf 102816283967642) (lf 123155772080156) (lf 102816283967642) (lf 102816283967642)) (node (lf 981902380739747986) (lf 128657893703776) (lf 981902380739747986) (lf 981902380739747986))) (node (node (lf 1237015) (lf 1630361895557480490) (lf 1237015) (lf 1237015)) (node (lf 15906250925) (lf 3440975) (lf 15906250925) (lf 15906250925)) (node (lf 106115557171361) (lf 16241279006) (lf 106115557171361) (lf 106115557171361)) (node (lf 118211594469526) (lf 16242311282) (lf 118211594469526) (lf 118211594469526))) (node (node (lf 88521223397517) (lf 1892559) (lf 88521223397517) (lf 88521223397517)) (node (lf 133603213631667) (lf 3359083) (lf 133603213631667) (lf 133603213631667)) (node (lf 15638012103) (lf 14631157850) (lf 15638012103) (lf 15638012103)) (lf 1558296054712582170))) (node (node (node (lf 1335435) (lf 139103322218701) (lf 1335435) (lf 1335435)) (node (lf 1482921) (lf 9298276040563618513076) (lf 1482921) (lf 1482921)) (node (lf 136902151184567) (lf 11678187544) (lf 136902151184567) (lf 136902151184567)) (node (lf 53331750412305) (lf 123159664394326) (lf 53331750412305) (lf 53331750412305))) (node (node (lf 43432789811215) (lf 1908965) (lf 43432789811215) (lf 43432789811215)) (node (lf 15637881001) (lf 139104597410012) (lf 15637881001) (lf 15637881001)) (node (lf 106115557187757) (lf 136349911810076) (lf 106115557187757) (lf 106115557187757)) (node (lf 14832804051) (lf 138553498501216) (lf 14832804051) (lf 14832804051))) (node (node (lf 118209782161559) (lf 139104396091565) (lf 118209782161559) (lf 118209782161559)) (node (lf 11745452199) (lf 3473751) (lf 11745452199) (lf 11745452199)) (node (lf 106115490054304) (lf 12215148598) (lf 106115490054304) (lf 106115490054304)) (node (lf 66526426882073) (lf 138555109113976) (lf 66526426882073) (lf 66526426882073))) (node (node (lf 53328528793625) (lf 16175177937) (lf 53328528793625) (lf 53328528793625)) (node (lf 12685058227) (lf 3391859) (lf 12685058227) (lf 12685058227)) (node (lf 58829979639883) (lf 15704899690) (lf 58829979639883) (lf 58829979639883)) (lf 120960977617050))) (node (node (node (lf 10134610055) (lf 1843297) (lf 10134610055) (lf 10134610055)) (node (lf 1026919682631073954) (lf 2039929) (lf 1026919682631073954) (lf 1026919682631073954)) (node (lf 9150449853405299277976) (lf 15369175064) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 132506252353737) (lf 136353804124246) (lf 132506252353737) (lf 132506252353737))) (node (node (lf 927820697673220230) (lf 1612345298024710182) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 102815948431499) (lf 3293443) (lf 102815948431499) (lf 102815948431499)) (node (lf 139100906021037) (lf 12214255646) (lf 139100906021037) (lf 139100906021037)) (node (lf 16443482325) (lf 16913309820) (lf 16443482325) (lf 16443482325))) (node (node (lf 119307817394327) (lf 8855504637150434525356) (lf 119307817394327) (lf 119307817394327)) (node (lf 97318524493969) (lf 3490139) (lf 97318524493969) (lf 97318524493969)) (node (lf 1745097) (lf 16644333688) (lf 1745097) (lf 1745097)) (lf 136904298930391)) (node (node (lf 123708011454621) (lf 1666395641519816786) (lf 123708011454621) (lf 123708011454621)) (node (lf 16443220149) (lf 3539315) (lf 16443220149) (lf 16443220149)) (node (lf 15906480331) (lf 16912859260) (lf 15906480331) (lf 15906480331)) (lf 68725987057755))) (node (node (node (lf 13355901063) (lf 123709890961617) (lf 13355901063) (lf 13355901063)) (node (lf 127005875314855) (lf 136905641107641) (lf 127005875314855) (lf 127005875314855)) (node (lf 846779546229620890) (lf 10940022812) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 63228026216531) (lf 136354072559706) (lf 63228026216531) (lf 63228026216531))) (node (node (lf 14161207443) (lf 8855486620552901755048) (lf 14161207443) (lf 14161207443)) (node (lf 1417261) (lf 3522847) (lf 1417261) (lf 1417261)) (node (lf 532511) (lf 1875998) (lf 532511) (lf 532511)) (node (lf 119311441748119) (lf 136354877866086) (lf 119311441748119) (lf 119311441748119))) (node (node (lf 120409073885339) (lf 1974479) (lf 120409073885339) (lf 120409073885339)) (node (lf 132504104607913) (lf 3440993) (lf 132504104607913) (lf 132504104607913)) (node (lf 1630279) (lf 12886327360) (lf 1630279) (lf 1630279)) (lf 9150562459341049888920)) (node (node (lf 1008894837687255184) (lf 134156727894194) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 101167352135846) (lf 3375485) (lf 101167352135846) (lf 101167352135846)) (node (lf 14027432077) (lf 16107651130) (lf 14027432077) (lf 14027432077)) (lf 123709890978005)))) (node (node (node (node (lf 1204359) (lf 139103053766813) (lf 1204359) (lf 1204359)) (node (lf 1859747) (lf 139104664576181) (lf 1859747) (lf 1859747)) (node (lf 106115288719541) (lf 126453501706256) (lf 106115288719541) (lf 106115288719541)) (node (lf 1504245711217672206) (lf 123159127523406) (lf 1504245711217672206) (lf 1504245711217672206))) (node (node (lf 13624369291) (lf 63229100089443) (lf 13624369291) (lf 13624369291)) (node (lf 15637749927) (lf 1711436585663037500) (lf 15637749927) (lf 15637749927)) (node (lf 1548349) (lf 15369207836) (lf 1548349) (lf 1548349)) (node (lf 1089988771796639890) (lf 16107962464) (lf 1089988771796639890) (lf 1089988771796639890))) (node (node (lf 17044108140563) (lf 1941613) (lf 17044108140563) (lf 17044108140563)) (node (lf 8707709976289488486540) (lf 3457359) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 106115557105825) (lf 16643981342) (lf 106115557105825) (lf 106115557105825)) (node (lf 1777753) (lf 16644964472) (lf 1777753) (lf 1777753))) (node (node (lf 121506840682651) (lf 1892527) (lf 121506840682651) (lf 121506840682651)) (node (lf 8929043885775664726162) (lf 3457387) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14564335817) (lf 15033811040) (lf 14564335817) (lf 14564335817)) (lf 1558295504352788506))) (node (node (node (lf 1335443) (lf 123709890863261) (lf 1335443) (lf 1335443)) (node (lf 1876137) (lf 9150688575524852891828) (lf 1876137) (lf 1876137)) (node (lf 136902151184565) (lf 102264782405656) (lf 136902151184565) (lf 136902151184565)) (node (lf 123709085573325) (lf 126458199326806) (lf 123709085573325) (lf 123709085573325))) (node (node (lf 96216999387275) (lf 1941733) (lf 96216999387275) (lf 96216999387275)) (node (lf 1400875) (lf 139104597409980) (lf 1400875) (lf 1400875)) (node (lf 106115557187741) (lf 138548935098396) (lf 106115557187741) (lf 106115557187741)) (node (lf 16443416787) (lf 1966309) (lf 16443416787) (lf 16443416787))) (node (node (lf 118209782145171) (lf 132507057627309) (lf 118209782145171) (lf 118209782145171)) (node (lf 792729753094504590) (lf 3359067) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 106115489988768) (lf 15033720928) (lf 106115489988768) (lf 106115489988768)) (lf 66526963769369)) (node (node (lf 53328528777241) (lf 16175145169) (lf 53328528777241) (lf 53328528777241)) (node (lf 16443154611) (lf 3424627) (lf 16443154611) (lf 16443154611)) (node (lf 120410416455883) (lf 1966254) (lf 120410416455883) (lf 120410416455883)) (lf 120960977551514))) (node (node (node (lf 11208351879) (lf 1585320401323098144) (lf 11208351879) (lf 11208351879)) (node (lf 1368103) (lf 1693419988130267192) (lf 1368103) (lf 1368103)) (node (lf 1531963) (lf 16107372568) (lf 1531963) (lf 1531963)) (node (lf 132506252353681) (lf 138552827412566) (lf 132506252353681) (lf 132506252353681))) (node (node (lf 88520417992845) (lf 1908841) (lf 88520417992845) (lf 88520417992845)) (node (lf 129205167038635) (lf 3547567) (lf 129205167038635) (lf 129205167038635)) (node (lf 139100906021021) (lf 12482723870) (lf 139100906021021) (lf 139100906021021)) (node (lf 1540279456911474758) (lf 128658296356966) (lf 1540279456911474758) (lf 1540279456911474758))) (node (node (lf 1269787) (lf 9298226494919463764140) (lf 1269787) (lf 1269787)) (node (lf 106114751783057) (lf 3318163) (lf 106114751783057) (lf 106114751783057)) (node (lf 1745101) (lf 16912769148) (lf 1745101) (lf 1745101)) (lf 136904298930389)) (node (node (lf 106113677861009) (lf 1666395641519816754) (lf 106113677861009) (lf 106113677861009)) (node (lf 101717107957927) (lf 3375481) (lf 101717107957927) (lf 101717107957927)) (node (lf 13758980237) (lf 102266795671606) (lf 13758980237) (lf 13758980237)) (lf 53332555816989))) (node (node (node (lf 5033517067) (lf 123709823844560) (lf 5033517067) (lf 5033517067)) (node (lf 100617059360903) (lf 136905574121688) (lf 100617059360903) (lf 100617059360903)) (node (lf 103366643826858) (lf 11678220316) (lf 103366643826858) (lf 103366643826858)) (node (lf 120410953392339) (lf 138553095848026) (lf 120410953392339) (lf 120410953392339))) (node (node (lf 12013756563) (lf 9150634525732254580904) (lf 12013756563) (lf 12013756563)) (node (lf 11879686315) (lf 3309867) (lf 11879686315) (lf 11879686315)) (node (lf 483383) (lf 15435874334) (lf 483383) (lf 483383)) (node (lf 118761685926086) (lf 138553901154406) (lf 118761685926086) (lf 118761685926086))) (node (node (lf 120409073868947) (lf 1974447) (lf 120409073868947) (lf 120409073868947)) (node (lf 1466419) (lf 3514795) (lf 1466419) (lf 1466419)) (node (lf 56630687948871) (lf 1425475) (lf 56630687948871) (lf 56630687948871)) (lf 9150593986187708924056)) (node (node (lf 352291) (lf 133605831098546) (lf 352291) (lf 352291)) (node (lf 101167352135830) (lf 3391869) (lf 101167352135830) (lf 101167352135830)) (node (lf 15906611405) (lf 133053390143546) (lf 15906611405) (lf 15906611405)) (lf 123709890977997)))) (node (node (node (node (lf 1335431) (lf 139103322218709) (lf 1335431) (lf 1335431)) (node (lf 1417379) (lf 139104933028021) (lf 1417379) (lf 1417379)) (node (lf 106115288719529) (lf 16107307024) (lf 106115288719529) (lf 106115288719529)) (node (lf 14027448523) (lf 16107814990) (lf 14027448523) (lf 14027448523))) (node (node (lf 918820095555379338) (lf 1053968771944571042) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 12416589993) (lf 1711436585662906428) (lf 12416589993) (lf 12416589993)) (node (lf 68723570860061) (lf 126454307012636) (lf 68723570860061) (lf 68723570860061)) (node (lf 1089990970819895442) (lf 133055940280416) (lf 1089990970819895442) (lf 1089990970819895442))) (node (node (lf 47830836387863) (lf 139104396091627) (lf 47830836387863) (lf 47830836387863)) (node (lf 97318524510375) (lf 3408215) (lf 97318524510375) (lf 97318524510375)) (node (lf 106115288670369) (lf 16912449566) (lf 106115288670369) (lf 106115288670369)) (node (lf 66526963769431) (lf 16913399932) (lf 66526963769431) (lf 66526963769431))) (node (node (lf 10551681742394114621454) (lf 1695919) (lf 10551681742394114621454) (lf 10551681742394114621454)) (node (lf 8929061900174174208146) (lf 3482023) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 15638143177) (lf 1876142) (lf 15638143177) (lf 15638143177)) (lf 121510733439131))) (node (node (node (lf 89070240874630) (lf 8265136760400524181660) (lf 89070240874630) (lf 89070240874630)) (node (lf 1482925) (lf 9298262528114529304756) (lf 1482925) (lf 1482925)) (node (lf 106115288604825) (lf 117657945423896) (lf 106115288604825) (lf 106115288604825)) (node (lf 132506252353743) (lf 16107880534) (lf 132506252353743) (lf 132506252353743))) (node (node (lf 96216999387271) (lf 2007269) (lf 96216999387271) (lf 96216999387271)) (node (lf 10994520700901422022666) (lf 139104597278908) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 139101174472891) (lf 1335326) (lf 139101174472891) (lf 139101174472891)) (node (lf 14832836821) (lf 16242221170) (lf 14832836821) (lf 14832836821))) (node (node (lf 118209782145159) (lf 139104127393965) (lf 118209782145159) (lf 118209782145159)) (node (lf 106114751783085) (lf 3391835) (lf 106114751783085) (lf 106114751783085)) (node (lf 106115221553312) (lf 1966243) (lf 106115221553312) (lf 106115221553312)) (lf 123709622509781)) (node (node (lf 53328528777233) (lf 132507057856689) (lf 53328528777233) (lf 53328528777233)) (node (lf 12685090997) (lf 3473779) (lf 12685090997) (lf 12685090997)) (node (lf 120410282221707) (lf 16241770610) (lf 120410282221707) (lf 120410282221707)) (lf 120410617757850))) (node (node (node (lf 13355835527) (lf 1585320401323032608) (lf 13355835527) (lf 13355835527)) (node (lf 100617059377319) (lf 1693419988130136120) (lf 100617059377319) (lf 100617059377319)) (node (lf 103916399648939) (lf 136349643374616) (lf 103916399648939) (lf 103916399648939)) (node (lf 8855378520966094717072) (lf 123159932829786) (lf 8855378520966094717072) (lf 8855378520966094717072))) (node (node (lf 10403111059) (lf 136905372803303) (lf 10403111059) (lf 10403111059)) (node (lf 102816082649227) (lf 3383707) (lf 102816082649227) (lf 102816082649227)) (node (lf 139101174472877) (lf 13825064990) (lf 139101174472877) (lf 139101174472877)) (node (lf 1540279456911474710) (lf 16108011622) (lf 1540279456911474710) (lf 1540279456911474710))) (node (node (lf 50029859676187) (lf 1974507) (lf 50029859676187) (lf 50029859676187)) (node (lf 132504104607919) (lf 3375457) (lf 132504104607919) (lf 132504104607919)) (node (lf 1876181) (lf 12215238710) (lf 1876181) (lf 1876181)) (lf 123709622493337)) (node (node (lf 123708011454617) (lf 1666395641519685682) (lf 123708011454617) (lf 123708011454617)) (node (lf 101717107957911) (lf 3424633) (lf 101717107957911) (lf 101717107957911)) (node (lf 14832771277) (lf 15369420854) (lf 14832771277) (lf 14832771277)) (lf 68725718605853))) (node (node (node (lf 10403045515) (lf 123709823844512) (lf 10403045515) (lf 10403045515)) (node (lf 127005875364007) (lf 136905574121656) (lf 127005875364007) (lf 127005875364007)) (node (lf 103366643826842) (lf 102265050841116) (lf 103366643826842) (lf 103366643826842)) (node (lf 133605361377491) (lf 15369764960) (lf 133605361377491) (lf 133605361377491))) (node (node (lf 14161240211) (lf 1630362445917470794) (lf 14161240211) (lf 14161240211)) (node (lf 12684992683) (lf 3359055) (lf 12684992683) (lf 12684992683)) (node (lf 483359) (lf 15704342558) (lf 483359) (lf 483359)) (node (lf 118761685926038) (lf 16108044394) (lf 118761685926038) (lf 118761685926038))) (node (node (lf 120409073868939) (lf 1925327) (lf 120409073868939) (lf 120409073868939)) (node (lf 102816619602099) (lf 3359079) (lf 102816619602099) (lf 102816619602099)) (node (lf 1035941177416278150) (lf 13825851470) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 1558296054712647754)) (node (node (lf 1368227) (lf 2007157) (lf 1368227) (lf 1368227)) (node (lf 101167352037526) (lf 3416479) (lf 101167352037526) (lf 101167352037526)) (node (lf 1504246261309063238) (lf 136351925076026) (lf 1504246261309063238) (lf 1504246261309063238)) (lf 139103322218715)))))
set_option maxRecDepth 65536 in
private def p1337619 : Prog := (q (q (q (q (q (q (q (q (w 0xb7a0b2c16502b1 0x73418a42df8602 0xbda18ac3c5074a 0xbe416d43cd85f2) (w 0xf3e10c82f785ee 0x28c07e43d1852e 0xad615a82ba87a7 0xb6215dc0f10521)) (q (w 0xbea1eac2fd05fe 0xb9c16243d7856e 0xf6606d814e858b 0xb3209ec13d0669) (w 0xcd616b82cd8602 0x3a1edc355001d 0x81c0ac434d869a 0xbe4164420b8416))) (q (q (w 0xae60dc82b90593 0xb0a1a5c34b001d 0x80c0ac43dd8592 0xbf617f82fc8407) (w 0xab215cc2b900cd 0x24a1efc22d045e 0x6e21aac3b306aa 0x35c0a441b98592)) (q (w 0xafe18082be81af 0xb1e16382ff059d 0xb3e198813f06b1 0xd6e198813b06b5) (w 0xcfa1a4c349001d 0x2821f0c343044a 0x37c08e40a180fe 0x8bc14f43e38252)))) (q (q (q (w 0x7dc1cb43e58456 0xb8a191c3230756 0xbe417642e38602 0xbe618082e885db) (w 0x952180c3d705d1 0xa041a24255845a 0xbae17f82ea87af 0xd1a17fc2f905e9)) (q (w 0x80410143d787ae 0xb9617382e48407 0xac415580f30519 0xf9e0d681a485cf) (w 0xac21f4c1070291 0x63c10e43eb8366 0x2b6056812287db 0x2820b0c16102bd))) (q (q (w 0x7440ac43d387a6 0x7640ac41d1839e 0xa5c17f827683b3 0xadc174827285ff) (w 0xa84055823a856f 0xf4c08040ab853a 0xc26184800e85d3 0xf4e1328261044d)) (q (w 0xfbe15480f30521 0x4821f8c19302b1 0x6c415543f38256 0xfd60c8826b02b2) (w 0x89a1fbc25b06bd 0xabc1b942278452 0xfee071827c87f3 0x7ac0f4802502e1))))) (q (q (q (q (w 0x3b413c828c804b 0x7660ea81d887fb 0x78a1f8c19107e1 0x4721ffc16b00ae) (w 0xa62200c0ed01e6 0xc721e7c1cd079e 0x7cc0fa8373026a 0xfe60f881f307f2)) (q (w 0x6fa201c0570661 0xd6200dc1bd0036 0x49e0928127023a 0x6f21acc0db0291) (w 0x2aa00dc01b02be 0x64050440583a6 0xd5a203c0fb01fa 0x1026167814101c6))) (q (q (w 0xdb2055c1ad0155 0x5e410e440b84ae 0x764055417982fa 0x50419840ab82b2) (w 0xb6c16481b683b3 0xb6e08380fa8593 0xa72206c2370539 0x7641ab440f835a)) (q (w 0x8ee052823a83b3 0xac19843578546 0x74c00d44118606 0xb4e16e82d28827) (w 0xd6a0f7c05f03dd 0x102419842dd80ee 0x10560ae817e8813 0xc0a20bc07906b5)))) (q (q (q (w 0x6240ca81830056 0x89e04282268833 0xa32073c08301cd 0x8bc147428d845e) (w 0x39604180e4851f 0xa2a05cc0810171 0x8bc15d428b845e 0xa4611782908577)) (q (w 0x942129c22d04a5 0x8ac11e422d845a 0x21604283d28457 0xfba11ec22f07f9) (w 0x1f405742518366 0x86e10d83f4815f 0x616a82b30001 0x3a03fc07f001d))) (q (q (w 0x20c00740818102 0x21e043800e8107 0x3a159c32f001d 0xd3c00742d586a2) (w 0xc6e18d800e865f 0x24a007c353001d 0x2c0494007800e 0x3600680928017)) (q (w 0x8f2042c2290109 0x8bc1284093835a 0x64e0c9821a8453 0x86e1af816b0829) (w 0x8be113840904f9 0x102413d423d8816 0x89c11e81ad04a3 0xd3e1b381590816)))))) (q (q (q (q (q (w 0x86e0c4818f0435 0x946205822704a1 0xd4600580070105 0x6360c8818d04d1) (w 0x23c0c8c0230171 0x8a4148811f023a 0xec17442298416 0x100c18e4269800a)) (q (w 0x47c011806085d3 0xbec1538125024e 0x9a417481e1059a 0x834105831d06e6) (w 0xb3c0ec821d03e2 0x66413f836306ce 0x94411e818d04f2 0xb3a093c40b069e))) (q (q (w 0x47a105c3670452 0x50c039800300c2 0x3c405181130142 0x76c0dd80fd0202) (w 0xb3c0ec82dd04d2 0x2e2051c20b0442 0xfc091811f017e 0x68c16780bf8012)) (q (w 0x63409380a303a6 0x9e41a781550816 0x142051c251047a 0xa6c07d80fd0032) (w 0x8740ec82dd03b6 0x102413d818d0442 0x7f40aa840b044e 0x28c0d0819f069e)))) (q (q (q (w 0x612051c40b045e 0x6b413e40f187ba 0x9641b6410184f6 0x65420881808227) (w 0x7dc1ff41238312 0x340038348824f 0x1540f241858016 0x65609782b0831b)) (q (w 0x136026804f0691 0xb0a051c1130145 0x86c0cfc27305da 0x66c12b836b044a) (w 0x28c1b7801b06c2 0x6ac0d7818f06d2 0xdcc051836f0502 0xd8c1b8836d040e))) (q (q (w 0x6861b3815903f6 0xd8412b821b06d5 0x68e0c783690036 0x11c0f082c7036d) (w 0x6a0dbc19b0396 0x15c0db836104b6 0x6ac03b83310616 0xc7411180a306de)) (q (w 0x7c40fd83630412 0x5640d7837106da 0x44c1ad81a106ce 0x77c16982e08227) (w 0x8940b5815d0462 0x95c12d836b06be 0x96c20941a18336 0xa7411a81a106c2))))) (q (q (q (q (w 0x6ac0f880a306de 0x10341b481fb06c6 0x5640d981af06da 0x6da089c11306ce) (w 0x6b415741a180ae 0x76e089821e83a7 0x67a0efc2eb04e5 0xdcc10d82250502)) (q (w 0x9640c9836b06d2 0x66c1b3822104ae 0x73c051836f06c2 0x44c1b3815903b6) (w 0x6820c9c36d06e2 0x1cc18e833103ee 0x67e16e830b06b6 0x57410d83dd0369))) (q (q (w 0x95c12c836b06d2 0xb7418581cb043a 0x6860cd83ed06be 0x9cc17782c50245) (w 0x6b415583730502 0x6c0b582250332 0x964135836b06d2 0xd7c051836f04ae)) (q (w 0xcc2091c21d07da 0x48c1b041e18832 0x44c1b381590342 0xb2a091c0a306de) (w 0x8940da823f05ca 0x6860cd816b02ba 0xdac12c836907ee 0xdcc1558245048e)))) (q (q (q (w 0x28c1b78113033e 0x73c1b081b1038a 0x64c1b381590246 0x6a091c37106da) (w 0x11c0dc4193833a 0x5a40bf83310586 0xb140f0416983d2 0x5a40cc81b50596)) (q (w 0x64c1b081cb02ba 0xd7c16e81890616 0xda41f6821f043a 0x5740b4417f84b2) (w 0x8840c4818f06be 0xae20b4c25906d2 0x11c1fb815d0056 0x1a420b83030662))) (q (q (w 0x7ac185805502d2 0x73c0d481d706c2 0x9641b4817f038a 0x44c1b3815906da) (w 0x48e091836306e2 0x5a606c812b0299 0x56409181d503b5 0x95c0cb417f86ce)) (q (w 0x44c12f818f843a 0x105c1b3815903aa 0x77a0c9c12302fe 0x68c1b082c10336) (w 0x89413f81ad0826 0x9641368369053a 0x28c1b7821d032e 0x105c1b3815903aa))))))) (q (q (q (q (q (q (w 0x28c1f6836c8147 0xd9c0ac81d50226 0xdac1b1817f0246 0x9b420740a38326) (w 0x8740c78197004a 0x2ac0f4418f83aa 0x63c1f68263030e 0x44c20b80a3043a)) (q (w 0xd9c0ac812303aa 0x4b416740a382fe 0x44e1b381848157 0x69a091c259044d) (w 0xee0e081bd0076 0x89a0acc28504f5 0x8520bfc25904ae 0x4820c2c2a707aa))) (q (q (w 0xb2410a4187825e 0x7b401f81a4831f 0x65e0ae81b48327 0x7b205fc041017d) (w 0x694004803f02e2 0x38c07d4171804a 0x67e0858148833b 0x5960d7817702c9)) (q (w 0x3920bbc19303d1 0x39608e8121007a 0x44a0c9c0f3051d 0x55405141a3850e) (w 0x66c0cb40a382a6 0x5f40b981e8832f 0x6a612582ac82e7 0x5da0d7c12b0291)))) (q (q (q (w 0x8dc050416d82da 0xa0415341778472 0x6e617b8214836b 0x94a0e0c0db0225) (w 0x3640e041cf82aa 0x10602081a48383 0xdba0eac0c30559 0x6c414741d78812)) (q (w 0x6120efc29f03b7 0x762037c1f900de 0x2dc09041858212 0x34005834a83c3) (w 0x65a0f2c00706ee 0x792078c15d01e2 0xf408e419786ee 0x80c0f5403d8242))) (q (q (w 0x20e01c808283cb 0xec20fdc3cd0529 0xaa40c9420387ca 0x6fc00b8160840f) (w 0x7740df40178386 0x6940d581ec82c3 0x7c40f641bf83de 0x7b606182528387)) (q (w 0x54c10081d303c9 0x796112827483a7 0x8420f7c15d0305 0x80610e822300ca) (w 0x605780010579 0xebc005800705a9 0x6640c6811e815f 0xd420c6c3fb01c6))))) (q (q (q (q (w 0x32104c0d1019e 0x1c159420b8676 0x504105833b0016 0x4f41994197832e) (w 0x82e12e8340827b 0x82c0a0825d06f1 0x44a10dc109041b 0x86c0c2421f8256)) (q (w 0x50409f8374830b 0x6ac0d3413d827a 0x82c1ad414183ce 0xe0a105c1850357) (w 0x4ec10dc35b04ba 0xaea0c2c1850416 0xa5a105c27b0202 0xfac14641b98372))) (q (q (w 0x62c1c342218516 0x7cc0fa832c8447 0xc34036831e83eb 0x5540d381608453) (w 0x7e41ce416182a2 0xbfa0d3c1f50642 0xab20e2c199038a 0x4a410f41f58506)) (q (w 0x8be094814a843f 0xc8a0bec17d04a5 0x4440a741a7834e 0x83610681d8847b) (w 0x5f6156817d055d 0x34c04c802f0199 0xa840b3823a8133 0x54c1ab40d3853e)))) (q (q (q (w 0x8ee069828f0362 0xcc2123c12f0291 0x964115425184ba 0x444123422b84e2) (w 0x97e1f8821c84a7 0x762131c25d06b5 0x3a606f80e901ae 0x6ba134c05b03d5)) (q (w 0x42c151426d8216 0x71c0e5831084f3 0xc5c0e483a88397 0x73418741c98396) (w 0x7260e483930716 0x6e0de81630035 0x58e06781370291 0x3fc07d803901cd))) (q (q (w 0x6ce0d9820681cf 0xd420a0c03f0281 0x1f400041cb801a 0x1f60ab81d28003) (w 0x3a2069c3e501a5 0xa4413d40e981d6 0x62c1af40eb8202 0x97412d830306ca)) (q (w 0x55e08281488203 0x44a0e9c25d059d 0x3fa103c107020a 0x4540e9427b8026) (w 0x9f604f80d2822b 0xd02141c1bb00a1 0x52a08ac13f022a 0x34007413f840e)))))) (q (q (q (q (q (w 0xa161d880070016 0xa1e1c882810729 0x9b20c5c18b079d 0x6c40c9426d81b2) (w 0x8e40cf8279053e 0x38c0e580db04a6 0x9b408583e501d2 0x64e12e82cf03b2)) (q (w 0x95c1fd80bf0505 0x6c4029828f02fe 0x91c0a78279053e 0x2fe0cf81290216) (w 0x36c050c2590141 0x3ec00c8177017e 0xb3c085819301fa 0x47a05fc25d03b2))) (q (q (w 0x4a404783e30322 0x3ec00c80a082ef 0xb3c074808b01fa 0x28612e81d9020a) (w 0x6e408181c10291 0xdcc1fc81cd0502 0xc2c1b8836306ca 0x974167828b06de)) (q (w 0xfa2074c0a1017e 0x12c07e419181b6 0x28412e81c08327 0x53c0b48206833f) (w 0x67c12e81d9059e 0x97410381d88363 0xab40c680e88383 0xf4416b827f059a)))) (q (q (q (w 0xb3c0c4826b0432 0x40c034825d03b2 0x5fc0d88143030a 0x83c17380e88313) (w 0xc0c1668071031a 0x54c14c818b05ea 0x9c4115823502a2 0x50c081806903b2)) (q (w 0x7340c4817f0122 0x5ac1b281850616 0x95c1b5825b06be 0xb3c0cf81b10382) (w 0x2fc12e837106c6 0x47407180e882a7 0x7640a980c10496 0x7040a1818500d2))) (q (q (w 0x3a612e82cf0362 0x7dc0e881b706c1 0x4741b9820103ae 0x304125824d07e6) (w 0x15c04880a307e2 0x9fc0fd415386c6 0x8441ff82ad05a2 0x5440b3821d03e2)) (q (w 0x54c138822b046a 0x1cc051831d07e2 0xc2c12d835f01d2 0xb3c1b8836b06c6) (w 0x95c0cf80bf04ba 0x6c40a181850206 0x82a074c1c10122 0x3a4128415381c6))))) (q (q (q (q (w 0x3a40d7811281d3 0x67c050825d059e 0xb3409383f681d3 0x7dc14082a705f6) (w 0x3ac04d822682ff 0x75c0c5c19d0313 0xdcc18e817f06de 0x41c1b8836b06c6)) (q (w 0x62e071818a82ff 0x78c12180550159 0xcdc13a816b01ba 0x26c19e825b07c2) (w 0xcf2056c343067e 0x37413a83e104b2 0xbec17c81d901f6 0x7dc1a183d7054e))) (q (q (w 0x2b41a383190672 0xbec16682e305f2 0x62c1a183d7054e 0xce41a3831903ee) (w 0x91c09280ab02fe 0x95c07481070292 0x2fc12e81d9059e 0x692056c19f0142)) (q (w 0x28c0f5825f0376 0xa9c0f881f906ca 0x46413a82f905f6 0x3ec07f80dd01c2) (w 0xa04112836f024a 0xdcc18e836f06d2 0x2fc0ec837106d6 0x2ac1678247015a)))) (q (q (q (w 0x23412e819f0292 0xadc17d40e984b2 0x9540b982a50332 0x5940f5417f848a) (w 0x3f402681bd00be 0x57406e819906c2 0x8cc13a827302b6 0xfc2026c2df05f2)) (q (w 0xa9c0fc83650146 0x5fc138804d05f6 0xda41af8281044a 0xdac1b9831d06de) (w 0x29404d825b06e2 0x2fc0ec80e9012a 0xb3c0d78247015a 0x67c0a480ab024a))) (q (q (w 0x13612b808d04ba 0x76402682570315 0xb3c12380a1017e 0x6bc089825d033e) (w 0x67c050825d059e 0x92c11081a8809b 0x66400d8360811b 0xbe4118827302ba)) (q (w 0xa0414a82f505be 0xdcc0a9836f044a 0x8d40b3821d03fe 0xd7c138822b06d6) (w 0xfc412b822706d2 0x67c051825904b6 0x24408182cf015a 0x76402681070382)))))))) (q (q (q (q (q (q (q (w 0x6e05f825d06e2 0x47410580b50245 0x1c4080409181c6 0xf440dc81f9063a) (w 0xdcc048836f0502 0x50c0818069059e 0x7340ec81c10362 0x2fc1b8801b06ca)) (q (w 0x1340c2825d0616 0x7c413f81b88123 0x73404882b10352 0x40c034801b06ca) (w 0xdc40e081b10286 0x61412e830b017e 0x7e40dc401b809a 0x740004091839a))) (q (q (w 0x19c120823f008a 0xbcc17782b505ca 0xd7c112802b04ea 0xc0c12c825b06d2) (w 0x44048836500f2 0x75c1a4831d0502 0x15402d805f01ba 0x47401e836b06e6)) (q (w 0x304124824b07e6 0xdc4185801b048a 0x70405d833106ba 0x13408181850286) (w 0x2fc0d88069015a 0x608a825d059e 0x460bc81c502e5 0x54a00dc00106d9)))) (q (q (q (w 0xeca00ec10b010a 0x1161d883af0502 0x3c1ed8281015d 0x114003800b001a) (w 0x8b401380c4801f 0x11605883f2804f 0x334026c0f50239 0xf1204ac01f00ab)) (q (w 0xf0c08580010502 0xf1c00d801d0002 0x7140f4409b8002 0x3140bd8175043a) (w 0x41e281fd0022 0x2c408e80dd019e 0x98401383c30256 0x4019800500c2))) (q (q (w 0x26c00e810b0206 0x2c4022809500aa 0x33c0a6807900e6 0x6c133812b0036) (w 0x2c006832e8023 0x4400dc3ad000e 0x460008105020e 0x1fa00ec0df0395)) (q (w 0x33c0d74027801a 0x1fe0d6828e808b 0xf0a04ac30104ed 0xe6a04dc3c70502) (w 0x522050c32b03ee 0x4a41f180a3818e 0x4440688148814b 0x65c05880e48157))))) (q (q (q (q (w 0x472056c1d9027a 0x16408d40af81c6 0x8841564059825a 0x24c0a082ae816b) (w 0x6ac00083408127 0x2d40e7828c8177 0x5413d40bf82fa 0x396070811c802b)) (q (w 0x2d2074c00104c5 0x9e2061c0bf0186 0x53a080c23903be 0x47a03bc10f00ee) (w 0x34184410f8262 0xc4c00383130016 0xf6058803c8237 0x48e00680070101))) (q (q (w 0x524156826f053d 0x3641ac80d70346 0x97408940d78292 0x35c09781d281b3) (w 0xe140b5839681af 0x43412580d88227 0x47209ec0d70222 0x43406c4141825e)) (q (w 0x2b206cc0d70222 0x35c088810b021a 0x4f406c813703ea 0x34003834c815b) (w 0x2ea06bc39f0016 0x5ac1da40d98276 0x4360c1818102ba 0x2ce09580b3015d)))) (q (q (q (w 0x5b2088c237053d 0x8ea09bc15503fa 0x92069c0d301da 0x2540da40ed835a) (w 0x38c1d382810336 0x88c183409581ba 0x48e00581228277 0x4f61e381f30731)) (q (w 0x15e19480570731 0x101a0a1c2370545 0x14030415b803a 0x3418d415d8006) (w 0x72a006c00b000e 0x4bc1ef80bf01b6 0x740918140817f 0xc5410a40db87be))) (q (q (w 0x41c1ec41658426 0xe4c14382a682d7 0x80c0e5416d872a 0x47c03e804082eb) (w 0x10602d820504d2 0x1f6045818905b5 0x42c1f2826d02b5 0x5de06f817682b7)) (q (w 0x6a0b0c1610459 0x22c080417981be 0x79c0ae4101820e 0x1c013415d80ca) (w 0x7540be40078016 0xa3412780ec8017 0x202013c2af0562 0xfc0ca814d02ba)))))) (q (q (q (q (q (w 0xfec08f80bd0182 0x4bc07180b3015e 0xefc04d81e4807f 0xc9400640b38786) (w 0xa040e3806e801b 0xee41938305071a 0xa04048406f877a 0xe041be837f063e)) (q (w 0x4541148115061a 0x3b60568100817b 0x242046c08f0119 0x4d4020406d80da) (w 0x23e1f280d28083 0x6fa048c1050149 0x2cc1db40a58042 0x30409140b3878a))) (q (q (w 0xe5c08980f081a7 0x41c12340f1870a 0x47c06980c1017e 0x4bc05a83df030e) (w 0x4dc0f68194817f 0x41411740c183fe 0x16607080588203 0x44e09581290509)) (q (w 0xeea091c0d106d9 0xe1c0b681ef00de 0xb5c16c82bf05fa 0xe5a037c13b042e) (w 0xea41d5838b012a 0xcc05281a700de 0xa400a805100ea 0x45c08c8267019a)))) (q (q (q (w 0x3ec07f80e1025a 0x1a41b6809701ce 0x48c0a481250116 0x540284033820e) (w 0x3fc08b8039019a 0x4e41b6809701f6 0x22c019807700e6 0x41c09181490112)) (q (w 0xce132836c802b 0x3c41d04015802a 0xe61c583a70746 0x37c037c0cf0035) (w 0x47406380fa80eb 0x32408e407580ea 0x4541bd407782f2 0x22e06780770113))) (q (q (w 0xe9409e809b0371 0x11c0f9818e812b 0xd1418b839b0336 0xf241d483930796) (w 0x40c08481c9012a 0x54034808b0292 0x5e408f404786da 0x1ec08a837b00b6)) (q (w 0xcba045c0d5019e 0x2dc02e80498092 0x2441f1811f01f2 0x524067801b02f2) (w 0x22c08a836d06f6 0xdb40a48047002a 0x484058801a80bb 0x1ec08a837b00b6))))) (q (q (q (q (w 0x46c036800c8117 0x21a006c00f06aa 0xf402a802d005e 0x40c05e800d0162) (w 0x22c0388109020a 0xe940848147020a 0x21c017807a801f 0x154090805f00b6)) (q (w 0xf1202fc0b1007a 0x54023805d001e 0xdc07c400f86da 0x47c06380b700c2) (w 0x1d40a44047823a 0x3c00a836d0022 0x4ac00d400f8112 0x54044805d8252))) (q (q (w 0x87c167400f801e 0x3e000800e802b 0x6a006c00d01ad 0x52c02280d10252) (w 0x29c037406d829e 0x41400d406f820a 0x17406780d10296 0x1d6007836d01a2)) (q (w 0x5340a7810700b9 0x176044800f00ea 0x5ac12e8015027d 0x540b481d2802b) (w 0x672007c00f00ba 0x54c00ac0eb0122 0x224071836d010a 0x1f4203405d801e)))) (q (q (q (w 0x89c071815304ba 0x3c02e81d304ae 0x6a007c05d04b2 0x34403b405d812e) (w 0xcba03ac045028a 0x25c0668099005a 0x1de0708179022e 0x4a403b805d01f5)) (q (w 0x1d40a4812d00f6 0xdb203bc36d008a 0x70c02b407580ea 0xad417d8067054e) (w 0xac17982f90042 0xe1c05980cd065e 0x46408b8043009e 0x3fc13380dd01c2))) (q (q (w 0xc1c00d809701f6 0x49405d83c70136 0x1d40a48129078a 0x1a403b807900e6) (w 0x1b41b68045001e 0x584062402186da 0x474031805b01ee 0x53403d805907e6)) (q (w 0x17c01d402b8162 0x5440aa815f03ba 0xd401780c5045a 0x2c402a802b0062) (w 0x41c082814d0036 0x3201ac01100de 0x40c01a812b025a 0x360088107020a))))))) (q (q (q (q (q (w 0xe240b2833507fd 0xc4050839b0656 0xac02f805500e2 0xa14035814d0162) (w 0xf2c18b81130782 0x44037800d0752 0x2ec0108105020e 0x52006c36d001e)) (q (w 0x89c006815301c6 0x172006c36d04c2 0x3fc06f836d008a 0x3408481930096) (w 0x40198089001e 0x3601f80b88003 0x23406d825702ed 0x32007c12f0322))) (q (q (w 0x2bc113811f0046 0xdb4007825701c6 0xf8a006c001025e 0x3e09780c30192) (w 0xefc1c381a10731 0x99c1db83c3071e 0x10403282b1048a 0x4bc06a81c900f6)) (q (w 0xdc1f180b70092 0x43c0a3809101f2 0x344067801d0186 0x409783df001a) (w 0x5c40b982b08023 0x1cc02380c103fe 0x3e401b83e70022 0x7408780910512)))) (q (q (q (w 0x33c06880c30016 0x3409783df028e 0x4341cd400b8002 0xb5c1e882bf0726) (w 0x4ec157821904fe 0x1ec01c8065070e 0x724197802f00be 0xa401e810300d2)) (q (w 0x7fc0134011803e 0x99c008807300c2 0x34c01e8055003e 0x41c05a80db017e) (w 0x2c12381570212 0x34000812f07be 0x3dc04980168017 0x2fc069814100aa))) (q (q (w 0x91c0ab8107016a 0x4bc1ef8267001e 0x404061400f84c2 0x4bc007800b029a) (w 0x2e000800d04c2 0x32c05882db01b5 0x38c057822702b2 0x3412e800b04c2)) (q (w 0xb3c000c001025e 0x600080888017 0x6000825d0015 0x2e00082590066) (w 0x48408f80e10101 0x5bc0f4400d83c2 0x24028400f804a 0x4cc00d40038006))))) (q (q (q (q (w 0x5606c821a8023 0x5e08881db0285 0x3d400e81630029 0x32c04b83ad023a) (w 0x8409880108043 0x3bc07e4011812e 0x25c1d6801d0036 0x9609580148043)) (q (w 0x27400640218042 0x28c072400d8042 0x41401e801a804f 0x3f2014c097004e) (w 0x2bc026800b011e 0x54014832f0046 0x2740088021001a 0x2a006c0ff013e))) (q (q (w 0x3600680150216 0x4600d81070029 0x4600881050029 0x4405880250239) (w 0x52008c00d01ee 0x52000c2650002 0xeb400f80cd0412 0x6a00fc121023a)) (q (w 0x25c13e802701e6 0x34041832f01f6 0x860088001008a 0x82405581170199) (w 0x4c07d80df003a 0x11401080050032 0x4008800d075a 0x49c1cc4005802a)))) (q (q (q (w 0xf1c03f8329001e 0xb4c00a8187025a 0xefc112827505e2 0x1405b83b704c2) (w 0x37c06e83c30682 0x9fc1c380fb0232 0x3e008819d0366 0x14c001840500f5)) (q (w 0xb400a812d047a 0xa7c0b380a9019a 0x99c132800f0542 0x1405b800d075a) (w 0x52001c0110002 0xeb4001801d008a 0x7a001c01101f6 0x1400180b70012))) (q (q (w 0xe00880fb01be 0x11413e84010035 0x2dc0018097002a 0x60088001000a) (w 0x98a001c0ed02b5 0xc1ad4005815a 0x37c0718005002e 0x4001c0f704ba)) (q (w 0x4001836c8003 0x3ea000c0fb01fe 0xa4c1018175000e 0x25c048800b0216) (w 0x224000836d008a 0x834074800b0216 0x2a 0x0))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1337619 : (runProg 5 (evenMask 217) (s1337619,get4 s1337619 0) p1337619).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h23 h31 h56 h59 h61 h79 h95 h97 h119 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u98 := Z1713
  have u55 := (R u119 Z2806 119)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u125 := (R u127 (R u119 Z3254 119) 127)
  have u123 := (R u127 (R u119 Z3257 119) 127)
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s1337619 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z2361,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,⟨(R u82 (R u65 Z862 65) 82),Z2966,(R u82 (R u65 Z862 65) 82),(R u82 (R u65 Z862 65) 82)⟩,⟨(R (R Z1393 u95 95) u123 123),Z3881,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨(R (R Z1982 u47 47) u55 55),Z4064,(R (R Z1982 u47 47) u55 55),(R (R Z1982 u47 47) u55 55)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z2485 u111 111) u128 128),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z966,(R (R Z3120 u123 123) u128 128),Z966,Z966⟩,⟨(R (R Z1497 u95 95) u125 125),Z3951,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,⟨Z2109,Z4135,Z2109,Z2109⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z2722 u55 55) u61 61),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u82 Z1109 82),Z3682,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R u63 (R u31 Z1572 31) 63),(R (R Z3977 u56 56) u79 79),(R u63 (R u31 Z1572 31) 63),(R u63 (R u31 Z1572 31) 63)⟩,⟨(R (R Z2221 u111 111) u123 123),Z4160,(R (R Z2221 u111 111) u123 123),(R (R Z2221 u111 111) u123 123)⟩⟩,⟨⟨(R Z666 u79 79),(R u127 (R u119 Z2847 119) 127),(R Z666 u79 79),(R Z666 u79 79)⟩,⟨Z1273,Z3791,Z1273,Z1273⟩,⟨(R u98 Z1827 98),(R Z4023 u23 23),(R u98 Z1827 98),(R u98 Z1827 98)⟩,(R (R Z2299 u47 47) u61 61)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z2368,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u82 Z906 82),Z3010,(R u82 Z906 82),(R u82 Z906 82)⟩,⟨Z1426,Z3921,Z1426,Z1426⟩,⟨Z2011,Z4112,Z2011,Z2011⟩⟩,⟨⟨Z300,(R u98 (R u82 Z2577 82) 98),Z300,Z300⟩,⟨(R u82 Z1009 82),Z3222,(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨Z1527,(R Z3957 u56 56),Z1527,Z1527⟩,⟨(R u98 Z2145 98),Z4139,(R u98 Z2145 98),(R u98 Z2145 98)⟩⟩,⟨⟨Z546,Z2783,Z546,Z546⟩,⟨(R u119 Z1159 119),Z3719,(R u119 Z1159 119),(R u119 Z1159 119)⟩,⟨(R (R Z1654 u95 95) u128 128),(R Z3982 u23 23),(R (R Z1654 u95 95) u128 128),(R (R Z1654 u95 95) u128 128)⟩,⟨Z2230,Z4165,Z2230,Z2230⟩⟩,⟨⟨Z777,(R u119 Z2855 119),Z777,Z777⟩,⟨(R u82 Z1316 82),Z3833,(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨Z1852,(R Z4028 u23 23),Z1852,Z1852⟩,(R (R Z2323 u111 111) u125 125)⟩⟩,⟨⟨⟨Z88,Z2380,Z88,Z88⟩,⟨(R u82 Z912 82),Z3017,(R u82 Z912 82),(R u82 Z912 82)⟩,⟨Z1438,Z3931,Z1438,Z1438⟩,⟨Z2051,Z4121,Z2051,Z2051⟩⟩,⟨⟨Z336,(R (R Z2615 u55 55) u59 59),Z336,Z336⟩,⟨Z1051,(R (R Z3227 u125 125) u128 128),Z1051,Z1051⟩,⟨Z1533,(R (R Z3963 u23 23) u79 79),Z1533,Z1533⟩,⟨(R u98 Z2157 98),Z4150,(R u98 Z2157 98),(R u98 Z2157 98)⟩⟩,⟨⟨(R Z560 u79 79),Z2800,(R Z560 u79 79),(R Z560 u79 79)⟩,⟨Z1213,Z3737,Z1213,Z1213⟩,⟨(R u98 Z1735 98),Z4012,(R u98 Z1735 98),(R u98 Z1735 98)⟩,Z2254⟩,⟨⟨Z817,(R Z2911 u128 128),Z817,Z817⟩,⟨(R u82 Z1329 82),Z3840,(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨(R Z1901 u97 97),(R Z4032 u23 23),(R Z1901 u97 97),(R Z1901 u97 97)⟩,Z2329⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z2460 u47 47) u64 64),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z949,(R (R Z3096 u59 59) u64 64),Z949,Z949⟩,⟨Z1479,(R Z3940 u79 79),Z1479,Z1479⟩,⟨Z2064,(R Z4129 u56 56),Z2064,Z2064⟩⟩,⟨⟨(R u65 Z446 65),Z2691,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1072,Z3463,Z1072,Z1072⟩,⟨Z1551,(R Z3971 u79 79),Z1551,Z1551⟩,⟨(R (R Z2195 u47 47) u59 59),Z4155,(R (R Z2195 u47 47) u59 59),(R (R Z2195 u47 47) u59 59)⟩⟩,⟨⟨Z650,(R u127 (R u119 Z2837 119) 127),Z650,Z650⟩,⟨Z1223,Z3759,Z1223,Z1223⟩,⟨(R u98 (R (R Z1745 u66 66) u97 97) 98),(R Z4018 u23 23),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u98 (R (R Z1745 u66 66) u97 97) 98)⟩,Z2266⟩,⟨⟨Z823,Z2948,Z823,Z823⟩,⟨(R Z1388 u95 95),Z3861,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u98 Z1943 98),(R Z4046 u56 56),(R u98 Z1943 98),(R u98 Z1943 98)⟩,Z2345⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z2363,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u82 (R u65 Z864 65) 82),Z2992,(R u82 (R u65 Z864 65) 82),(R u82 (R u65 Z864 65) 82)⟩,⟨Z1394,(R Z3900 u23 23),Z1394,Z1394⟩,⟨(R (R Z1983 u47 47) u55 55),(R Z4075 u56 56),(R (R Z1983 u47 47) u55 55),(R (R Z1983 u47 47) u55 55)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z2486 u111 111) u128 128),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u82 Z998 82),(R (R Z3122 u123 123) u128 128),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R (R Z1499 u95 95) u125 125),Z3952,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨(R Z2112 u97 97),Z4136,(R Z2112 u97 97),(R Z2112 u97 97)⟩⟩,⟨⟨Z512,(R (R Z2726 u55 55) u61 61),Z512,Z512⟩,⟨(R u82 Z1115 82),Z3683,(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨Z1644,(R Z3978 u79 79),Z1644,Z1644⟩,⟨(R (R Z2222 u111 111) u123 123),(R Z4162 u56 56),(R (R Z2222 u111 111) u123 123),(R (R Z2222 u111 111) u123 123)⟩⟩,⟨⟨Z699,(R u127 (R u119 Z2849 119) 127),Z699,Z699⟩,⟨Z1274,Z3801,Z1274,Z1274⟩,⟨(R u98 Z1828 98),(R Z4024 u23 23),(R u98 Z1828 98),(R u98 Z1828 98)⟩,(R (R Z2300 u47 47) u61 61)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z2369,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u82 Z907 82),Z3013,(R u82 Z907 82),(R u82 Z907 82)⟩,⟨Z1427,(R Z3922 u23 23),Z1427,Z1427⟩,⟨Z2020,Z4115,Z2020,Z2020⟩⟩,⟨⟨Z309,(R u98 (R u82 Z2583 82) 98),Z309,Z309⟩,⟨(R u82 Z1011 82),(R (R Z3224 u125 125) u128 128),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨Z1528,Z3959,Z1528,Z1528⟩,⟨(R u98 Z2148 98),Z4140,(R u98 Z2148 98),(R u98 Z2148 98)⟩⟩,⟨⟨Z548,Z2794,Z548,Z548⟩,⟨(R u119 Z1168 119),Z3721,(R u119 Z1168 119),(R u119 Z1168 119)⟩,⟨(R (R Z1655 u95 95) u128 128),Z3984,(R (R Z1655 u95 95) u128 128),(R (R Z1655 u95 95) u128 128)⟩,⟨Z2233,Z4167,Z2233,Z2233⟩⟩,⟨⟨Z784,(R u119 Z2888 119),Z784,Z784⟩,⟨(R u82 Z1319 82),Z3835,(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨Z1866,(R Z4029 u23 23),Z1866,Z1866⟩,(R (R Z2325 u111 111) u125 125)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z2435,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u82 (R Z916 u66 66) 82),Z3071,(R u82 (R Z916 u66 66) 82),(R u82 (R Z916 u66 66) 82)⟩,⟨Z1446,Z3933,Z1446,Z1446⟩,⟨Z2054,Z4122,Z2054,Z2054⟩⟩,⟨⟨(R Z348 u79 79),(R (R Z2620 u55 55) u59 59),(R Z348 u79 79),(R Z348 u79 79)⟩,⟨Z1057,Z3325,Z1057,Z1057⟩,⟨Z1535,(R Z3964 u79 79),Z1535,Z1535⟩,⟨(R u98 Z2160 98),Z4152,(R u98 Z2160 98),(R u98 Z2160 98)⟩⟩,⟨⟨Z598,Z2802,Z598,Z598⟩,⟨Z1214,Z3739,Z1214,Z1214⟩,⟨(R u98 Z1736 98),Z4014,(R u98 Z1736 98),(R u98 Z1736 98)⟩,Z2255⟩,⟨⟨Z819,(R (R Z2933 u59 59) u61 61),Z819,Z819⟩,⟨(R u82 Z1332 82),Z3841,(R u82 Z1332 82),(R u82 Z1332 82)⟩,⟨(R u98 Z1937 98),(R Z4033 u23 23),(R u98 Z1937 98),(R u98 Z1937 98)⟩,Z2332⟩⟩,⟨⟨⟨(R u65 Z129 65),Z2472,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z952,Z3113,Z952,Z952⟩,⟨(R Z1494 u95 95),Z3942,(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨Z2076,Z4131,Z2076,Z2076⟩⟩,⟨⟨(R u65 Z447 65),Z2696,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1076,Z3467,Z1076,Z1076⟩,⟨(R u63 (R u31 Z1563 31) 63),(R Z3974 u79 79),(R u63 (R u31 Z1563 31) 63),(R u63 (R u31 Z1563 31) 63)⟩,⟨Z2200,Z4156,Z2200,Z2200⟩⟩,⟨⟨Z654,(R u127 (R u119 Z2840 119) 127),Z654,Z654⟩,⟨Z1226,Z3760,Z1226,Z1226⟩,⟨Z1746,(R Z4019 u23 23),Z1746,Z1746⟩,Z2273⟩,⟨⟨(R Z825 u79 79),(R (R Z2960 u123 123) u125 125),(R Z825 u79 79),(R Z825 u79 79)⟩,⟨(R (R Z1389 u95 95) u123 123),Z3873,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨(R u98 Z1944 98),(R Z4061 u56 56),(R u98 Z1944 98),(R u98 Z1944 98)⟩,Z2356⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2365,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u82 (R u65 Z866 65) 82),Z2998,(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨Z1421,Z3912,Z1421,Z1421⟩,⟨(R (R Z1984 u47 47) u55 55),Z4105,(R (R Z1984 u47 47) u55 55),(R (R Z1984 u47 47) u55 55)⟩⟩,⟨⟨(R u65 Z238 65),Z2499,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u82 Z1000 82),(R (R Z3199 u61 61) u64 64),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z1500,Z3954,Z1500,Z1500⟩,⟨(R Z2114 u97 97),(R Z4137 u56 56),(R Z2114 u97 97),(R Z2114 u97 97)⟩⟩,⟨⟨Z513,Z2753,Z513,Z513⟩,⟨Z1126,Z3684,Z1126,Z1126⟩,⟨Z1646,(R Z3979 u79 79),Z1646,Z1646⟩,⟨Z2223,(R Z4163 u56 56),Z2223,Z2223⟩⟩,⟨⟨Z701,(R u127 (R u119 Z2850 119) 127),Z701,Z701⟩,⟨Z1285,Z3806,Z1285,Z1285⟩,⟨(R u98 Z1836 98),(R Z4025 u23 23),(R u98 Z1836 98),(R u98 Z1836 98)⟩,(R (R Z2302 u47 47) u61 61)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z2370,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u82 Z909 82),Z3015,(R u82 Z909 82),(R u82 Z909 82)⟩,⟨Z1433,Z3924,Z1433,Z1433⟩,⟨Z2039,Z4118,Z2039,Z2039⟩⟩,⟨⟨Z329,(R u98 (R u82 Z2586 82) 98),Z329,Z329⟩,⟨Z1023,(R (R Z3225 u125 125) u128 128),Z1023,Z1023⟩,⟨Z1529,Z3960,Z1529,Z1529⟩,⟨(R u98 Z2151 98),(R Z4146 u56 56),(R u98 Z2151 98),(R u98 Z2151 98)⟩⟩,⟨⟨Z554,Z2795,Z554,Z554⟩,⟨(R Z1176 u95 95),Z3733,(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R (R Z1656 u95 95) u128 128),Z4000,(R (R Z1656 u95 95) u128 128),(R (R Z1656 u95 95) u128 128)⟩,Z2242⟩,⟨⟨Z790,(R u119 Z2891 119),Z790,Z790⟩,⟨(R u82 Z1323 82),Z3837,(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨Z1880,(R (R Z4030 u23 23) u56 56),Z1880,Z1880⟩,(R (R Z2326 u111 111) u125 125)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z2458 u47 47) u64 64),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z917,(R (R Z3093 u59 59) u64 64),Z917,Z917⟩,⟨Z1447,(R Z3936 u56 56),Z1447,Z1447⟩,⟨Z2057,Z4123,Z2057,Z2057⟩⟩,⟨⟨Z381,Z2647,Z381,Z381⟩,⟨Z1058,Z3339,Z1058,Z1058⟩,⟨Z1536,(R Z3965 u79 79),Z1536,Z1536⟩,⟨(R (R Z2191 u47 47) u59 59),Z4153,(R (R Z2191 u47 47) u59 59),(R (R Z2191 u47 47) u59 59)⟩⟩,⟨⟨Z618,Z2804,Z618,Z618⟩,⟨Z1216,Z3756,Z1216,Z1216⟩,⟨(R u98 Z1739 98),Z4016,(R u98 Z1739 98),(R u98 Z1739 98)⟩,Z2261⟩,⟨⟨Z820,(R (R Z2934 u59 59) u61 61),Z820,Z820⟩,⟨Z1369,Z3858,Z1369,Z1369⟩,⟨(R u98 Z1938 98),Z4034,(R u98 Z1938 98),(R u98 Z1938 98)⟩,Z2333⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z2482 u111 111) u128 128),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z960,(R (R Z3118 u123 123) u128 128),Z960,Z960⟩,⟨(R (R Z1495 u95 95) u125 125),(R Z3943 u23 23),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,⟨Z2091,Z4132,Z2091,Z2091⟩⟩,⟨⟨(R u65 Z449 65),Z2697,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u82 Z1103 82),Z3524,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R u63 (R u31 Z1566 31) 63),(R Z3975 u79 79),(R u63 (R u31 Z1566 31) 63),(R u63 (R u31 Z1566 31) 63)⟩,⟨(R (R Z2217 u111 111) u123 123),Z4157,(R (R Z2217 u111 111) u123 123),(R (R Z2217 u111 111) u123 123)⟩⟩,⟨⟨Z663,(R u127 (R u119 Z2841 119) 127),Z663,Z663⟩,⟨Z1235,Z3763,Z1235,Z1235⟩,⟨Z1763,(R Z4020 u23 23),Z1763,Z1763⟩,Z2275⟩,⟨⟨(R u18 (R u1 Z836 1) 18),(R (R Z2964 u123 123) u125 125),(R u18 (R u1 Z836 1) 18),(R u18 (R u1 Z836 1) 18)⟩,⟨(R (R Z1390 u95 95) u123 123),Z3874,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨(R u98 Z1948 98),Z4062,(R u98 Z1948 98),(R u98 Z1948 98)⟩,Z2357⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2367,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u82 Z902 82),Z3004,(R u82 Z902 82),(R u82 Z902 82)⟩,⟨Z1425,(R Z3914 u56 56),Z1425,Z1425⟩,⟨(R u119 Z1987 119),(R Z4110 u56 56),(R u119 Z1987 119),(R u119 Z1987 119)⟩⟩,⟨⟨(R Z295 u66 66),(R Z2537 u97 97),(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u82 Z1007 82),(R (R Z3200 u61 61) u64 64),(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨Z1510,Z3955,Z1510,Z1510⟩,⟨(R Z2115 u97 97),Z4138,(R Z2115 u97 97),(R Z2115 u97 97)⟩⟩,⟨⟨Z519,Z2781,Z519,Z519⟩,⟨Z1156,Z3718,Z1156,Z1156⟩,⟨Z1649,(R Z3980 u79 79),Z1649,Z1649⟩,⟨Z2229,(R Z4164 u56 56),Z2229,Z2229⟩⟩,⟨⟨(R Z746 u47 47),(R u127 (R u119 Z2852 119) 127),(R Z746 u47 47),(R Z746 u47 47)⟩,⟨Z1286,Z3830,Z1286,Z1286⟩,⟨(R u98 Z1839 98),(R Z4027 u23 23),(R u98 Z1839 98),(R u98 Z1839 98)⟩,Z2309⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z2377,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨(R u82 Z910 82),Z3016,(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1437,Z3929,Z1437,Z1437⟩,⟨Z2045,(R Z4120 u56 56),Z2045,Z2045⟩⟩,⟨⟨Z332,(R u98 (R u82 Z2587 82) 98),Z332,Z332⟩,⟨(R Z1044 u23 23),(R (R Z3226 u125 125) u128 128),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨Z1530,(R Z3962 u79 79),Z1530,Z1530⟩,⟨(R u98 Z2154 98),Z4148,(R u98 Z2154 98),(R u98 Z2154 98)⟩⟩,⟨⟨Z558,Z2799,Z558,Z558⟩,⟨Z1210,Z3735,Z1210,Z1210⟩,⟨(R (R Z1657 u95 95) u128 128),(R Z4010 u56 56),(R (R Z1657 u95 95) u128 128),(R (R Z1657 u95 95) u128 128)⟩,Z2250⟩,⟨⟨Z792,Z2898,Z792,Z792⟩,⟨(R u82 Z1325 82),Z3839,(R u82 Z1325 82),(R u82 Z1325 82)⟩,⟨Z1887,(R Z4031 u23 23),Z1887,Z1887⟩,(R (R Z2328 u111 111) u125 125)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z2459 u47 47) u64 64),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z948,(R (R Z3094 u59 59) u64 64),Z948,Z948⟩,⟨Z1478,Z3938,Z1478,Z1478⟩,⟨Z2060,Z4124,Z2060,Z2060⟩⟩,⟨⟨(R u65 Z443 65),Z2678,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1063,Z3341,Z1063,Z1063⟩,⟨Z1541,(R Z3969 u79 79),Z1541,Z1541⟩,⟨(R (R Z2193 u47 47) u59 59),(R Z4154 u56 56),(R (R Z2193 u47 47) u59 59),(R (R Z2193 u47 47) u59 59)⟩⟩,⟨⟨Z622,(R u127 (R u119 Z2834 119) 127),Z622,Z622⟩,⟨Z1217,Z3758,Z1217,Z1217⟩,⟨(R u98 Z1742 98),(R Z4017 u23 23),(R u98 Z1742 98),(R u98 Z1742 98)⟩,Z2262⟩,⟨⟨Z822,(R (R Z2935 u59 59) u61 61),Z822,Z822⟩,⟨Z1370,Z3860,Z1370,Z1370⟩,⟨(R u98 Z1942 98),Z4043,(R u98 Z1942 98),(R u98 Z1942 98)⟩,Z2339⟩⟩,⟨⟨⟨(R u65 Z231 65),(R (R Z2484 u111 111) u128 128),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z961,(R (R Z3119 u123 123) u128 128),Z961,Z961⟩,⟨(R (R Z1496 u95 95) u125 125),Z3945,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,⟨Z2102,Z4134,Z2102,Z2102⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z2721 u55 55) u61 61),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u82 Z1107 82),Z3680,(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨(R u63 (R u31 Z1569 31) 63),(R Z3976 u79 79),(R u63 (R u31 Z1569 31) 63),(R u63 (R u31 Z1569 31) 63)⟩,⟨(R (R Z2219 u111 111) u123 123),(R Z4158 u56 56),(R (R Z2219 u111 111) u123 123),(R (R Z2219 u111 111) u123 123)⟩⟩,⟨⟨Z664,(R u127 (R u119 Z2846 119) 127),Z664,Z664⟩,⟨Z1262,Z3784,Z1262,Z1262⟩,⟨(R Z1795 u97 97),(R Z4022 u23 23),(R Z1795 u97 97),(R Z1795 u97 97)⟩,(R (R Z2297 u47 47) u61 61)⟩,⟨⟨(R u82 (R u65 Z859 65) 82),Z2965,(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨(R (R Z1392 u95 95) u123 123),Z3875,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨(R (R Z1979 u47 47) u55 55),Z4063,(R (R Z1979 u47 47) u55 55),(R (R Z1979 u47 47) u55 55)⟩,Z2358⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1337619 ok1337619)
