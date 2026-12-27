import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2242575 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 102264245534736) (lf 155655) (lf 155655)) (lf 3825606697) (lf 6241755211) (lf 1099011914909499570)) (node (node (lf 96216999387275) (lf 136350046027806) (lf 96216999387275) (lf 96216999387275)) (lf 35737416622097) (lf 1089990970819895442) (lf 114852675792889672658419804)) (node (node (lf 118207768879239) (lf 548928) (lf 118207768879239) (lf 118207768879239)) (lf 101717107957911) (lf 778319) (lf 3408175)) (node (lf 2080595991) (lf 139100905971869) (lf 130307900334283) (lf 3539297))) (node (node (node (lf 10134560903) (lf 95667712540696) (lf 10134560903) (lf 10134560903)) (lf 58827831894059) (lf 12322848423588720623686) (lf 139104664576213)) (node (node (lf 79724190736521) (lf 15435874339) (lf 79724190736521) (lf 79724190736521)) (lf 1466419) (lf 118211594469526) (lf 1056863)) (node (node (lf 101165338640532) (lf 16107044931) (lf 101165338640532) (lf 101165338640532)) (lf 66524816023593) (lf 133056343859362) (lf 3473723)) (node (lf 4362313753) (lf 581699) (lf 68727060930605) (lf 3457387))) (node (node (node (lf 5033287691) (lf 10469269532) (lf 5033287691) (lf 5033287691)) (lf 3288703019) (lf 7583965263) (lf 2039929)) (node (node (lf 5570224147) (lf 119858445107246) (lf 5570224147) (lf 5570224147)) (lf 8929061901273753084066) (lf 104576584825608357357895706) (lf 3195139)) (node (node (lf 87421711769739) (lf 16107880560) (lf 87421711769739) (lf 87421711769739)) (lf 32439015923739) (lf 128108608413863) (lf 3342661)) (node (lf 434217) (lf 127007486173319) (lf 1080994218401956012) (lf 3473779))) (node (node (node (lf 95117487743115) (lf 138548935098396) (lf 95117487743115) (lf 95117487743115)) (lf 1433647) (lf 63228026183699) (lf 136905574121656)) (node (node (lf 117108257235091) (lf 131953610063926) (lf 117108257235091) (lf 117108257235091)) (lf 12416622741) (lf 8389369941) (lf 3293467)) (node (node (lf 8043618172539944263826) (lf 133056342933606) (lf 8043618172539944263826) (lf 8043618172539944263826)) (lf 35738222026797) (lf 108807751488355205353373736) (lf 3342675)) (node (lf 56628540137479) (lf 120410416455883) (lf 65428794531939) (lf 3473789)))) (node (node (node (node (lf 1335431) (lf 14362476560) (lf 1335431) (lf 1335431)) (lf 12416524455) (lf 14832738507) (lf 68727597867123)) (node (node (lf 96217938927759) (lf 12215148598) (lf 96217938927759) (lf 96217938927759)) (lf 62126769446953) (lf 7852466261) (lf 139104664527069)) (node (node (lf 118208171532423) (lf 827456) (lf 118208171532423) (lf 118208171532423)) (lf 12282388631) (lf 6375989279) (lf 3522863)) (node (lf 10671579287) (lf 1532087) (lf 1062978719843958954) (lf 3359079))) (node (node (node (lf 11208351879) (lf 10201096216) (lf 11208351879) (lf 11208351879)) (lf 129204361732267) (lf 114912858300615) (lf 139104933028021)) (node (node (lf 97316510998665) (lf 16107044899) (lf 97316510998665) (lf 97316510998665)) (lf 63225878470707) (lf 5973385241) (lf 1720445434587955294)) (node (node (lf 32437673631771) (lf 14362984526) (lf 32437673631771) (lf 32437673631771)) (lf 101717107974297) (lf 893029) (lf 3309885)) (node (lf 204817) (lf 696393) (lf 139104396091627) (lf 3342701))) (node (node (node (lf 9597722763) (lf 102265050841116) (lf 9597722763) (lf 9597722763)) (lf 7315267629) (lf 7583965257) (lf 66528440295513)) (node (node (lf 10134659219) (lf 131953073193006) (lf 10134659219) (lf 10134659219)) (lf 1482805) (lf 120410684874907) (lf 3326211)) (node (node (lf 102814874558603) (lf 14630559834) (lf 102814874558603) (lf 102814874558603)) (lf 11585104750433446215706) (lf 127558852591782) (lf 3342663)) (node (lf 1482915) (lf 126458200121478) (lf 13577380161132188991568) (lf 3309941))) (node (node (node (lf 95118293082253) (lf 100066161770526) (lf 95118293082253) (lf 95118293082253)) (lf 1360113478899417102) (lf 133605092925651) (lf 8389615723)) (node (node (lf 954862087519248530) (lf 12482773050) (lf 954862087519248530) (lf 954862087519248530)) (lf 16443154581) (lf 139103053766869) (lf 3178789)) (node (node (lf 1286173) (lf 133056611369066) (lf 1286173) (lf 1286173)) (lf 68723570860077) (lf 136905372803241) (lf 3391835)) (node (lf 127005338443943) (lf 120410282221707) (lf 65428660183123) (lf 3383707)))) (node (node (node (node (lf 89070240874630) (lf 131951059927056) (lf 89070240874630) (lf 89070240874630)) (lf 11879653513) (lf 15906513101) (lf 68727597867093)) (node (node (lf 113811198697611) (lf 1335360) (lf 113811198697611) (lf 113811198697611)) (lf 132503030849709) (lf 16443482325) (lf 139104597410012)) (node (node (lf 7896026202252887867526) (lf 16241279040) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 31339772813337) (lf 12987084340327049003088) (lf 3408183)) (node (lf 2080612377) (lf 1499295) (lf 1941613) (lf 3506535))) (node (node (node (lf 13356032135) (lf 10201374744) (lf 13356032135) (lf 13356032135)) (lf 102816082649227) (lf 936862535504150670) (lf 1135041812513849524)) (node (node (lf 936828446616682632) (lf 16644333688) (lf 936828446616682632) (lf 936828446616682632)) (lf 133602945179827) (lf 12691900403601361141784) (lf 8658067521)) (node (node (lf 50029859659795) (lf 131955220676686) (lf 50029859659795) (lf 50029859659795)) (lf 136901614297241) (lf 65427989127239) (lf 3473729)) (node (lf 319523) (lf 1736908) (lf 139104127639725) (lf 3441009))) (node (node (node (lf 10403045515) (lf 14362574876) (lf 10403045515) (lf 10403045515)) (lf 11611234445) (lf 132505178595473) (lf 113643749955258445950943320)) (node (node (lf 10403111059) (lf 102266795671606) (lf 10403111059) (lf 10403111059)) (lf 4094107701) (lf 120960977551514) (lf 3514795)) (node (node (lf 120407194820755) (lf 133055537627226) (lf 120407194820755) (lf 120407194820755)) (lf 103916399648939) (lf 62129454243913) (lf 3408207)) (node (lf 98967590600866) (lf 1663051) (lf 132507057856721) (lf 3424633))) (node (node (node (lf 25840603766799) (lf 113260301500446) (lf 25840603766799) (lf 25840603766799)) (lf 97318524510351) (lf 133604958691475) (lf 8255332443)) (node (node (lf 30238650327047) (lf 119859250413626) (lf 30238650327047) (lf 30238650327047)) (lf 65424767508519) (lf 139103053766813) (lf 3309861)) (node (node (lf 121508719730837) (lf 136355548954736) (lf 121508719730837) (lf 121508719730837)) (lf 68723839311901) (lf 1925227) (lf 3244381)) (node (lf 127005338427527) (lf 129206509461643) (lf 111830139851395168316571698) (lf 3506559)))) (node (node (node (node (lf 4764852231) (lf 85772107743256) (lf 4764852231) (lf 4764852231)) (lf 15637749897) (lf 15906480269) (lf 112434676557187076642734132)) (node (node (lf 6420178585566483398790) (lf 1753251) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 132503030833297) (lf 118211661586583) (lf 1139544861982818492)) (node (node (lf 101715094462613) (lf 1753155) (lf 101715094462613) (lf 101715094462613)) (lf 66524816023607) (lf 106994141352965631956762658) (lf 3211577)) (node (lf 253977) (lf 4362575929) (lf 68726792478797) (lf 3342697))) (node (node (node (lf 92369178402950) (lf 133051108442136) (lf 92369178402950) (lf 92369178402950)) (lf 6862972516324592599178) (lf 1712209) (lf 8121147447)) (node (node (lf 936845489248239752) (lf 11677466670) (lf 936845489248239752) (lf 936845489248239752)) (lf 133603213631667) (lf 51133398212635) (lf 8657969217)) (node (node (lf 50031738707979) (lf 14631485530) (lf 50031738707979) (lf 50031738707979)) (lf 1116994424628740264) (lf 13208400238713586106406) (lf 3195205)) (node (lf 1368227) (lf 12027628456416746422278) (lf 132507057627309) (lf 3539313))) (node (node (node (lf 13624369291) (lf 128653330300956) (lf 13624369291) (lf 13624369291)) (lf 15906250925) (lf 131955422773392) (lf 136905641238713)) (node (node (lf 14161240211) (lf 14362787894) (lf 14161240211) (lf 14161240211)) (lf 12685058227) (lf 6241869901) (lf 3277079)) (node (node (lf 120409073868947) (lf 16107044965) (lf 120409073868947) (lf 120409073868947)) (lf 12550758555) (lf 66528037642313) (lf 3539279)) (node (lf 56628540153895) (lf 50033081278475) (lf 132506990543024) (lf 3219847))) (node (node (node (lf 43432789794823) (lf 126454441230366) (lf 43432789794823) (lf 43432789794823)) (lf 35737416622125) (lf 133605361344659) (lf 8255135803)) (node (node (lf 118207768879251) (lf 131953878499386) (lf 118207768879251) (lf 118207768879251)) (lf 11437512781245968695318) (lf 995415378645057692) (lf 3244331)) (node (node (lf 990895282651873420) (lf 138555109113976) (lf 990895282651873420) (lf 990895282651873420)) (lf 139100906021045) (lf 13355992207901063921738) (lf 3440993)) (node (lf 8486322021408760414342) (lf 1053955576194228362) (lf 133605898215603) (lf 86871082516496))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 9664200720) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 7046832169) (lf 7315497035) (lf 1099011914909499570)) (node (node (lf 113809185431691) (lf 138549069316126) (lf 113809185431691) (lf 113809185431691)) (lf 62126769446959) (lf 1744981) (lf 114852675792889672658419772)) (node (node (lf 118209782161559) (lf 13825065024) (lf 118209782161559) (lf 118209782161559)) (lf 12416639143) (lf 778271) (lf 3440943)) (node (lf 2080595983) (lf 139100905906333) (lf 130307900137643) (lf 3162467))) (node (node (node (lf 11208302727) (lf 100065759117336) (lf 11208302727) (lf 11208302727)) (lf 58827831861259) (lf 12322848423588720623630) (lf 139104664576181)) (node (node (lf 114908697059469) (lf 15436374118) (lf 114908697059469) (lf 114908697059469)) (lf 32439284441139) (lf 14430027926) (lf 1007735)) (node (node (lf 101165338640520) (lf 16241279043) (lf 101165338640520) (lf 101165338640520)) (lf 66524816023577) (lf 133056612294818) (lf 3506491)) (node (lf 237593) (lf 614467) (lf 110016382146554406048989228) (lf 3506539))) (node (node (node (lf 2885902347) (lf 10940022812) (lf 2885902347) (lf 2885902347)) (lf 4094009387) (lf 5436465169) (lf 66528440393833)) (node (node (lf 3422773267) (lf 11677769774) (lf 3422773267) (lf 3422773267)) (lf 8929043885775664726162) (lf 104576584825607806998102042) (lf 3227907)) (node (node (lf 120407194837147) (lf 16242098290) (lf 120407194837147) (lf 120407194837147)) (lf 67623924949035) (lf 127558852821190) (lf 3162439)) (node (lf 10773348927599370633250) (lf 127008023044231) (lf 1135037413930401964) (lf 3506547))) (node (node (node (lf 112709673787531) (lf 10603487262) (lf 112709673787531) (lf 112709673787531)) (lf 26941189349415) (lf 12470404363979179180050) (lf 16712007864)) (node (node (lf 99516339658901) (lf 133053121708086) (lf 99516339658901) (lf 99516339658901)) (lf 16443187381) (lf 8389369933) (lf 3408159)) (node (node (lf 8043618172539944263818) (lf 136354877866086) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 35738222026781) (lf 136905372803303) (lf 3178841)) (node (lf 88858040197222780681601030) (lf 129206509478091) (lf 64329148555347) (lf 3506557)))) (node (node (node (node (lf 1204363) (lf 119856431841296) (lf 1204363) (lf 1204363)) (lf 11342766217) (lf 15906480331) (lf 66528306159701)) (node (node (lf 113810124972175) (lf 12482723875) (lf 113810124972175) (lf 113810124972175)) (lf 62126769446929) (lf 14832804051) (lf 139104664527037)) (node (node (lf 118209782210711) (lf 15435874368) (lf 118209782210711) (lf 118209782210711)) (lf 828762948696850582) (lf 761945) (lf 3326257)) (node (lf 10671579279) (lf 1532079) (lf 129758144315562) (lf 3408231))) (node (node (node (lf 13355835527) (lf 113259898847256) (lf 13355835527) (lf 13355835527)) (lf 102815948431499) (lf 114912858267791) (lf 136905641074869)) (node (node (lf 114908697043081) (lf 16107462768) (lf 114908697043081) (lf 114908697043081)) (lf 63225610002451) (lf 8120901705) (lf 8658067577)) (node (node (lf 50029859676187) (lf 119860592590926) (lf 50029859676187) (lf 50029859676187)) (lf 136901614297269) (lf 958565) (lf 3350935)) (node (lf 532505) (lf 696397) (lf 132507057873101) (lf 3285391))) (node (node (node (lf 10403029131) (lf 10469507100) (lf 10403029131) (lf 10403029131)) (lf 7315365933) (lf 7583965201) (lf 66528306077785)) (node (node (lf 10403094675) (lf 133052584837166) (lf 10403094675) (lf 10403094675)) (lf 3825639475) (lf 120960977617098) (lf 3350935)) (node (node (lf 120407060603019) (lf 126458467762266) (lf 120407060603019) (lf 120407060603019)) (lf 11585104749883086422042) (lf 127008761233574) (lf 3162443)) (node (lf 1417385) (lf 5973286983) (lf 13577380161132188991536) (lf 3342709))) (node (node (node (lf 112710479126669) (lf 102265185058846) (lf 112710479126669) (lf 112710479126669)) (lf 1360113478899384334) (lf 118211795902611) (lf 8389615707)) (node (node (lf 1237015) (lf 12482797626) (lf 1237015) (lf 1237015)) (lf 1499191) (lf 121510733455517) (lf 3195173)) (node (node (lf 86322065875085) (lf 136355146301546) (lf 86322065875085) (lf 86322065875085)) (lf 68723570860061) (lf 131957033582760) (lf 3473755)) (node (lf 127005875314855) (lf 129206375243915) (lf 111830139851395719213367378) (lf 3408255)))) (node (node (node (node (lf 1105927) (lf 133050571571216) (lf 1105927) (lf 1105927)) (lf 15637815465) (lf 14027432077) (lf 68727597867061)) (node (node (lf 113810124955783) (lf 13825064995) (lf 113810124955783) (lf 113810124955783)) (lf 97318524493969) (lf 14832803989) (lf 139104597409980)) (node (node (lf 1253401) (lf 16643981376) (lf 1253401) (lf 1253401)) (lf 66524279136309) (lf 1859683) (lf 3424567)) (node (lf 4362330141) (lf 1433759) (lf 68727060930667) (lf 3539303))) (node (node (node (lf 84122371432583) (lf 126454038577176) (lf 84122371432583) (lf 84122371432583)) (lf 129205167055019) (lf 114363102478478) (lf 1135043461982617780)) (node (node (lf 7674638247921714299016) (lf 16912769148) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 102816485367955) (lf 1794139) (lf 8658034801)) (node (node (lf 32437673615371) (lf 133054732320846) (lf 32437673615371) (lf 32437673615371)) (lf 136901614280857) (lf 65427854876743) (lf 3522881)) (node (lf 352291) (lf 1630279) (lf 130307900154029) (lf 3457393))) (node (node (node (lf 11476787339) (lf 119857237147676) (lf 11476787339) (lf 11476787339)) (lf 15906218155) (lf 132505178579089) (lf 113643749955258445950943288)) (node (node (lf 12013723795) (lf 12214337590) (lf 12013723795) (lf 12013723795)) (lf 7852204085) (lf 120410617757850) (lf 3547567)) (node (node (lf 102815008776331) (lf 136354072559706) (lf 102815008776331) (lf 102815008776331)) (lf 103916399648923) (lf 62129454243881) (lf 3440975)) (node (lf 1368103) (lf 50033081294923) (lf 132507057856689) (lf 3449251))) (node (node (node (lf 43432789811215) (lf 14362591262) (lf 43432789811215) (lf 43432789811215)) (lf 11745452199) (lf 133605361377491) (lf 8255332411)) (node (node (lf 10256524826167014998022) (lf 12483076154) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 65424633258023) (lf 139103053717661) (lf 3326245)) (node (node (lf 846763051944411276) (lf 138554572243056) (lf 846763051944411276) (lf 846763051944411276)) (lf 95507501207548606221221916) (lf 67627280851043) (lf 3318163)) (node (lf 127005875298439) (lf 129207314768011) (lf 134706483716307) (lf 3539327)))) (node (node (node (node (lf 2617434119) (lf 86871619387416) (lf 2617434119) (lf 2617434119)) (lf 1400875) (lf 8707854109071898132620) (lf 139104933028083)) (node (node (lf 7600842263877932630150) (lf 14630469667) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 132503030800529) (lf 14430126278) (lf 1139544861982818492)) (node (node (lf 101715094462601) (lf 14630469699) (lf 101715094462601) (lf 101715094462601)) (lf 31339772715033) (lf 106994141370980030466244642) (lf 3277113)) (node (lf 4362330129) (lf 4362575921) (lf 68726792478765) (lf 3359083))) (node (node (node (lf 1138699) (lf 136349643374616) (lf 1138699) (lf 1138699)) (lf 8633859947400709554314) (lf 5436465229) (lf 7986896999)) (node (node (lf 1204243) (lf 11677491246) (lf 1204243) (lf 1204243)) (lf 133602945163411) (lf 50033349713947) (lf 1056833)) (node (node (lf 85231410240267290920763402) (lf 1753189) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 1531963) (lf 13208400238163494748198) (lf 3227973)) (node (lf 1400995) (lf 12027736542807803314182) (lf 139104127393965) (lf 3359091))) (node (node (node (lf 13624500363) (lf 131951865233436) (lf 13624500363) (lf 13624500363)) (lf 12684992653) (lf 131955422757008) (lf 16712106216)) (node (node (lf 14161436819) (lf 119858981978166) (lf 14161436819) (lf 14161436819)) (lf 12148170901) (lf 8389369947) (lf 3293463)) (node (node (lf 120409073868939) (lf 16241279077) (lf 120409073868939) (lf 120409073868939)) (lf 846779546229620890) (lf 66528037642281) (lf 3162451)) (node (lf 30239724199943) (lf 99739700883462732043010058) (lf 132506722107568) (lf 3375485))) (node (node (node (lf 43433863536647) (lf 128653464518686) (lf 43433863536647) (lf 43433863536647)) (lf 62125695688749) (lf 1089990970954121427) (lf 2072701)) (node (node (lf 87421443301511) (lf 133053390143546) (lf 87421443301511) (lf 87421443301511)) (lf 11437512781245968597014) (lf 1135028616763703452) (lf 3309867)) (node (lf 8117414155484147122316) (lf 103916399599773) (lf 13355992207901063921706) (lf 3473761)) (node (lf 3288670247) (lf 1053962173263995018) (lf 134156727894226) (lf 10939924496))))) (node (node (node (node (node (lf 1138823) (lf 9664225296) (lf 1138823) (lf 1138823)) (lf 7046897705) (lf 7315628109) (lf 133605831098546)) (node (node (lf 87420906365063) (lf 11677319203) (lf 87420906365063) (lf 87420906365063)) (lf 62125695688721) (lf 5973385299) (lf 114852675792889672658288700)) (node (node (lf 118208171532435) (lf 1753152) (lf 118208171532435) (lf 118208171532435)) (lf 12416639127) (lf 6376087631) (lf 3457327)) (node (lf 2080563215) (lf 851282596235411612) (lf 129758144512202) (lf 3309923))) (node (node (node (lf 13355786375) (lf 102264782405656) (lf 13355786375) (lf 13355786375)) (lf 90067113590792198824411146) (lf 12322848423588720590862) (lf 134706483601589)) (node (node (lf 97316511015049) (lf 15704342563) (lf 97316511015049) (lf 97316511015049)) (lf 63225878454323) (lf 118211594469526) (lf 1007711)) (node (node (lf 101165338624136) (lf 16643981379) (lf 101165338624136) (lf 101165338624136)) (lf 94298575369917379513745432) (lf 827491) (lf 3522875)) (node (lf 237585) (lf 680003) (lf 110016824868412175078228012) (lf 3244397))) (node (node (node (lf 5033385995) (lf 95667980976156) (lf 5033385995) (lf 5033385995)) (lf 7315234859) (lf 62127843434513) (lf 66528440393817)) (node (node (lf 5570256915) (lf 126455514972206) (lf 5570256915) (lf 5570256915)) (lf 8929061900174174208146) (lf 121510733439179) (lf 3260675)) (node (node (lf 102814874558611) (lf 16644751480) (lf 102814874558611) (lf 102814874558611)) (lf 11585104750433446281258) (lf 127558852821158) (lf 3211591)) (node (lf 1384611) (lf 117661570228358) (lf 1135039063399170220) (lf 3539315))) (node (node (node (lf 95118293049483) (lf 10940039198) (lf 95118293049483) (lf 95118293049483)) (lf 25841409253391) (lf 12470512450370236071954) (lf 136905574121656)) (node (node (lf 117108525703317) (lf 136351656640566) (lf 117108525703317) (lf 117108525703317)) (lf 12685058197) (lf 8389369885) (lf 3490079)) (node (node (lf 8043618171440365453450) (lf 138553901154406) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 68723839311931) (lf 132506789404841) (lf 3211609)) (node (lf 88859811120682653817520134) (lf 113813212455051) (lf 64329148555315) (lf 3539325)))) (node (node (node (node (lf 1335435) (lf 126453501706256) (lf 1335435) (lf 1335435)) (lf 15637749927) (lf 13758980237) (lf 66528306159669)) (node (node (lf 113811198713999) (lf 12483584058) (lf 113811198713999) (lf 113811198713999)) (lf 91880723694654925561987088) (lf 16443416787) (lf 139104664395965)) (node (node (lf 118209782145159) (lf 15704342592) (lf 118209782145159) (lf 118209782145159)) (lf 1515577) (lf 761937) (lf 3162419)) (node (lf 10671546511) (lf 1532063) (lf 1062978719843958954) (lf 3424615))) (node (node (node (lf 11208417415) (lf 14362542104) (lf 11208417415) (lf 11208417415)) (lf 129205167038635) (lf 113813078204559) (lf 1135043461982863540)) (node (node (lf 114910844559497) (lf 16241279011) (lf 114910844559497) (lf 114910844559497)) (lf 92487031301390908245950482) (lf 5973286937) (lf 8658067569)) (node (node (lf 50031738724379) (lf 126457662455886) (lf 50031738724379) (lf 50031738724379)) (lf 101717107875993) (lf 1892455) (lf 3375425)) (node (lf 532497) (lf 11953940565911115726914) (lf 132507057873069) (lf 3375473))) (node (node (node (lf 11476770955) (lf 10469531676) (lf 11476770955) (lf 11476770955)) (lf 11879686315) (lf 132505178595533) (lf 66528306077753)) (node (node (lf 12013707411) (lf 136351119769646) (lf 12013707411) (lf 12013707411)) (lf 4094074931) (lf 990912328639266970) (lf 3449251)) (node (node (lf 120409073885339) (lf 128657491050586) (lf 120409073885339) (lf 120409073885339)) (lf 12685107379) (lf 1908841) (lf 3244363)) (node (lf 1482921) (lf 7047028807) (lf 13577380161132188794928) (lf 3252619))) (node (node (node (lf 918828892453707914) (lf 10603724830) (lf 918828892453707914) (lf 918828892453707914)) (lf 1360112928808026126) (lf 133605361361107) (lf 8389615675)) (node (node (lf 30238650343447) (lf 113262180548666) (lf 30238650343447) (lf 30238650343447)) (lf 31339772796967) (lf 139103053766861) (lf 3227941)) (node (node (lf 103914386186389) (lf 138554169589866) (lf 103914386186389) (lf 103914386186389)) (lf 68723839311925) (lf 136355080093864) (lf 3490139)) (node (lf 127004935774343) (lf 129207314800843) (lf 111830139851395719213367346) (lf 3441023)))) (node (node (node (node (lf 1543626759) (lf 136349106503696) (lf 1543626759) (lf 1543626759)) (lf 12416524425) (lf 15906611405) (lf 112434528969722038816768052)) (node (node (lf 113811198697607) (lf 13825761358) (lf 113811198697607) (lf 113811198697607)) (lf 132503030849705) (lf 16443416725) (lf 139104597278908)) (node (node (lf 3825410071) (lf 16912449600) (lf 3825410071) (lf 3825410071)) (lf 35737953558569) (lf 63229100089443) (lf 3473719)) (node (lf 253981) (lf 102266796621982) (lf 62129722712141) (lf 3211625))) (node (node (node (lf 92919001391241) (lf 128653061865496) (lf 92919001391241) (lf 92919001391241)) (lf 129204361715851) (lf 114363102445710) (lf 8121147507)) (node (node (lf 936845489248256140) (lf 100067235512366) (lf 936845489248256140) (lf 936845489248256140)) (lf 133603213615283) (lf 51133398278219) (lf 1056889)) (node (node (lf 50031738740763) (lf 136353267253326) (lf 50031738740763) (lf 50031738740763)) (lf 136901614182553) (lf 13208400238713586335814) (lf 3547567)) (node (lf 417827) (lf 56630151028807) (lf 139104396091597) (lf 3482023))) (node (node (node (lf 13624270987) (lf 10469810204) (lf 13624270987) (lf 13624270987)) (lf 12685025453) (lf 131955422773452) (lf 113643749955258445950812216)) (node (node (lf 14161207443) (lf 12214362166) (lf 14161207443) (lf 14161207443)) (lf 7852236853) (lf 1810525) (lf 3383707)) (node (node (lf 120407194820747) (lf 138553095848026) (lf 120407194820747) (lf 120407194820747)) (lf 12550824107) (lf 66527500755017) (lf 3457359)) (node (lf 30239724216359) (lf 58829174317131) (lf 132506990739664) (lf 3539321))) (node (node (node (lf 43433863553039) (lf 119857371365406) (lf 43433863553039) (lf 43433863553039)) (lf 792729753094504590) (lf 120410953375891) (lf 8255266907)) (node (node (lf 87421443301523) (lf 126456320278586) (lf 87421443301523) (lf 87421443301523)) (lf 65424633258007) (lf 139103053652125) (lf 3211559)) (node (node (lf 990878240020267148) (lf 136355683172466) (lf 990878240020267148) (lf 990878240020267148)) (lf 95509714830349899516968988) (lf 59930565173323) (lf 3375457)) (node (lf 6715398561535624495238) (lf 1053962173398221003) (lf 134706483716275) (lf 83572547584016)))) (node (node (node (node (lf 4764917767) (lf 10200834072) (lf 4764917767) (lf 4764917767)) (lf 32438747504683) (lf 1695823) (lf 136905641320661)) (node (node (lf 7600842271574514024582) (lf 14631067738) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 797232803100295312) (lf 118211594469526) (lf 1056891)) (node (node (lf 828746454143238280) (lf 15435874371) (lf 828746454143238280) (lf 828746454143238280)) (lf 66524279136297) (lf 133606435250403) (lf 3359035)) (node (lf 253969) (lf 4362543153) (lf 59930564993069) (lf 3391851))) (node (node (node (lf 1812062219) (lf 138548666662936) (lf 1812062219) (lf 1812062219)) (lf 8633913990596238000266) (lf 62127843434573) (lf 7986896951)) (node (node (lf 1812127763) (lf 113261375242286) (lf 1812127763) (lf 1812127763)) (lf 133603213598867) (lf 104576584825608357357961290) (lf 3162371)) (node (node (lf 85232590831888008332066826) (lf 15436791910) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 33539064487979) (lf 128108608643271) (lf 3260741)) (node (lf 1466531) (lf 127008023109831) (lf 1135039063399416012) (lf 3391859))) (node (node (node (lf 7453250302387237781643) (lf 133051376877596) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 15906349229) (lf 1728595) (lf 136905574121656)) (node (node (lf 7748434236364146507923) (lf 126456051843126) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 16443154611) (lf 6241869853) (lf 3162395)) (node (node (lf 6862900449933387776138) (lf 128658296356966) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 1548349) (lf 108807456308923179341512744) (lf 3277139)) (node (lf 56628540203047) (lf 99740291179273090748661770) (lf 1085497268139327664) (lf 3391869))) (node (node (node (lf 43433863667727) (lf 131951999451166) (lf 43433863667727) (lf 43433863667727)) (lf 35737416622121) (lf 981902380739747986) (lf 68727329366109)) (node (node (lf 100615985504407) (lf 136351925076026) (lf 100615985504407) (lf 100615985504407)) (lf 11437512780695877238806) (lf 1135028616763637916) (lf 3326251)) (node (lf 990895282651824268) (lf 139100906021037) (lf 13355992207901063725098) (lf 3490145)) (node (lf 3825541159) (lf 1053962173398212746) (lf 134156727894194) (lf 95667175669776))))) (node (node (node (node (node (lf 1204359) (lf 113259361976336) (lf 1204359) (lf 1204359)) (lf 11879653543) (lf 14027432139) (lf 2007157)) (node (node (lf 113809185431687) (lf 11678277678) (lf 113809185431687) (lf 113809185431687)) (lf 62126769446957) (lf 7852433491) (lf 114852675792889672121417788)) (node (node (lf 118209782145171) (lf 14630469696) (lf 118209782145171) (lf 118209782145171)) (lf 101717107859607) (lf 6376087583) (lf 3506479)) (node (lf 10551960965571011592206) (lf 1135011022429913260) (lf 129758144512170) (lf 3342691))) (node (node (node (lf 10134610055) (lf 10201071640) (lf 10134610055) (lf 10134610055)) (lf 90068884478223274941366282) (lf 12322848423038629232654) (lf 139104933028053)) (node (node (lf 114908697059465) (lf 15704809578) (lf 114908697059465) (lf 114908697059465)) (lf 32439284424723) (lf 8120901717) (lf 974943)) (node (node (lf 1269787) (lf 16912449603) (lf 1269787) (lf 1269787)) (lf 94300641436780481642561560) (lf 860261) (lf 3244349)) (node (lf 532509) (lf 811075) (lf 110016824881924623227781164) (lf 3309933))) (node (node (node (lf 5033517067) (lf 100066027552796) (lf 5033517067) (lf 5033517067)) (lf 4094042157) (lf 7583965261) (lf 66528440393785)) (node (node (lf 5570453523) (lf 128654538260526) (lf 5570453523) (lf 5570453523)) (lf 8929061901273685835922) (lf 121510733439131) (lf 3293443)) (node (node (lf 120407060603027) (lf 16913186940) (lf 120407060603027) (lf 120407060603027)) (lf 11585104750433446281242) (lf 1044962122311188646) (lf 3293511)) (node (lf 1417379) (lf 126457663250566) (lf 1974385) (lf 3277173))) (node (node (node (lf 112710479093899) (lf 95668115193886) (lf 112710479093899) (lf 112710479093899)) (lf 1360113478899417126) (lf 120410953392339) (lf 8389615731)) (node (node (lf 954862087250813074) (lf 138550679928886) (lf 954862087250813074) (lf 954862087250813074)) (lf 16443220149) (lf 105181121517887267174711324) (lf 3522847)) (node (node (lf 8043618172539877081226) (lf 131957099724906) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 68723570860085) (lf 136904835915945) (lf 3359067)) (node (lf 96218610196615) (lf 129207314784459) (lf 64329148424243) (lf 3359103)))) (node (node (node (node (lf 1335443) (lf 128652524994576) (lf 1335443) (lf 1335443)) (lf 12416589993) (lf 14832771277) (lf 68727329415221)) (node (node (lf 113810124955787) (lf 524323) (lf 113810124955787) (lf 113810124955787)) (lf 97318524526737) (lf 14295916693) (lf 139104127525053)) (node (node (lf 6715326495144419672198) (lf 16107044928) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 35737953558581) (lf 729169) (lf 3309875)) (node (lf 87421510402190) (lf 1499311) (lf 129207784521898) (lf 3457383))) (node (node (node (lf 13355901063) (lf 119856968712216) (lf 13355901063) (lf 13355901063)) (lf 129204227498123) (lf 114363102478534) (lf 1117027414004367540)) (node (node (lf 792713258540826760) (lf 16241680498) (lf 792713258540826760) (lf 792713258540826760)) (lf 92487031319405306755432466) (lf 8120901657) (lf 1056893)) (node (node (lf 32437673615379) (lf 128656685744206) (lf 32437673615379) (lf 32437673615379)) (lf 136901614297257) (lf 57731273482311) (lf 3408193)) (node (lf 1335331) (lf 1745101) (lf 139104127639757) (lf 3408241))) (node (node (node (lf 13624254603) (lf 113260167282716) (lf 13624254603) (lf 13624254603)) (lf 12684992683) (lf 114912858316945) (lf 66528305946681)) (node (node (lf 14161191059) (lf 138550143057966) (lf 14161191059) (lf 14161191059)) (lf 7852171315) (lf 120960977617050) (lf 3482023)) (node (node (lf 102815008776339) (lf 131956025983066) (lf 102815008776339) (lf 102815008776339)) (lf 12685107371) (lf 66528037642343) (lf 3359055)) (node (lf 1482925) (lf 7047159881) (lf 13577380161131920359472) (lf 3375481))) (node (node (node (lf 1171471) (lf 10603749406) (lf 1171471) (lf 1171471)) (lf 11879702699) (lf 120410819158163) (lf 8255332459)) (node (node (lf 30238650327059) (lf 14362820666) (lf 30238650327059) (lf 30238650327059)) (lf 65424767508531) (lf 121510733389981) (lf 3260709)) (node (node (lf 121506572230805) (lf 133057014022256) (lf 121506572230805) (lf 121506572230805)) (lf 68723839311917) (lf 136355549880488) (lf 3539291)) (node (lf 127005875364007) (lf 120410416439435) (lf 111830139851395719213236274) (lf 3473791)))) (node (node (node (node (lf 2617368583) (lf 138548129792016) (lf 2617368583) (lf 2617368583)) (lf 15637881001) (lf 14832738445) (lf 112434676543674628493180980)) (node (node (lf 113811198828687) (lf 1753123) (lf 113811198828687) (lf 113811198828687)) (lf 132503030849681) (lf 1098999269653364884) (lf 139104060407996)) (node (node (lf 84122774184073) (lf 13825065027) (lf 84122774184073) (lf 84122774184073)) (lf 35737953558553) (lf 106993846205060452603936802) (lf 3522871)) (node (lf 4362330137) (lf 35738222010417) (lf 62129722712109) (lf 3309929))) (node (node (node (lf 92368641532038) (lf 131951596797976) (lf 92368641532038) (lf 92368641532038)) (lf 129205167022219) (lf 113813011087502) (lf 8121147495)) (node (node (lf 936845489248256136) (lf 102266258800686) (lf 936845489248256136) (lf 936845489248256136)) (lf 133602810945683) (lf 51133398278171) (lf 1056881)) (node (node (lf 50031738707987) (lf 138552290541646) (lf 50031738707987) (lf 50031738707987)) (lf 833265998702641304) (lf 13208400238713586335782) (lf 3178821)) (node (lf 811043) (lf 56630151012359) (lf 139104396091565) (lf 3506545))) (node (node (node (lf 11476885643) (lf 126454307012636) (lf 11476885643) (lf 11476885643)) (lf 11879686285) (lf 114912791199888) (lf 113643749955258445145505848)) (node (node (lf 12013756563) (lf 113261912113206) (lf 12013756563) (lf 12013756563)) (lf 12416622771) (lf 6241869909) (lf 3162391)) (node (node (lf 120409073901723) (lf 15704342629) (lf 120409073901723) (lf 120409073901723)) (lf 12550824091) (lf 66527500754985) (lf 3490127)) (node (lf 56628003282983) (lf 58829979639883) (lf 132506990739632) (lf 3187075))) (node (node (node (lf 25840603750411) (lf 10604027934) (lf 25840603750411) (lf 25840603750411)) (lf 1450033) (lf 133605092909203) (lf 8255266875)) (node (node (lf 100615582834835) (lf 128655343566906) (lf 100615582834835) (lf 100615582834835)) (lf 11437512781245968695334) (lf 1135028616763703500) (lf 3309863)) (node (node (lf 990895282651873428) (lf 138554706460786) (lf 990895282651873428) (lf 990895282651873428)) (lf 103916399665309) (lf 67627280851019) (lf 3408225)) (node (lf 8486285992611741450374) (lf 981897982156300426) (lf 134706483585203) (lf 85771570872336)))) (node (node (node (node (lf 4765048839) (lf 10939990040) (lf 4765048839) (lf 4765048839)) (lf 32438747488267) (lf 43435743043599) (lf 136905641320629)) (node (node (lf 3288473615) (lf 1335397) (lf 3288473615) (lf 3288473615)) (lf 1080961229026328744) (lf 14430126230) (lf 1056887)) (node (node (lf 84122707067016) (lf 15704342595) (lf 84122707067016) (lf 84122707067016)) (lf 66524279136281) (lf 128658297348258) (lf 3391803)) (node (lf 532511) (lf 11806492703664571351088) (lf 68727060930637) (lf 3441003))) (node (node (node (lf 2885804043) (lf 86871887822876) (lf 2885804043) (lf 2885804043)) (lf 1417261) (lf 5436465225) (lf 7986798647)) (node (node (lf 3422740499) (lf 14362722350) (lf 3422740499) (lf 3422740499)) (lf 6863008549520194945170) (lf 104576584825608357357961242) (lf 3187075)) (node (node (lf 87421711769747) (lf 15705227370) (lf 87421711769747) (lf 87421711769747)) (lf 33539064422427) (lf 128108608643239) (lf 3293509)) (node (lf 1859747) (lf 118211393151111) (lf 1135039063399415980) (lf 3424627))) (node (node (node (lf 86321394720907) (lf 136349911810076) (lf 86321394720907) (lf 86321394720907)) (lf 15906218125) (lf 63228026200147) (lf 16712106168)) (node (node (lf 86321931657363) (lf 128655075131446) (lf 86321931657363) (lf 86321931657363)) (lf 12685090997) (lf 68725718605853) (lf 3244315)) (node (node (lf 8043492070650799079562) (lf 131956831289446) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 35738222026805) (lf 108807751456828358694338600) (lf 3293523)) (node (lf 56628003266567) (lf 99740291233316286277107722) (lf 1990771) (lf 3416479))) (node (node (node (lf 87420906365067) (lf 133051511095326) (lf 87420906365067) (lf 87420906365067)) (lf 62125695688745) (lf 1089988771796639890) (lf 68727329366077)) (node (node (lf 118208171548823) (lf 138550948364346) (lf 118208171548823) (lf 118208171548823)) (lf 12416639155) (lf 778331) (lf 3359023)) (node (lf 1302559) (lf 139100906021021) (lf 13355992207350703931434) (lf 3514795)) (node (lf 7046766631) (lf 1679437) (lf 134156727763122) (lf 100065222246416))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16924bdc4730935 0xa2c45c497d8a52 0xa0c401428b850a 0x1082145c28b0ffa) (w 0x2606220897f8a02 0x260e1d083a70a69 0x26160d881b70a6d 0x14d24c3c3b30935)) (q (w 0x1fa43c449898c6e 0x26360cf887c9317 0x1c0a4c7c19f10f1 0x14ec133878d0fa6) (w 0x2394466863f03ba 0x67c440470392c6 0x264e02980989323 0x1cca4cac44f0865))) (q (q (w 0x1f4c3e847338da6 0x266628e8542932f 0x1de237fc7e90dfd 0x19423e8c7d10fa6) (w 0x1aa24cdc54f0c6e 0x1f9a4cec6d50fce 0x1fa438e499f8fd2 0x21f422587f89343)) (q (w 0x2696367878e9347 0xa0c38149a78a76 0x1f3a381c971119a 0x26a6354899f933e) (w 0x26b631b89ab9336 0x20d24d7c3ed0995 0x8342b749b18356 0x26d601384349367)))) (q (q (q (w 0xefc1d883e50021 0x26e63f487ac936f 0xec24ddc1ad101d 0xf941d849bd889e) (w 0x1b9e36986e6937f 0x1e924e0c21b0b0d 0xeb42d2873b0f9a 0x270e0ee82668b4b)) (q (w 0x1eb24e2c5f30b09 0x1fc435449c78dfe 0x272e08084a29393 0x273633a867711e1) (w 0x23624e7c4ff1271 0x23724e8c9450c72 0x258a4e9c6370c72 0x274e4e988e50c7e))) (q (q (w 0x275627f850310e9 0x21ac4ebc22104d1 0xaf400849d990ce 0x1f5c38649db837a) (w 0x70c15686e90e1b 0x277e18c82f693bb 0x18ca4f0c365073d 0xd9c34149e385c6)) (q (w 0x172a4f2c6ab0c26 0x1e224f3c27f0ab6 0x11341d847899372 0xafa4f5c3c713d3) (w 0x94c34949ed85ae 0x16a42ea49ef849e 0x24541bf88e893e3 0x27d644c801093e7))))) (q (q (q (q (w 0x1df24fbc6d50fb5 0x1ed43aa49f98efe 0x1d5e3bf87568eab 0x1b3438947078e0e) (w 0x1f743ef872e8d9b 0x51c0a580108e27 0x27f63f4876693f7 0x19ac47f49ff8eea)) (q (w 0x1b443914a0191e2 0x28163ef871e9407 0x23a2501ca030ed9 0x1aec4834a078d76) (w 0x22344fd88f09413 0x227644e801093f7 0x27ec0a681450292 0x282e4fe87da93f7))) (q (q (w 0x42506c8b30021 0x22340084a0f9122 0x284609f8141111b 0x1bcc1d686cb0e81) (w 0x28561de842e9427 0x240a3f6c7ed0d51 0x1b3c3824a1787de 0x24a404780109433)) (q (w 0x3d407f85011132 0x287618682fa9437 0x5860b1800b02c1 0x58e0a881550021) (w 0x4250fc2a1068d 0x1ed43f748899112 0x1c1635487051443 0x1b4c3844a2384d6)))) (q (q (q (w 0x236418c89448e13 0x13b41d84a25920a 0x28a63ef87dc944f 0x1baa368c6d10dc9) (w 0x1b960e187190fb2 0x742515c6670d09 0x1cdc1d648999132 0x22ce45981d0945b)) (q (w 0x28be43486391101 0x1b2e0e186cb0de5 0x10da379c61b0cbd 0xe344684a318932) (w 0x28d623a849e9467 0x28de481808f141d 0x2442119c2330b15 0x244a51cc9130c6a))) (q (q (w 0x17f251dc8d30c72 0x27dc3a74a3d8c36 0x290628e8586947f 0x1dd4521c7e90e9d) (w 0x291e3ef8768948b 0x24f2524c61b0cb5 0x1762525c9410ac6 0x1ad44894a4d8b6a)) (q (w 0x5c40744a4f8d76 0x2532528c2e50926 0x27364e688f70cf2 0x219a3a9c7d30ea5) (w 0x132a529c8bd0a12 0xd8c4304a5587de 0x153c29c4a5786ca 0x296e443801094b3)))))) (q (q (q (q (q (w 0x32c249816f01d1 0x225644a801094bb 0x21e252fc50310e5 0x145443d4a618a06) (w 0x140c532c87f14c7 0x29a6281886494cf 0x127a535c5b90ba9 0x6e40fb4a6d88d6)) (q (w 0x81c10685da83ef 0x29c636787b294df 0x29ce02c858b0a45 0x29d6127825d0b15) (w 0x116a53bc4110b89 0x1fa43cd445b875e 0xdac11083488f37 0x29ee4e385ca94f3))) (q (q (w 0x2ba53ec7d30f7d 0x1eea53fc04d00a6 0x10442e14a818fd2 0xce2541c5db0bae) (w 0x2142542c1cb039e 0x83c14e4a87834e 0x2a2e0d688089513 0x2a3640581ad120d)) (q (w 0xec2547ca810f59 0x1f7c3884a9188ce 0x27dc3dd4a938f7a 0x42408280108f77) (w 0x2a563eb86bc93ef 0x2a5e0e180030dd2 0x195254cc54d0ca5 0x18244404a9b8c16)))) (q (q (q (w 0x2a7e3ef87bc953b 0x1e2e3de87df0f15 0xa3deca9d1105 0x1eba35ec6bf0d7a) (w 0x1f7c38046bf9452 0x20ea38fc71f0e03 0x233254ec3170632 0x22e2550c8fd0442)) (q (w 0x213a551c8b50632 0x2a9e4818aa5834e 0x24aa554c157099d 0x20fa555c4ff0a02) (w 0x1b4c3924aad8346 0x1c9628985848da7 0x1482557c1dd0a75 0xd944814521837e))) (q (q (w 0x2ace4d087da9563 0x1b3c38a4ab5868e 0x15c02c858e956f 0x2aee55a8a2a9573) (w 0x163a55ec3ed086d 0x173a55fc05300aa 0x1a84560c44b050a 0x2b162a786569587)) (q (w 0x1d3a563c5a90b0d 0x1b3c398474f9372 0x140428188708d9f 0x2b264ea83ed1373) (w 0x1eca565c6070d21 0x16a434846cf8d9e 0x2b3e281881a959b 0x21a2568c31910d9))))) (q (q (q (q (w 0xaa42f84ad38a06 0x2b5e2748a2695ab 0x14044944ad98996 0x29ee53d826895b7) (w 0x1272534ca690021 0x6943fc4add81f2 0x140c4334adf907e 0x2b8e281887a95c3)) (q (w 0x1c843d0c7b50f41 0x1a5c173869095cb 0x2ade55b878e95cf 0xd22574c2210af9) (w 0x1e72575c57d15ca 0x2bbe3888aed8fbe 0x2b961a48ae50af5 0x1e7a578c5910d2d))) (q (q (w 0x15e43dfc7bf0fa6 0x1b4c1a24af38bd6 0x271e4e3826895eb 0x2022561c2851586) (w 0x1c043ce4af78352 0x1e760ee82f68e03 0x1a5a57cc5910ba9 0x1f5c3ad4afb8922)) (q (w 0x1d2a57ec7370eb7 0xf6c39b874b8fae 0x25c52d43db875a 0xfb42694aff8126) (w 0x232414088109603 0x2c1613082831607 0x1a1a581c28b1605 0xc7c4894b078b26)))) (q (q (q (w 0x2c2e51a80109613 0x1732586c47309a5 0x1f4c3c64b0f8b26 0x2c461de84368fa7) (w 0x127a589c0510865 0xdac4254b15820e 0xb4018849c962f 0x240c0498a369633)) (q (w 0x140450b8906946f 0x128c4824a1789fe 0x1764109856c9637 0x127c4824b1d8baa) (w 0x1641fd8b1f8992 0x2c8e27f89069643 0x14044814b2587c2 0x241a590cb21164a))) (q (q (w 0xf8c1f389030a0a 0x16458f83f6964b 0x2c7c1f68b22963f 0x129258fcb21164a) (w 0x63c4364b21877e 0x142658f8509164b 0x119c23a89b70945 0x1424481849f1122)) (q (w 0x141c5924509920a 0x142658f8509120e 0x241c4368475146d 0x12944dbc4ff0a06) (w 0x142420e842d120a 0x2c6c0158b0a963f 0x241c28480551122 0x2c7c48189050a0a))))))) (q (q (q (q (q (q (w 0x2c2e24583b08a13 0x196c33182e30c61 0x2c9606c849e963f 0x127a572c6a515c9) (w 0x2c9e268840f1616 0x2c9c21989b709a5 0x140c43683bf02c6 0x13fc48385091122)) (q (w 0x241458d85011206 0x285c0478a3082c7 0x140c436889113ee 0x134c0b185011206) (w 0x21b44fb8a1702aa 0x58e0b188910a06 0x196a284c4290935 0x26de2a688918c0e))) (q (q (w 0x15aa50bc2d7066d 0x28c632d865f042e 0x15f20b1c1631645 0x58c4824b1b8f42) (w 0x207e40f801082c7 0x1a1a3d8c7b10b9d 0x1cda36ac6d50fb6 0x2a561d68003152a)) (q (w 0x2c8e15182a7152d 0x42593c2e70c65 0x88457241c5838a 0x284e50981c29653) (w 0x2cae35786bb1229 0x13ee27d83af09f9 0x10da596c1ad0ff9 0x1dfc3db4b2f80b2)))) (q (q (q (w 0x2cc6239849e8f6f 0x2cce27683e709a1 0x133c59ac4910bf5 0xfb42174b3788da) (w 0x196c10b865e9673 0x2cf634a88ce9677 0x2cfe2698409099d 0x1952371c7df0dc5)) (q (w 0x18244cfc6a9133e 0x291c3f54b418c6a 0x2d1635484bd1687 0x2d1e27f86af09b6) (w 0xf661e983d91529 0xfe25a4c25d0d21 0xfe626784cb00b2 0x1a4416f825d03a1))) (q (q (w 0x170a5a5c65f1676 0xd042f84b4d882a 0x1b543b34b4f8afe 0x126424b4b51897a) (w 0x108c522851096a7 0x164c2bc4a458882 0x9401c4b558cd2 0x176a5acc21516af)) (q (w 0x1b8c3b44b5b8ac6 0x175412c8b4c8dc7 0x119c1fb47698bb6 0xef42524b4d8762) (w 0x19ac26d84c096bb 0x2c4e02c8b1296bf 0x1db42f5877f0f85 0x2d8610a80368f87))))) (q (q (q (q (w 0x10d25b1c5af0b09 0x1edc3be4b658116 0x2d9e14485ca8f6f 0x2da62a884490b91) (w 0x23025b3c55b16cd 0x19ac4658b6b88e6 0x5d44224b6d8cce 0x181c15085fe96df)) (q (w 0x22e232ac65505f2 0x6743fe4b71833e 0x23242d488ce96e7 0x17225bac6b30d56) (w 0x15942a24b778882 0x2dee10381f696f3 0x1aa25bec1951089 0xdfc4224b7f8fd6))) (q (q (w 0x136c26e88cf1703 0x135426d8b3d1707 0x1f743ef87ea967b 0x1a045c3c6a9170b) (w 0x1d063a083ac9713 0x1a0a5c5c1211041 0x7b45bc4b8d8fb6 0x219a0f6c1d10b8a)) (q (w 0x42c5bcc8210332 0x2e4624f8b8f8206 0x26243548a210f1d 0x20823c7c8c90a9e) (w 0x27b432f4a218206 0x1c4e38986869727 0x20845cac1ab1171 0x2e665b88866972f)))) (q (q (q (w 0x127c5cc80ff172d 0x1eb428785c89737 0x2e7e2e8865a973b 0x2e8645c8365116d) (w 0x14d25cdcb9b117d 0x153c22085c90f12 0x1f9c1b286d48f13 0xe3435488b9116e)) (q (w 0x2e1434346d590ce 0x8dc4ed47e78d52 0x2e8e36987f2970b 0x219a5d2c6a90696) (w 0xfc40084b7d96fa 0x126c24f83c701a6 0x1c5e39a8716974f 0x1cd635482f90fe6))) (q (q (w 0xbe24d802f093d 0x2ea6219802b085d 0x10da5d5c02f117d 0x2c841df8bad804e) (w 0x219c1c68ba0975f 0x2ec61b583469743 0x1ede2e487b70a21 0x11044c0874f0b91)) (q (w 0x2ed607f88669767 0x1aa25dbc71705f9 0x126a5dcc8b50c7e 0x1ff25ddc02f078e) (w 0x1bc04f8277016a 0x2ef60458866813f 0x1fbc3544bbf8ffa 0xf223dac7b50fdf)))))) (q (q (q (q (q (w 0x219a5e0c42f1752 0x23c0418b7396e6 0x10cc5d48bc38022 0x2eec45f4bc5910e) (w 0x2f261978662978f 0x2e925e5c4410b99 0x6744334bcd826a 0x2f0423b8bc2979f)) (q (w 0x2f0e44384331752 0x1f743ef87eb1771 0x28c435b86070d02 0x1fae46488c50b22) (w 0x219a5dcc3911731 0x2f4e0858bd1833e 0x19ac26d8bb90fd5 0x1fae27f85af119e))) (q (q (w 0xec45eac469117d 0x1fae5cd87eb17af 0x2f0e5cd84111785 0x17243d9c7b50f65) (w 0x2f0c45e84410f6b 0x18dc35b84ff0b22 0x19ac46288cd0a9e 0x22d25e1c5af119e)) (q (w 0x1fac5e14bd99772 0x1fae5cd8bd71192 0x1fac5e1c5ab17ad 0x102c5eb47eb9736) (w 0x22fa3f5cb9b0fd6 0x1fac5ebc8c108e6 0x1f5c39b47eb9736 0x2dba39bc3ad0f06)))) (q (q (q (w 0x153c4c44b6f832a 0x1514104866297b7 0xd544f64bdd8ace 0x74430f85fd0cbe) (w 0x163c4438bb917ba 0x2f7e1d8840b0b66 0x187c1d885b303a1 0xbfc2fe4be1891a)) (q (w 0x159c0f5854497c7 0x187c15885fc97cb 0x122c5a5869497cf 0x2d2e2d7861b0762) (w 0x2f8239dc73b0759 0x2e6c3f5851d17ba 0x14745ef4be1910e 0x2f545cd80db0fd6))) (q (q (w 0x1fac28e8be10bfa 0x2ef42194bdf9736 0x49c45e87fd16de 0x144425f84410896) (w 0x1f7c3f487770ece 0xba434087dd0fb6 0x19ac27f86070c66 0x1aa23b3c8cf09b6)) (q (w 0x1fc43f186810c86 0x1edc288877d0efe 0x11f450a88bd0882 0x11743b385fd01b6) (w 0x147427f84b3119a 0x1d9e46784db0cd6 0x15bc2a184990241 0x278c31982e9039a))))) (q (q (q (q (w 0x172435f86808fbb 0x1fc632486450fbf 0x151415883c303e9 0x278e2b781d10a86) (w 0x221c5dc8355057d 0x1f742fe89e3039a 0x22fc25784771042 0x16cc20c858f0ece)) (q (w 0x102c2d784150822 0x2e6c2c888870762 0x233446487eb0a3a 0xc41e2476797be) (w 0x1d9a3eec5430a8a 0x152a3b3cb9b17aa 0x278e2a189b39366 0x1d9e5cd876717ad))) (q (q (w 0x1d9a5b7c5630cb5 0x196a3b3cb9b1786 0x16ac2b183b1091a 0x2d2c46786ad1192) (w 0x1fac3b38b75119a 0x2e823b3cb9b110e 0x186c34847eb826a 0x27dc07c8b789697)) (q (w 0x22e24fbc8870022 0x2e6e3fe8b75835a 0x27dc0058bc5089e 0xf8c5d7849f07c6) (w 0x2f0e1e8858a977b 0x14443be877f1391 0xec45de8bba8efb 0xd2e09a834a977b)))) (q (q (q (w 0xcc0584bc5916e 0x2f5e09a84c097ab 0xeb25decbbd117d 0x144c2fd473f8e7e) (w 0x181416e863297bf 0x26a432b4be18bf6 0x1ec218fc31f1353 0x9242d247b18492)) (q (w 0x14443e886508b4b 0x1a5c34984d50c0e 0x67c0d68bbe8fa3 0x127c07c8820977f) (w 0x2e0445b4be9895e 0xeb25c0c1350256 0x69c45c4afd95fa 0x8dc1848b9297d7))) (q (q (w 0x34c5d380110b16 0x2e4e443849f005e 0x22fa5f6c77f0ed9 0x18742ff87671726) (w 0xe344334b93977a 0x2e8c3544bef916e 0x2fc65f588449747 0x16125f9c54d0a69)) (q (w 0x23225fac02f174e 0x2fd445f49ab9356 0x2fd63b388870bea 0x1e3e46286370f1d) (w 0x2c745fbc4511735 0x233424d83b30f1e 0x18dc4d54bf98cd6 0x2fe445f49ab918a)))))))) (q (q (q (q (q (q (q (w 0x18844678b930ece 0x2fd43028513177a 0xfb45e34bf5978e 0x12445fa88c10996) (w 0x6242674bf5977a 0x127c27f8ae11182 0x2ef42488bf5117e 0x86c1aa8bc497eb)) (q (w 0x2e841a24bc58542 0x86c1aa8bc5116e 0x2fba5e2c66b0542 0x125a5f7c12b025a) (w 0x5cc27e4bf981ca 0xb6c16c84970d26 0x8dc02b804d057e 0xc245d380110b16))) (q (q (w 0x22fc24f802f01a6 0xebc3b388870966 0x13f65fa85ff177a 0x8e41c881cf057d) (w 0xd5402b80d702ba 0xfb4275858b09a6 0x13a4348415d935e 0x23040ae8bc6974f)) (q (w 0x2ef43b3888709fa 0xfda0aecbf50bfe 0x13f62c3858500b6 0x23225d1cba3068d) (w 0x28825dec8c517b6 0x288645c8aa30646 0x1d4e4c087530f19 0x233a3c6c8c9177a)))) (q (q (q (w 0x135426d8bc78d22 0x233435a815c97eb 0x2d0c25f415d9726 0x93c11c4b438d52) (w 0x2eac008435186a2 0x18144438b3701ae 0x2cde1d7805b07ee 0x1db434287eb16bd)) (q (w 0x1c8c3f4877f0fb6 0xd545e288b70e3a 0xd5633584db09fe 0x22fc38ec3bd0935) (w 0x14742c28a41166e 0x233a3b6c15d0ece 0x2acc342435586aa 0x230434b83548eff))) (q (q (w 0x1db41d883e70812 0xd441e885fb0c0e 0x1474302858500b6 0x221c3b3815d1482) (w 0xd562b185d486a3 0x1abc466861b119d 0x14742fd83510d6a 0x6fc28f415d82ba)) (q (w 0xb160de82c486a3 0x148a0fac1b903e9 0x6f4161451f837e 0x8e60dd82388587) (w 0x8ea11ec1bb0479 0x6e40fc423b8376 0xb1e0de82c683f3 0xafa160c1bd0581))))) (q (q (q (q (w 0x6f44f642bf837a 0x1db60478afe8a47 0x266a113c1b3044d 0x149c2ae47e98d66) (w 0x185e29586168abb 0xeea443c66d13c9 0xe8c1ef43bb8742 0xf761d183dc87bf)) (q (w 0x15822afc5270abd 0x14ac30c45618a4e 0x185629586148c33 0xab2157c1b5055d) (w 0x6c40f142ad836a 0x169e29485a683c7 0x118a2d1c5290b45 0xe942324463874a))) (q (q (w 0x8960d9822488cb 0xee20f2c1b103c9 0x6dc28c43b98742 0x145e0db85168a33) (w 0x29b228dc1b70a35 0x13fc5af499b81f2 0x279e35989e693cb 0x27724f6c6351535)) (q (w 0x19b453c49dd836a 0x291635b8a4494f3 0x2eca54dc66b168d 0x6fc5394ab38d6e) (w 0xf661d183d894e7 0x1e2257fc66b16a1 0x1adc3db47898d6e 0x7b600481ec8f6f)))) (q (q (q (w 0xa3e8c6b50fa1 0x1b2400146c78d8e 0x1b0636080028d93 0xa361c6c30005) (w 0x1ba40e140038d8a 0x1ba637581c28d8b 0x70a375c6ed0385 0x1bc40e146ed8dde)) (q (w 0x1bbe39c83ac8387 0x1aa21d6c73d0759 0x1f5c3c146a98fe6 0x1ce63eb87428de3) (w 0x1b7236bc7d70dad 0x1f6436046dd8fae 0x1ba63ec86e88d83 0x1b0a377c7d90ddd))) (q (q (w 0x1f3437546c38f9a 0x1cee3e6873a8dd7 0x1bb2001c7ab0005 0x1eac1d646ed8f56) (w 0x1b6e3b986da875b 0x1d1a370c7730dc1 0x1dcc3af473d8ee6 0x1b1e3b986c68e87)) (q (w 0x1bf239fc7730e7d 0x1cac38546fd8e56 0x1b2639586c88e17 0x420dcc1b90021) (w 0x6fc00841c98392 0x6be0d78010837f 0x420ddc1bb0021 0x71c00841bd837a)))))) (q (q (q (q (q (w 0x1cae44f8010838f 0x423a3c8650021 0x22bc008475f9146 0x1e0e45580108ee7) (w 0x423d5c8430021 0x229c00847cd9162 0x463fd80108faf 0x742004c00903a1)) (q (w 0x3c0e8400d801a 0x7461d38518801f 0x146a28bc3a70a2d 0x14940e84519874e) (w 0x145e292851683a3 0x278228cc5250a31 0x18e44ef451b8d62 0x1fce2808a448fb3))) (q (q (w 0x1e223fdc05714e5 0x1acc3f847898c6e 0x10cc0298a5a8fe3 0x21961d9842e9087) (w 0x1d4244fc1f3057d 0x15b42ed48a3948e 0x229e2e182590396 0x148a455c12d1761)) (q (w 0xd442fd48af8602 0x3400481bc9163 0x2786096884493bf 0x1cb2522c4150bb1) (w 0x1ecc2e64a73933a 0x2d1e19f857c966f 0x1c3a5a8c39110cd 0x16d458e4b5f8d8e)))) (q (q (q (w 0x2cd62458b349727 0x2eae2fe848d0c09 0x10d4217805507f5 0x176c12c85c29763) (w 0x1e843f74bb38baa 0x2f1646388c916aa 0x1a545fdc25d0b81 0x2ffe1b786ca97fb)) (q (w 0x4b43438a0b0981 0x2dba600c36b09be 0x1240ba4c038c3a 0x301e234871c980b) (w 0x15e25efc45d17bd 0x302e3cd8c098a26 0x1812606c0db08f9 0x14c11d4c0f8a26))) (q (q (w 0x304e35f86829823 0xf441eb8a151179 0x305e3648760982b 0x34007800914b5) (w 0x306e22e85fe9833 0x303e150845d181d 0x231c46485930fcd 0x307e2b18768983b)) (q (w 0x2cda610c5931191 0x43452d4b378b26 0xf0c52d4c23820e 0x127a613c4a5184b) (w 0x11742674c298206 0x11841ec4c2b824e 0x30be1d98420985b 0x1082618cb870d09))))) (q (q (q (q (w 0x164c1eb8681147e 0x164c1eb8afe947f 0x1a1c2c885d895ff 0xf2421a4c3384ee) (w 0xfec61ac055000a 0x1d3c2104c379782 0x179c342474f8b92 0x30e62c887de8bcf)) (q (w 0x1a54422849502ed 0x30ee0938b810256 0x126a61ec48d0d29 0x94c2e24c3f985e) (w 0x1614621c58f1883 0x1c742148521188b 0xc8c5c54c478936 0x2e2e45c830d1442))) (q (q (w 0x15642ad82471425 0x17242e68683110e 0x17aa443c7ad0fb6 0x1cfc3cb4c498c0e) (w 0x312e39f87a68f2f 0x296a626c05514b5 0x313e24f802f01a2 0x133c068805914b5)) (q (w 0x314624f802f0996 0x2ea452d4c5388ce 0x284a62ac4c91626 0x296a62bc5a10b3e) (w 0x172262cc15502a2 0x1b4c4554c5b8b26 0x16c416f8c189157 0x2cec32f86910d2a)))) (q (q (q (w 0x2ff43484c5d8c4e 0x189c3484bfd8c4e 0x31161f68c4498bf 0x197a630c45d093d) (w 0x181c3ef4c638c0e 0x319e4db85ce98cb 0x2f1e3038609178d 0x12f2634c2e70c5d)) (q (w 0x39a3e1c6710f86 0x31ae0be81790196 0x31b6328854d0ba9 0x31a63488c690d2d) (w 0x2fd434a876717f5 0x2fee1d8862109aa 0x3142328019182d 0x12f426084230446))) (q (q (w 0xf5c2bf8421116e 0x17fc46385130572 0x22d4234815d0bf6 0x1e6c4ce8639117e) (w 0x14443ba8a4313fa 0xec4241862117f6 0x232c46688851176 0xeea5fdc8c90882)) (q (w 0x156400c86ef0e8a 0x1d5c32889810846 0x11043f689c9132e 0x31c631c8bd898df) (w 0x22ec46184d718de 0x26ac29683ff1192 0x31be46083d7119a 0x1d841dd83a908c9))))))) (q (q (q (q (q (q (w 0xf406286c90e92 0x260425e84c10032 0x1dd452189fd0ec3 0xf5c63785110fe6) (w 0x232422088851176 0x26ac29688c117f6 0xfac6124c6f919a 0x147423b858513c6)) (q (w 0x31bc463876702ba 0x232c46689ab117e 0x31be45e88c117f6 0xf5c05a806f0845) (w 0x231c45c82771606 0x10642d784110b9a 0x1eb42888bf50b22 0x27244ce875713f2))) (q (q (w 0x128a581c8c90882 0x1d3c45c83b317a6 0x23242208bf50b22 0x117424d4bd387ae) (w 0x31d625e83b318e7 0x290c4fe8c779302 0x2f4c288877518f3 0x2f4e464844107ae)) (q (w 0x147434884090b09 0x22d45e988c70ece 0x18e445f8643118a 0x31bc3038b030c6e) (w 0x230445e88cd17f6 0x114c5964b039196 0x8e42c34bd38baa 0x21142f98b830706)))) (q (q (q (w 0x135426e8bf50d2e 0x15e412285a697f7 0x2f4c45c4c6f8afe 0x16446044c7b8b6a) (w 0x18842348bf50bf6 0x17ea604cc7b0762 0x15e41d885130c42 0x10e42ea85910b6a)) (q (w 0x302425e851108ba 0x2bb44fc86510a9a 0x2dfc4e48997148e 0x2f4a604c3d70fda) (w 0xe0c45c8c190aca 0x16d45fa86970c46 0x2f4e26e884509aa 0x11a424b80e5172d))) (q (q (w 0x21145e983b10c42 0x2fc224bc4d509ba 0x16d43488bd389ea 0x27f463a842098f7) (w 0x31d628887751486 0x17642b282551831 0x31d663a84390baa 0x188c63a8bd30d2d)) (q (w 0x2f4e1eb85b518f6 0x119263ecc750d25 0x10fc21d8c7f95fa 0x12f42608511018a) (w 0x15e43d18bed13f2 0xac463e8c818b22 0x11a42fd85ff0a26 0x2f4c1d884830c42))))) (q (q (q (q (w 0x18e446288b5092e 0x230c1eb8c090c6e 0x16125e9c8cb1176 0x2fd45fd85f307d6) (w 0x2c742078acc97f7 0x31d2604c51d0be6 0x2c7456686970c46 0x16141e884070812)) (q (w 0x11a41d88bfb1812 0x2f4c463876702ba 0x22c25e9c8cb119a 0x16d41d88469092e) (w 0x125e26a8bf5159a 0x320434982d918f9 0x231c289835107ae 0x11a40ae85fb0bfe))) (q (q (w 0x125c63d83b10906 0x2c0c45f8bd30c0e 0x230445e88bb1186 0x1a5a24bc8cb119e) (w 0x278a458c4d51706 0x290428e8237184a 0x2c0e0ae84770ece 0x195c3488a511715)) (q (w 0x1fa42a786070fa2 0x22fc23b8b03118a 0x11042888779132e 0x5743b388cd1192) (w 0x15943118c188fa3 0x8b458e85d5159a 0x16142c384070812 0x2b32528c76709fa)))) (q (q (q (w 0x29442f98c091616 0x1d9c0ae88b10fa2 0x19e433a88b7118e 0x230445e84970d46) (w 0x2d1224bc8cb119e 0x641dd47d187ae 0x110421189810777 0xd741208348968b)) (q (w 0x2cf434a81c3116e 0x221446186070c1a 0x17aa120c4d50ce2 0x12e428b8241096a) (w 0x1d143c28b4507ae 0x156c2ac86ef0e7e 0x230c2e485cd0a9e 0x110426b84d91176))) (q (q (w 0x1fb453e86a90da6 0x26743d689c90eae 0x267a120c6710c6a 0x31a45e384951716) (w 0x9042c884b597ea 0x19c446686350bbe 0x74c2a2424189aa 0xaa432b87d90a9a)) (q (w 0x22d455188b9116e 0x18d44338391071a 0xfc03c8a948973 0xecc2108427087e) (w 0x178c328854d0a86 0x12e461d84c308c2 0x15f41d88515118a 0x230c2c885b50af2)))))) (q (q (q (q (q (w 0x19c431a88851176 0x177c2b8851f07ae 0x18d42ef84b4967b 0x12d626a8671119a) (w 0x12d42d48b3d118d 0x265c5238aed0eae 0x1fb45bf89c90e2e 0x19c446686350d52)) (q (w 0x232426b84d909aa 0x90645f88bd0482 0x1df225ac9f90a21 0x8142ae477d8882) (w 0x178c102c99f0ca2 0x18d43f689970a2a 0x1cec3ca87a518de 0xf5c3e8845f0dde))) (q (q (w 0x18d43388b7f15da 0x14f451084a28abb 0x2dc42a684b90cae 0x231c2d485d5163a) (w 0x10e421f843b0aba 0x1c5c4cb89f90a22 0x230c35487ed1392 0x1df446488cf1176)) (q (w 0x12e646686350ce2 0xe4445b82a91169 0x22fc12084b88abb 0x230424b88cf117a) (w 0x6436487488483 0x108c5a28461007a 0x19c425e84c11302 0x3fc24f44978882)))) (q (q (q (w 0x13cc27a83b08973 0x63a59ec6971443 0x12fc212812700de 0x12e4251845d0766) (w 0x143c5b8886701fe 0x12bc41088bd1707 0x27243ab8b7f148e 0x2f4e27a84fc9717)) (q (w 0x108c25c818310cd 0x291c3ab845d0982 0xf5c5bf89c90fa2 0x2fee22e84bc97eb) (w 0x272452387571705 0xf4425e4b8396fe 0x147422e8c258b0a 0x2e0c4104c3b82ba))) (q (q (w 0x23046388b8a98df 0x31d61c68b989717 0x2e2c33c8c7b916e 0x2e2e46688bf1182) (w 0x31f6310846917f1 0x906120850b1715 0x2e2e31a86711391 0x643a480c50d91)) (q (w 0x260425e84c10086 0xf5c2be87f3168a 0x1d9c3db88c70ab2 0x110444288bb0b22) (w 0x320622e84a4968b 0x2902641c6cb0f51 0x30ec58e4c858436 0x322614c8c18990f))))) (q (q (q (q (w 0x2d3c2614c8b8536 0x18d43048b88969f 0x32362c887671196 0x156c2e782010ca5) (w 0x194c2a78516991f 0x70c16682d10bda 0x167c39f8785191e 0x129c3408a2b0b42)) (q (w 0x265c5148a710956 0x2dfc3f7877d14fa 0x110431a86090fda 0x30c18982f89923) (w 0x78c1ec81c3017a 0x14dc2d083b703f6 0x14642e485cf0f1e 0x231437a87850a9e))) (q (q (w 0x30ec25f86ef0e7e 0x29c425584a707a6 0x2a6c38b87d3148e 0x1fb45bf87ef0efa) (w 0x117464684410d52 0x232464888cb02ba 0x22ec44284db0cd6 0x233463888c71186)) (q (w 0xc4e2c9868083c7 0x324e259841d0481 0x128c24d80d50901 0x28ac5b88ba0992b) (w 0x28a41208609192f 0x906466863516fe 0x1a04515824b0b45 0x90620e82409933)))) (q (q (q (w 0x9022d1c7a50b45 0x40c0fa42418966 0x136c64947a5805a 0x128a120c2411937) (w 0x2fd40f14c9d8206 0x23342578821117e 0x327e64988c90882 0x327c3f8859303c5)) (q (w 0x232422088cd1926 0x4c43ae846483c7 0x12e426083ad10ce 0x2fd422e8a470876) (w 0x230c1eb87d116fe 0x2dc436a41319176 0x327e062846497eb 0x16a4467859117e9))) (q (q (w 0x12bc4108131118e 0x2e6a5fac4ab094e 0x321c23483b108a6 0x3fc2514ca182ba) (w 0x2dfc5238ca09947 0x208409888c71196 0x2fd425584a7095e 0x233412088bf03c6)) (q (w 0x2fd6234849e8263 0x328608185b50762 0x74423287430f09 0x279425e8579018a) (w 0x1a043ed89fd0f36 0x329465088ce994b 0x16443b388c707ae 0x7cc2a54ca19196))))))))) (q (q (q (q (q (q (q (q (w 0xfac23b8a5b0786 0x14742c284fd02ba 0x279464f84bc83e7 0x108c1dd8420993f) (w 0x1d54653c50f0777 0x1d143ae8c9f0ed6 0x32942cc86ef075a 0x327e1eb88bb1186)) (q (w 0x32840f988c71926 0x18e432288c5116a 0x12cc20e81310c6e 0x232c45f84a70956) (w 0x233425788210482 0x1d843f9413183c6 0x2d1461d88c707ae 0x231452189fd0f36))) (q (q (w 0x1df428886370eea 0x233444288bb0882 0x78e09882411196 0x233a0f9c7671195) (w 0x121c1d886810b6a 0x10ec63f85910906 0x130428880c5087e 0x27245238a2913f2)) (q (w 0x231c1eb87d116fe 0x7ce45d88c303e6 0x27e42888439190d 0x7cc5bf89c9148e) (w 0x232412088cb0262 0x121c636464583c6 0x10e421f843b18fe 0x27e42608511018a)))) (q (q (q (w 0x2dfc4e48997148e 0x231c1eb87d10fda 0x22ec46181f30c8a 0x23240988241119a) (w 0x14745f0413183c6 0x11941d483ba83c7 0xc360875d0e8a 0x12f401e8019018a)) (q (w 0x27f421084230982 0x7ce28887751486 0x4c64668c710261 0x185a120c51d0b09) (w 0x4c221dc65705a6 0x11a42fd41319936 0x10ec32844658c42 0xd4423283b08877))) (q (q (w 0x322c22b46178b6a 0x31a41d785d50bae 0x181c17386510a9a 0x191646686970d22) (w 0x8163f689970409 0x812360c14309a1 0x8e2102c6ef0f2a 0x144c2c3824d071a)) (q (w 0x134422e83f30bd6 0x2dc44338143099e 0x91c341475d8bae 0xb2c0e185a10b9a) (w 0x1cfc3c285170bda 0x2d0464786510ab2 0x1fb44cb8a7d0c12 0x1fbc5388b7f1452))))) (q (q (q (q (w 0xb4412383728597 0x2d043418887073a 0xe0460c43738c12 0x1cec3b884e68ec3) (w 0x1dc622e85fa89cf 0x17b42f580c708c5 0x1fce239815c8f2b 0x132c26783f3189d)) (q (w 0x16ac1f38584910f 0xf0c58c8548968b 0x133c1f9814714b6 0x16ac5484b198996) (w 0x296a3aec75d1632 0x132c26884750296 0x147c2a183c31633 0xf3421083d10eba))) (q (q (w 0x814328843f0a9a 0x22ec46185df0c12 0x1d5c3f6899714fa 0x1d7629685c71392) (w 0x313a636c1010949 0x313e26584cf07d2 0x232c23987f307f2 0x1354466841d0eba)) (q (w 0x138c09888c1117e 0x1d76272884509c2 0x1094210804107bd 0x14343ca852f0a2a) (w 0x1cec516874d0eb6 0x230c30486510aaa 0x1fb44cb8a7d1176 0x138427189c90eae)))) (q (q (q (w 0x155620680b087bf 0x6641d98c6d1041 0x219c52d850d0842 0xf440a18059028e) (w 0x135423984cb099e 0x812636c4e5108a 0x230c21f844107be 0x182427084e31176)) (q (w 0x1d741ef88c4840b 0x1d5c63688cb119a 0x4c446088bf1392 0x1c9c1b985cc87bf) (w 0x1564165873b0b26 0x8141ef88c90fd2 0x31b446586090ca2 0x230c27284e309c2))) (q (q (w 0x230446688851176 0x265c4ce88bf0262 0x1d5c5bf8a290fda 0x8163f78a711392) (w 0x16a42da8a9107f1 0x22fc26a841d0c8a 0x81446787ed132e 0xb2e2ef81311182)) (q (w 0xdce2e6839d1171 0x15645f584e7080a 0x22ec461899f0ca2 0x1fbc53887ed132e) (w 0x153c39e83ba87bf 0x100445c82870386 0x156c2ac8beb09ce 0x2f1c2c885c90b9a)))))) (q (q (q (q (q (w 0x22ec46183df0c1a 0x29c43ab84d5110a 0xf7e4e484410fde 0x27b4634859106e5) (w 0x232422083df0906 0x135446685df0596 0x1fbc53887ed132e 0x8160988205119e)) (q (w 0x27dc084810116f1 0x10841d984a50597 0x133c1e880590a1a 0x81446584730996) (w 0x22fc26a89c90eae 0x3142102c1311182 0x18d4465837388e6 0x22fc26a88cd040a))) (q (q (w 0xec2102c1311182 0x11d452d43df87ce 0x10162da83b08803 0xecc25144e798d2) (w 0x81628582048ab3 0x22e2322c6cb0f31 0x28a44cf86850732 0x2d44551472796fe)) (q (w 0x309a39dc99f16e2 0x133c1f480d70596 0x126a39ec3f90996 0x1fcc39e87690a7a) (w 0x5741a8475d88e6 0x11cc2fd85ff0eba 0x1c9c30386091196 0x27e428884390cf6)))) (q (q (q (w 0x2b5c56647279392 0x2b5c62984e68ebb 0x27b60ca8bb489cf 0x2fc24fbc5df09cd) (w 0x2d465668a9189e2 0x17fc1a88ad70e79 0x1cec3038b510bf6 0x233c4fb88cb08e6)) (q (w 0x10743be88c90e4e 0x230445f8205119a 0x1c9e4668c710262 0x22dc1b582a91575) (w 0x49c0a5815b108a 0x40c1f988b509a6 0x2fa424f802f14b6 0x1cee30484af1042))) (q (q (w 0x145c64c87bb0f29 0x28b43c287a70eb6 0xffc1d8473d8e7e 0x15c439d84670e7a) (w 0x129c25588bb1186 0x14b430485c71182 0x1e542ba8ca68e7b 0x1bbc51687450eb6)) (q (w 0x28a43ab86810b32 0x1fb45bf89c914fa 0x230c296873d118e 0x182425384ab1176) (w 0x2d3439d473d9196 0x10742c283f307ce 0x1cee30486810b22 0x14542cc8afd0f29))))) (q (q (q (q (w 0x28a4340873b118e 0x14843f68b7f14fa 0x232c304873d118a 0x12ac46088bb1186) (w 0x12e45cc473b894e 0x11cc25788210e7b 0x230445f82050e76 0x1cee46687270262)) (q (w 0x305a3adc24f0471 0x17ac2f68795018e 0x14ec01d864b03c2 0xecc52d88b51312) (w 0x127c24d802f0206 0x129c44288bb17d2 0x15e2063c4af1042 0x1d0436283d50b3a))) (q (q (w 0x76401d86c90d7a 0x40445a8a5b0556 0xecc1db84a30206 0x192c30685350a6e) (w 0x117423a85eb0be2 0x221445d88c3018e 0x208446084a70956 0x31e4628515095e)) (q (w 0x4c446084e7117d 0x2df20f0c73b119e 0x11cc1b984b909e2 0x22fc39d88cf03c2) (w 0x12bc41081311182 0x221a0f0c8cd0e4e 0x16bc1d843d595ae 0x31a22cec58509cf)))) (q (q (q (w 0x192c2e4859115ae 0xf7c2ce85130bd6 0x23341ea845d08ce 0x324446788bf1196) (w 0x221445d88c30ae2 0x233439381311182 0x1fbc53887ed14fa 0x7844648441040a)) (q (w 0x182418943d59196 0x167607f8b988627 0x2b5c1e88b1917e1 0x1cee1d983c31302) (w 0x1cec3cac59d0945 0x208409888c1117e 0x27243ab8727095e 0xf544638313119e))) (q (q (w 0x23245bf8a291196 0x31c466820503c2 0x22fc46583d5118e 0x1f4c46687270262) (w 0x2dfc57687ed14fa 0x8160a58b0c818f 0x26040ca83d1108a 0x12e416583b310ce)) (q (w 0x31c239849f0936 0x78446489c90eae 0x208409888c1117e 0x31e4668727095e) (w 0x22d446581031661 0x208406386390c6a 0x230439388bf095e 0x902063c8cd0262))))))) (q (q (q (q (q (q (w 0x2140c741318ece 0x21143fe80fb0286 0x2e540d381ad1042 0x8ea0f0c8b910ce) (w 0x2b32189c25300b6 0x29421eac5a9138a 0x13f2393cacd0be6 0x1cee28e82410812)) (q (w 0x19cc45b838d17a1 0x1eee06388cb1172 0x1eea4fbc3c30945 0x10ea3ddc8bf06e6) (w 0x1ea43e5897d0756 0x92410082d30d96 0x265c2e787e90cae 0x1edc3bd877914e2))) (q (q (w 0x20821d5c54f0a22 0x2a443dd443b93da 0x31c4658667119e 0x2a460ae88c693db) (w 0x2b5c23988cf0cd2 0x15dc2b9878c9577 0x221446183ab0f6e 0x23142a784410d46)) (q (w 0x2aec4f645739192 0x15de45f80c70f76 0x1d3c28c83d30e6d 0x1cde220854f0f12) (w 0xeaa3a7ca911195 0x1a8c44288c31162 0x19e445b86750ce2 0x1e26220866b119e)))) (q (q (q (w 0x2ef44be87d30f61 0x128c1d987370f1b 0x1e143d385190b3a 0x129c257873f1042) (w 0xffc2a787890956 0x2c0c3b383b1118a 0x110423488bb1186 0x22fc3a787271192)) (q (w 0x233c33a88c7119a 0x22dc33888cb0cd6 0x31c2bb88c10cf2 0x30241d84727883a) (w 0x16a40ae8a5108d2 0x211421d84a28e9f 0xec41d584f5095e 0x5745818469118a))) (q (q (w 0x233c46688851186 0x232426a88cb118e 0x232c46788c70e9e 0x1e9c28c878c8757) (w 0xffc39b873f0f0a 0xec42a784ab094e 0x2c0c23488c50ae6 0x233445d88c302ba)) (q (w 0x231c33c88b70cd6 0x110433888cb0cea 0x11041d583b31192 0x1a8c20e874f1192) (w 0x19ac4678679116e 0x19c44658675118e 0x22fc06385771182 0x296a063c72709aa))))) (q (q (q (q (w 0x3721d5c10101f2 0x36423f443b81be 0xc8428d447f89a2 0x2d1c26045738512) (w 0xc84144839e8aef 0x1a14309861118ae 0x167c2e447278d0e 0x17aa21ec43d0e6f)) (q (w 0x324074474f8a26 0xd12064c123024a 0x164415485870436 0xe4436a88b7116a) (w 0x28144338ba1071a 0x13ac1d846d596fe 0x69c422878989de 0x1054620478d9172))) (q (q (w 0x89a3d3c5850b1e 0x27da113c6eb0df2 0x42425146f98212 0xf9c1f98b4c8f63) (w 0x78462c888709a2 0x22fc3c6841d10ce 0x221e10786628f77 0x175c31482551832)) (q (w 0x16a456685630d2e 0x1eee3dd88c093db 0x29bc20385c30bad 0x7d426881cb040e) (w 0x15141c8803118b2 0x157a528c5630a86 0x30ac2f84a6f8f2e 0x22dc45a82a9068e)))) (q (q (q (w 0x219c5d0838d0722 0x17ac33e85789523 0x133c268845d07a2 0x2aee27288450286) (w 0x2dfc53e8a051521 0x231431d85150fda 0x11044648a5115fb 0x233c4638867018e)) (q (w 0x74c1ce82f69607 0x1a0c45c88b50bca 0x2e841c88a910a8a 0x17242e6854d10ce) (w 0x29f45028a2914e2 0x1fb45bf87ef0d9a 0x179646388c90b26 0x2a4631e83911169))) (q (q (w 0x219c0638a510bca 0x231c57e8b03119e 0x147c46088cb119e 0xc40fa45e58f76) (w 0x2bf62da869094a3 0x150a2aec38d0ab9 0x1972528c54514a2 0x30642e08569066a)) (q (w 0x1a441c0825d0816 0x11742f786070d2a 0x69c26784d1108a 0x157445c8c591042) (w 0x29f443381e1172a 0x232c54880c70fda 0x1eec46085e510ce 0x110460f88c88bcb)))))) (q (q (q (q (q (w 0x1e342f247bb8872 0xe3445b45e59182 0x232c43385e50ce6 0x2dbc2468b1e8bcb) (w 0xc0c528478d8ac6 0xc0e2a28bdd0cc6 0x17541078c8908ad 0x16ac2c24b038bae)) (q (w 0x2d4616584a2969b 0x8e22f2cb710bc9 0x163c2d98b7980ae 0x4344fb4ba18b0a) (w 0x2ed62488b1e821b 0x2de25dec56316de 0x131461f4b7986b2 0x11fc26544c587a2))) (q (q (w 0x16c453a869688ff 0x3026273869697d3 0x13445f48b790b1d 0x1006200849a96f3) (w 0x133a537c20314dd 0x158c1814be9828e 0xc34150830a982f 0x30ae1f38b62984f)) (q (w 0x30fe31483790d29 0x31063f68a7d0bd5 0x12e2628c54d0a85 0x17c44108c6d88ba) (w 0x1b542ae8513172a 0x1b563f68a7d10ce 0x179426d88cb0ce2 0x233c46588671522)))) (q (q (q (w 0x14e2548cb71117e 0x26dc2e44c878a9a 0x28a43bd8a710d02 0xcac32f49b78eee) (w 0x32465ee8c189917 0x16c4649c3830d2d 0x18a42078b029933 0x158c5b785d50cc6)) (q (w 0x31c20e85a913da 0x1a5459d876093db 0x326e19a8b968ec3 0x30642b38ca18cc6) (w 0x211464c87610c52 0x31ba653c4d509ba 0x329c338877d172a 0x31c46585e5117e))) (q (q (w 0x27b654889ed1192 0x2f62637c5671791 0x27b646589ed0c7a 0x16a42b488870bad) (w 0x329e01a8122910f 0x20843fe80ff066a 0x67c0d581ad10ce 0x1d843148c191172)) (q (w 0x13744228c99117e 0x179454880c709aa 0x9343148c188ec3 0x101c20485d9159a) (w 0x221c2c284fd0b0e 0x326c60c4ca98b52 0x153432d86630c52 0x326e2c885b10b92))))) (q (q (q (q (w 0x25f425484ad1895 0xec4124882107fe 0x15342e785c91706 0x1eb433d88bb1186) (w 0x19c44ce84410efa 0x306465088cb0bca 0x25f606386290c4e 0x2fac4228bd31931)) (q (w 0x110464d857112fa 0x12cc2908ca91192 0x1eb43b088bf083a 0x1794338863b133a) (w 0x2a444f688c51196 0x14846548a31018e 0x31c20e8a9113da 0xa723b0c5e50966))) (q (q (w 0x734318497d849a 0x178c3ef49ed8ad6 0x23245e284410b26 0x19c426d87d107ae) (w 0x178e46388cb0bca 0xed402185991529 0x14d42bf8579076e 0x178c2b188c50a2a)) (q (w 0x2fb43e98aed13ca 0x1fb45bf845f08c2 0x22ec46187d11392 0x232c33880c7110a) (w 0x179426d88c707ae 0x1e6c5aa45e38a9a 0x17243ef87ad0bc2 0x158c46484410b26)))) (q (q (q (w 0x15342f1863b118a 0xf5c4658671018e 0x17862f284db118e 0x16442c98b031191) (w 0xebc303862b0d02 0x1f6c58f865b0cc6 0x19c4063841d133a 0x179426d88c71196)) (q (w 0x178e3b088cf0bc2 0x22d43efc331172d 0x178c31e86631523 0x233c2f088cb018e) (w 0xe0c60c45e18ec2 0x211434b85e38702 0x125a54ac4d509ba 0x164454a877d0796))) (q (q (w 0x232422089810b92 0x22ec29685630ace 0x17841eb80c7110a 0x1d5c4ce87ad0a9a) (w 0x1d8446389c917da 0x2c0e46585e50ce2 0x2d3c11184610d91 0x135c4588741116e)) (q (w 0x221445d88c309b2 0x19c42bc85910afe 0x88c63987d08447 0xecc1db83b5117e) (w 0x2c0c46285150a6a 0x2fb43e98a7d15da 0x19c44e487ed16fe 0x1d8446383d71196)))))))) (q (q (q (q (q (q (q (w 0x88e2a685e10bca 0x296c0bd80650b81 0x434247846b075e 0x130c093849b192a) (w 0x27f43cd85790bd2 0x2acc2e483b30f5a 0xf5c33884b30b22 0x18ec46288bf118e)) (q (w 0x1104465863d116a 0x21142f186971192 0x158c2a684d509ba 0x232c31d88c50ace) (w 0x290c4fe849680cb 0x17243db87ad0796 0x43622083d71566 0x291c25e845d1721))) (q (q (w 0x120c64a44978ea2 0xf2c1dd87450dde 0x31dc52387770a22 0x165424b89810766) (w 0x23242208065021a 0x22fc46288b50ac6 0x1534111863b0c7a 0x12cc44288bb1186)) (q (w 0x231c1eb88cb0ce2 0x31c2f085e50ec2 0x4362db8c9080cb 0x17342e483cd14dd) (w 0x43446484411302 0x190445d88c30b22 0x10e4617410d8a5a 0x151a111c5d50a86)))) (q (q (q (w 0x26041d98a950412 0x18a408682231192 0x135c26c865b0cc6 0x17b41548a908777) (w 0x22dc32d86630c0e 0x14542bc85911162 0x29f457683bb118a 0x1fb45bf87ad0eae)) (q (w 0x232c338899d1392 0x1d8446383d70a3e 0x19406385e10bca 0x125e2dd86968777) (w 0x31bc2f18c190762 0x231445a86270c52 0xeec31d863d0cb6 0x232c26a84dd108a))) (q (q (w 0x19406385e10bca 0x31dc11188c88777 0x22fc1d883ff021a 0x1eb43ab8bed08be) (w 0x19c44ce89c90fa2 0x231c1eb851f1196 0x189c1dd85e50ec2 0x31c032865b0c52)) (q (w 0x18f4548410d8bc2 0x31c4658663021a 0x2fbc09d410d80ca 0x1bec1ad86e11702) (w 0xa841a088b7044a 0x10c32d86070bda 0x15fc093821b048a 0x2bb423084c10af2))))) (q (q (q (q (w 0x2dfc3e88bed14fa 0x18ec28a89c90fda 0x1941dd810d118a 0x232c33880c70bc2) (w 0x17943b088c707ae 0x43622f8c2c80cb 0x137442285e30d29 0x18fc5ec422389aa)) (q (w 0x173a1ddc8c50683 0x1d545388423013e 0x13f43b5840d080e 0x1d9c61d844107a2) (w 0x14742b188c90262 0x136c25986a3083a 0x176204fc54d119e 0x187c64541318872))) (q (q (w 0x19404f83ba88bf 0x2f74528409f818e 0x18fc462851d09af 0x27c33187df116a) (w 0x22fa04fc065018e 0x27c26cc8c10fe6 0x1cec5a5409f80ca 0x12cc1dd85e18ece)) (q (w 0x19404f84d9083a 0x31e43d6409f818e 0xf5c22085930b92 0x158c1dd45e589b6) (w 0x1a8c06385e51192 0x12f22f4c54d118e 0x1f6c65289fd090a 0x26dc34085310a22)))) (q (q (q (w 0x11042c985e5147e 0x14c626d83d70d46 0x175419a85b91831 0x2e5421c88211766) (w 0x31c44288bb03e6 0xf5c35180650bbe 0x7ce46784db118e 0x177c25684a9193d)) (q (w 0x2f42254c4db00ca 0x294445c85f30972 0x12a44108331066a 0x187c35188c503e6) (w 0x181c29888c90cc6 0x231c46785e90cb6 0x7ce06380650bbe 0x7cc254c63f1521))) (q (q (w 0x233c2f480c70cc6 0x164434941f3917e 0x14c62f18bf0895b 0xec43d68c0b1669) (w 0x1a4c2c884150b92 0x1a8c22085310d2a 0x196c2a68b3b07ae 0x179606380650c36)) (q (w 0x23242b184a91189 0x197c32d88c70bca 0x31c03281f30c36 0xea42af41f3813e) (w 0x164c63243a98c2a 0x158c29e88c90bf6 0x10742a68bbb0f76 0x126c26a88cf118e)))))) (q (q (q (q (q (w 0x52c62c8b7c8953 0x1f6c52184c5161a 0x196c30386810596 0x127c017837309aa) (w 0x233c2c9844108e6 0x179620783b0898b 0xc0445a45e9983e 0x23141a8863f0c0a)) (q (w 0x196c331861d0bd2 0x127c25484c51192 0x231c351837308e6 0x13160638065117e) (w 0x22fc370cad706e5 0x7cc46084c50df7 0x316a04fc065013e 0xad42ff41f38882))) (q (q (w 0x10e457c44c58c3e 0x1dd43ed85110d02 0x181c4ce84db0cd6 0x1df4464856316de) (w 0x136c335809f018e 0x231c2c88c3a8ec3 0x2fb422081f30b92 0x26744e488c90f5a)) (q (w 0x194063854d0ac6 0x1eee26d866b013e 0x31fc21f83cb0841 0x16644f28485018a) (w 0x30ec46383d70fa2 0x196c30386810b22 0x27243ed875717da 0x177c45d88c3133a)))) (q (q (q (w 0x19ac04f80c700ca 0x1d863dd876109b6 0x231c1a887710fa1 0xc0439a88b48ee3) (w 0x30641998b968603 0x22dc0bc89e08f77 0x162c53a822d04a2 0x1d842b54251824e)) (q (w 0x1f7e0638b3b119e 0x944126840f0bb1 0xec41e8858b0f76 0x117423484bf097a) (w 0x1f7c3b8815d0ece 0x31c032865f1676 0x27245f688bf09b6 0x27c467866b0ec2))) (q (q (w 0x11742f98c2484a3 0x2eea3efc15d0ee3 0x231c3e888b188ba 0x181c34085910fbe) (w 0x136c032841d04a2 0x2fb44ce87db117e 0x19ac04f87611392 0x2fb43b84251919e)) (q (w 0x164c46385911392 0x26743ed86070d02 0x19426d809f0cd6 0x1dc6165849e8ec3) (w 0x164c463876102b9 0x94432d86070d02 0x1f6c26d80c700ca 0x27c467866b133a))))) (q (q (q (q (w 0x136c33587de8ec3 0xf2c63f47df80ca 0x12162888421090a 0x17743fe820f1911) (w 0x31424284390886 0xf5c3e8859913ca 0x1d8446487df118e 0x181c30f86810b22)) (q (w 0x2fb4128865b0cc6 0x27243ba87db0eae 0x177c45d88c3133a 0x19ac04f80c700ca) (w 0x12a2128c8cf09b6 0x121623983730fe6 0x944254c7f31181 0xa8418045dd80ca))) (q (q (w 0x23242f483510c0a 0x1a042ee88c70b26 0x198c303861d061a 0x127c07584850cb6) (w 0x233c063837308e6 0x1f6c03282511182 0xc0645f809f133a 0xc0426a8373117d)) (q (w 0xc0603282511182 0x233c33484d9118d 0x94603282510602 0x1eb42e485310959) (w 0x231c2f08a308603 0x171c30d88c10cea 0x1104180899d0df6 0x153459d809f083a)))) (q (q (q (w 0x944032861b0cb6 0x16dc349409f818e 0xdce3dd85310603 0x12161d885b51695) (w 0x2322256c46d15ae 0x197c59d809f06e6 0x31c03282510c36 0x17ec60685fc80cb)) (q (w 0x31e05e86c6813f 0x1b12128c5130b19 0x219226cc5190de2 0xebc23f458d87a2) (w 0x19722eecc450f4e 0xef42a145e18c0e 0x11e02383da8bd3 0x116a1edc5e9117d))) (q (q (w 0xfc421784370106 0x2dbc183854b0a3e 0x128c2468c230cbe 0x22d438e83bd192a) (w 0x18ec31e88bf118a 0x94c11c43079196 0x1d865df88b88df7 0xb2c63047df8866)) (q (w 0xf441f88a9b10cb 0x145429a49b78fbe 0x28544f0c3b3118a 0x278424d4a3f885e) (w 0x2a6c4f0c45d0e3a 0x26dc4638a3f07a2 0x19445e87ed0fa6 0x29be2a688cb0ce2))))))) (q (q (q (q (q (w 0x26d61df89b50945 0x1dc652d846b0ee1 0x231a537ca6f119d 0x17544648593136e) (w 0x1a042c88065117a 0x232c338899d0fb6 0x233c537865b0c0e 0x29be3138a30936f)) (q (w 0x16142d785a90762 0x3172548ca150a42 0x2fbc42283b109e6 0x2a441e883e30982) (w 0x12f2548c8cb0ce2 0x19c451f83d113c2 0x17b42ae8b9893c3 0x181c46285150abb))) (q (q (w 0x27842a6865b0bd2 0x22f454888c70a3e 0x27245f689b700ca 0x19c43f68a7d0fa6) (w 0x20c21b49b79196 0x2a6c1d583d113c3 0x117464a84a308b6 0x12cc38e83bd0ac6)) (q (w 0x19c45b886d48757 0x22f425983071196 0x12c236ac8cf00ca 0xee424187390ec6) (w 0x7c1d983cb192a 0x145439cc5370a6a 0x22f42a683ab118a 0x208425986411196)))) (q (q (q (w 0x196c3038c968757 0x1b541d588c68ec7 0x1d8c28887ed0fa6 0x10e43ba8b95119e) (w 0xc1c4ce87db136e 0x19c403288bd0966 0x122c62e43ab9196 0x1b5638e83bd192a)) (q (w 0x32541d8842916c5 0x197c59d83728ec7 0x14843b1862714de 0x1e942a543738daa) (w 0xef42f485670946 0x196c303855c8dab 0x231428a87390a9a 0xdcc463851f0daa))) (q (q (w 0x2e5441086411196 0x29f428883ab117a 0x26743f687750fa6 0x26dc21c88cb0ce2) (w 0x19445e84b3060e 0x21c0418a5a86e7 0x9c3b689928757 0x12f41e884370b12)) (q (w 0x126c251845d08d6 0x28b43a583dc8abb 0x14c42d886928e73 0xdcc45f45318f76) (w 0xef45c784a286e7 0x18f445f88c5116a 0x1d2e03288bd0c76 0x10dc1d5818d16e5))))) (q (q (w 0x1d8e03288bd07da 0x1d8c28f86d5172d 0x1c741de84750946 0x1b5603288bd117e) (w 0x1e96248848d135d 0x23023ddcbfd0761 0x134a36ac3730daa 0x296c11c847506b2)) (q (w 0x264e4da843300a6 0x2e7c1d8849118a5 0x2de24dbc41114ee 0x264c4db8a7795ae) (w 0xfb42c2858f04a6 0x136f 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(23,14430126215),(35,2028463814962558657141726528421931),(50,783696710215524398),(79,9003105606939157643476),(99,122406174359336165880971270),(100,7822248248550802792584),(134,2332724719933924086383570313297926),(152,132506990280785),(174,1094503916161581102),(176,981886983952629915),(177,778304),(215,80273610948643),(220,91819019944070),(221,94018043199622),(222,98416089710726),(223,124804368777350),(225,14905419600110310195234),(226,92918531571846),(227,95117554827398),(228,99515601338502),(232,194621209362531),(240,986383984965828638),(241,76171477315286115515269330),(242,10847144912192706764806),(246,623993417178057513059625566343),(249,111225898334040836727963727),(250,819750800968704134),(251,1035923583082487942),(252,1035927981128999046),(258,8966104026352293486731),(273,76473560885451965942423598),(274,10994520702001000833034),(275,2150183021712667094620374800023562),(281,1062978718233223343),(284,837765199746654346),(285,1053937981860438154),(286,1053944578930204810),(288,1094504467595583690),(296,1062978718233084003),(325,95667176218673),(342,11289920813158069854226),(343,11289920815357093109778),(351,837769598330101906),(352,1089973376620331187),(353,1089971177462849682),(354,1089973376486105234),(355,1089973376620322962),(357,968369587530842158),(384,1139544862318100653),(385,1121523866068074670),(387,75264561477040871446601774),(393,1067481768171782315),(399,2596450523211359390422295739031577),(416,95665498415150),(421,94905178255162380384550943),(424,15705358563),(426,1121528814205984976),(441,616567285996249512051282239534),(468,7545947725658798511526516850327592),(469,7637735753124997619758),(470,14794739153262386675778),(476,1468216364308684806),(477,126455515111470),(490,76473524293741835720483018),(492,2028466290842674116885172300431366),(493,8560329705973861433390),(494,12175328513094859710474),(495,129207314841803),(508,8634067138824709456076),(512,66196621615661035415453742),(514,139104396091604),(541,63475173277808086433841299),(542,111225898334040836526432333),(557,131955691233424),(559,136905506611381),(561,1522266157712302098),(562,1139544311555875029),(575,8929215044004330766538),(578,9335174031211086184660),(587,1139531665762648237),(596,8966176083944451817518),(598,9335174031211086176467),(602,15827882927678319951952),(604,118211594150041),(610,1121529911972421813),(619,9187523510829667762350),(620,282282369181081190045405478946),(627,139104127639764),(637,138553297944732),(638,8707921672962785788108),(644,968389382633021643),(651,194620672491619),(652,194621209395299),(653,11806479192865622130736),(655,16242262243),(656,16242229475),(657,837771247731761298),(664,626472924513742985364279459886),(682,7674768884196946591880),(684,14429634631),(686,2121150446192557722812665691097265969380761747466729775150),(687,13282196222757367775272),(688,13282196226605859799080),(697,96718677800186443045756969),(699,492786358887057991742693032035886645616699),(710,114363101438023),(718,968369587665166382),(721,14610325769466728251436),(722,2515288693821595292415957181939761),(723,13429788193594314162220),(750,5111766455643455235414079143796938),(752,136904768422005),(753,9334903777295393333294),(754,14832795857),(755,7707632599821125204926016757661747),(756,1044962122311327951),(778,13724918087124272185396),(779,76473524293742936171790551),(780,13724936103172250435636),(802,13318999609771288756258),(810,511836192363073621732937076042714550034454),(852,1945625415956480094),(862,14351864145614343323654),(863,3121521),(864,990912328102043805),(865,14647012050793696149510),(866,14315123789751604543522),(867,14942159955973048975366),(868,15089733908562725388294),(869,15089887040847405711394),(870,3449143),(871,3023169),(872,3514655),(873,3547451),(874,616567288099385520728862064686),(875,3186967),(877,3318039),(878,3186971),(880,9335146996417437220910),(881,2842911),(882,11548112178695171801122),(883,3547423),(884,14499591230488700059682),(885,14647165183078376472610),(886,14794739135668052885538),(887,14499591248083033849922),(888,3187043),(889,139104933011640),(892,127008022716551),(893,1067455377946534026),(894,3350827),(895,3383599),(896,2973999),(897,41210936217144699076994581777021935658),(898,1364661064025686110),(899,2744623),(900,3547439),(901,3350833),(902,3186995),(905,97021019953573891794501692),(907,3547447),(910,127008023134415),(911,2580783),(914,129758144315491),(915,284378990019264943986674732126636339133730541925793826),(917,80273610948709),(921,3547457),(922,316949526648410567114448322582),(923,111225898334040836526440525),(924,2150183031385254387290908018622474),(925,73450951463264434129682638),(926,968389380283768878),(927,14942313105852063088706),(928,15052993570294320398402),(929,3318099),(931,711649014735487006),(933,6420043463831887527982),(935,111834013685666696307564626),(937,1616854393935183942),(938,3481935),(939,3514703),(941,851282595832750218),(942,1139544862318485723),(943,1035908187906162790),(944,113811131588654),(945,4766908534443597764173621613019182),(947,1094505017350930478),(948,9298244509318241820880),(950,932332543839166510),(952,7933059314082510848046),(953,1089951383434608754),(958,316949526648496156400572629071),(959,95207631224151948569313340),(961,1080944184179867760),(964,14832853149),(965,3039591),(966,9298280542513911357651),(967,39881505258598139870402266897112940590),(970,968382783214002222),(971,13318999627365622546498),(973,3383659),(974,93696104915636708130045999),(976,3481963),(978,1103511116020621519),(979,9298240006267967611082),(981,702641815480746012),(984,118210788843655),(985,1661898639432138846),(986,316949526648496164097959379024),(987,34156139369259239916372048),(989,9335174029561348980940),(990,9298275992726473170974),(991,3039595),(993,2393611570080244617397536708771914),(998,1116972981198831736),(1000,2596450522304259152304606664081487),(1001,3449191),(1003,1053922586415644778),(1004,11437526296992653131814),(1006,1044962122311319758),(1007,936862535503953966),(1011,316950433490457345656982569020),(1012,13872496542763753201752),(1013,52592885249115901642784795),(1014,1891582220428034142),(1015,1909596618937516126),(1016,2535603294400441313178694900719696),(1017,8966176086146227224622),(1021,1090000867430719627),(1039,684627416971264024),(1057,515045625707151577549691207726),(1074,968369586657976366),(1091,1139547611097555113),(1092,819735405792378934),(1094,837749804301860922),(1096,16712007797),(1098,927821796849270862),(1100,117659825176744),(1102,981864992377716826),(1103,69822329082286605218234503),(1105,2842959),(1107,623996742093045890855978270924),(1109,130870832208791221827944477),(1111,837771247530205330),(1112,126458267287635),(1113,1135006073687965820),(1213,133605361377478),(1214,797232803033186448),(1215,1504246261309063238),(1216,1504264403250921542),(1217,1612353544764842051),(1218,1612353544764842019),(1219,14430126151),(1220,13208413749512468447302),(1221,3383655),(1222,131951999451201),(1223,126454441230401),(1224,136350046027841),(1225,4442380080288389018192681278726190),(1226,932357836364718222),(1227,3449209),(1228,1094503917638443206),(1229,118211795427475),(1230,1860057023036440670),(1231,316949526759199150935728914488),(1232,3383611),(1233,1080950781651853342),(1234,3481959),(1235,15680263944040574664742),(1236,316949526759199144338659147832),(1237,39881505258598139870402276792717738030),(1238,316949526759190142087810760792),(1239,1058466873409683663),(1240,128653061865537),(1241,9150666052579115155654),(1242,118211460325511),(1243,616565172294936464210282266670),(1244,13825720415),(1245,128652524994625),(1246,116562259992721),(1247,116562125742219),(1248,129758144512043),(1249,11142297321521979711530),(1250,9039999100585275711690),(1251,1661854653933240334),(1252,1927611017446998110),(1253,118210788794503),(1254,128657491705979),(1255,14631485535),(1256,136353804632183),(1257,136354878374007),(1258,14631026783),(1259,11142315338119512449038),(1260,747772005199160331514836926478),(1261,1094477525801844870),(1262,282280554095039643588122443794),(1263,810746350761476242),(1264,932356186828841099),(1265,1117024664487215302),(1266,1558314196654440474),(1267,13577348635934796931113),(1268,132505379938511),(1269,8892366588004559020166),(1270,76171366630320822544023764),(1271,139104596893867),(1272,1139543212648366288),(1273,851266649557827642),(1274,117657543196806),(1275,127008022642823),(1276,3514721),(1277,707150362641645626),(1278,3383643),(1279,2892123),(1280,1135026965348048954),(1281,2842939),(1282,3416379),(1283,12483305530),(1284,14630789210),(1285,3121499),(1286,1134987379708313724),(1287,80273610948672),(1288,6862904954082770862138),(1289,2028448957264014187371642338213922),(1290,1040449725382910154),(1291,833265998635532440),(1292,3481903),(1293,5866753749205350662239),(1294,11437814556505862881302),(1295,11585361489697134043162),(1296,16980353181),(1297,316949526648410562715864842254),(1298,136353804632121),(1299,139103053766868),(1300,3416445),(1301,114852675792886374056296508),(1302,14315123807345938333762),(1303,1116992773750186014),(1304,136905574187238),(1305,100066228912182),(1306,120410952876179),(1307,716152614697943104),(1308,136355683164224),(1309,136351656632384),(1310,1139547611231699122),(1311,487320076652424365086622212236282994425902),(1312,1094504467595583658),(1313,3383631),(1314,1085489020191482032),(1315,3416411),(1316,139104933011688),(1317,1121524414682103910),(1318,1139543210836205744),(1319,2031745),(1320,8560329705972183711912),(1321,927837191353917486),(1322,990912328639307915),(1323,1134992872366907451),(1324,108203325499062034197168166),(1325,783706608773414958),(1326,121508115734677),(1327,14362591327),(1328,126454441230431),(1329,8633787858466026315806),(1330,8929278060856559296542),(1331,8929278060856559296607),(1332,711649014735487071),(1333,1085495067505434797),(1334,118211795402899),(1335,1139547611030405333),(1336,3481969),(1337,1445725857318355038),(1338,129206173802669),(1339,9335110971468977619118),(1340,94905289007684416478355482),(1341,316946806196426584322304458766),(1342,3449203),(1343,792727552393306248),(1344,3383667),(1345,9298244509318241452204),(1346,136351858475181),(1347,14362574913),(1348,833263249520951440),(1349,14362476609),(1350,14630912090),(1351,3039601),(1353,3039543),(1355,2028404384168011861222355525255174),(1356,113647623803040771750133816),(1357,563014830714929226),(1358,1116976274834137143),(1359,3416435),(1360,9150422825756194070571),(1361,819750797813686318),(1362,113260167282753),(1363,13825704014),(1364,990912328639144095),(1365,14631419999),(1366,86871887822873),(1367,108203214751035348977377327),(1368,927810247950049339),(1370,14056968456310526197786),(1371,2941239),(1372,129207784136843),(1373,276899939103890948608755821712823051342469842739109934),(1374,1058466322848465038),(1375,129207784038539),(1376,13577380161131920089105),(1377,34155991754748411714347022),(1378,930969599633477187580793126968),(1379,1139543212648317098),(1380,129206240657503),(1381,139104060407925),(1382,1139544862318485724),(1383,86871619919896),(1384,711635265403674654),(1385,100066162106422),(1386,916112505662629218849355423799),(1387,16980353243),(1388,139102919475402),(1389,14362984543),(1390,968389381894381715),(1391,86871888756766),(1392,95668115595310),(1393,128653464518751),(1394,267427390867306544109615136794),(1395,139104060407989),(1396,109412288167125514036142127),(1397,302090014530698913198681440282),(1398,3416427),(1399,2974007),(1400,139102986403949),(1401,2474746160557867147875230319001674),(1402,15975429839976319565866),(1403,14362476569),(1405,1139545411738575036),(1406,1139544862318362829),(1407,21270183513565901537836806884918157372),(1408,1058466323049865370),(1410,1080943079768596527),(1411,940873120095352196768440483900),(1412,1116927895785627673),(1413,14832787660),(1414,1094495120404332698),(1415,111225898334040836727767088),(1416,1040449725315760270),(1417,114363102093451),(1418,118211594346643),(1419,702630265642000443),(1420,544759813907200996390814662702),(1421,15680281961188467228714),(1422,1117025214578606288),(1423,1135044011537268948),(1424,968389382498336903),(1425,16616688732438838669006218255830958086),(1426,118207903088787),(1427,1135043461982617789),(1428,267427390867306544109615177754),(1429,2064513),(1430,95667175825454),(1431,932353984919879819),(1432,133605361377430),(1433,1139539913039519898),(1434,133605831188693),(1435,2596457951153826598147146302226480),(1436,1058466322915647686),(1437,16712106153),(1438,139104060145821),(1439,120410617782426),(1440,316950433490470860304155344952),(1441,316949526648410586908073803802),(1442,1085496717980950733),(1443,896305464665092210984210620443),(1444,1139544860908822701),(1445,1139547611231781084),(1446,1085496717980836042),(1448,968382783213879342),(1449,73752592532275843088703636),(1450,13356005721448725102666),(1451,109412682498185),(1452,109413823348873),(1453,1121528813870252208),(1454,1040449725517127830),(1455,11326598117525976858630),(1456,101714490368134),(1458,936862535235395729),(1459,111225898316026438285271081),(1460,13577380161132188983369),(1461,8966086009752881152046),(1462,7933050306882383601710),(1463,136905574195431),(1464,11677319199),(1465,95668115996718),(1466,11677319185),(1467,13577380161132188991567),(1469,1035925232752582790),(1471,1873567821918552158),(1474,8966176068551625236614),(1475,1715941834960584798),(1476,316950433490457350055968620636),(1477,15790989454375851376731),(1478,124524082349806706056069180),(1479,968374536876777518),(1481,9335169526511208890573),(1482,11677319193),(1484,11678236718),(1485,11678122030),(1486,15200693639618629533785),(1487,1121530463809020113),(1488,71032730754029767500349595),(1489,316949526648410569313740013594),(1490,316949526648410568763380154394),(1491,1139544861982810325),(1492,114363102478471),(1493,133605831123122),(1494,932356186828890247),(1495,968389382498762887),(1496,8634058125577939419334),(1497,9298244509318241714380),(1498,9298280544163245916381),(1499,15975411822828426936342),(1500,12282347566),(1501,126458267320526),(1502,9298280542513911357661),(1503,932340789974409262),(1504,1035945575999725770),(1505,129758144053323),(1506,326709955692433855183003170597991831126062),(1507,71334740708348416979001390),(1508,136904768413865),(1509,13577380161132188786736),(1510,2596450522303779523429746639978527),(1511,95668115193873),(1514,7674534665130284777607),(1515,856691382891383663475881893919),(1517,13208413754460270772294),(1518,136904701657257),(1519,134156726853715),(1520,9298276039463033012434),(1521,1099011914909294775),(1522,1121523315976364201),(1523,1121529913046130869),(1524,990912328638898323),(1525,11677319197),(1526,3514715),(1529,13208918160367315337286),(1530,133605092925590),(1531,1085482423054352430),(1532,9003002017000365203609),(1533,104579868472155366803333194),(1535,1012672734756945604285477224482),(1536,2596457951153457577688481755783197),(1537,1121529914053157077),(1538,8117274542246028501131),(1539,1094501717474189519),(1540,1139539913106686140),(1543,133597307232307),(1544,1053937981860438159),(1545,111528129788949442427977788),(1546,571993285587279193149851394094),(1547,1121528813870399662),(1548,810743601982406702),(1549,134156727500883),(1550,326709955692433855183003170595792673538094),(1551,76171514199766513923891408),(1552,8855220850442539720750),(1555,824250001340702771),(1556,118211594346649),(1557,1139539913509396685),(1560,316950433490457350055029080124),(1561,7707912399355435863853073401610289),(1562,8486466158589753516171),(1563,70730646931632093585334476),(1564,4807248026498936338816705732771920),(1565,470991175906181368355094357779100635717678),(1566,1139531666299707580),(1567,1139547609687875765),(1568,316949526648509678744729534546),(1569,76171182140359338062610634),(1570,76171182131347190535807180),(1571,5111766455643455185869535104852172),(1572,111834677768453349784174674),(1574,7490161800535186915374),(1575,66499000721098271756763182),(1576,127008761233513),(1578,542281515718759107548736012334),(1579,20771479616325677961960456857401491490),(1583,1139547610761887957),(1584,14429634643),(1585,16711614581),(1587,111230362459619672747278384),(1588,9335169527061367455956),(1589,66498742345067553988214924),(1590,118208171548755),(1592,95665632763950),(1594,12550783022),(1596,8377167517401439484404218207002698),(1597,11677417518),(1598,76473524199155247959220377),(1599,282280555201983913344918634514),(1600,118210788769875),(1601,13466573562360965169186),(1602,1094504467595583531),(1603,13208918160367315107878),(1606,39383146172226814787100439672032821294),(1607,7627097173532032990508998829146153),(1609,1139540462862180509),(1610,1089990971021230278),(1612,1139539913106366621),(1614,118210789040281),(1617,118210788843673),(1619,828755250437603473)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2242575,get4 s2242575 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2242575 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xebc3408bb31841 0x19bc32d8b1f0c0e 0x2a4646788cb118e 0x14d41f783b30801) (w 0x10064da8515147e 0x117456b8c4f0761 0x2a4430386270bd6 0x19bc200854d0cb6)) (q (w 0x100646588c70a2a 0x22d401d82ab0d91 0x40c16587490be2 0x126c25183b908ba) (w 0x14dc1d983cb003e 0x22fc44288bb0a6a 0x17ac2ce8c608557 0xaac2a6865b0c0e))) (q (q (w 0x22fc2888b951042 0xf2c21c84008797 0x1dd43ed87d314fa 0x19bc28a899d0fda) (w 0x22f445f89b7118e 0x232c460874b00ca 0x2b5c62f83b08797 0x231429083ca8803)) (q (w 0x10d21b9c3730daa 0xef450a89b5189a 0x167638e84750797 0x13422eec3ed0bb9) (w 0x35425146c98f12 0xf2e38e83bd0796 0x1b5603288bd117e 0xf442c08bc70f85)))) (q (q (q (w 0x11ac28983ab086e 0x32544f1845b0916 0x18d438e83bd08ba 0x22fc46088cb119a) (w 0xdcc03288bd0daa 0x1943ef88bc8dab 0xfc443284bc8e93 0x19445e874907a2)) (q (w 0x232c5c58bed0ce2 0x10a41f88b508e93 0x10e42e485910b0a 0x29c403288bd0e92) (w 0x232c33886350fde 0x2314290854f117e 0xdcc46688c90daa 0x1d3c2ae46d59182))) (q (q (w 0x1fb46468bed14fa 0x19445e86351716 0x2b3446786090ce2 0x1174228848b091a) (w 0xef438e83cb192a 0x232c4608065117a 0x1d2602984328abb 0x1dc43a5c3f10b1e)) (q (w 0x26d458e85ab0762 0x2fdc2908065117a 0x19445e88cd0aba 0x15761b986d5117e) (w 0x16742908c8d0b09 0x199c03288bd07da 0x11d43b146d59196 0x22f41de871d0946))))) (q (q (q (q (w 0x30e42c2474f80ca 0x1d3c46285210a9e 0x199c30486d50872 0x22f41f688cd1196) (w 0x29da36ac8c900ca 0x1b54467874f0a42 0x22fc03288bd07da 0x264a36ac55d06e6)) (q (w 0x163c2d68bf707da 0xfb43a785210b0a 0x1b5403288bd0aba 0xf2c45e455d917e) (w 0xf8c5a646d580ca 0x134406c8c548e9f 0x278a3b1c3ed135e 0x1b541b983bd17ee))) (q (q (w 0x19445e855d0a3e 0x1dc6233871c8dab 0x28aa070c0e101b9 0x1b5445f47c38c12) (w 0x7c3a283b88dab 0x111c30585370dde 0x1e3c4d5854f0892 0x19445d88c31192)) (q (w 0x18d43f687d3118a 0x12f41658c808fbf 0x10bc21a83d100aa 0x10cc0458b9a90cb) (w 0x15e45b883d110ce 0x1f7c4c9cb1d0b22 0x145403288bd0a22 0x2dfc576899d0eea)))) (q (q (q (w 0x19bc4668635118a 0x23242a782aa8fbf 0x29f43e9851500ca 0x19bc31a88c50fda) (w 0x264c25788211196 0x145403288bd0fbe 0x18d44628b7f15da 0x1f7e465866f119a)) (q (w 0x264e21783ef16a1 0x11743fe84b9179d 0x192c46485eb08a2 0x12bc41082ab0a9e) (w 0x22f43ef84390a22 0x26743ba851500ca 0x23143f68a7d0fa6 0x232c33788cd0c6a))) (q (q (w 0x157436a88c7117e 0xa2436542ab86e6 0x76429b4287850e 0x1d9c61d41d98aae) (w 0x26721b9c15d16d6 0xdcc46283418682 0x22fc3ba89fd0556 0x5640ad8a5a86e7)) (q (w 0x22dc5b68b0d175e 0x22fc33588c10cda 0xdcc33588c107da 0xaac03288bd119e) (w 0xdce1e8843282b3 0x117423b8a9b0756 0xeec254855782ba 0x22f446782ab0796)))))) (q (q (q (q (q (w 0x112c3fe843900ca 0x56646481590a22 0x296c0ae84710761 0x56445f44a98782) (w 0x2d545ef84bc82b3 0x1f2c1d4455d8cd2 0x80c12386cb0f32 0xea616a85c90b9a)) (q (w 0xea436ac4390795 0x177c44288c30a5a 0x1a04343877b14e2 0x19a42c987771452) (w 0x12fa1d4c8cf117e 0xae446088b70fd6 0x22fc45a845d08e6 0xd4431f85fb0bfa))) (q (q (w 0x1a1c30383a9118a 0x27f44ce8a290d02 0x19445e87750eee 0x233c46385930cd2) (w 0x1cfc3e486148753 0xeac1b9855c8ef7 0x17ec23984771182 0x2fb457686810c0e)) (q (w 0x26744e48b7f0fb6 0xd445dc88b50c7e 0x19445e83cb118a 0x232446385930cd2) (w 0x10e422587fd117e 0x233c0ac83a90a22 0x14c20acc8c90556 0xdce30d865f1676)))) (q (q (q (w 0x1ff42278c070761 0xd021d4cb750796 0x17ec23988c10cea 0x1dd41d488c506a2) (w 0x231c30d8065117a 0xaac466815906e6 0x10e41e58a308683 0x19445e83410a22)) (q (w 0xaac46681590c36 0x10e460a4159917e 0x1a1c32185770f6e 0x1e6c4ce8a290d02) (w 0x164c3ba877713fa 0xd0436a85108683 0xd064648065117a 0xdce1de851d13c5))) (q (q (w 0x2192298c065117a 0x1dd45f685110872 0x31ea2aec99d1392 0x19ac29888c70682) (w 0xaac0ac88cf0c82 0x264c21c85108683 0x18e44ce87750a63 0x231c3348b8f116a)) (q (w 0x2304239815d16ba 0x56415583bd0682 0x22fc03288bd119e 0x91c100828c8683) (w 0x30742c983990b96 0x1d042ab870b118e 0x112c22384490ffa 0x1f3c28886570872))))) (q (q (q (q (w 0x267430887750f5a 0x22ec461866b1356 0x153c31b8065117a 0x26aa100c8c9118a) (w 0xd4433485fb0c0e 0x230423987f3118e 0xaac0ac88cf0402 0x1572100c8bf0682)) (q (w 0x22f41de867518e2 0x2a8c32a428d80ca 0x1e043bc8717132e 0x2e3c29888b50c72) (w 0x23042398b5d01d6 0xef41b988c7051a 0x22f415581590c82 0x195a146c8bf00ca))) (q (q (w 0x19e44ce87cf1546 0x18dc5dc8c75116e 0xd0646488c50a9e 0x22fc1a086e11181) (w 0xaac0ac8201051a 0x8061d488be82b3 0x1dea146c065117a 0x10ca1a0c2d50912)) (q (w 0x11dc58a437387e2 0x11a430e85fa8a63 0x1a1c1a086808abb 0x2e6c4de85568683) (w 0x1fcc460815d08d2 0xaac03288bd117e 0xaac14683bb119e 0x154c12386ec8aaf)))) (q (q (q (w 0x18542e485cd0f8e 0xd0424482d5088e 0x1eb43ed8b690d02 0x19a42c9899d183a) (w 0x23141dd8557118e 0x22ec46188cf051a 0x232415585df110a 0xea445e428d82b2)) (q (w 0x22fc51882ab00ca 0x2334155828d0c36 0x22d41de8c9c851b 0xea631b8639118a) (w 0x12bc41083bd0f29 0x15de03288bd117e 0x19a42c9899d1739 0xea44678557118e))) (q (q (w 0x22f445f84af1042 0x15dc462854f00ca 0x155e14688c902b2 0xec430ac3e31329) (w 0x22e459683ab0c87 0x22f40ae846908ee 0x7c1dc465580ca 0x12f42ba878f0a6e)) (q (w 0x1bbc3a2873d08ba 0x22ec46185c90b2a 0x1eb446488c50a9e 0x1f4c4e48bed133a) (w 0x19445e83a90fda 0x129c32a88c70a1e 0x22fc25788210956 0x1b8446086750aee))))))) (q (q (q (q (q (q (w 0x22fc2ab8655118e 0x7e1558159051a 0x10ba0acc40b0ba9 0x17cc2f4428d87c6) (w 0xea62b18b6f0e3a 0x162c22689b51085 0x11dc23487670762 0x11dc24f43b982ba)) (q (w 0x20c1d582cb0aaf 0xb2c2ab8a5a8aeb 0xb2e2ba843307ca 0x26d452d83f10771) (w 0x11a44f4815d08ee 0xb2c3fe43b982ba 0x19445e89b516ea 0x15de2ae83b08597))) (q (q (w 0xea41dc83510596 0xb2e03288bd119a 0xd44165844d0aed 0x19445e83a90772) (w 0x7c15588bf119a 0xea610785da8597 0x15de52d80290a95 0x19563b683ab16e5)) (q (w 0x1c741e5846913d1 0x10cc20588a68797 0x1ff42288575163a 0xee41e5864116ea) (w 0x10d21dcc065117a 0xec425484710aee 0x57428e874f0e96 0xf2e16c82be82bb)))) (q (q (q (w 0x61a0acc1591765 0x11c609a84c10dc6 0x7c15583b9117d 0x57458e43b98596) (w 0x11dc56e415d8b52 0x2c72254c4350756 0x57425483bd0c2e 0x20843fe88bf08a2)) (q (w 0x22f43208b9516ea 0x7c16583b900ca 0x1024585401f8556 0x180c1a984ce82bb) (w 0xaae310846d0d2a 0x29c42bd8b69008d 0x2dfc3f78bc515da 0x22ec461863b0a2a))) (q (q (w 0x23242c9866700ca 0x2e846224047918e 0x10dc01389f70a42 0x134458c814d077e) (w 0xf0421b42cb87da 0x52c22d8a5b0756 0x134423f852101b2 0x1d8c4d783ed0bba)) (q (w 0xeae23784ce86a7 0x2dfc5768a9f1575 0xfb446386670a2a 0x1394422814309a2) (w 0x7c26d88c109aa 0x2fa21dcc065117a 0xc1c466446f88f2 0x1c72183c8cb0c6a))))) (q (q (q (q (w 0x15d61de84a301aa 0x15de06c80d116b9 0x31a22eec6070bdd 0x198a301c3af0b6a) (w 0x195e2b38617866a 0xec236ac20703e9 0x26ac46646e18822 0xf6a371c6070c36)) (q (w 0x26743d685c90a9a 0x167445f43db8b26 0x22f400f84db1182 0xd4a2cec8cf00ca) (w 0x147c1ed42cb8596 0x22d431e82cb118e 0x211428684d51772 0x7c26d88c109ca))) (q (q (w 0x232c3338065117a 0x2e621a9c8c9119e 0x1674462863b0772 0x11a1dcc8cf1196) (w 0x11441a988c50596 0x22f45ba87fd0772 0x138c27084d500ca 0x139442284db1182)) (q (w 0x11e465801f119e 0x10a452d89cb117d 0xec423684cb14aa 0xefc45f42cb889e) (w 0x10cc21a83ef14b6 0x2114023846f0caa 0x233c26d88c109ca 0x19445e801f09aa)))) (q (q (q (w 0x208416587fc86a7 0x2114023846f172a 0x230403288bd09ca 0x7c26a88cf09b6) (w 0x328a023cb7506a6 0x2dc443388bf077a 0x19445e8b951042 0xd4e09f818e8597)) (q (w 0x2d405882110bc5 0x2c4c02f81790773 0x10341dc869687b7 0x296c4cd83b10816) (w 0x10d41ed88bf077e 0x20843b083b98866 0x137442284d5172a 0x19445e8047003e))) (q (q (w 0x23345518ac487b7 0x2ee446288c914de 0x19c43f689970a16 0xb2c1ed844f0762) (w 0x232c00f8047060e 0x2e6c03288bd1182 0x80610083ba8597 0x12a42278c7d0761)) (q (w 0x2e5441088bf077a 0x22f400f84d5008e 0xe0c2e0430780ca 0x188434886950ece) (w 0x21121ddc44f0762 0xc1e00f84dd060e 0x22e413b8bbf016d 0x1eb42c880350b9a)))))) (q (q (q (q (q (w 0x1b8c4ce86910446 0x31d441088b70cf2 0x8041dd8307172a 0x2114286850b09aa) (w 0x19445e801f09ba 0xb2c5cd80471192 0xee441042019182 0x21141008451172a)) (q (w 0x135402388c109ba 0x1d8403288bd003e 0x2dd43fe8065117a 0x3d41f78a5a808f) (w 0x50c0c781e109a2 0x2ee445c8395033e 0x22f45ca882118ea 0x7c26a804700ca))) (q (q (w 0x211403288bd0ec2 0x280c1a4401f97d6 0x196314865e808f 0xd220f0c6bb1171) (w 0x2adc29a42018da6 0x7e0f0801e8447 0x786309861118ad 0x6e2165c12d097d)) (q (w 0x128a183c02d01aa 0x4fc44443b9877e 0xf6e2c988de8777 0x11d4252842d09a5) (w 0xc8e19188e4885b 0x146a254c51d0b1d 0x132421b44e194e6 0xeea264cb21077e)))) (q (q (q (w 0x19a458343bb8282 0x9e413e86c489c7 0x170633c8bd68b3b 0x70a2f1c4531499) (w 0x198a32ac27904fa 0x1b8e5ab8b590432 0x1c2e007800d1111 0x1c2a39ec19f11a5)) (q (w 0x144c628470b8012 0x1d860cf88688e8b 0x208a39ec73d10d1 0x24421b47638356) (w 0x4c62c881308ecf 0x2d5a3b6c40707f5 0x1dde05880b50422 0x32e0bc80cb02f9))) (q (q (w 0x1de612a82590d2d 0x310a3c0c20d03f1 0x17f23c7c2410a3a 0x1a023cac2b50c3e) (w 0x2f7c5aa47998c96 0x1f1e12a85d88f6f 0x127a3efc4151639 0x1fce23a87eb81a2)) (q (w 0x162c43e821b1585 0x147c2a6844d0822 0x15243fc8ae10762 0x25423984670a96) (w 0x29a45d78029010e 0xef421b806f00a2 0x26e452f8577142a 0x20fa014c50313aa))))) (q (q (q (q (w 0x2b2c4414577834a 0x1ee43e28b0f0bd6 0x1ee635286a70d42 0x1ff64dc83b914bd) (w 0x1a5c369835d0691 0x2ad23dcc6a50f72 0x210e2ff86870542 0x21162c58c470b22)) (q (w 0x2b840e9827704e9 0x29c453c853b161e 0x1f8453389a11316 0xd442718b350fb6) (w 0x21ac1b5884515c6 0xecc215815b00ae 0x220c41f8a6114d2 0xa4068849b005e))) (q (q (w 0x124456b8789024e 0x1a8426584d309aa 0x21f421c86a50d4e 0x27541d88467093e) (w 0x26e42848a5f1372 0x275452f83b108ce 0x14264dc844f08a2 0x3122422c36b1651)) (q (w 0xd743cf869514fa 0x2114572857b1106 0x21ac41f85910442 0x131c0ad814b0836) (w 0x117435286a7024e 0x26e40418432898f 0x21c21848458a12 0x134c4ea4865877e)))) (q (q (q (w 0x297c4ea84750fd6 0x22144228a68910b 0x14244dc8a5f10ca 0xefc0438434908b) (w 0x21943f98a6890cb 0x21141f78a5f0a12 0x133a3f9c9b913aa 0x1e24556488595ae)) (q (w 0xec44cd8acf099e 0x29a423a87f307c2 0x21141f7850910ca 0x14264ea8a5f1372) (w 0x297a3f9c1ab02c5 0x1fac53448458936 0x133c42283bf0fd7 0x22de0d48ace914f))) (q (q (w 0x2754266814715bd 0x26e41df8a690a12 0x15da45cca5f108a 0x275445c88c38f12) (w 0x196a45cc5090ff2 0x230c4ea48c5976a 0x15da461c5090ff2 0x22e446184cd0296)) (q (w 0x22e628487f913aa 0xf841d8899b116d 0x275445c83ef14d2 0x26e452f8845077e) (w 0x17b2422c5090ff2 0x27b451848b78552 0x2a3c2e448b9963e 0x22043de854f0bd6)))))))) (q (q (q (q (q (q (q (w 0x230e35286a70d42 0x2b4a3c5c78b0bd5 0x2764135838903ba 0x9dc29a87930e12) (w 0x2b843b485d90a9a 0x13440378091082a 0xec41f28b130866 0xecc1df8a6913d6)) (q (w 0x11d4571852d0d4e 0x21142398a6708ce 0x1a9e4dc8a5f13aa 0x10bc1f789b514d1) (w 0x27a44dc89d514be 0x119c23a89b90d4e 0x1a9e52f89d5108a 0x22e23fec0270ff9))) (q (q (w 0x297c4ea847308ce 0x1fe422588c30a5a 0x2b8c44185930a12 0x21fc53386a710fa) (w 0x117452f89d508e6 0x10443a546a7908a 0x297c1df8a690762 0x211656489b90b0a)) (q (w 0x161442286e11671 0x11d423984670a42 0x27544dc8a5f108b 0xdac42148c39592) (w 0x162c43585210b22 0x1e9402b815b0b1e 0x103c06883b114d2 0x2ebc35286a1093e)))) (q (q (q (w 0x2b24269812709aa 0x26bc52f8789107e 0x1faa350c9d51372 0x2ebc26986a11626) (w 0x220c3538ac91186 0x14b44ea89b914be 0x2b244228ad88d43 0x1a964ea89b914be)) (q (w 0x15da353c2dd0585 0x144268857789e2 0x26e421b87fd14d2 0x275423a85090ff2) (w 0x1d323d2c6a114be 0x2a4c17d474d8dd6 0x198c303830d0bd6 0xa143dc47eb8cb6))) (q (q (w 0x10e44f5841110fa 0x12c093845d098e 0x13440ad886b0442 0x21fc57185090ff2) (w 0x14b4352847314ce 0x2b5c23a83bf14d2 0x26e43d283b10d42 0x131e4ea8a5f08ce)) (q (w 0x72c12a81f904e9 0x1a5c1c78629070a 0x2c4c208869118d2 0x56c0a584c715c2) (w 0xec4268805700a2 0x1e941df8a6915ae 0x11d4350852d1372 0x275452f846708e6))))) (q (q (q (q (w 0xf861f083b082b7 0x26e452f846702b6 0x2954453415b93aa 0x56c4ea89b914be) (w 0x14243fc89d50aee 0xc1c251415b8d42 0x147c2a584c78936 0x297c0ad8879077a)) (q (w 0x26e44ea83ef1592 0x21e41de89d512f6 0x142652f89b902b6 0xa450a85e509a1) (w 0x21e452f850913aa 0x21e43b889b902b6 0x27544dc8a5f02b6 0x8844e340298a06))) (q (q (w 0x101c22b415b961e 0x142606981bc8a07 0x134c268848b0bc9 0x179616e82be8aef) (w 0x10d2350c6050bf6 0x11cc30246a58eda 0x17ec16e86048edb 0x90c54b477188e6)) (q (w 0x1dc415f86048f4b 0x41444e477188e6 0x8340fa47b98212 0x128a2a1c5430a96) (w 0x6ac41747fd877a 0x21160b18ca31087 0x63c06c81411139 0x214c04580ff0972)))) (q (q (q (w 0x6ac0d3880b105e 0x58c42283bf035a 0x21164e78aab0052 0x482453c22104cd) (w 0x13fc42248c381be 0x231e289857e908b 0xd12464c4150b89 0x1bec2c2471f8e3e)) (q (w 0x1c042be46fb8b1e 0x23360d680108e03 0xa4049808b011e 0x23960d68806919f) (w 0x14040148163010a 0x225403f88e492f7 0x58c494884508ea 0x127c4bd85010052))) (q (q (w 0x201a472c5011252 0x2254415807f0352 0x2394013810501fe 0x239628080291252) (w 0x22c4bdc1a90021 0xa4472808f0126 0x264c0828af69327 0x264e01488e50116)) (q (w 0x26564168105103d 0x26524d5c3bd0a95 0x24c04789931436 0x58a049c02911ca) (w 0x2a2a467c8e5119e 0x233c0a88163085a 0xa4472808b108a 0x69c3d540938126)))))) (q (q (q (q (q (w 0x10b42648aa4885b 0x63c0aa81430a02 0xa40498163108a 0x63c0a18163150e) (w 0x58e04988450052 0x3ec264c7f31059 0x15dc21948cf8052 0x264e1f7815511cb)) (q (w 0x2b6c4c988cf13e9 0x58c04988450052 0x3fc3f98994919f 0xbf24c9c1091326) (w 0x1fcc41549b78d9a 0x58c46780ff1326 0x24c28088450052 0x41407a84c882c7))) (q (q (w 0x24c0b18151031e 0x150a014c8450052 0xfb42c74093877a 0x77c0eb8a9682c7) (w 0x1a4c20a84f88993 0x304c2e547f38d2a 0x198c32f854d0c0e 0x233e35f85ce908b)) (q (w 0x99a4c9ca9f0bdd 0xaa417b49b98e12 0x272e0ee8516938f 0x273e0a184f109a1) (w 0x27562c884390b99 0x446002800b0221 0x27661d8846d1109 0x278e2748c3d1109)))) (q (q (q (w 0xd124f6c5630a89 0x10ca4fac2a306ce 0xdf43494a038812 0x148c16b89df0b62) (w 0x17ec06d865f1676 0x163a50dc61b0bfa 0x29ea515c5870816 0x1fe251fc6b90506)) (q (w 0x7a526c07500fa 0x68c4254a5394a6 0x21c40cf890294ab 0x21b40ce880294b7) (w 0x29862d6858694bf 0x14533c3c50a85 0x8c08f4a6987ee 0x6f41e0854b060e))) (q (q (w 0xe2c19b8a6907e2 0xec42ae846d091e 0x163c5158a611462 0xb5c4ef8523045a) (w 0x17ec06d8b3b0cbe 0x1ae44b940238bfa 0x11041418902860f 0x2dda1e0c5c90b96)) (q (w 0x2bd43544a698d6e 0x29de336836514e7 0x29e6481807d10d9 0x29ee00680090ee5) (w 0x2a1e00680091119 0x1eae00881a50f55 0x1d1a543c00f150d 0x2a2e0078009001a))))) (q (q (q (q (w 0x24006800f141d 0x53c0a98a0e951f 0x212c0d28802829f 0x69628e854482a7) (w 0x18ba548c48b08f9 0x24c2316c62d15f6 0x2182225c4430896 0x2062317c4db09ba)) (q (w 0x2122549c85f095e 0x16a42eb4a9589ba 0x1b2c3c381d09547 0x2aae1eb8420954b) (w 0x18bc42984e512a9 0x2ab630d86928c5f 0x43a559c6071835 0x2a2a55ac49f005e))) (q (q (w 0x2b5c27c4ab784a6 0x2aee2488a21081e 0xfcc561c14b09a1 0x115e1d78456958b) (w 0x1d1a564c20f0bad 0x17f2043c083010e 0x172a565c2e305ae 0xa6c5454acf8a9e)) (q (w 0x2aec34b4ad38532 0x69c4364abb8d26 0x2b862b185d695b7 0xe0c56dcadb107d) (w 0xb2a571c5b71576 0xde434942cb8cf2 0x29f42f843798c52 0x206c0d5886c95cb)))) (q (q (q (w 0x2bde2e9865a95eb 0x206a57cc1ab1035 0x18a43484afb8352 0x2c1e1eb84c09607) (w 0x14d258ac56310f1 0xf1a3c5c63b0f16 0x2c662408c95000e 0x1ed635685930f69)) (q (w 0x8c2fe82ff0cbd 0x2f8c01145818b02 0x7041564b1f8a3a 0x1b1c37b870f03ca) (w 0xd141a480170186 0x1bfc4d0826704d2 0x88433b839f0e5a 0x9a401e83488383))) (q (q (w 0x70439686ff1342 0x7061108677073e 0x28c2156c2210af5 0x1fe237bc5fd0a3a) (w 0x8e453f870f835a 0x15ac0e582190426 0xe3c1c482410b16 0x233c3424b2190da)) (q (w 0x21d426d88cf8882 0x2c841f183e710e2 0x1ae41c788670506 0x21b41b2854d10fa) (w 0x2c861c4886b0cda 0x186c30e88830762 0x21d237bc6f70c0e 0x2c37d4b2989b6))))))) (q (q (q (q (q (q (w 0x2cb60f581e9057e 0x181430f8b851516 0x5ea5a6c51d0bf6 0x15125a7c83f06ba) (w 0x2e145458565165a 0x9042c7878f04a6 0x5ec41f478f8a3a 0x1714600825f04ba)) (q (w 0x2cb6441866b0b22 0xf125a8c3bd10e5 0x34c5a88b57893e 0x21ca5acc00701b6) (w 0x16c5ac87470786 0xf14003847c96b3 0xf0c23b874696bb 0xec41f38b5c96c7))) (q (q (w 0x18145d58b6316bb 0x2d4428e805b16b2 0x1c0698b5696b3 0x72c530856e96af) (w 0x1d1c1e181ed0fba 0x17ec312862116ae 0x161c5a883f308da 0x2d6451583b11756)) (q (w 0xae452841ed8a3a 0x15bc596886b0716 0x2cd42c38a8b14c2 0x147451583b11756) (w 0x2cb644088830d56 0x1a0434184df169d 0x7ac517899d0fb6 0x72c2e285650a8a)))) (q (q (q (w 0x1254355866b165a 0x17ec44186070c4a 0x1641e2846908ca 0xfdc2828005009e) (w 0xec459a81ed10ea 0x2d642c38a2b0b22 0x2d44438851d07a2 0x18943c741ed9102)) (q (w 0x2eac23484650bf6 0x2b6a3c7c51d075e 0x17f417382e902f6 0x7342b78a510562) (w 0x28fc4364adb882a 0x84c10c80b3149a 0xafc0f585450a9a 0x2b6c3198a8b0bfa))) (q (q (w 0x16ac20885af10fa 0xf14433878f0762 0x8d402b8237009a 0x21c4002800b157e) (w 0x904129859116a2 0x14740f6858f0436 0x1e3c2738be0878b 0x90428e83c316c6)) (q (w 0x7b61e2887303da 0x2a2a1e2c66d0fdd 0x159c55b478f97ba 0x2d743ee8a2b0482) (w 0x2d4428e8b630762 0x1f760f6861f0c3a 0x159c2a280311699 0x147412082531516))))) (q (q (q (q (w 0x2e1411c4a3f83da 0x159c2a2803103d2 0x7a60f6851d1516 0x294401882bb0e8d) (w 0x22ac3ac4a4d8a8a 0x3340bd8981107e 0x21c41d9874701ae 0xafa455c66b0542)) (q (w 0x293445580071642 0x93c116822910d6 0xd5443e81e90396 0x1024205840d10ea) (w 0x28fc1e883e7080e 0x181c5a883b11456 0x18140f6861f0c3a 0x7a644187dd0a3a))) (q (q (w 0x7a42fd8b6310e5 0x27bc52041e98a3a 0xac45f28a8b0b62 0x147430d8a1b0bfa) (w 0x161c2c0858e8fbb 0x7b43ee81e9045e 0x18741d845818a3a 0x2a2c1178a2b0b02)) (q (w 0x1f740f482b117ca 0xec22c0c51d03da 0xafc5c288ab9456 0x1428e861d0c3e) (w 0x7b43ee81e90016 0x14742c080230b02 0x2eac455458183da 0x1e3a51fc51d0b02)))) (q (q (q (w 0x17f430f8a3f045e 0x7b43ee81e90b02 0x16ac1d841e98a3a 0x187c2c0c56f03db) (w 0x2a2c15885fd1756 0x8d411782410a86 0x152c106800500b6 0x1e3e0f489990a3a)) (q (w 0x8e406d81f10e8d 0x187c3ca85fb0bfa 0x1d1c0f882388fbb 0x17ec2fe80db056a) (w 0x28fc3128580947f 0x8341298a8b0fba 0x7a44cc851d0a96 0xe2411c45818f1e))) (q (q (w 0x167413341ef83de 0xbdc05f82af0e1a 0x1f54384871705f6 0x218c43683190ca6) (w 0x219c11c833b10ee 0x74c4cc854d0bbe 0x1aac30382c90436 0x28bc43488811106)) (q (w 0x1f7451f862303de 0x7a42a5878f039e 0x11dc43941ef8a3a 0x2f840f781f10e8e) (w 0x1f7451f86250c46 0x7a428e854b039e 0x1bdc2a141ef8f1e 0x11f431980070ac6)))))) (q (q (q (q (q (w 0x8a42c0848d0bee 0x266410681ef1516 0x7c628e81e90a96 0x36c23ec89f0e8d) (w 0x1bde384876e8c47 0xec41f384c703e1 0x1e3c31185fd1756 0x19ec11685810482)) (q (w 0x152c10681ef1516 0x7c60f489990a3a 0x11f400382bb0a85 0x2b8c2ec447d8a96) (w 0x220c30d856f0c47 0x11f42fe860503e2 0x2a2c1268229045a 0x8343c7858103de))) (q (q (w 0x7a44cc851d0a96 0x7a44d9899883df 0x157443941f18a3a 0x7bc51581f10762) (w 0x11a443941f18a3a 0x7b454586250bf6 0x152c10681f114c2 0x7bc2c381e91332)) (q (w 0x1640b341e98a3a 0x7be1f6843283db 0x7c635786b512f1 0x83651083830d35) (w 0x19bc28a89a70fdd 0x17dc06d82c488fb 0x1eb42e442dd85ba 0xf763a683dc8a97)))) (q (q (q (w 0x21a4517863f1629 0x34c18485e48b03 0x2eac234849f0bf6 0x21e40f4887e8613) (w 0x17de2b48a828bcb 0x18961c4839110d5 0x1a5a386c19f0e1d 0x86c2c5470f8b5e)) (q (w 0x101c208858a8e9b 0x11c633c84708f1f 0x5ca3eac0e30249 0x1f5408f82df0312) (w 0x3ec44447dd81c6 0xe3c5dc486781ea 0x269e3868a5e913f 0x219a043c08b010d))) (q (q (w 0x18845d340fd81fa 0x170628385c090cf 0x277a4d9c6ad161d 0x19b44fa49df801e) (w 0x1f0e35587c293eb 0x762271c6ad09c5 0x19dc15641d98c72 0x28fe1d28c7e855b)) (q (w 0x1dea526c66d1801 0x1adc0f9477b8a56 0x1ce61d1873883e7 0x26b22fbc1cb0bed) (w 0x1aac5a049ad8d66 0x1df635b877c94bf 0x323a3e8c6750fa1 0x14a462b4a618d66))))) (q (q (q (q (w 0xaae27482aa956f 0xf020f0c52903c1 0x6c426443c18d6e 0x13a635688448993) (w 0x2da23f5c63d0fd5 0x13cc63e48458d6e 0x10f6356843c95b7 0x297a238c50708e1)) (q (w 0x14043be4a5f8cce 0x1f4628287d08efb 0x1ed253bc6b114ed 0x18ec23e47b58cd2) (w 0x56e356815a88fb 0x18ce5d586330bf9 0x2392571c5150a6d 0x15043c04b0f87da))) (q (q (w 0x110c40b40318062 0xf5c5264781926e 0x2c5620383f6949b 0x1512590c3c70945) (w 0x1c641924b2d8ade 0x153c4bc47198dd2 0x16c11c4b4192ca 0x157a5a6c5870b0a)) (q (w 0x2443a3455f8c8a 0x28ac2e24095812a 0x153c4ba46458b0e 0x153c4b54b4f92c2) (w 0x3c3e64b5192ba 0x130a5abc009001a 0x18244a34b5987ae 0xf5c2bf4b5d9286)))) (q (q (q (w 0x188e2db862296c7 0x1a120afc0d102bd 0x10640364b699416 0x16dc316830080db) (w 0x3400781be8c5b 0x3c0dc4b6b8012 0x2db624686308373 0x194a45cc4911171)) (q (w 0x11cc0174b718a9e 0x2dd622e8c2896e7 0x26ca464c8c90b15 0x20fa35fc4e30d7e) (w 0xa143fc4b778342 0x199c5c387c296f3 0x2acc3424b7d8d56 0x2fb43ed8ab3897e))) (q (q (w 0x2e0633589c9133a 0x30c25bec63516f9 0x7a443d4b838cd6 0xaa417c41e990fe) (w 0x2e16084899485f3 0x24006800f103d 0x2d265a48694970f 0x3c00680090fad)) (q (w 0x3c00481ba971f 0x3400488949723 0x77446b4b95801e 0x4a44294b97925a) (w 0x88438089d69733 0x1efc2f647018cee 0xaa43398515055a 0x2e6e2b18a508f7f))))))))) (q (q (q (q (q (q (q (q (w 0x2baa5cec61b0cb9 0xd22575c6770442 0x114c1d84ba18cee 0x2e6609a8b98974f) (w 0xbda5d7c6590d25 0x14540ee82ad15de 0x1e5a577c2a90c7a 0x80c2b08403090e)) (q (w 0x15fc2f885ed079a 0x2bbc13385370a76 0x286433785150442 0x2a7c38a87a1134a) (w 0x77415482f70e22 0x2c2c01743cd8c7e 0x19cc33788f68ac3 0x1c5631f89608e23))) (q (q (w 0x1eaa3cbc0eb093d 0x1eae006800f0012 0x2bbe0968135107d 0x3b60ee80ed1065) (w 0x3400780090ebd 0x29ee0078a7a9617 0x1c1e13487070845 0x7744dcc9b90d51)) (q (w 0x2ed622885da9767 0x1e921e2c6ad0789 0xfe1358267007e 0x99a3d2c509093d) (w 0xa9c17e4bb98436 0xb4c0e14bbf817a 0x6ea5e2c52b03fa 0x43a5e3c0f90202)))) (q (q (q (w 0x2c00283330656 0x2cac3148a4e821f 0x5cc03584f6979f 0x158c3314bd182ee) (w 0x2144278869497a7 0x250a5ebc9471272 0xa2c4874bd98c7a 0x7744ae428b960a)) (q (w 0x2c1613589d711be 0x2f7e28d8307073d 0x1c4e28d86b10e25 0xa7a270c6b109c1) (w 0x2c15f4be3841e 0x2c4108829e97cb 0xcd45ca4be9816a 0x11c2604beb8666))) (q (q (w 0x96405a40478cf2 0x13540bc4bef84be 0x182430984d897e3 0x142c34286870492) (w 0x2ffa26ccb7f1452 0x111c39b4bf786da 0x1c7e38f82668e6f 0x2a9630486131549)) (q (w 0x5ca3ccc7990a21 0x2d7445b4bfd80be 0x22de4a3866d1286 0x18fc5ec851d1279) (w 0x2ffe0a481be96bb 0x2cda600c5911909 0x4cc35e4b378cd2 0x168e37585a29817))))) (q (q (q (q (w 0x162a100c2010d51 0x2262375c5ab07c6 0x60439a48998b5a 0x24140cf8872981b) (w 0x2aca60ac3931827 0x1af2559ca29148e 0x300c1d84c1b81e2 0x2cf62db8b3c983b)) (q (w 0xb2a54cc6071531 0x121c30c44dd89ba 0x35c06681769843 0x1a8206bc2c7019b) (w 0x1a542fa82dd019a 0x4e45d240cd81ae 0xb1e30d869481af 0x2dc2611c3d71251))) (q (q (w 0x19cc4a14b718d66 0x99c1798344984b 0x30a6525866285e7 0xe52616c19f1209) (w 0x2afc4724c2f982a 0x2afe1f686fb02aa 0x9b429d82210a31 0x1b5c0798015003a)) (q (w 0xa8c153859d0de2 0x77417b82fb138e 0x22dc26c8a5e8daf 0x136c34344d99286) (w 0x2afc2ec89390b22 0x22de477866d08a2 0x11740a18a9b1271 0x1bec350818f07a2)))) (q (q (q (w 0x14003808501f6 0x305428e88b714ce 0x26743ed857109b2 0x250413e827714fa) (w 0x20b414088090506 0x1b5c49e81a710a2 0x1fb43e983650356 0x1ac435487090e2e)) (q (w 0xa44a3866d09c2 0x289449d889702fe 0x2414617894513a2 0x23bc46c8c15117e) (w 0x4f42288c2289b3 0x15fc2c880450bb2 0x1bc436e81d1055a 0x2e8415482a70b3a))) (q (q (w 0x24fc1108a7713ea 0x20240d386d709b2 0xa0c14081ab1282 0x1b4c3e98aed04ee) (w 0x2dfc27087090e2e 0x274451286a90fda 0x22fc46c88971276 0xd94358866d182a)) (q (w 0x5fc4a388ef120a 0x1b0209ec029185e 0x139449c885107da 0x1b5a26cc4d509b6) (w 0xecc64344e5873a 0x1b0622884350baa 0xa0c270830d0cbd 0x202404586c11282)))))) (q (q (q (q (q (w 0x1a142c88607035a 0x1f6c1b284d90d0e 0x19b43f687d3133a 0x2efc5d146c18d62) (w 0xa9e3548717054e 0x87c10e807b152d 0x99c1358315061e 0xa9c354870909c2)) (q (w 0x1ac41b2863f03ba 0x24a40d584e50cda 0x225c49d89190d82 0x1c5c38481dd02fe) (w 0x18fc3f687d30d52 0x1396358866d127a 0x24a429c854d1769 0x202435e807b0032))) (q (q (w 0xa042ce803d1282 0x2e8413682770506 0x24fc110826713ea 0x1b4c3e982a709ca) (w 0x77435487ed0e12 0x24ec48c893d0c7e 0xd94358866d112e 0xc34141851a8033)) (q (w 0x181c5b7865f1282 0x1ac433684d90d0a 0x14b4614403d86ca 0x13962a6866289b3) (w 0xc3426c84410b9e 0x19b44ce87ad09c2 0xccc44c46c18d62 0x25046148ae1066a)))) (q (q (q (w 0x24a436082770506 0x1f6c3548733007a 0x20b4358866d133a 0x251c00c852d0356) (w 0x13841768266807b 0x1ac433686a90e12 0x164415644e194ee 0x25043788ae103a2)) (q (w 0x138413b82830b3a 0x88453b89f50552 0x1b4c576803d127e 0x225c49d86a916fe) (w 0x6429686b10cda 0x3004341403d928e 0x1bfc4d08a2905e6 0x1ac4336872d0e5e))) (q (q (w 0x22c32144e186ca 0x8741e7855e8c87 0x27e413385cf0a22 0x1f843f1870914e2) (w 0x1ac433686850fca 0xf7c26846c186ca 0x135426d89390286 0x190c49484410d82)) (q (w 0xbc4428880909b2 0x6b41868315061e 0x24ec270851b034e 0x642968641112e) (w 0x292c26b43df97b2 0x181c30e83df0506 0x642968b5d0046 0x22fc4a3803d17b2))))) (q (q (q (q (w 0x268417943df91b2 0xbc438f42f38dfe 0xbcc396851b05de 0x307226bc3650cda) (w 0x292c57085db0822 0x135c13b82831282 0x2f641ef893f0442 0x4f400c852d007a)) (q (w 0x22fc46c88ef0052 0x30bc4828947182a 0xc740ea82f68033 0x4f60978c0a807b) (w 0x144218ec0ef1835 0xb3c34243df8956 0x13861108a7289b3 0xe7a321c0eb1439))) (q (q (w 0x1f4c360c1ab0dae 0x1fb439987090e2e 0x1b7631f86bb0d52 0x276236bc1ab0dad) (w 0x69c42881431666 0x24fc49c89430dff 0x1b7433b86790ce6 0x24ec512819f10e6)) (q (w 0x23644828029112e 0x18fc35d86c08dbb 0x24fc15084e08d83 0x144c38fca1b147a) (w 0x186c32e854d0a6e 0x18fc3f687d303ba 0x2a8c4a0465d91b2 0x14e413b82830a9a)))) (q (q (q (w 0x1b1c00a801d04d6 0x24fc10f821d0386 0xaa4270834505fa 0xc54187865d1286) (w 0x1c5c3e986c1061a 0xa9c50287330e12 0x2dfc0cf86a90fda 0xa444b893b1232)) (q (w 0x23640ee863f0d76 0x197637f8c12803b 0x19dc49f86791272 0x1b7400e86731286) (w 0x305445f8019120a 0xc34379401d91de 0x24fc2d48a408d83 0x54136821b0442))) (q (q (w 0x25040e186db01e6 0xa0c13e82790546 0x6ac1cf87d905f6 0xa9c39987090e2e) (w 0x225c49d86a9033e 0x305445f88d911de 0xa9e35d80290032 0x250c4e387170d51)) (q (w 0xa446c88ef054e 0x15fc49f42a78d76 0x1bc449c81d10dfe 0x2c8c2ce8139008a) (w 0x98c1a283490546 0x1ccc439839f04f2 0x1aa40cf8a0515da 0x24ec48c85df16fe))))))) (q (q (q (q (q (q (w 0xa400c88ef112e 0x23640ea81db0d76 0xe7a151cc15117e 0x1ccc1a2859d84c6) (w 0xaa45bf86a9140a 0x23bc15382a31286 0xa460a88bf11b2 0x62153c93d0d76)) (q (w 0x24fc33c89390cba 0xa9c33989430cee 0x744a289d1144a 0x2502153c8ef120a) (w 0x164413b828315c2 0x24fc110857b04ce 0x1c2438f85130a3a 0x19765bf86a915da))) (q (q (w 0xbce179872d073d 0x1b761418b6f1281 0xbce49f822105e6 0xa841778a3d16ba) (w 0x2d7450d42ef8c36 0x1b7413346ff91b2 0x8841a287211432 0x197417786ff127e)) (q (w 0xbbe30d893d11b2 0x1aec17786c10545 0x305445f80190052 0xbc417942a391de) (w 0x186c17782a30dfe 0x305445f88d911de 0x24f435d80290032 0xbbe31389e88547)))) (q (q (q (w 0xbc62f68c210be1 0x1b2c37887cb0a2e 0xbce18a830f0d8a 0x874179859d05ed) (w 0x2a7c3998717068a 0x13845bf86a9140a 0xa8c4a18bd90552 0x236447788971276)) (q (w 0x6433d8c15117e 0xa8e32086bb0052 0x250c2cec51d1435 0xa8c33b8673127e) (w 0x23bc00e893d054e 0x1b5a00ec9050032 0x5413e8b2300ee 0xbec19e826d04ce))) (q (q (w 0x1c2438b87d30fb2 0x1aec0ee86a90fda 0xe6c133401586c2 0x151203bc7d9067a) (w 0xa8e28e85fd1532 0x1042d3828313ad 0x24fc2bf857b0806 0xa8419e8b230546)) (q (w 0x24ec36587a91232 0x1061af889706c2 0x1aec1518a210199 0x741b1885106ba) (w 0x27444a2890511de 0x31a066c019144a 0x8842bf8ba5008a 0x10439a80cd127e))))) (q (q (q (q (w 0x70c36286f103a2 0x1dc0e981db03aa 0x2bb43848717132e 0x177c5bf86a90fda) (w 0x24f41af83610d76 0x25144e88a25002a 0x19ec0148905003a 0x236460a88bf0032)) (q (w 0x246449d889711de 0x1b1c10f80d68083 0x17c430580c108c6 0x1d0c5bf8a9f0bda) (w 0x2f40d580f280ef 0x145c1108ba5027a 0x1b1436d86f100ee 0x271c01e81db0386))) (q (q (w 0xaa435487350e2e 0x246400a80411286 0x22fc46c88971276 0xd8435d8029182a) (w 0x2414477801d06be 0x5651289d1128a 0x1a5434b862109cd 0x24fc49c894309e2)) (q (w 0x5433b86790ce6 0xd8c428835d0032 0x5648288ef003a 0x144c29b854d0cb5) (w 0xb1c27984f1013e 0xf60ee863f0c36 0xf44a18399138d 0x1aa43f687170fa6)))) (q (q (q (w 0x1aec014863f03ba 0xf61b1885106ba 0xbca020ca21058d 0xd8417b8397114e) (w 0x13c457840778552 0x4e402289390afa 0x3142ee8bd6813f 0x2e9404f86c7026e)) (q (w 0x1f2c17885170442 0x70c36286cb0de2 0x1c5c03b81db03aa 0x1aa45768a9f0e12) (w 0x250c5ec82a916fe 0x24ec48c803d0082 0x1aec014867b112e 0x21441af836106ba))) (q (q (w 0x250a01ec64106c6 0x19e43398bd70c36 0xd741b18015007a 0x23644778905003a) (w 0x6433d8c15117e 0x6610d88aa802b 0x176200ecad70d29 0x4d4559403d8b52)) (q (w 0x52020c66d09b6 0xe4443940158722 0x5600a887280ef 0x19b409a8a1f0081) (w 0x27e1eb85c08083 0x2f637787650961 0x2774264827d04cd 0x93412c858a8183)))))) (q (q (q (q (q (w 0x17642dc83b0818f 0x8841a240cd974e 0x4f603480b481af 0xa8e17182df0d25) (w 0x169a153cb450801 0xf5c57442f19906 0x1541fb42f38cf2 0x24140cf8014867b)) (q (w 0x24140cf8076802b 0x19a4335894c80ef 0x118e18c8846872f 0xaba258c66712a1) (w 0x15a447042af96be 0x30c15744e78e16 0x16cc2c542af836a 0x12c633584b089e7))) (q (q (w 0x15ee12e825515c1 0x2042116c22d09e5 0x112e22588070882 0x12c44aa867112ed) (w 0x13ce26d8b828963 0x11442b4829b0bb5 0x2a7419188228b4f 0x2a7458488268647)) (q (w 0x16e60068b908b67 0x18a42eec3330cbd 0x19c433a89688cbb 0x1b5e3d985ce8d83) (w 0x1b6e31f81dd1445 0x1b7631a86710d51 0x1bbe497866f1265 0x1bfe40a83190ffd)))) (q (q (q (w 0x200a38fc2831795 0x202a390c90300ea 0x220a3a1c81709b6 0x2a2433147659652) (w 0x246c3e8891e8f53 0x1aec48247b3874a 0x20261508ba28f97 0x2146495812d109d)) (q (w 0x255214ec2130539 0x18e442f48978cda 0xa6409e4899908e 0x25343378950827b) (w 0x1a40bc46c18d82 0x22de228813c914f 0x229a45fc06b02e9 0x32c0f648a78706))) (q (q (w 0x3940ba48d98836 0x472275c4eb1273 0xe040bb493b81c6 0x19e444b493d81c6) (w 0x24fe550896a912f 0x4824a0c32d194d 0x17c058494581c6 0x236646c8178928f)) (q (w 0x265e31e82a91745 0x4ea4e8c1a710a5 0x21fa09dc6c30dbe 0x6b43fb46c38cde) (w 0x144c29d46df834e 0x16040f9887c93b3 0x18f42f24a238a9a 0x10fc1ef45e58c7e))))) (q (q (q (q (w 0x130408684be87bf 0xccc30f865e821b 0x255433a896c887f 0xddc5454397872e) (w 0x164c4984a2586f6 0x118c42f4a4b925e 0x1c2c18c8b5688c7 0x299e072812494bf)) (q (w 0x29ce1c18381150d 0x2a66440863710f1 0x22a44ac89211425 0xe1c12d81749153) (w 0x17f406d852284b7 0x4e436349598bf6 0x1b941934a13826e 0x23a41108bcc864f))) (q (q (w 0xae633a82a10572 0xd2a372c1951095 0x19cc474434b8442 0x2a865058680953b) (w 0x16e2559c149141d 0x2ba61098abf849a 0x34007863d0ee5 0x21a2578c70b0012)) (q (w 0x2ca643f8b098c7a 0x237631e863b11b9 0x1c5646e871511c5 0x2e3a5abc1dd15c5) (w 0x25a25aeca870cee 0x1c4638888fb0cee 0x25a64a9863911b5 0x2d7e43d867710d5)))) (q (q (q (w 0x1fde0ca819d0fed 0x21f2596c1f51659 0x19b447b4b7996f2 0x2b4054841a9707) (w 0x19dc33488fe8153 0x23e411089669723 0x239c31c8978977f 0x21ec33488829797)) (q (w 0x21ec5118882979b 0x1fde3fb8ade9447 0x2b7e476807d10d5 0x21ac441815b10f9) (w 0x265e339899682b7 0x28025ebc67310fd 0x17944344897912e 0x21ac33c88748bcb))) (q (q (w 0x19cc33689769403 0x23fc33388fa9803 0x101c22a4c019802 0x18e447e4c0b816a) (w 0x14541564c1391a2 0x20dc0d5890e982b 0x19c433c88fa9837 0x67c0cc88269843)) (q (w 0x23c433989509847 0x67c57c49519842 0x20bc33c882495f3 0x238431c89709853) (w 0x208c31f8832985f 0x30e61c08a8e9863 0x2c1a361c6c310f5 0xcac0324b078cea)))))))) (q (q (q (q (q (q (q (w 0x2bee0ce8afa80cb 0x2bec3fc81990fe9 0x24ac03a880a95f7 0x24dc52586869877) (w 0x2e0e5c88b82987b 0x2d32621c9df1479 0x2e0c4b64c458b52 0x102402e4b839722)) (q (w 0x311e20784f69723 0x312647a863711f9 0x258631a863712c1 0x25b2625c63b12e9) (w 0x2782626c8ff0442 0x312c4b149e187e2 0x18ec499496192c2 0x8dc2c74963925a))) (q (q (w 0x3400481b89897 0x23b433c892a8373 0x31462a789a8989f 0x152a54aca9511e1) (w 0x26b43be899d0cfa 0x152e22086370a9e 0x71a33ec4411055 0x153c5604c539626)) (q (w 0xeb42d088449583 0x184c192871b0dda 0x1f3c3f489a90c22 0x26743d6854f0e6e) (w 0x153c36b43258c6e 0x37c08e43ad8c6e 0x1bb661288ee8daf 0x253a38dc5931711)))) (q (q (q (w 0x10445f747e989c6 0x26b22dec5bf0b7a 0xe405748458c12 0x309610c803891df) (w 0x252036c25f00d9 0x9841454095812e 0x97e07f8b84812f 0x29ca145c1b11789)) (q (w 0x18f44e34a7386fe 0x2aae2828aaa938f 0xbe226ec4ff09b9 0x1ab439b42f98c7a) (w 0x2b3e3598ace8e6f 0x35a1efc6b507bd 0x1acc56040d78cee 0x157e293855e9583))) (q (q (w 0x2a92316c1cf0c59 0x18ec3df4aa5836e 0x1c4e33687128f7f 0x168a270c67709c1) (w 0x19d41a545a38a52 0xbc629482f08697 0x13ca591c1b51645 0x1ad43cc44f38d5e)) (q (w 0x436338810c8f33 0x1c9a020c4ff0081 0x14041ef47278d72 0x14062828b0687bf) (w 0x1c4a552c52b1549 0x1ae438f471386ca 0x2c1e3568b368e3f 0x13ca066c2990199))))) (q (q (q (q (w 0xe0c59e44f389fe 0x436282810c89ff 0xae2020c6af0081 0x110c21142b98a0e) (w 0x1416567894e8887 0x2162283c2530b71 0x13845d186af825a 0x14be2978650966f)) (q (w 0x194641c86731049 0x2cf641a86771049 0x202e40086791015 0x13844e68b371299) (w 0x162c1388432966f 0x2e162398bba84e3 0x2f825e2c4730995 0x40f24c55966a))) (q (q (w 0x6d437489dd0dea 0x149429482ac8003 0x91c16681fb0002 0x275c1a58ba104da) (w 0x14144a940018442 0x26b443c41b59296 0x21aa0f2c87d1102 0x4b4280450597ae)) (q (w 0x1bd61eb87068dd3 0x28d2322c1bb0c89 0x308c57a49dd820e 0x82e10581f695eb) (w 0x2f5e48a88451221 0x2bd2611c1a91005 0x2f5c4874c578722 0x6ac4124bd79216)))) (q (q (q (w 0x18242794c5991d2 0x24443338bd698b7 0x199c4224bd7922a 0x211643c887f1106) (w 0x228448e8bf70e81 0x2d042ad859f16fa 0x17342938b4f0a9e 0x142c28782830b9e)) (q (w 0x67c1c888449683 0x67c1c8887c908b 0x21165eb8845169f 0x17bc32981d3184d) (w 0x24442a78a590c12 0x1eb45a0890b122a 0x2dfc54f899d0f9e 0x30044b087ed0fa6))) (q (q (w 0x243a5a0c4ab094e 0xe445a08bd7931a 0x128c24f83b308ba 0x7c42280150206) (w 0x21161c7838918ae 0x243410d85130b0d 0x16442c982670a6e 0x26944f381d704fe)) (q (w 0xf141928a711432 0x23a431b854f0cda 0x2424447890b122a 0x11240f043259202) (w 0x26144d68acf0b9e 0x26743d6854f1306 0x21e24f3c7ed0fa6 0xe444414b418722)))))) (q (q (q (q (q (w 0x314419089e717ef 0xa0c0cf8b410c6e 0x7c1758113064a 0x18943368bf68643) (w 0x7c1928321033e 0x315c1c4811305d6 0x2d3c4874321871e 0x1af2190c321064b)) (q (w 0x12fc51681df026e 0x26945f6873714b2 0xec26d89c914e2 0x241c31b854f078a) (w 0x242c48a88e9141e 0x225c4808909111e 0x67c1d68b408c4b 0x18944f3c2830a1e))) (q (q (w 0x14c425584a7003e 0x225c25183b308ba 0x54081849f08e6 0x315c1c488450642) (w 0x189626d84e28a63 0x22a2298c38f0a61 0x146c124840303ae 0x193c30986870a72)) (q (w 0x1cb43ed87d30c96 0x2a6c4ce87ed09e6 0x18dc25584a7003e 0x136c47c836512be) (w 0x243c4b9894f071e 0x11cc1d988970a62 0x40c24f84a308ba 0xe244228321002a)))) (q (q (q (w 0x19d4483432198ae 0x212c0a28ab28a63 0x53e0a7886d032a 0x229a1b9c08306e5) (w 0xec2422cbe91442 0x21142278a211272 0x128a422c05f0106 0x10941d9890501d6)) (q (w 0x29e448181870882 0x65409a884b108a 0x200c1c88af510da 0x1eb436887571582) (w 0x18dc33c899d1392 0x7c48588e9120e 0x11041d688789153 0x20fc500884510e2))) (q (q (w 0x67c1c88af5134e 0x7c4548283034e 0x2ace61188269153 0x243413b86770759) (w 0x1541f98c0b0882 0x17c42284d11206 0x21b40ca884b09e2 0x23a41c88af5134e)) (q (w 0xeb25a0c8a91216 0x21c41f9844116be 0x20fc278884509a2 0xe4457a89a710f2) (w 0x2d0414181a7033e 0xe2400f83211152 0x229c61c8176908b 0x5ca454c0351442))))) (q (q (q (q (w 0xcb400780690706 0x37c454811d0652 0x21b407b81951096 0x283c1c88af5134e) (w 0x2272196c8450642 0x1d1a5a0c88d0cf2 0xe040074b4f8722 0xd451088a702ee)) (q (w 0x3dc36b8bf781be 0xe4457a89a7107e 0x18dc4d4830d169e 0xe445004c0b8a9e) (w 0xeb42878c0a9847 0x1414278846e8a1f 0x21e2605c3911846 0xe4441f8c0b0a1e))) (q (q (w 0xa0c0d3819f169e 0x7c1908845065a 0x127c00a432d8712 0x95451086988a1f) (w 0x10e42c880b517d2 0x26743d683ad159e 0x9ec38c46998c6e 0xb4c303869904fe)) (q (w 0x242417589a9135a 0x200c089854f111e 0x18dc4ce87ad1582 0x12fa13dc90b003e) (w 0x9ec285801516ea 0x242c31b89c917da 0x241c33c81951096 0x21b40ca884b0296)))) (q (q (q (w 0x12c028839115ea 0x21b213dc8e9024e 0x36428742d38dca 0x9ec507850f81a2) (w 0x2dec10580b284f7 0x79430386988417 0xe444d3816110f2 0x9ec0cf801f0506)) (q (w 0x14402583210712 0x279c00f4699865a 0x1c660a5883e8dcb 0x67c0d386990722) (w 0xc84196827b0dca 0x121c39c46998712 0x21d2243c4c1097e 0x121c3a3883f028e))) (q (q (w 0x2fb4100821f0442 0x143422084470892 0x31441d689c90732 0x2a64435887703ca) (w 0x1b9434c839110f2 0x69c00f8283024e 0xe24196827b033e 0x1c6450041e58642)) (q (w 0x51c41f44478722 0x111c1c88a010e8e 0x9ec0d3819f03ca 0xc941c48321065a) (w 0x9ee23485fe83cb 0xc864748679120d 0xb4c0d3819f107d 0xb6c1c88bfd05a7))))))) (q (q (w 0x133a162c2c505b2 0x263c485432589e2 0x241c5ac8902865b 0x67c3a34447921a) (w 0xb4c0a781450893 0x11262248a0e829f 0x792243c19f0641 0xb6c0bd41e5871e)) (w 0xb6e4518aaa82f7 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,33069976172687890742095584226902422332824149508110),(1,14794586003383372562438),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(10,1753274),(12,129207784603691),(14,139104597270716),(15,11677712430),(17,9187577560622870315190),(20,95),(23,14430126215),(24,128106460790951),(30,1139543212648169648),(31,3367548648892260790728930442054176270729756678),(32,1032536902406527517464153514015),(35,232760536037143348928926007322),(50,139104932520117),(54,130302598029450),(59,1753271),(67,932325396946477086),(73,69823804979453883109982342),(74,932341339932188702),(75,131951059410991),(79,104576031414278396255363103),(84,71334740848004539675189385),(94,297135835857880420980431011864),(96,225993643518444017146163687565865960321770866845302794),(99,129206173704365),(100,7822248248550802792584),(101,990895282651816076),(102,132505379643537),(107,11585037196439035723823),(112,64383048328715367900954771),(118,69518842685763405895426071),(126,716156463526002742),(134,57491443542417847953778846112267059206),(135,9187311814154826997899),(136,963870386017198219),(152,132502963200081),(157,1338782645162543749576811622776838),(158,8892267487368790024334),(167,842260002139881606),(169,10470162496),(172,9298244509318241714379),(173,41875550106091177529371455989481717774),(174,14832787659),(175,8043492070650799120522),(176,981886983952629915),(177,1058470171944542378),(189,66497856869826268782346380),(210,1094503917638443174),(215,80273610948643),(218,911198831170329092483483123760),(220,98967590600871),(221,94018043199622),(222,98416089710726),(223,124804368777350),(224,11693284386781341629056450419557270302328657141794),(225,14905419600110310195234),(226,92918531571846),(227,95117554827398),(228,99515601338502),(232,194621209362531),(236,13208413748962376736809),(240,2535600817311215543840439949131810),(241,76171477315286115515269330),(242,614090803521052000414520516702),(244,1040418382992457758),(246,8043694749126906568850),(247,1058466322915647630),(248,16913465473),(249,13577366650333239771215),(250,819750800968704134),(251,1035923583082487942),(252,1035927981128999046),(256,316949526648410569313739948058),(258,8966104026352293486731),(261,569515288634114005683500318854),(262,1139544861982433437),(273,11474406295784888483910),(274,10994520702001000833034),(275,2150183021712667094620374800023562),(278,1058458625931436205),(281,1062978718233223343),(284,837765199746654346),(285,1053937981860438154),(286,1053944578930204810),(288,1094504467595583690),(296,1062978718233084003),(301,623988277693617491513252724884),(303,968361341193633816),(312,71335294263840300300902575),(317,1099011914171326642),(323,123616834470152191827386402),(325,1819518574713471015),(326,1058460275534569670),(334,1049436031634735248),(337,139104060121269),(339,76473745654671270997672155),(341,9335147000265996673211),(342,13355929156955920621615),(343,282270278373146871828672757766),(348,40379012496145511939448064938135117855),(351,837769598330101906),(352,1089973376620331187),(353,1089971177462849682),(354,599219200817050693290989592715),(355,1139547611231649980),(357,104575551798932480008347677),(361,1294492),(365,12802522322347705884742),(366,134704335896755),(375,9335174032310597722319),(376,307042983687456028022492430370),(377,109411771653779054783848495),(380,11437499272096421175318),(384,1139544862318100653),(385,1121523866068074670),(387,1135039056150757441),(388,1094498968695120058),(393,1067481768171782315),(398,117570471175457090184601610),(399,2596450523211359390422295739031577),(400,119859250683968),(401,1116992773347090489),(402,1139531116342124698),(403,2434136759790973803798492227059736),(406,15436333158),(414,981897982156300431),(416,34712091304463106888794960173574668351694030045250),(421,94904624852840169098043423),(424,15705358563),(425,716158662482223246),(426,1121528814205984976),(441,1058460275534078091),(444,1139547610761617589),(459,138554170359931),(468,1085495067505270953),(469,990912328840200339),(470,316949526759176625790766415920),(476,118211392749703),(477,6715331001493094449206),(480,13577731441903123890223),(482,15643401989337891192891),(485,851282596369686674),(486,163354646046384696539016463816118745096239),(490,76473524293741835720483018),(492,2028466290842674116885172300431366),(493,8633895950355312517174),(494,17614299378252118969355661541422415882),(495,1585333595462557769),(496,120410752016587),(508,8634067138824709456076),(512,1139547610761879756),(514,139104396091604),(534,702641815480746049),(541,63475173277808086433841299),(542,13577366650333038239821),(543,136905506594969),(545,12322848423038628798478),(547,7018293144695921301700897181007898),(548,86871217619078),(549,131955220938833),(555,117112015798416),(557,131955691233424),(559,136905506611381),(561,9150404801458388541468),(562,1139544311555875029),(567,1094495670428213395),(568,27808651491856696255627278),(574,38689869460746878073749542),(575,8929215044004330766538),(578,9335174031211086184660),(579,119859250683935),(587,1139531665762648237),(596,1094503917571096746),(598,9335174031211086176467),(600,138554707230843),(602,15827882927678319951952),(604,118211594150041),(610,1121529911972421813),(611,118210788909194),(612,2089335797133173826439968242941962),(619,309520977762821076142776508458),(620,940873120095352185220413956147),(622,1558295504352665629),(624,316948317316762585062955171887),(625,14020088508102268911676),(626,16711614569),(627,75264229273503114548084790),(628,616549754764057169553382670384),(629,8080633257327412322444),(633,563014832392724540),(637,138553297944732),(638,8707921672962785788108),(639,139104395567261),(640,12765628834750780792858),(641,114912791191696),(642,1089973375009251358),(643,130304208887976),(644,98416425255046),(647,12483518611),(651,194620672491619),(652,194621209395299),(653,11806479192865622130736),(655,16242262243),(656,16242229475),(657,837771247731761298),(663,7626502960197445134172656916693063),(664,119855022694464),(673,8523413684433464967302),(677,2596457951153937278609389536346191),(682,7674768884196946591880),(683,133605092409491),(684,14429634631),(686,1121529913046393045),(687,297137347494716228791800496162),(688,121510464946311),(697,96718677800186443045756969),(698,127008023109779),(699,120410550648986),(701,1121528813870096557),(704,8892380082307343507486),(710,114363101438023),(718,9335174031210683621558),(721,277331515939561726010775109666),(722,2515288693821595292415957181939761),(723,1121528812259319953),(729,136349642858551),(732,98967590625448),(734,9298240007368015487118),(736,12765561280205473407007),(750,136905573703833),(752,136904768422005),(753,1139543210634641553),(754,1058445978594369566),(755,7707632599821125204926016757661747),(756,1044962122311327951),(763,9298280541963685331113),(769,9335169527061703000269),(778,1058459725644046478),(779,136904768299161),(780,13724936103172250435636),(785,9335137965575863779358),(786,14020088508102268903484),(790,9335169527061702738093),(791,138553096110173),(793,9298276039463032750258),(801,11437814574652032737318),(802,623994324019996159026714984582),(808,1089973374606598168),(810,122105197422654854925770786),(811,136904701190297),(814,139104932503705),(830,927825093705998360),(848,8966135548799832473746),(850,70730204160228680669446282),(851,1103514961828012178),(852,1945625415956480094),(855,8633778846318163615771),(862,14351864145614343323654),(863,37783101309053563100954672),(864,133056612221051),(865,1089999763288317982),(866,14315123789751604543522),(867,14942159955973048975366),(868,120410080518298),(869,15089887040847405711394),(870,3449143),(871,3023169),(872,3514655),(873,3547451),(874,819752450638798982),(875,6789108968389319221384),(877,316949526095008244352936173582),(878,15938563406965527789659),(879,10470162497),(880,15906537681),(881,136902553567369),(883,3547423),(884,104576031414278396255363101),(885,1085496716705767594),(886,133055269781627),(887,1089999766509543502),(888,3187043),(889,139104933011640),(890,2170450587824128617949406171578382),(891,2842927),(892,127008022716551),(893,8670987639222433071242),(894,3350827),(895,9150404794861318774800),(896,32644945066125572801159182),(897,41210936217144699076994581777021935658),(898,1364661064025686110),(899,232756908816962640674497576974),(900,3547439),(901,819754099772031030),(902,10604380225),(903,1139539913106628796),(904,133056611958907),(905,37782916774043986778587184),(906,133056343490679),(907,3547447),(909,2596457951153826611661244591751260),(910,127008023134415),(911,13577312604387052888111),(912,927820692370874383),(914,129758144315491),(915,34714232176002165848896478907955065038720685539362),(917,80273610948709),(921,3547457),(922,316949526648410567114448322582),(923,1657393389933232205),(924,262473514573395310948597170186),(925,73450951463264434129682638),(926,12215107638),(927,14942313105852063088706),(928,15052993570294320398402),(929,1135026962529230864),(930,127006881423459),(931,711649014735487006),(932,936862535503929483),(933,1058470171206344843),(934,129758144315435),(935,1085496717980852429),(937,1616854393935183942),(938,3481935),(939,3514703),(941,851282595832750218),(942,1139544862318485723),(943,1035908187906162790),(944,100066161860662),(945,100065759207478),(946,1135026963468754974),(947,932356186829086859),(948,9298244509318241820880),(950,1094498968963571890),(952,73450582456316567458594962),(953,1089951383434608754),(955,7674741834561635860620),(956,139102986313901),(957,297140974714950986839901093940),(958,4501537040869742018639),(959,95207631224151948569313340),(960,1135020365459718225),(961,1080944184179867760),(964,14832853149),(965,302092432677621179267322363974),(966,9298280542513911357651),(967,129206643695786),(970,1121529913046163637),(971,14430126103),(972,63145469517485875874361892038515589200),(973,3383659),(974,93696104915636708130045999),(976,3481963),(978,968389380619190406),(979,9298240006267967611082),(980,9187523481139364069520),(981,810742502202245264),(984,118210788843655),(985,70730203804397573748940867),(986,37783285803524145908793424),(987,896342341883292443312474710090),(988,8043748777478558138458),(989,9335174029561348980940),(990,9298275992726473170974),(991,287236849716500806075570118703),(993,14020088512500852293692),(995,1085497266528559277),(997,1753217),(998,1116972981198831736),(1000,38689980141205272815878223),(1001,3449191),(1002,828761847775830152),(1003,1053922586415644778),(1004,11437526296992653131814),(1006,6678437513345541177480),(1007,9150670554528803848397),(1011,316950433490457345656982569020),(1012,940906973449409311594649436220),(1013,5050894432363975042791408939614230),(1014,1891582220428034142),(1015,1909596618937516126),(1016,2535603294400441313178694900719696),(1017,9335151499467107565724),(1019,10604478608),(1021,1090000867430719627),(1022,127008023109782),(1028,443221224191930836969710903322),(1029,981886983012835344),(1039,684627416971264024),(1057,119856968712257),(1064,8043708243427744768027),(1074,968388282986668167),(1075,1139544312226996437),(1090,139102919475354),(1091,1139547611097555113),(1092,819735405792378934),(1094,837749804301860922),(1096,16712007797),(1098,927821796849270862),(1099,138553096355963),(1100,1116992773615968284),(1102,981864992377716826),(1103,1499182),(1107,9335043388333347782801),(1108,626445115899108600113186021440),(1109,129207784603818),(1111,837771247530205330),(1112,126458267287635),(1113,1135006073687965820),(1115,8892262983769162653838),(1116,76171514217785311083938013),(1119,8117490716677812420753),(1121,828748653367836819),(1122,1135044011537268957),(1123,13356465093558519021610),(1124,76171182131344440615600298),(1126,657604719695413313),(1127,21270183535851543029098103294791221296),(1132,39216688545572550453213186462703657100),(1134,126456051982451),(1138,986402131404865678),(1143,53198934853679317580349574),(1180,8117526745474831425676),(1181,6789217056979600720008),(1182,9335043392731394293913),(1183,9150639005139001606187),(1184,824251650810232977),(1186,828761847775830166),(1187,7674552679528794251400),(1192,133055538217083),(1196,9003105606937009922230),(1200,136355684073591),(1201,1089997567486255182),(1204,1117012566570098778),(1213,657604719695413273),(1214,797232803033186448),(1215,1504246261309063238),(1216,1504264403250921542),(1217,1612353544764842051),(1218,1612353544764842019),(1219,14430126151),(1220,13208413749512468447302),(1221,3383655),(1222,131951999451201),(1224,136350046027841),(1225,126035018231867612016033842),(1226,5866749245605387747352),(1227,38689869402176441069002778),(1228,1094503917638443206),(1229,118211795427475),(1230,1860057023036440670),(1231,316949526759199150935728914488),(1232,3383611),(1233,1080950781651853342),(1234,3481959),(1235,1294480),(1236,316949526759199144338659147832),(1237,1040455773166624934),(1239,1058466873409683663),(1240,128653061865537),(1241,13577366650333239574576),(1242,118211460325511),(1243,15532689965059397697558),(1244,316949526648410562715864875046),(1245,128652524994625),(1246,116562259992721),(1247,116562125742219),(1248,129758144512043),(1249,11142297321521979711530),(1250,9039999100585275711690),(1251,11437499272096421175334),(1252,1927611017446998110),(1253,13060772240176380764199),(1254,128657491705979),(1255,1139531115805270173),(1256,119857237147713),(1257,136354878374007),(1258,13577871106269472759856),(1259,11142315338119512449038),(1260,13208891138769550884902),(1261,1094477525801844870),(1262,120410953146515),(1263,98968060395688),(1264,1058459725174284427),(1265,1139531116543705242),(1266,1558314196654440474),(1268,132505379938511),(1269,8892366588004559020166),(1270,1121528813870399654),(1271,139104596893867),(1272,1139543212648366288),(1273,851266649557827642),(1274,11585118260682304167978),(1275,127008022642823),(1276,3514721),(1277,707150362641645626),(1278,3383643),(1279,2892123),(1280,981886983952359454),(1281,995409880751382670),(1282,3416379),(1283,12483305530),(1284,14630789210),(1285,3121499),(1286,1134987379708313724),(1287,80273610948672),(1288,6862904954082770862138),(1289,122407096840672632358789126),(1290,1040449725382910154),(1291,833265998635532440),(1292,3481903),(1293,9335174031210683580598),(1294,11437814556505862881302),(1295,11585361489697134043162),(1296,16980353181),(1297,7464550726654371997607294589853726),(1298,6973711525362110013470),(1299,139103053766868),(1300,3416445),(1301,129207784546474),(1302,14315123807345938333762),(1303,1116992773750186014),(1304,136905574187238),(1305,100066228912182),(1306,120410952876179),(1307,716152614697943104),(1308,136355683164224),(1309,136351656632384),(1310,1139547611231699122),(1311,34458075586179676921987090),(1312,1094504467595583658),(1313,3383631),(1314,1085489020191482032),(1315,3416411),(1316,139104933011688),(1317,8855491110951476633678),(1318,2596457946922180315549132560752669),(1319,2031745),(1320,8560329705972183711912),(1321,113261375897646),(1322,10469507097),(1323,1134992872366907451),(1324,108203325499062034197168166),(1325,13825720398),(1326,121508115734677),(1327,74960116241692341310070841),(1328,931042135182654066981213962281),(1329,8633787858466026315806),(1330,8929278060856559296542),(1331,959367886237016200),(1332,1657386792527921231),(1333,1085495067505434797),(1334,118211795402899),(1335,1139547611030405333),(1336,3481969),(1337,1139514620849135674),(1338,129206173802669),(1339,37783285717932660224311338),(1340,927828388952268815),(1341,1089970077414260850),(1342,3449203),(1343,792727552393306248),(1344,3383667),(1345,9298244509318241452204),(1346,136351858475181),(1347,837768498281513018),(1348,833263249520951440),(1349,810742502202261534),(1350,14630912090),(1351,98967590600768),(1352,995415378779332754),(1353,1116978479696125980),(1354,981886983817895994),(1355,2028404384168011861222355525255174),(1356,1117019162029252638),(1357,563014830714929226),(1358,102262836715584),(1359,3416435),(1360,104879037781068981967093852),(1361,1139543212648366256),(1362,37783396502000237560561704),(1363,13825704014),(1364,990912328639144095),(1365,12322906976431257542726),(1366,1139547611231781052),(1367,108203214751035348977377327),(1368,927810247950049339),(1369,10201727040),(1370,7933045807683017572498),(1371,2535581007851665260734022372622370),(1372,129207784136843),(1373,139104060317884),(1374,1058466322848465038),(1375,98967926169768),(1376,13577348635934461386769),(1377,990912328102027403),(1378,1058466873409249419),(1379,1139543212648317098),(1380,1085497268139139241),(1381,133605830893749),(1382,1139544862318485724),(1384,711635265403674654),(1385,8892141388778314014750),(1386,916112505662629218849355423799),(1387,16980353243),(1388,139102919475402),(1389,9335146994218279608473),(1390,968389381894381715),(1391,7600896314764337471503),(1392,1121528814205984944),(1393,108203214805083494590242854),(1394,127243944051481690294075442),(1395,139104060407989),(1396,128105185681579),(1397,32644945066126123295170586),(1398,3416427),(1399,711654509138894875),(1400,8929043885775195013239),(1401,2474746160557867147875230319001674),(1402,1294488),(1403,1121530463809020081),(1404,10604445761),(1405,10604445840),(1406,1139544862318362829),(1407,21270183513565901537836806884918157372),(1408,1058466323049865370),(1409,1139547610761887925),(1410,747786514375139103323181146126),(1411,37783285803524145237590064),(1412,819742001586921502),(1413,1035926881885814886),(1414,1094495120404332698),(1415,1058466322848104590),(1416,1040449725315760270),(1417,114363102093451),(1418,981899631557959818),(1419,702630265642000443),(1420,73148498570861901959028942),(1421,15680281961188467228714),(1422,1117025214578606288),(1423,9187577560622870356153),(1424,1035946125620854918),(1425,2028404386284037923462673126735878),(1426,118207903088787),(1427,1135043461982617789),(1428,1089971175985963038),(1429,2064513),(1430,614090803558139169737283010694),(1431,932353984919879819),(1432,133605361377430),(1433,1139539913039519898),(1434,133605831188693),(1435,318540520673798003020703081439368277540911),(1436,1058466322915647686),(1437,16712106153),(1438,1053944577587634200),(1439,120410617782426),(1440,8043618165941666365563),(1441,316949526648410586908073803802),(1442,1085496717980950733),(1443,896305464665092210984210620443),(1444,139104597278893),(1445,1139547611231781084),(1446,8707921672960638042284),(1448,9150639029324163661929),(1449,73752592532275843088703636),(1450,13356005721448725102666),(1451,886400735683243987683269599279),(1453,1121528813870252208),(1454,8633913994994351669371),(1455,1053944577990287390),(1456,101714490368134),(1457,109412288162616967747461162),(1458,936862535235395729),(1459,111225898316026438285271081),(1460,104879037781068981966962748),(1461,124806650757288),(1462,1135041812513841332),(1463,136905574195431),(1464,113643491687329515422146616),(1465,133605361377415),(1466,118209782161491),(1467,711654507393826841),(1468,8855148803289835233310),(1470,4612231017210527318076),(1471,1873567821918552158),(1472,40378910957826702979563899946699030554),(1473,138554170097787),(1474,1094501167986827470),(1475,810742502202212376),(1476,316950433490457350055968620636),(1477,15790989454375851376731),(1478,124524082349806706056069180),(1479,1053941280395296874),(1480,66800715464475091397607563),(1481,9335169526511208890573),(1482,927840490828922958),(1483,8486430115490425069607),(1484,981870484633411611),(1485,75264524642109965081100456),(1486,1139547611231748280),(1487,1121530463809020113),(1488,11585037196439035658266),(1489,316949526648410569313740013594),(1490,316949526648410568763380154394),(1491,132505379938449),(1492,114363102478471),(1493,133605831123122),(1494,932356186828890247),(1495,9335174027362258354361),(1496,8634058125577939419334),(1497,2596450522304111578331673136586794),(1498,1085495067438088337),(1499,15975411822828426936342),(1500,1360181098931675174),(1501,126458267320526),(1502,9298280542513911357661),(1503,8855491099955487432747),(1504,1035945575999725770),(1505,129758144053323),(1506,1094495670428688586),(1507,968367938397724810),(1508,136904768413865),(1509,1135043457754038391),(1510,1135035759562022942),(1511,16443154561),(1512,623987674079266906143974391953),(1513,136905372786872),(1514,7674534665130284777607),(1515,16107421808),(1516,133055269232695),(1517,13208413754460270772294),(1518,136904701657257),(1519,792357796324009019919118565424),(1520,9298276039463033012434),(1521,1080965627274182828),(1522,837769598330101899),(1523,1121529913046130869),(1524,72543223806133316550246540),(1525,9187406391946964574286),(1526,3514715),(1527,1067467472507117710),(1528,846763051944345693),(1529,13208918160367315337286),(1530,133605092925590),(1531,76470351061902905220145289),(1532,9003002017000365203609),(1533,104579868472155366803333194),(1534,6936682921528617214091),(1535,8375664068916520566918),(1536,138554706968699),(1537,1121529914053157077),(1538,8117274542246028501131),(1539,1094501717474189519),(1540,1139539913106686140),(1542,2596450522303779365801560658665499),(1543,133597307232307),(1544,1053937981860438159),(1545,1116994974384054330),(1546,109412029912708484048576559),(1547,1121528813870399662),(1548,810743601982406702),(1549,16107372656),(1550,1121529914053157068),(1551,76171514199766513923891408),(1552,133053390217307),(1554,128103306305670),(1556,981886983549706264),(1557,1139539913509396685),(1558,1753119),(1559,1117024661198004336),(1560,1035927980054863896),(1561,7707912399355435863853073401610289),(1562,8486466158589753516171),(1563,70730646931632093585334476),(1565,8043708236831480209423),(1566,63143441561285572801942744025963020348),(1567,1139547609687875765),(1568,316949526648509678744729534546),(1569,76473745663672969002844328),(1570,76473450479738993033724076),(1571,1135028616763703505),(1572,1117019163908300858),(1573,1058470170803527819),(1574,9298212957725321977899),(1575,981897980947685454),(1577,7674777874904198037638),(1578,9298276039463033086162),(1580,12483493946),(1581,4612231018861204037692),(1584,14429634643),(1585,16711614581),(1587,111230362459619672747278384),(1588,9335169527061367455956),(1589,66498742345067553988214924),(1590,118208171548755),(1596,8377167517401439484404218207002698),(1609,1139540462862180509),(1610,1089990971021230278),(1612,1139539913106366621),(1614,118210789040281),(1617,118210788843673)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2242575 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a660cf83911101 0x1d220f2c1e51226 0xae443646e580b6 0x2e4c1d842b9921a) (w 0x2b1c127862c8e33 0x93c6224749988a 0xecc651483f958e 0x228e4f4842e908b)) (q (w 0x242c4748c151221 0x6ac3fa498f921a 0xd9427947f5835a 0x21b4441886b0f7a) (w 0x2a3a3dec87510fe 0x269c56989ad833e 0xca4162830a93cf 0x82c01a89e70712))) (q (q (w 0x20c45b80b1016a 0x1124590805f08a2 0x2bd408182d3134e 0x316c48a420b8722) (w 0x67c1ae8911120e 0xb4c4d387bd17a2 0x21c42288b1c8f7b 0x8842c8857f07ae)) (q (w 0x299443d886b055a 0x47a360c6c110ea 0x22a606f81031152 0x67c5bf8aed0d81) (w 0x1ef445489510e92 0x82c1c480df1336 0x269c169832d00ee 0x79400f839115ea)))) (q (q (q (w 0x53a03bc9610a42 0x540a7c2d30292 0x2c842288b128417 0x2bd408189a70892) (w 0x2bd41058103164a 0x1de0f280770722 0x12fa105c4871401 0x2fc2243c4db18c2)) (q (w 0x117410084bf06ba 0xae448686050442 0x4d45bf8a4706a2 0x11441b946c190da) (w 0x13541e883d48e93 0x127c22e84bf0986 0x4d424389150d82 0x291c474890710da))) (q (q (w 0x3021eac05f16fe 0xd9411084e10b36 0xedc4ec85848183 0x12f41ec83d103be) (w 0x127c438845d07be 0x1644060887b0e92 0x1a1c09b86130c22 0x220c1b2848709e6)) (q (w 0x1f6c3ba85df0eca 0x1c243f687d3133a 0x18dc5bf8a470d52 0x21bc43b88750076) (w 0x114438c40c190c6 0x1084303852e83bf 0x1354285850d0d22 0xbcc3e8857f0b22))))) (q (q (q (q (w 0x127c438845d07ae 0x1f3c43d822103be 0x1d545bf8aed133a 0x108643a86370fde) (w 0x30456d8ba70e31 0x40c1ea819f10d6 0x7941758449002a 0x18dc16989a715ea)) (q (w 0xf561c8820b065a 0x37c06e84770029 0xe241ea82bb01ee 0xe4400f8af505a6) (w 0x117422343d580ee 0xd4415c81df0c0a 0x16a42c541df920e 0x245456d81df0573))) (q (q (w 0x40c0f28907090e 0x2b6c15c842083bf 0x77c0cf886b0182 0x7b402b80150206) (w 0x49c0f282eb0892 0x291c16989a715ea 0x82c196863716fe 0x53c00f850f029e)) (q (w 0x1de03b83d50722 0x176c194829913cd 0x27ac0fb856d0616 0x5408184a31282) (w 0x2bd402f84eb03ca 0x11241c482c505a6 0x30603b8391134e 0x3041c489dd0029)))) (q (q (q (w 0xd445f040c180ee 0x133c26984f107e6 0x77c239801483bf 0x269c57a805f09d6) (w 0x3dc21d41df85a6 0x77c22484790576 0xb4c57a80c10712 0x1122060c0770722)) (q (w 0x30407bc14b028e 0x1de03b839105a6 0x54a060cb3509ed 0xe3c03b41538dbe) (w 0x77e15284c880ef 0x10650283650081 0x28c20fbc62104f5 0x11dc302427b8c3a))) (q (q (w 0x123c08f42b98576 0x5460a883aa8577 0x15d426381bf1355 0x10d402a82c5877a) (w 0x2f840ae87a68653 0x22e451843ab966a 0x1086047818e87ab 0x191221dc1050aad)) (q (w 0x17f223cc1bf038e 0x121e32f8b3b142e 0x158c2a282070bed 0x11a45dd42079736) (w 0x134e367839e8993 0x143e5dd851d0d41 0x14be10f821d1645 0x3a22b6c48b0971)))))) (q (q (q (q (q (w 0x3a608f812305c2 0x21222bac5a909f9 0x237a2cdc8250342 0x1d437a45f78c72) (w 0x205c49b8955189a 0x1402322c02912da 0x16cc46942db85b6 0x1acc35589728d83)) (q (w 0x24dc28089548dbf 0x10241fa46f592da 0x1ef63f4894c8e33 0xae01580270945) (w 0x24542c986ad1499 0x212c483890d1206 0x25c23f4c029121e 0x21ea412c6ab0d5a))) (q (q (w 0x22a643a88710fa2 0x22e60148135097d 0x242a4b8c9b11219 0xf1a4d8c8d30c7e) (w 0x115c62349d98056 0x201c0d6890293bb 0x209c25789a8900f 0xa451d86c11226)) (q (w 0x280631f87d093d7 0x2e5c11084d71371 0xa4497890311ae 0x29960d68914949b) (w 0x241a567c19f1219 0x4d416d4b4f833e 0x210e421890685b7 0x220c5acc19f1229)))) (q (q (q (w 0x6b4271881096f7 0x2d3c43a4b9386ca 0x2f86567887a969f 0x18e447a8c1f11f9) (w 0x67c4354c0b8c7e 0x308e4fe8500982b 0x309e41581a1109d 0x214a380c2830e01)) (q (w 0x6444364c398326 0x20620c8c84b104e 0xc7c4234c45832e 0xa442f88191132) (w 0x140419f84e2863f 0x1e845f687db0afa 0x1ab41e289c9133a 0x26c2626c0290b26))) (q (q (w 0x1ef2628cc310356 0x1f8a3dec90706ca 0x1ef422084b5896a 0x220a3f1c029129e) (w 0x12d42714c57833e 0xd940cf887d0882 0x27fc28844b58052 0x243c43684410b82)) (q (w 0x2f8401483d7096a 0x17dc4b544b58fc6 0x253c04f887c8b83 0xf5c5a38500813f) (w 0x2e022fbc79b13fa 0x1a82404c0291012 0x2dfc22e8aed118e 0x27fe61c8906918f))))) (q (q (q (q (w 0x15845f7807f038d 0x170e2ec84150b86 0x2e5429e8acb1289 0x9dc14d8299149a) (w 0xe4c00f87690b86 0x3fc251843b0722 0x122c27b840f0052 0x201c0d5882b0972)) (q (w 0x2cac27d833b112e 0x303c25e4a4d9206 0xf5c11080d70afe 0xa43cd89fd1342) (w 0xafc16c8bfc9343 0x127c2ff81bf0312 0x122c2498491166a 0x170c20784f70ac2))) (q (q (w 0x124e1c8843b09f6 0x181c32f81ad0dfd 0x1f6c1cf8685061a 0x26843ed8c330e5a) (w 0x225c26a89dd1376 0x15861b28b2b0676 0xc8c52f80ff1289 0x1a1418686070cbe)) (q (w 0x170e39687db073e 0x25744b5833317a5 0x6ac31f8639106a 0x26744d088df171e) (w 0x9dc14d82990b86 0x13541c885610926 0x293459584fb112e 0xd9419d8393003e)))) (q (q (q (w 0x26742e145618052 0x9dc14d829909ae 0x124c37fc02906ca 0x2a34110839111b6) (w 0x225c26a8561129a 0xe4c00f8b2b09f6 0x2dba2b0c0290676 0x117454d49458c3e)) (q (w 0x197c1a88aca93bb 0xa64547861f128a 0x2802565c4930536 0x291c5fd4b4788ba) (w 0x110c41387510972 0x6a601480750352 0xa419d88c71535 0x110c5658a3a8887))) (q (q (w 0x8840d488030722 0x1584483890d07ae 0x225c26a8393003e 0x2934595843b0676) (w 0x93414e41a98052 0x10542c585d90baa 0xa76245815d09ee 0x2672221c43b0a1d)) (q (w 0x139c2e1833318a2 0x31c14d86ff0cbe 0x2c742f9821b04ee 0x16142c585d90baa) (w 0x1054204829d0e76 0x110c24584f7081e 0x13541c9801f0722 0x13ec2e3833b112e))))))) (q (q (q (q (q (q (w 0xa41b281a91656 0x9dc31f8bb2853b 0x1764485850f8436 0x103c20a873b0b16) (w 0x110c245815d09ee 0xe4c00f839111a6 0xa4595833b112e 0x19120d4c1a9053a)) (q (w 0xcec3c088170502 0x2eec5a38964853b 0x12e441e4561926e 0x2f2c3e881ab08ba) (w 0xa6c14c88b3128a 0xe4447385610926 0x255426a896d053a 0xe4c00f89151656))) (q (q (w 0xa40d489370676 0x17642878964853b 0x103c20a873b0b16 0x110c245815d09ee) (w 0x7c14e839111ce 0x6a419d88970726 0x205a0d4c0291656 0x6a44d3429d94ca)) (q (w 0x21a431f88a88887 0x1c14136449390f2 0x143e01481dd0c7e 0x17642c085910fcd) (w 0x158601484d50ed2 0x15e41ef8599147d 0x22a457689f9026e 0x28bc5bf89c91012)))) (q (q (q (w 0x2cd460185131102 0x158420784f70906 0xcec44b85df09aa 0xa443d83d710ee) (w 0x6a41308297113e 0x1cfc32a81c08ac3 0xf7c32386110c26 0x2dbc22e88810fa2)) (q (w 0x40c3038599093e 0xe54342868705d6 0x294c4d087750fb6 0x218c43d8af50ac2) (w 0x177c26a887710de 0x110c595833b112e 0x14b41b281a914b6 0x103c24584f68383))) (q (q (w 0x181c2c885d90bfe 0x1a1434382970542 0x1b4c3ed801f068e 0x11c3b789fd0442) (w 0x2b3c09a83d70a02 0x2cac19d889709aa 0x2f9c1ca40478052 0x176458e829715a6)) (q (w 0x2cd427b840f082a 0xcec02381c106a2 0xd940d48a5b0886 0x48c01283c6808f) (w 0x33454141c18946 0x28ea2b0c5631806 0x98414b8561113e 0x11c417a80008ac3))))) (q (q (q (q (w 0x15845298a790696 0x4d448685df0a5a 0x279c2ec400190da 0x334081894108be) (w 0x244c469840f082a 0x2cd431b863f09ee 0x2bd400083511216 0x1dbc369870907ae)) (q (w 0x291c5bf876b0f42 0x296c43681350a02 0x2cac26a890d0352 0x11c014833b112e) (w 0x60d48b4f0886 0x1cec28e84150181 0x1b4c50f85fe808f 0x13dc3f2848b0922))) (q (q (w 0x13542c884150d0e 0x2a2a060c33b112e 0x176c2ec85690b5a 0x9240fd8a9685eb) (w 0x26241cf8537076e 0x13f4325864f0a26 0x2c7421c840f0a22 0x4dc30986870b22)) (q (w 0x28a44fc87d30272 0x1fb440484f30e66 0x2a643548b7f1392 0x21dc1b284d51102) (w 0xa443c886310de 0x2b4c22f83948493 0xcf413a434b852e 0x103c11481d30b16)))) (q (q (q (w 0x144c2ec8a8b0a6e 0x8c2c883330a9a 0x1a1c32f865b1676 0x13cc51487d30c0e) (w 0xe3c2f28b7f0fda 0xa4023887909aa 0x13dc20782f48453 0x2eec1ca848b08be)) (q (w 0x2bd4124834b0452 0x11c595833b112e 0x296c4d383650002 0x40c0e042298352) (w 0x67c11441c18662 0x291c45888b88453 0x135431b824996fe 0xa4023833b112e))) (q (q (w 0x225c26a824885eb 0x92601480470676 0x92431f81c111a5 0x242c57a82f51226) (w 0x2cac0d4822910da 0x2912000c001008e 0x45a741c1881e 0x144c62a40018352)) (q (w 0x307c6018c468453 0xbd620787de8493 0x13dc19ec48b1775 0x7021a5c04705ea) (w 0x236a221c409018e 0x15a45e4445f8c7e 0x40d48b7a88e3 0x240c1b28c3c8003)))))) (q (q (q (q (q (w 0x14041b2890c8353 0xa45bf8a471012 0x16061eb8c4c8ac3 0x235a2ccc90f121a) (w 0x170e49a86390722 0x2ac22f2c02915fd 0x26ea2b0c8090ac2 0xa45bf8a291726)) (q (w 0x191625c8c1a8c23 0x191e3e8859308ba 0x259c4b583df0e4d 0x20943438529114a) (w 0x1174322887c8c97 0x1a1c32587d10b26 0x6a43d9859906ca 0x1ccc51489f9026a))) (q (q (w 0x1aa45bf89c90ac2 0xa4412833b112e 0x170e2e18a5a8c8b 0x126c52183b31555) (w 0x1794271845d0fb6 0x30bc2e0864b8882 0xd9426a8391104a 0x164c22087f08c9f)) (q (w 0x67c43d887d1102 0x225c2e1864f096a 0x135432288250676 0xe443f884b48b87) (w 0x243451d84410b26 0x170c481890f1226 0xcec44b84d50c8a 0x19240f945c3904a)))) (q (q (q (w 0x1f6c3f0899d14e2 0x1ef44a9894d0fc6 0x13542e1892b129e 0x4412833b112e) (w 0x160404f45c38052 0x128c4ec818e813f 0x21f460d864581fe 0xf7644983dc8c93)) (q (w 0x2284327c3df03c1 0x153c4c2864e8cab 0x12f41d183dd0caa 0x14a409c8bbb08ba) (w 0xa42cf85a10c26 0xe4c13f801e8273 0x240c43684410b9e 0x192409c855b0ae6))) (q (q (w 0x1a1c3428127026a 0x291c35487331012 0x27244fc8b7f1452 0x1fb43e9899d0f5a) (w 0x19fc53041398052 0xf7c53484a7156e 0x242c2a784410efa 0x223c4818901121e)) (q (w 0x1f3c09c836506ce 0x27244ce89f90f5a 0xe4419641398052 0x225c09c89d30c6e) (w 0x20ea09cc8250676 0x6ac09388810c8a 0xd945bf88090082 0x1a644e940418052))))) (q (q (q (q (w 0x11c09c89130082 0x209419d889709aa 0x1062e185710002 0x194a09cc51d0755) (w 0x78455b868505a2 0x1bc428c853703f6 0xf7c2e784a7145a 0x10f4220854b14d2)) (q (w 0x27e43d687cf0fa6 0x27244ce87ed1452 0x225c2ef84d516fe 0x252448d85710676) (w 0x252c2a7892b1136 0x253c41285c30272 0xa402089530002 0x254c09c894b0c6e))) (q (q (w 0x10600085c30082 0x28a4343864712cd 0x1f5a09cc02916fe 0x3fc4fb818f00fe) (w 0x4e42c981ab106a 0x16641b286870876 0x4e60148b7f1452 0x184409c809f10f5)) (q (w 0x291c51481a90b32 0x15845bf8127026a 0x419d889709aa 0x28c204fc0470052) (w 0xd9434281398c0e 0x135402081a90b32 0x404f8b7f1452 0x6a6014833b112e)))) (q (q (q (w 0x28c40f0c5f30f4d 0x2eec22e84bd07a2 0x225c5bf8a4709aa 0x10404f81a90676) (w 0x1f6a04fc0290002 0x233a0d4c4e31342 0x197c33186070a9a 0x7ee1418bdf061a)) (q (w 0xa0c389830d09d1 0xf7652589311206 0x148c251853d0bf9 0x196c60d839101fe) (w 0x1f6c34286070cbe 0x7c21d89671342 0x10f6014833b0726 0x29c4342844118cd))) (q (q (w 0x7ec39787311452 0xe4c00f843d0506 0x6a448641fb8052 0x7c1ee81fb121e) (w 0x157a0d4c0290726 0x172413f81fb879e 0x1dd43d689b30a22 0x24342c985f70882)) (q (w 0xda44478903121e 0x7c0d4836506ce 0xa429686410726 0x7cc10181fa8353) (w 0x1dd43d689b30a22 0x24342c985f70882 0xda44478903121e 0x7ee014836506ce)))))))) (q (q (q (q (q (q (q (w 0x6a619d88970351 0x1d12101c64b17ad 0x2aac2bc81f30766 0x1f84521879b14e2) (w 0x138c2c984410fb6 0x80c5f043dd87ae 0x11c0fd81a914b6 0xcec44b84d50a5a)) (q (w 0x6a602086410002 0x7ee496863f11ad 0x80e4ae863f11bd 0x22ba21ec3651361) (w 0x2a8428044e981a6 0x78410145198b26 0x1f6c4fe84bd07ae 0x117426a86070d0a))) (q (q (w 0xcec44b8a310052 0x13dc20480410002 0xe440fd8bbb0916 0xe4421e809f0352) (w 0xcb221ec1a9013e 0x1e6c55585790a66 0x164c22087db1486 0x2f841eb898d09c6)) (q (w 0x2eea299c33b112e 0x124427b840903c2 0x10f452d853303c3 0x1354000809f0352) (w 0x40d480411462 0x138c5058500813f 0x1b4c3a683488a67 0x1a1427b87e50812)))) (q (q (q (w 0x225c26a86070922 0x14cc5f08a310676 0x243c43681350182 0x6a402084d5013e) (w 0x27e000843d14b6 0x13dc1da83ff0ef5 0x2cd416d85190912 0x13541a8890d096a)) (q (w 0x240419d88970bbe 0x4d448784411216 0x40f040c190da 0xd941b380c11462) (w 0x6a421e8a5b013e 0x10602086410002 0x27e35686b1121d 0x17ea020c0010082))) (q (q (w 0x2382060c65b0a7a 0x1ffa0d4c95f0c7e 0x30424d41e18c7e 0x7c1c98b4e8183) (w 0x11044a686bf0506 0x253c49584d5008e 0x10448383650002 0xac5ea43678052)) (q (w 0x3fc25183c7087b 0x105c5a78a8d1086 0x2eec24584f7081e 0x31e2020c04106ce) (w 0x3fc41e43678052 0xa7403f81ab031e 0x10ec37c8a0d0282 0x245427d819f1106))))) (q (q (q (q (w 0x49c322429d8082 0x291c0d584bf107a 0xe44473863f16fe 0x315c014896509aa) (w 0xcec44b8bbb08ba 0x25cc48a86b912aa 0x614e80010082 0x3112020c6df12f1)) (q (w 0x2644489429d8326 0x24ac220894e896b 0x14ce1eb8b548a33 0x20aa22fc45f1295) (w 0x309c481454b8342 0x1f4416588588ab7 0xa45bf8a470052 0x1c8c5f684dc8abf))) (q (q (w 0x88425c8ba108ba 0x213c497855b06c6 0x156e495890310a2 0x25a444c86e90b81) (w 0xcec4e689fd133a 0x2a4c18f45618052 0x27ac191839f06c6 0x69c44c431f949e)) (q (w 0x274448345739476 0x11742b9855f0b33 0x9dc2a6831f0972 0x103c20a81c10baa) (w 0x1584396833b139a 0x234a18fc4d5149e 0xa451d86c10e6a 0x1cd41b188468ac3)))) (q (q (q (w 0x15841918573166e 0x127c25c82a101d6 0xc7c27c848b03ee 0x7c52789cd0722) (w 0x156c014833b0726 0x28840148393003e 0x260442d431f8002 0x140424d812d0766)) (q (w 0x157c523875708ba 0xa41eb8b7f1392 0x117425c8970825b 0x15cc2cc855f025a) (w 0xcec4e68aa70722 0x1374427412d949e 0x135409643639256 0x4b60008a21063e))) (q (q (w 0xb4a18fca210001 0x34c302412d825a 0x4b22adc49f0d42 0x3e408f412d863e) (w 0x119427c431f81be 0x157e39d851d082a 0x15ce438844110f9 0x13e22d0c6791171)) (q (w 0x1cec5dd82f50916 0x16942e742f58b52 0x1df42a784a714d2 0x216c42b83df0882) (w 0xd8c42f8855109a 0x1dd43d68bed0596 0xa433c899d1392 0x122c27c83ff0b32)))))) (q (q (q (q (q (w 0xe445dd89d308ba 0x135416982f50abe 0x4b452785710cf6 0xa0c1cf412d8002) (w 0x4510812c85eb 0xb7c07f8336825b 0x7dc29e87f30946 0x1bcc1c88523147a)) (q (w 0x10ec30d8b3b0cb6 0xe4429185fc83ef 0x186c21d81f706a2 0x4b419d82d30de6) (w 0x7de0008a210002 0xe121b1c61b163d 0x1fcc0ae82df14ea 0x122c379861b0676))) (q (q (w 0x1adc35d890e894f 0x16963fa8ab28abf 0xd8c5dd8a21094d 0x409686f303ee) (w 0x21f45ed88788003 0xe4c169412d9102 0x24340d3885883ef 0x129e2cd88e886c7)) (q (w 0x64414e8b771035 0x2bb430387b68323 0xf5c5bf871b0fa2 0x2094020429d8052) (w 0x242c28788d28083 0xe4c435450f94f2 0x4474859b833e 0x2a1a2e1c38b0b83)))) (q (q (q (w 0x1f422fbc2990536 0xe44468863918da 0x23f40cf8c5910d6 0x135447688f711d2) (w 0x261c21346119656 0x19161c68a5a8c27 0xec21380170275 0x3e422483b305f6)) (q (w 0x127c017849b01d6 0xa4431886f15ea 0x1d5422e8501018a 0x1fbc3e88a470d9a) (w 0xf5c18c8b7f0fda 0x21ec4408869145e 0x184a00bc029033e 0x1fbc3e8875508ba))) (q (q (w 0x243451d8a7907ae 0x135400f838d002e 0x18443228b2b02d2 0x13ec2e18001072e) (w 0x430883890052 0x23c41c68b4e818b 0x412480c50277 0x12e460589dc8493)) (q (w 0xf5c62c839111a2 0x305447f88ed11ee 0x447484f7081e 0x14061248351166a) (w 0x280446945c3871a 0x1174249819f159e 0x124e52d832d1776 0x170c1248b2b09aa))))) (q (q (q (q (w 0x409d85010712 0x1a045b38aa48493 0x29c43d087db0a66 0x12f41b7876b13fa) (w 0xa42c983d70bca 0x1f6c3cc81f28a03 0x1e8c3cd89f90f5a 0x170e01484410b26)) (q (w 0x11742e182290a65 0x23a447c88fd0a02 0x135447688f711fe 0x6fa114c1f10a5a) (w 0x28ec14e4501828a 0x7c448a890d121e 0x13541c68a5b002e 0x92411481f102d2))) (q (q (w 0xe2400084fb072e 0x41cb82490452 0x8a62208966802f 0x1e6c3d6839b1365) (w 0x308c3d645c38882 0xa1c11289b30086 0x15f40e887870dfa 0xdbc1b685c316aa)) (q (w 0xf5c1ee85930882 0x23cc47f88e911f2 0x14b444588ed11ee 0xbc4ed404384c2) (w 0xe2c02141d18c0a 0xe5c00085df09aa 0x170c35f40438492 0x7c29982830882)))) (q (q (q (w 0x23dc47f88e911f2 0xd6a112c02911da 0x2c0a2823b8476 0xa1e5b58657156a) (w 0x46407c8bff02e5 0x105c14381cb066e 0x198c24885f509ee 0xe2429e838d0182)) (q (w 0x131424f802f0936 0x13ec0218513044a 0x5c26a80010492 0xa1e0a485008183) (w 0x109c21283d70451 0x2c44d342298052 0x43c25140218042 0x2cec32f853d16d6))) (q (q (w 0xd6c1c6822b0cb6 0x82143c287037e 0x8637c89f70056 0x13dc2078417050e) (w 0x11dc24585f90be6 0x10c28982250182 0x412484fb002e 0xd44d340c189aa)) (q (w 0xe3457a8335024a 0x13542898001044a 0xdec1bb8b6b02e2 0x13ec28982250182) (w 0x5c26a80010492 0xd9c3d640c18086 0xf5c14184411366 0x23fc47488f9003e))))))) (q (q (q (q (q (q (w 0x89601488ed11ee 0x276c23b81bb06b5 0x7cc48741d183a2 0x288c0cf8acf122a) (w 0x290c3aa87ad0fde 0x8ac02e806f0452 0xecc0a781d1001a 0xc0c2a18bdd0a9a)) (q (w 0x1e5420b8b2b071a 0xa426a82250c8a 0xe2420b840f0042 0x207a010c4d5044a) (w 0x3c32c81210332 0x17f424c8a25001a 0xd342a18bdd0c0a 0xdec3ca838d0606))) (q (q (w 0x159c2a3414f8712 0x141e18009098e 0x840b8837b029e 0x13dc26a82250f2a) (w 0x5c02180c1166a 0x1c641cb84fb0002 0x5e000813b0492 0x1f414186db11b5)) (q (w 0xe2c43a88c10712 0x1041cb8907071a 0x23c4014894b129e 0x92400080c51256) (w 0x18fc14e4021802e 0x8941c786ad11a2 0x23e447688f709aa 0x2452020c8f511fe)))) (q (q (q (w 0x124a021c09f060e 0x10426a8043071a 0x92400b8001072e 0xe5c12480410712) (w 0xd02020c0170002 0x1df43da8a290aa2 0x246c46d863f16fe 0x11042c986ad1292)) (q (w 0x13dc1ff83890052 0x2cd41cb85df09aa 0x25344aa892b0c82 0x23c44a58249129e) (w 0xd4401080010082 0x144c37d4017802e 0xecc1e3853b000a 0x1f4c5dd84a302ba))) (q (q (w 0x23d40ee82fb01d6 0x1fb436688e90632 0x7c00b80471892 0x447f88fd0d56) (w 0x234401485c1112e 0xe4460a40218002 0x4010804191d2 0x105420482328043)) (q (w 0x27e3358b7a8087 0x220a060c38b0041 0xd2c00b40c5871a 0x7740768878829f) (w 0x1fb4366873505ee 0x274c19187630052 0x234c360879c81db 0x1fb436680ed1216))))) (q (q (q (q (w 0x1362076c02913a6 0x3b45bd82af06da 0x274c0f88b7f1452 0x1a145bd40ed8052) (w 0xe8c15782cd059e 0xa46064171808a 0x4b438181710632 0x3b45e384a30766)) (q (w 0x11e41d180450026 0x117423b84bd097e 0x291c00f85df1776 0x1fb43e98b7f1452) (w 0x86c4e981f10ec2 0x162c28982370052 0x3b61c684d50756 0x77410d82510a6d))) (q (q (w 0x244c469850f0a9e 0x1f4c076890f1216 0x7c4e981f10fda 0xe3404f8029071a) (w 0xcf427b84150812 0x5c02380210002 0x841c480c1029e 0x162c13b8bb88043)) (q (w 0x27e20484150382 0x3065dd89c51461 0x166c00f81dd013e 0x23d44748409082a) (w 0x18fc35487090052 0x444b88f511a2 0x11c19e84f70042 0x27e0148b2b002e)))) (q (q (q (w 0x187c32f82e117a1 0xd3c1ac897d0b72 0x1754116858b0ad2 0x102420a840f0382) (w 0x13ec06084f70086 0x27c20484150042 0x5c023833d09ee 0x8660a88e8802f)) (q (w 0xe2400b80010081 0x409d4017802e 0x64c4354017802e 0x23a40d388488083) (w 0x400b8a210087 0x11e1c682d28003 0x69c42d40018002 0x5c5108000813f))) (q (q (w 0x5e0148b428003 0x1752060cb6b1885 0x2bc4d340ed8ad2 0x2eec19e8b18825b) (w 0x18f44ba413b8002 0xa40c3414f8c72 0x61e01484c082e3 0x12f20ccc029097d)) (q (w 0xa428841d18052 0x7ce01484c283e3 0x1092112c0290845 0xa4213422d8052) (w 0x92601487348467 0x267a128c0291339 0xa435442878052 0xabe01487ec853b)))))) (q (q (q (q (q (w 0x2722167c02916fd 0xa43f743038052 0xcf60148ba4860f 0x7a1a0c0291715) (w 0xa453b401f8052 0xb2e01482ca8697 0x11f21acc0290f69 0xa462043678052)) (q (w 0xdbe014870686db 0x2df21d5c0291711 0xa45d144178052 0xf1601483c48847) (w 0x2c1a212c02909c1 0xa44dc44278052 0x124601486dc88fb 0x802249c0290db5))) (q (q (w 0xa44cb42018052 0x12fe014871a897b 0x1da260c0291351 0xa422340778052) (w 0x79601481e4888f 0x148a014c0290759 0x31c2ec42ff85fe 0x285c2ff43ad8b5a)) (q (w 0x130e30e848b0cbe 0xdae42b836b11e9 0xf241fd800b1569 0x7a1e4c4350866) (w 0x65c41c44c584ea 0x42408089111652 0x13661758bd90772 0x1640c9817510b9)))) (q (q (q (w 0x57426c82c5009e 0x1c741de8c95091e 0x64e5ec82eb0e2a 0x150c0c9839310fd) (w 0xb141f8851f077a 0x2f64175871509b2 0xbac38a82c507de 0x64e48884d917b2)) (q (w 0x2ca4409819b1221 0x64c588808f0106 0x13665ec82eb0e2a 0x1364162c02b0589) (w 0x1c545ec81931622 0x17c0ba419385d6 0x16ec2bd869689b3 0x18a43138af10762))) (q (q (w 0xbac38a814f16de 0xe0c24b87ba89c3 0x288457884e11932 0x69c42e86570cba) (w 0x24440a782eb0e2a 0x2f7c36785ce892f 0x197c32d830d0a9a 0x482270c2830d3e)) (q (w 0x13845b6833305d2 0x1e341b2896f0882 0x232c47d849712ee 0x3fc25c8393071a) (w 0x64c49982eb0e2a 0x53e488814f17b2 0x24440a7819f1651 0xb8c19b414f85d6))))) (q (q (q (q (w 0xf5c110836e85c7 0x20e40d5891085d3 0x41c536414f829e 0x125e03e822c820f) (w 0x197c185838905b9 0xc2e12e817885bb 0x2dba27dc5b70f8d 0xe4443f45018c4e)) (q (w 0x53c4718911033e 0xc3c1af839e829f 0x87410f86c70386 0x9ac13481d503b6) (w 0xec20e1c7330e12 0x1c4427881511666 0x53c14e89511802 0xf2187c13f071a))) (q (q (w 0x1c442788151174e 0x143e1c689511802 0x1b5c2ed821714f5 0x5dc05080a30702) (w 0x13fc51080df02ea 0xe1c16f86d68a23 0x5d40bb80690142 0x29c08f453381be)) (q (w 0x135434385910bb2 0x1f6c28889770a66 0xa0c4b7850f04a2 0xc3c0e182770736) (w 0x37c09f818f00de 0x22b4491895b0176 0xe4447186bb029e 0xe4c465838d11f6)))) (q (q (q (w 0x69c42e81ad1026 0x67c43f81ab1072 0x21403f8772861f 0x5be0b7811e8a1f) (w 0x3940b58ba70161 0x275434b4511823e 0x47c0b5816d0162 0xc54297416f82de)) (q (w 0xd9428d82010846 0x1ccc3d6816f12ee 0x25bc141829d04a2 0x4c01989510a22) (w 0x49c0a081430ee6 0x232c187850f031e 0x256c1c6839311f6 0x238c35d814f1246))) (q (q (w 0x21740d688130722 0x21fc0d58839034e 0x3fc4a1416f833e 0x6ac43f883902de) (w 0xa720b7c911033e 0x1c9a187c1710dce 0xa7412887330fb6 0x251a18ac6b106ca)) (q (w 0x28a4167450f8106 0x14be02f89388a23 0x14ce02f814102e9 0x1a522a1c1cd0add) (w 0x8dc1ad83890d4e 0x25440a484b106fe 0xcf2258c00b158a 0x1a9421b45478442))))))))) (q (q (q (q (q (q (q (q (w 0x4240828a0e8aa3 0xc4418d82f08adf 0xc6e151865e8623 0x15f634f869d15e5) (w 0x1b22cdc40907ed 0x1b621980b3009e 0x314a059c6bb151d 0x16ee27a81790196)) (q (w 0x281c1e683110f7d 0x209c1c8838d11a6 0x2404485890d1222 0x171c33d8909111e) (w 0x2cac563823f07fe 0x3244d386bb0a42 0x7c27d82570b76 0xdc0598291049a))) (q (q (w 0x181c5e789b50762 0x2f4c32f89e90ad2 0x2cac32086f30cc6 0x16d415180b28193) (w 0x324595820f0762 0x13ec3494311949e 0x16d42ea86590622 0x3244f48b2b0762)) (q (w 0x10142ec40c9949e 0x157c59589e90192 0x13ec2148a748193 0x122c34980b30936) (w 0x2cec2d48acd0546 0x293c59586270cbe 0x12e41ca43118abe 0x10ac018833704ea)))) (q (q (q (w 0x122c24f849b060a 0x9541be84fb0cb6 0x197c16f80b3049e 0x157c52786271676) (w 0x2cc2db86911656 0x189c32f8b3b05be 0x2cac064855f149e 0x189c2458694879b)) (q (w 0xbe21ffcb2b149e 0x244446985150446 0x1aec34f890b121a 0x197404c83c88447) (w 0xe3456b80b3021e 0x1a54180838b0ba2 0x2cac1118a070d26 0xc3432d854d1676))) (q (q (w 0xecc18280eb0cbe 0xffc24f849b005e 0xc441a88465079a 0x293c31385010cbe) (w 0x2cac06483af0abe 0x88e35d890a8193 0x1f2a182c6bb1219 0x15a41d440c98192)) (q (w 0x2d6c2da8c368623 0x2ca1d4c03d0bb2 0xf2659584fb05be 0xf361d485d3175d) (w 0x2ca1ffc6bb11a5 0x2cac34b8ae709f6 0x16ee18886628857 0xf222e0c6bb1221))))) (q (q (q (q (w 0x1aba2e1ca4f0622 0x197a06bc94d01ae 0x2cc5e786950b86 0x157c2d3842b0b6e) (w 0x10ae59580c9149e 0x170e06484510abd 0x2bda2e8cad71655 0xea414c80b3179e)) (q (w 0x169c59585c30ba2 0x17d6527855f0192 0x14841fd8239158d 0x2f043798c350812) (w 0x2dbc2fa82a306f2 0xa6414b80b3179e 0x10ac59585d10752 0x3242af85a70b86))) (q (q (w 0x2f3c18d45f5949e 0x2cac2ec82990166 0x3242af85a70b86 0xd6c1ca431b949e) (w 0x20c0458c1102be 0xb5c036849f011a 0x1b8c24585d30656 0xec432d865f0cba)) (q (w 0x1a3c34480b31762 0xc6c2db85b50b52 0x2cac2fa8ad71442 0x157c2d385c30856) (w 0x240a064ca4f0192 0x242218dc0c90d76 0xcbc291442b8d76 0x17ec16b80db0166)))) (q (q (q (w 0xcbe5278b2b147a 0x148e06486bb0e41 0x20fc1a482210609 0x157c595869d06ba) (w 0x2ca130ca0704c2 0x2cac14882951606 0xd2214ac55f149e 0x1b02125c24b048a)) (q (w 0xe4c04d43238646 0x2dbc5dd409b831e 0x2eec55d83548b87 0x32459585c30d1a) (w 0x15ec5d38a888beb 0x2eec1aa8bd315c2 0x170c31383930d2e 0x17d62fa8b2b0192))) (q (q (w 0x1f2c2e18627080a 0x157c0648b2b149e 0x2c1fb461188ba 0xe3417f84430b16) (w 0x277c2d48acd13de 0x158c2ff835105ae 0x292430d85fb0ad2 0x32459585c10de6)) (q (w 0x13ec06685028c27 0x2b9c34b8627070a 0x140e0648b2b0d22 0x140c2da85a907f1) (w 0x132c2678aa90286 0x19921fccb2b0192 0x132e5958bcf0546 0x157c5958ad707f1)))))) (q (q (q (q (q (w 0x119c3e543f9949e 0x2cac2af85b50762 0x1140ef450387f2 0xd1429b857f0186) (w 0x1b4c4d287a104c2 0x8841d087c50f82 0x281c00f878b0bd6 0xdf41c98515047e)) (q (w 0x181c18280b306ba 0x2d1457386970b82 0x12b4290822315fa 0x15a42b1840115ae) (w 0x293c34f869d0a9a 0x175a022cb2b0856 0x2cac276869704aa 0x30e5958a4f0802))) (q (q (w 0xa541128523003d 0x17542eb8439174e 0x273c3e083d10eaa 0x181c31383850bde) (w 0xaa42e886910d2e 0x30c059847107fe 0x132c34f869d140e 0x140c0228a490b82)) (q (w 0x293c2af861107f2 0x1752022c38d1656 0x293c32d868d1576 0x2e9c3d440c39656) (w 0x1a4434b862704aa 0x17542eb82951656 0x30e527855f0186 0x189c0efcb1908f5)))) (q (q (q (w 0x3245958b4b0d22 0x157c0618563008a 0xf245564261949e 0xec420781df0de6) (w 0x15a42b182610916 0x157c0648b2b0186 0x1bca061c045149e 0x9865278b2b065e)) (q (w 0x260c0f983b71425 0x2fb43e48535130a 0x1e7c3d186190fa6 0x170428a85790afa) (w 0xb2461f8a0704c2 0xd4424186270916 0x158c1d880b30446 0x1a7c34e854d0ad2))) (q (q (w 0x19042af8b2b0cf6 0x98618283d7149e 0xf5c28a88910af9 0x2cac5278a490b82) (w 0x88c28083b0852b 0x16a41828261052a 0x30c2c885b70b6a 0x293c308855f1656)) (q (w 0x305a061c0451412 0x9862d4851f0726 0x83c05982551575 0x198c130835515c2) (w 0x2cac5b785630c52 0x293c06186130bbe 0x1f2a130c55f008a 0x157c52780c30bea))))) (q (q (q (q (w 0x181c2e187ca852b 0xc141eb85150afa 0x88c14a85910b52 0x2824061861304c2) (w 0x3245958a4f008a 0xa9a022c6110abe 0x16dc64940c38b52 0x88e2b486168193)) (q (w 0x29245ee88870a3d 0x88c57a42618ad2 0xa5652780450abe 0x1141698a211655) (w 0x32432e80b2854f 0x2cac1698af5054e 0xa5452780450abe 0x33440340458636))) (q (q (w 0x18a41308501172a 0x10141aa40b396de 0x2ce28080b313d2 0xab4224838d0bed) (w 0x306454482cf15da 0xa5c4664261808a 0x18ec28a8261052b 0x2a3c53d8b0b0cde)) (q (w 0x3c0068009171e 0x16442db83110c52 0x27c42ea86630cb6 0x15e2130ca490bb6) (w 0x1f4c57685350b1a 0x18ec28a82af059e 0x2c2c51e8a7b0cde 0x16a45b589df171e)))) (q (q (q (w 0x153402285910b6e 0x275a153c2610ad2 0xe2421a8a8700de 0x14d40ee83b309ce) (w 0xabc38487d30a6e 0x15340228c19053a 0x29ec28a863b0cde 0xa545b589df147a)) (q (w 0x2a3c5858ac70fae 0x3c00680090b72 0x9842b485c716d6 0xa5615385d904ee) (w 0x197c34d856d066d 0xf941c883b10c4e 0xc160478433186a 0xc142ec8299134d))) (q (q (w 0x15a4153829509f6 0xc1614a81c704c2 0x26620480990865 0x1a5c31383b10722) (w 0x2342188c00b0d26 0xc6e58288f50926 0x1a5c3138a030761 0x286418d806f0d26)) (q (w 0x9dc0228711060e 0xc14188801f0e2a 0x148456382910532 0xa5412684fb155a) (w 0xec2126c2a70bb2 0x1a5c313838d0132 0xc14005824d0d26 0x13ec2ec82910532))))))) (q (q (q (q (q (q (w 0x2ea204cc2a7052a 0x1a5c31383b10812 0xa5427d80990d26 0x57c11d4099854e) (w 0xea424f838d021e 0x174c3f9848b0716 0xde456b8a210b52 0xb5c0e78261187e)) (q (w 0x264314865f05be 0x2bb43fa898e82bf 0x63400f806d059e 0xea424f81910726) (w 0x1a5456b8a210916 0xcac38a82df008a 0x174c2c886290cbe 0x16a438885b50762))) (q (q (w 0x26432e8c2502be 0xf344da82a304c2 0x18a432f82df003a 0x1fca036c2610132) (w 0x1b416384c31442 0x197c16f832b003a 0x15a404c86290cba 0x2b5c0a8406d84c2)) (q (w 0x2cc03640998762 0x15a4564866480db 0x57e51087aa82a3 0x11440af82df0cbd) (w 0x546347868d02a2 0x11440a8838302a5 0xbbc5cf8aba82a3 0x6362d48aba82bf)))) (q (q (q (w 0x1a420a8c15102bd 0x1b40a882ef173e 0x161420384fc80db 0x57e56b869082a3) (w 0x20ac0d0820d109d 0x2e542db865f0662 0x11f20c8c47100ca 0x100c178827d03ae)) (q (w 0x2bb411082ad0afe 0x30c49541a1859e 0x30e49986ef0ce2 0x2b1c221824f0d2d) (w 0xe3c45e41d78b6e 0x29f42f682a50342 0x145444988ed055e 0x75c49783891266))) (q (q (w 0x171c33d83b10186 0x1945ca823f125a 0x1484313860708e2 0x240c0c8861b12c6) (w 0x19603680450166 0xecc07584a11251 0x153418685350492 0xabc3e9865b0cbe)) (q (w 0x17b42f8860708ba 0xabc53e892d0552 0x2cc03281fb11ae 0x2a9a0c8c04500da) (w 0x2fac2a541a180da 0x2e5442785690cca 0x1a5461f837d06fe 0x198c32184a083af))))) (q (q (q (q (w 0x14dc1b3854d0766 0x24a41c588bd172e 0xabc3e986cd125a 0xdb422e819111da) (w 0x2cc0fd80450c0e 0x1b4499806511ae 0x8ee2788aa683f7 0x7ec0eb8a21154d)) (q (w 0x240c499819111da 0xdf415f419180da 0x19745f580db0602 0x186c24385fb0bfa) (w 0x75e03680650de6 0x75c49985150321 0x1b4496857106a2 0x13c40d041918166))) (q (q (w 0x161402d8acd0b36 0x6444978ac70b52 0x8ec2cd41a180da 0x3b45d3880683f7) (w 0x7ec34b824f172a 0x16c0d086290c4e 0x24bc2d48ac70b0a 0x2a9a0d0c06d0322)) (q (w 0x186c1518b6b041a 0x68429088870de6 0x1b40c8892f0b52 0x286c06141918166) (w 0x2dac1be8c4e8187 0x186c55682a302be 0x30c29088870de6 0x2cc03680650b52)))) (q (q (q (w 0x75c37740658322 0x1b40c8806506a2 0x29c4183406d8166 0x30e4c982ce8167) (w 0x21ca0afc4510bb1 0x24140cf8015071a 0x64658d8306802b 0x2e20d0c5650bb5)) (q (w 0x5d20ebc06b08a6 0x73c14f41fb81be 0xb8c331420d839a 0x1e84183423b8cb6) (w 0x1ab41288b8c847f 0xc0a126c6690b26 0xf5c0c842618eae 0xf5c0f941918cea))) (q (q (w 0xa8e2888686852b 0x52152cbdb1215 0x19b415142a78212 0x18241d542a386ca) (w 0x66c48742ad8cce 0x114167419b9022 0x8fe11f857e859f 0xa7e0e381c5053d)) (q (w 0xcf216bcbb70539 0x247a171c63d0552 0xbbe1d183a70af2 0x1b9412985830479) (w 0x10cc21a803104ea 0xa5c0468bb502be 0x1552018c451071e 0x67c474423d880e)))))) (q (q (q (q (q (w 0xbc6019811e84a7 0x1412180c4670dd9 0x94e4a8814304a6 0x94c192848f02ed) (w 0x5bc339895109e2 0x94c2788c0884a7 0xc92129c9510e22 0x67c28243018602)) (q (w 0x254433d89f30286 0x19cc12989510602 0x40408e430182de 0x15243288219042e) (w 0x30ac29081970786 0x162c282823903ce 0x27ec0a1816d08fe 0xec42d78b3307ce))) (q (q (w 0xe0c4f98a730602 0x1c44610867b04a6 0x5bc339895109e2 0x79e0a28172832f) (w 0x8ca10bc38d12a1 0x85c5a7425380fa 0x5210bc16f0ce2 0x184477410b8216)) (q (w 0xc06022830280c3 0x1202182c1ab0cf9 0xcae32f8311891a 0x1362197c3eb0b15) (w 0xcde16989a70292 0x26ac58883f10a3d 0x186002806086ab 0x10d21bccb830605)))) (q (q (q (w 0x5d21d4c437080e 0x189c00e43ab824e 0xede2338884803b 0x1c441c68acf0d85) (w 0xc4a1e4c16f0cde 0x2432189c35b0716 0x17fa1e6c8e90cee 0xb4a1fcc62108da)) (q (w 0x67c1e64325864a 0x200433b880e87ff 0x10ae5e280148807 0x27345c183f90791) (w 0xec4203842a87f3 0xfe61fc89cd0792 0x10ae424867710b1 0xfe2221c1a70799))) (q (q (w 0x2e0c221842b09e2 0x1ac1d843f9939a 0x21403f829e88a7 0x2e405882930536) (w 0x24f45ae803508a6 0x50c26788a708da 0xf2423783ff16be 0x2e0c221842b09e2)) (q (w 0x6b41e6429f939a 0xf3214fc29f0806 0xfe414f8b3d0356 0x1a5c18984d0853f) (w 0x11c1bf814d09e2 0x19d45f04047853e 0x11c14f838d169e 0x2b3c3348b58808f))))) (q (q (q (q (w 0x64e31e81928627 0x1da1e6c4ed0c05 0x19d45b140778d6a 0x1860e5806087f3) (w 0x89a1ffc6ad0bc9 0x36c24f42278366 0xab631a82ac81b7 0xa2201c6ad097d)) (q (w 0x1142b040298d66 0xf7633a83dc8857 0xc52221c5c709c1 0x18dc52c43158cda) (w 0x1de320807688db 0x2d5a06dc0d301b5 0x1aac156446f8c7e 0xa8e35882a2855b))) (q (q (w 0x1152238c66b0b01 0x136c1ee447b875e 0xe341898bcc87bb 0x2432023c047053e) (w 0x19dc475429f8a62 0x10545564313923e 0x2b44434447f8d2a 0x21ec33a8874890f)) (q (w 0xef400284c68943 0x2fc2256c0931356 0x12fe0f981d1024e 0x15da1fac40707e9) (w 0x17fa261c05100aa 0x2ba42ea44cb89d2 0x28ac2d581510bb2 0x584025817c89a3)))) (q (q (q (w 0x96c0bb416182ce 0xa5609a829484b7 0x18120f0c1e11019 0x8e206dc47701b6) (w 0xaf430244e197ca 0x1440b342bd88ee 0x139e26d840282cf 0x2202280c17905a5)) (q (w 0x18fc47a4487890e 0x9745a5450391a2 0x84c2ea4505858e 0x3e406e42138bb2) (w 0x21241b888fe81bb 0x5840bb437194ae 0x67c1c684a082c3 0x163a14fc29f139a))) (q (q (w 0xe12250c5850a0e 0x65c1c2450785be 0x1a5c5738057049e 0x16bc2768b330b16) (w 0x30041e4821707ce 0x13c42588196870b 0x65e60083c9042e 0x197a1f3c75b0b15)) (q (w 0x189c00e85b10a0e 0xf2410b83b10802 0x760cb83851802 0xc821c2c49f0029) (w 0x19e44298401834e 0x2122258cad71442 0x2b5c51084b10802 0x243c22089028803)))))))) (q (q (q (q (q (q (w 0x8161f982048963 0x19b443081a71229 0x13b620088970f12 0x225c27687890085) (w 0x2f7425044018802 0x16ac07644ed8a3a 0x187c5f3802281db 0x3440df86048047)) (q (w 0xfcc24f84cf0a12 0x545e28473005e 0x7420088971706 0xc840d58c288a0f) (w 0x148e30d8b3a8a23 0x1bca298c01d0a0e 0xb1c29880c105be 0x7420085070a0a))) (q (q (w 0xec42da8696803b 0xa4c54544019442 0x37c0f34507851e 0x14c651482ce83cf) (w 0x128c24f854105b9 0x89216ec1030662 0xb8408f422587ae 0x2bbc42442e18246)) (q (w 0x4ae5cc88f10256 0x106a29bc2210401 0x134c2e6454180aa 0x152e14185cc89a7) (w 0xca64da83291429 0x20522aacb0d0001 0xad4023455f835a 0x10445ad42b58792)))) (q (q (q (w 0xb7c060456195c2 0xb1e16386f30a46 0x15b623487a51755 0x146a268cb4509a1) (w 0x109423e872d05da 0xd9411084d704a2 0xd2c176847c8aef 0xbb6128872d0a36)) (q (w 0x295228dc9590cbd 0x69c413457d8356 0x15f62be857f9032 0x283a2c0c2211385) (w 0xd222c1c0f90202 0x1d5c11943498efe 0xb1e28282c68b1b 0x63a10cc219006d))) (q (q (w 0x5e207dc08501f6 0x2c02f80e705ca 0x16c609a81f281cf 0x11fa059c0b30b9d) (w 0x12541d8447f8c36 0x27a410945b98cbe 0x58c3eb421390ce 0x2d040df888d0cee)) (q (w 0x3540688b0082c7 0x18c372805c8b83 0x18e0418b1307ca 0x63a2e1c67910a5) (w 0x1f322e3c14100fe 0x3fc2e380fb0876 0x4fc37c87cc8b9b 0x6b440a85c70b9a))))) (q (q (q (q (w 0x3fc4e981a710be 0x18e448981ab1076 0x18f40a782eb002a 0x174631c88810b9b) (w 0x414084897b04bd 0x115e22b86e08ba7 0x6941c983c30da9 0x2e9c22b45d59332)) (q (w 0x8ea22bcae116b6 0x158c5b785f30972 0x6e211dcbd3041e 0x8ec2a282070522) (w 0x25145e985d5041e 0x115a103c5631492 0x300c1038b5b13d2 0x53c17580150b9a))) (q (q (w 0x158460e42078c7a 0x6e45b589ec8477 0x6e414883948373 0x8ec5e98945041e) (w 0xcec31e814f05d6 0xc241d8423b840e 0x18e425a44579456 0xec2103c2070476)) (q (w 0xef4194423b8752 0x301c4f445618002 0x30c22b0c0010ac2 0x6540d188790972) (w 0x65617580150c7e 0x81c31f878910ae 0x18f40a7801508e6 0x132e265865e8347)))) (q (q (q (w 0x158e24f89e90c3a 0x70437580ed157d 0x132c30e861f0762 0x7c2bb890a81db) (w 0x18fc351869f0522 0x1802148c277040e 0x702274c65f09d2 0x187c1d88b0b0522)) (q (w 0x1da42b484e90c3a 0x2594076820306a2 0x158c20e849f00da 0x274c31f81a30002) (w 0x18f40a7833b040e 0xc6a036c2eb002a 0x21e400f85a10dee 0x9dc037808f0122))) (q (q (w 0x1bac0ae81c10866 0x26d43af86e50762 0x117423b846913d2 0x68c22f800100da) (w 0x54351869f09aa 0x18fc19d863d029e 0x21e2036c2eb040e 0x10cc0f0808f033a)) (q (w 0xbac22683e500c6 0x127a076c63f040e 0x68e234861d0996 0x5407681c18762) (w 0x274c19d863d029e 0x8e2076c2eb040e 0x16ac1d685d904e2 0x9c622686eb07c6)))))) (q (q (q (w 0x11345d480db0ebd 0x18fc0e0827106a2 0x53c00a833b01da 0xbac10389d30c7a) (w 0x2c2c30f851a81b7 0x102c2b485d90522 0x12144b280db02b2 0x80c036844d075e)) (q (w 0x18fc0e0827106a2 0x5419d89d301da 0x81c31e814f05d6 0x36e2b485ba80db) (w 0x187c32f833318a1 0x18f40a780db1616 0x81c31f82eb13a6 0x3b61758c5081b7))) (q (q (w 0x4f42e3802b0ebd 0x6b40d3880d10ae 0x10ec07680ff1216 0x18f40a780150c7e) (w 0x36c31f8207065a 0x18fc0d6890a81b7 0x1b42648ba703c2 0x36c00a863d029e)) (w 0x36c20705d6 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1094496220117393614),(1,14794586003383372562438),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(10,214),(11,38690127764697458393366554),(12,129207784603691),(14,16711630971),(15,1425454),(16,12483543098),(17,1121529913650462901),(20,4501550551669362262064),(21,14429577351),(23,14430126215),(24,1085481322133446801),(30,1139543212648169648),(31,3367548648892260790728930442054176270729756678),(32,837756396472057885),(33,12483526714),(34,129),(35,15704932475),(48,6494033120253912924299),(49,936862535705043083),(50,1139547611097555022),(54,132499137585207),(59,126456119214201),(67,932325396946477086),(73,69823804979453883109982342),(74,932341339932188702),(75,131951059410991),(76,1139531115939487891),(77,62265546468405657786728582),(79,131951865233473),(84,71334740848004539675189385),(89,38690127764709004137857072),(94,297135835857880420980431011864),(96,9335174031206992150696),(97,38690127764710654143512626),(98,138551015473182),(99,129206173704365),(100,1139543211641249949),(101,990895282651816076),(102,132505379643537),(107,52176945458194211648724393209652174875),(110,64987511238522682488291475),(112,64383048328715367900954771),(115,544757696146978173362172469387),(116,7822122132917426733192),(118,126454038716471),(123,986375190350094470),(125,716157013416091783),(126,716156463526002742),(131,118211795673235),(133,12282224791),(134,57491443542417847953778846112267059206),(135,9187311814154826997899),(136,963870386017198219),(149,8043618172539943247899),(150,792720405366407304),(152,132502963200081),(156,136905305669749),(157,1035949424961577166),(158,8892267487368790024334),(167,16241320050),(168,8707921672962785812686),(169,1278096),(173,41875550106091177529371455989481717774),(174,14832787659),(175,1085497266461343889),(176,544759510679549846363074363538),(177,62568774119544690008178811),(179,8043618172539877081231),(183,1982578),(184,1288046537603203086),(189,66497856869826268782346380),(195,12765696388745191309338),(198,1139543212648177852),(200,38689980145717118780432426),(201,133054799470647),(202,1035943371002535965),(203,133053390495867),(204,12765696388745191374874),(205,131951059927071),(208,1085494517749383337),(209,1121529912308179130),(210,1094503917638443174),(212,1080990366620901488),(215,80273610948643),(218,911198831170329092483483123760),(220,9187564043223227007144),(221,94018043199622),(222,98416089710726),(223,124804368777350),(224,1121529912308105402),(225,4828285576670432177931104467669742351640838158),(226,92918531571846),(227,95117554827398),(228,99515601338502),(232,12765696388745191374922),(235,8892253978219175354504),(236,13208413748962376736809),(239,8929260079450714431694),(241,76171477315286115515269330),(242,9150666050926625734784),(243,6936818031167041331340),(244,1040418382992457758),(246,8043694749126906568850),(247,1058466322915647630),(248,1585337443753328720),(249,12765696388194831515674),(250,819750800968704134),(251,1433756),(252,1035927981128999046),(253,8117274542246364078220),(256,38690127764679864059510810),(257,1053968768856678506),(258,8966176086146227085451),(261,119859250970747),(262,131953543487662),(265,76473524293742385409155241),(267,16242131067),(268,128102769434758),(273,136905372278937),(274,12322906976431257542670),(275,262473513392659557448776220682),(276,100954161428869262558674958),(278,1504246261309030414),(281,1504245711217672206),(284,837765199746654346),(285,116562125701262),(286,923349533773119624),(287,38690127764705705200271402),(288,1094504467595583690),(292,38690127764677664767885334),(293,11585104777371481120794),(294,4612217506962676211772),(296,227057742069878),(297,12322780866295170981919),(301,76170444040882567483965588),(303,968361341193633816),(304,184176788586614),(317,1121529913986040021),(323,38690127778222552604409912),(325,1819518574713471015),(326,1058460275534569670),(330,856691383370994500845236084767),(334,237503102533750),(335,15705260155),(337,4612217502563220070459),(338,108207346902780901425987648),(339,10671546503),(341,9335147000265996673211),(342,563016481593196636),(343,230906032767094),(346,128655411290235),(348,1094498968694874259),(349,959382729375531144),(350,1094498968694907027),(351,837769598330101906),(352,1089973376620331187),(353,1089971177462849682),(354,1040449725315276938),(355,139104933011676),(357,12765561280206010277917),(359,27918286966),(361,1294492),(363,38690127764677114676428822),(365,264946977058590268120166260767),(366,9187528014428556943513),(368,99516071198856),(369,38690127751168515153149978),(372,264946674421302480245042307086),(374,21270183535852145720917797206984351786),(375,1630431716156735555),(376,689133216293068935),(377,109411771653779054783848495),(378,96718788444595699669467183),(380,11437499272096421175318),(383,102266997989522),(384,28723593334),(385,235304079278198),(386,927825093705998401),(387,233105056022646),(388,1094498968695120058),(389,8744747577974642131084),(391,38690127764663918926151694),(392,1103514964244193426),(393,128655343706179),(394,170161290427509616490580595336327041867810),(398,117570471175457090184601610),(399,968360241816297608),(400,119859250683968),(401,136351656902713),(402,1139531116342132890),(403,2434136759790973803798492227059736),(404,1040449725382910150),(405,9187568539678109270162),(406,15436333158),(407,1062978718434410635),(411,990894732963119243),(414,38690127764679313699717146),(416,1927611017379864667),(420,2596457951153752716569418416865306),(421,4612217478921505357866),(424,15705358563),(425,716158662482223246),(426,73148535450834849361936523),(428,4612217505313006092368),(433,15704752234),(435,4722884455657577693222),(437,8486340029207381065789),(438,38690127764710654143643730),(439,24181431311148993462222862),(440,1135009371148263485),(441,1058460275534078091),(444,15791547962856817295478),(450,1720470),(459,138554170359931),(468,113813212414094),(469,990878239617548315),(475,1139531116678127770),(476,118211392749703),(477,6715331001493094449206),(480,13577731441903123890223),(482,1909594969401598011),(484,16242262139),(485,851282596369686674),(486,9335169527061702992077),(490,9298280542513844240605),(492,2028466290842674116885172300431366),(493,8633895950355312517174),(494,69820078277728850099691580),(495,1585333595462557769),(496,120410752016587),(499,71335294236808805858263178),(506,1053962173599563979),(508,13355924648408021327914),(511,309519165923766794971811274812),(512,1139543211104501917),(513,37783433399999682128470108),(514,139104396091604),(523,563016481593065532),(528,932332544376094859),(529,38690127764679864059576346),(530,38689980141187678482087983),(531,4612217505313005895728),(533,74960116115564056973557782),(534,702641815480746049),(541,133605092483219),(542,7933036784539971715207),(543,136905506594969),(545,41875732791366868146129078999824425007),(547,856725237389638830773229846554),(548,86871217619078),(549,131955220938833),(553,116558769823885),(555,8966176089994518020266),(557,131955691233424),(559,1035947773277429850),(561,9150404801458388541468),(562,1139544311555875029),(566,13208413754460270542886),(567,108203104088588605979025455),(568,309520677302469796687564628027),(572,9298240006262598221958),(573,131955691233486),(574,38690127764673266184437798),(575,1139547611231527100),(579,1116992773749678110),(584,1945625415889346651),(585,38690127697123120131727374),(587,12322785372643577421855),(592,1058470170803470504),(595,102265051611194),(596,1094503917571096746),(598,8523413693780991590574),(600,131955220422720),(602,16644292728),(604,118211594150041),(606,4722884429816101527578),(607,856711332491913247970353102922),(608,38690127778222551799103544),(609,120410550165643),(610,792727004046802990),(611,118210788909194),(616,8892389113699075989684),(617,316946806196318507277968932912),(619,309520977762821076142776508458),(620,8117274542246028517515),(622,1558295504352665629),(624,56221766037669437796352171),(625,14020088508102268911676),(626,16711614569),(627,37783433399999682128470107),(629,8080633257327412322444),(630,9187573052624927801524),(633,563014832392724540),(637,1139543210836074669),(638,8707921672962785788108),(639,139104395567261),(640,990895282718982284),(641,1035930181091385402),(642,1139547611231649965),(643,6641625099887354978334),(644,98416425255046),(647,7674777866107433869448),(648,119859250921595),(651,194620672491619),(652,1080983771161509969),(655,16242262243),(656,16242229475),(657,139104933011625),(663,66498779098929819039178891),(664,25569476726),(665,8117283551094550700171),(667,316949526648469116108895805466),(672,71334740861516985543000203),(673,136355549880501),(675,316949526648469115558536011802),(677,111225898279994890608189487),(680,8634058125027579117706),(682,8966113033551817031834),(683,133605092409491),(684,14429634631),(685,8966135551550222188726),(686,1121529913046393045),(687,136349106503745),(688,8966203114341464228055),(694,8966135551550423122054),(695,968361341193633856),(697,1080977170870444062),(698,76473450479738995181469900),(699,2596457951153420553578351681732655),(701,1121528813870096557),(702,1278104),(703,10470227992),(704,91277847448039477437923375),(705,968358042658750528),(710,1932087675817869326),(716,14631010394),(717,995415378242396298),(718,9335174031210683621558),(720,12765561280206010277919),(721,277331515939561726010775109666),(722,1245328),(723,1121528812259319953),(728,104576584812092059776671775),(729,136349642858551),(732,136902889373845),(734,9298240007368015487118),(736,1058466322848080019),(737,981870488928608284),(739,716158662482206859),(742,136350113128503),(744,136347428249630),(745,968361341193683082),(750,136905573703833),(752,136904768422005),(753,1139543210634641553),(755,7707632599821125204926016757661747),(756,1044962122311327951),(769,9335169527061703000269),(778,1058459725644046478),(785,9335137965575863779358),(786,14020088508102268903484),(790,9335169527061702738093),(791,138553096110173),(793,9298276039463032750258),(811,136904701190297),(814,139104932503705),(848,8966135548799832473746),(862,14351864145614343323654),(863,37783101309053563100954672),(866,14315123789751604543522),(867,14942159955973048975366),(868,120410080518298),(869,15089887040847405711394),(872,3514655),(873,3547451),(880,15906537681),(882,114363102224523),(883,3547423),(885,1085496716705767594),(890,856730678146176996341057290266),(892,127008022716551),(893,8670987639222433071242),(896,279807093823562070999276314638),(900,3547439),(901,819754099772031030),(902,10604380225),(903,1139539913106628796),(907,3547447),(910,127008023134415),(911,13577312604387052888111),(914,129758144315491),(917,80273610948709),(921,3547457),(923,1657393389933232205),(924,262473514573395310948597170186),(926,12215107638),(928,15052993570294320398402),(929,1135026962529230864),(931,711649014735487006),(932,1085496716705276043),(933,1058470171206344843),(935,1085496717980852429),(937,1616854393935183942),(938,3481935),(939,3514703),(942,1139544862318485723),(943,1035908187906162790),(944,100066161860662),(946,1135026963468754974),(947,932356186829086859),(950,1094498968963571890),(952,73450582456316567458594962),(955,7674741834561635860620),(956,139102986313901),(961,1080944184179867760),(964,14832853149),(966,9298280542513911357651),(967,129206643695786),(971,14430126103),(976,3481963),(984,118210788843655),(988,8043748777478558138458),(993,14020088512500852293692),(995,1085497266528559277),(998,1116972981198831736),(1000,38689980141205272815878223),(1001,3449191),(1002,828761847775830152),(1003,1053922586415644778),(1004,11437526296992653131814),(1006,6678437513345541177480),(1012,623994323983066660774645071931),(1013,5050894432363975042791408939614230),(1018,10201727041),(1019,10604478608),(1021,1090000867430719627),(1022,127008023109782),(1027,13825605710),(1029,981886983012835344),(1039,684627416971264024),(1055,76473450479738993235148974),(1057,14630977626),(1058,118208171548743),(1074,968388282986668167),(1075,1139544312226996437),(1090,139102919475354),(1092,819735405792378934),(1094,837749804301860922),(1098,927821796849270862),(1102,981864992377716826),(1105,1085484072322023622),(1107,9335043388333347782801),(1109,129207784603818),(1112,126458267287635),(1115,8892262983769162653838),(1119,8117490716677812420753),(1121,828748653367836819),(1122,1135044011537268957),(1124,76171182131344440615600298),(1126,657604719695413313),(1132,39216688545572550453213186462703657100),(1134,126456051982451),(1138,986402131404865678),(1181,6789217056979600720008),(1182,9335043392731394293913),(1183,9150639005139001606187),(1184,824251650810232977),(1200,136355684073591),(1208,15704719466),(1215,1504246261309063238),(1216,1504264403250921542),(1218,1612353544764842019),(1221,3383655),(1226,5866749245605387747352),(1229,118211795427475),(1233,1080950781651853342),(1234,3481959),(1235,1294480),(1237,1040455773166624934),(1238,98967590600735),(1239,1058466873409683663),(1242,118211460325511),(1243,15532689965059397697558),(1246,116562259992721),(1247,116562125742219),(1248,129758144512043),(1249,11142297321521979711530),(1251,11437499272096421175334),(1253,13060772240176380764199),(1257,136354878374007),(1259,11142315338119512449038),(1261,1094477525801844870),(1263,98968060395688),(1264,1058459725174284427),(1265,1139531116543705242),(1266,1558314196654440474),(1268,132505379938511),(1274,11585118260682304167978),(1275,127008022642823),(1276,3514721),(1278,3383643),(1279,119857237147679),(1282,3416379),(1286,1134987379708313724),(1287,80273610948672),(1288,6862904954082770862138),(1290,1040449725382910154),(1292,3481903),(1294,11437814556505862881302),(1296,16980353181),(1299,139103053766868),(1300,3416445),(1301,129207784546474),(1304,136905574187238),(1305,100066228912182),(1306,120410952876179),(1307,716152614697943104),(1308,136355683164224),(1309,136351656632384),(1310,1139547611231699122),(1312,1094504467595583658),(1315,3416411),(1320,8560329705972183711912),(1325,13825720398),(1326,121508115734677),(1327,74960116241692341310070841),(1329,8633787858466026315806),(1331,959367886237016200),(1332,1657386792527921231),(1333,1085495067505434797),(1334,118211795402899),(1335,1139547611030405333),(1338,129206173802669),(1340,927828388952268815),(1342,3449203),(1343,792727552393306248),(1344,3383667),(1345,9298244509318241452204),(1346,136351858475181),(1352,995415378779332754),(1354,981886983817895994),(1356,1117019162029252638),(1357,563014830714929226),(1358,102262836715584),(1359,3416435),(1361,1139543212648366256),(1363,13825704014),(1365,12322906976431257542726),(1366,1139547611231781052),(1367,108203214751035348977377327),(1372,129207784136843),(1374,1058466322848465038),(1375,98967926169768),(1376,13577348635934461386769),(1377,990912328102027403),(1378,1058466873409249419),(1382,1139544862318485724),(1386,916112505662629218849355423799),(1387,16980353243),(1388,139102919475402),(1389,9335146994218279608473),(1390,968389381894381715),(1391,7600896314764337471503),(1392,1121528814205984944),(1393,108203214805083494590242854),(1394,127243944051481690294075442),(1397,32644945066126123295170586),(1398,3416427),(1402,1294488),(1404,10604445761),(1405,10604445840),(1406,1139544862318362829),(1408,1058466323049865370),(1412,819742001586921502),(1415,1058466322848104590),(1417,114363102093451),(1418,981899631557959818),(1419,702630265642000443),(1422,1117025214578606288),(1424,1035946125620854918),(1425,2028404386284037923462673126735878),(1426,118207903088787),(1427,1135043461982617789),(1430,614090803558139169737283010694),(1431,932353984919879819),(1432,133605361377430),(1436,1058466322915647686),(1437,16712106153),(1438,1053944577587634200),(1439,120410617782426),(1440,8043618165941666365563),(1444,139104597278893),(1445,1139547611231781084),(1446,8707921672960638042284),(1447,14631026778),(1448,9150639029324163661929),(1449,73752592532275843088703636),(1452,16912449567),(1456,101714490368134),(1458,936862535235395729),(1460,104879037781068981966962748),(1461,124806650757288),(1463,136905574195431),(1464,113643491687329515422146616),(1465,133605361377415),(1466,118209782161491),(1468,8855148803289835233310),(1469,16912728188),(1474,1094501167986827470),(1475,810742502202212376),(1479,1053941280395296874),(1480,66800715464475091397607563),(1485,75264524642109965081100456),(1486,1139547611231748280),(1491,132505379938449),(1493,133605831123122),(1494,932356186828890247),(1496,8634058125577939419334),(1501,126458267320526),(1502,9298280542513911357661),(1503,8855491099955487432747),(1505,129758144053323),(1507,968367938397724810),(1513,136905372786872),(1515,16107421808),(1517,13208413754460270772294),(1520,15704768618),(1521,1080965627274182828),(1524,72543223806133316550246540),(1526,3514715),(1527,1067467472507117710),(1529,13208918160367315337286),(1530,133605092925590),(1531,76470351061902905220145289),(1532,9003002017000365203609),(1536,138554706968699),(1538,8117274542246028501131),(1545,1116994974384054330),(1554,128103306305670),(1558,1753119),(1560,1035927980054863896),(1565,8043708236831480209423),(1573,1058470170803527819),(1576,126456052252791),(1580,12483493946),(1584,14429634643),(1585,16711614581),(1588,9335169527061367455956),(1589,66498742345067553988214924),(1590,118208171548755),(1610,1089990971021230278),(1612,1139539913106366621),(1614,118210789040281)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2242575 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17042078b130ebd 0xd441d889af1602 0x11cc5988b730ab6 0x54239827b1776) (w 0x1b419d863d029e 0x36e31f82eb13a6 0xdac26f8b690595 0xcec351869f10ae)) (q (w 0xe4c2e386fa82b3 0x6b4628880d01fe 0x80c4fe81d107a2 0xd9434283ff0fb6) (w 0x18fc351869f1216 0x1b40d4833b002a 0xbac06d845f09b6 0x31442f984b883c3))) (q (q (w 0x18f40a7801503c2 0x24b4196860705d6 0x36c00082c712ca 0x18f40a7863f002a) (w 0x5445882eb13a6 0x56422e819483c3 0x117c30381e110ae 0x36c00082c712ca)) (q (w 0x274c31e814f002a 0x110a0cac63f05d6 0xcb41c9801f06ca 0x1b40d484411216) (w 0x41638965032a 0x18f40a7801501b6 0x18fc49682eb13a6 0x6a60368a30832b)))) (q (q (q (w 0x274c31e814f0c36 0x18fc19641e185d6 0xbac0d489d28407 0x20342e3875e8353) (w 0x11740d683bf02b2 0x3fc25c890b0946 0x53c00a843b01da 0xbac06d845f0c7a)) (q (w 0x18fc0f08965032a 0x36e10181a90c0e 0x3b615f83cb02f5 0x11a40a7c3bd0475) (w 0x14f42ad41598e3a 0x14f415e417b8936 0x22020bdc49b02f6 0x1a5a0cac93f0726))) (q (q (w 0xf20d4c37d0b6e 0x4d40b8403d831a 0x18d4304824c831b 0x80e1308aaa83c3) (w 0x207a0e0c1c102dd 0x36c0b786f90876 0x12dc06142078c7a 0x18241548417097a)) (q (w 0x11f211dc66d0c72 0x20b2126c2010736 0x2eec416426184be 0x9c620e845d0a5a) (w 0xcf40ea83611645 0x17410d824d0402 0x8b41e884bb00f6 0xec180875712fe))))) (q (q (q (q (w 0x39e073853280f7 0x1b423d8455081e 0xecc3bb843900f6 0x107435d88311052) (w 0xe4c410838d18b2 0x1fc0a083911046 0x15fc3fa805f15f2 0x108a03dc45d0936)) (q (w 0x70c119839b0976 0xaa4180829d0eae 0x147437d42018c7a 0x8cc1e883d7106a) (w 0x1d6213dc3010eae 0xc14141822d0386 0x5bc13d806d106e 0x4fc0c7806f0402))) (q (q (w 0xecc1e1881f0176 0x208c03d825f094a 0xe4c1c88c591042 0x20c4414881d071a) (w 0x117457c857f0d76 0x20b41388833083a 0x2be41c6851080f7 0x1f4428682248403)) (q (w 0xa0c41b803d106a 0x207414e81c304ee 0xf635d88311052 0xf2138c47f02dd) (w 0x1bc10383030eae 0x2ec4168995031e 0xf657c86bb103e 0xf40428261031d)))) (q (q (q (w 0xe4c41083911046 0x28840bc403d95f2 0x20da01ec03d00be 0x20842c885a90e3e) (w 0xf5c41a83930d2e 0x1eb45f684d503e6 0x1aec1288303002e 0x81c416426195f2)) (q (w 0xf4093814104c2 0xf657c83911046 0x2d2c186859109a5 0x2e7418282830002) (w 0x20b42b3883702de 0x30c42e6806d0c7a 0x81e4118af90d76 0x5bc30382a90185))) (q (q (w 0x16441918b4b0d22 0x1ccc141871f073e 0x1aec12887ad053a 0x15942468bba84c3) (w 0x9ee34885d70762 0x16442d482f31069 0x20dc14d85e304f6 0x1e8420e882304c2)) (q (w 0xd7451086bb060e 0x20b41c18381170e 0xe441c98821040e 0xd7420e84b315f2) (w 0xf41c18381170e 0x80403d838d18b2 0x1fd457c857f0966 0x9e413e85a2807b)))))) (q (q (q (q (q (w 0x86c17689f50506 0xf4c41a85910b16 0x1f4415186d307a2 0x1aec40e829d1536) (w 0x147422b420789b6 0xf7426b88350436 0x18f441b816f0506 0x20b41038c3100da)) (q (w 0xe4c62c882106ca 0x1ec01e883d071a 0x80457c83911046 0x564416403d8966) (w 0xe4441181931862 0x1ac3bb407b8116 0x64e22783a902b3 0xecc1de8aaf1065))) (q (q (w 0xc24289849b040f 0x1ec1c8882308d2 0x9861c98821071a 0x17c12f8353103d) (w 0x22c5b288650eee 0x14542c2883484f3 0x81c21488330a42 0x20d2103c16f077a)) (q (w 0x20cc2c089c31382 0x97c3fe427b8bd2 0x9ec28f852107e2 0x15342c88207086e) (w 0x20dc14180b30a96 0x98413c843908a2 0xa7438488230762 0xc1c4d282510f5a)))) (q (q (q (w 0xe4c410839100f6 0x3164416808b0326 0x15fc01e882b071a 0x80435d87f515f2) (w 0x98c1a2403d8966 0x207a03dc2a9138e 0x127c0c78475010a 0xaa41a5419384be)) (q (w 0x5bc10d883d0c7a 0x8141f9805d09e2 0x30945414201958a 0xa0c03080af106e) (w 0x1441e857704ee 0xedc0734061906a 0x80459e806109e2 0x31640c9807f00be))) (q (q (w 0xe4c410882d071a 0x208c01e882f0286 0x1aec57c857f0722 0x1db40b740618fea) (w 0x806302816e8327 0x2d2a0c6c07d0319 0x155c0b742078002 0x5c3ed85e684c3)) (q (w 0x11433682510846 0x186030882684c7 0x141a13cc8cd141d 0x9ee1478293135a) (w 0x2ca13ec04505e9 0x95463540b3808a 0x2d444b3425784ae 0x4d41b283468523))))) (q (q (q (q (w 0xa96152890e8597 0x18f4154826505ad 0x5ba132c04505c6 0x11cc0b742d79482) (w 0xac6158816e85db 0x5ba15bc2b702dd 0x17fc0b742f38bfa 0xc0e28e816e85eb)) (q (w 0x5ba182c5df0c61 0x177c28f431b93b6 0xd1e2fc816e867b 0xe7a1b5c5f302dd) (w 0x177c161439f808a 0xeb62ef84808587 0x5ba1dbc61b02dd 0x11432943bd8c42))) (q (q (w 0xf2e234816e877f 0x17221e9c47702dd 0x11434343e3808a 0x108e02285ca87cb) (w 0x7c2214c0450d05 0x177c16041f1808a 0x110e30e816e8583 0x28e2226c0450b9d)) (q (w 0x177c3fd444f8bbe 0x117e2ef852088af 0x5ba124c0450491 0x78c0b744699696) (w 0x11ce2ef8c6883c7 0x5ba23bc5df1929 0x114128446588ca 0xa1e022828684a3)))) (q (q (q (w 0xa7223ecadb02dd 0x114157429d808a 0xc1e0228306855f 0x5ba23fc0450fa1) (w 0x219c0b744819756 0xd060228340890b 0x2ef2252c55d02dd 0x9040b744b38bbe)) (q (w 0x12ee2ef86028483 0x5ba155c2ab02dd 0x177c46244c98ee2 0xd9e02283668997) (w 0x5ba1b6c04506d9 0x18cc0b744df947a 0x141e2ef862c89d3 0x5ba286caad02dd))) (q (q (w 0x1a840b743098612 0x1476598816e8a37 0x5ba212c0450849 0x12a40b7451f8b3a) (w 0x124602284908953 0x12f2249c0450925 0x177c4b044bd808a 0x14b62ef8c008a43)) (q (w 0x13022a5cb8502dd 0x1140f244c1808a 0xae615c816e83cb 0x5ba1e6c5df0799) (w 0x156c0b740018002 0x5e02280168aaf 0xf5221dc43b02dd 0x177c3c643d58bbe))))))) (q (q (q (q (q (q (w 0x70e02281c28ab7 0xb8a0efc5df03bd 0x6940b742e3808a 0x8fe022823e834b) (w 0xc3a0c8c0450321 0x177c195430f808a 0x85e2ef82168657 0xde21e4c5df0791)) (q (w 0x1140614379808a 0xd562ef83548187 0x5ba188c5df0621 0x3040b745058a0a) (w 0x15562aa816e8183 0x5ba276c4ed02dd 0x1142a340238046 0x148e291816e8a8f))) (q (q (w 0x5ba0cbc5df032d 0xaf40b74205840a 0x134e02284d2857b 0x5ba2aec56102dd) (w 0x11429b42138426 0xd2602283488a6f 0x5ba163c2c702dd 0x15b40b741a38346)) (q (w 0x158e5fa816e8ac3 0x5ba2b3c0450aed 0x114101417b82f6 0x8ee022823a8407) (w 0x5ba022c0450499 0x10fc0b74207840e 0x93628a83f882df 0xa3e149828f0019)))) (q (q (q (w 0xa4e31a854f15c5 0x92201ec1ab0079 0xaa42a343f98552 0x15a603c8170887f) (w 0x2fb44fc83df0219 0x6ac469410d8682 0x15b60d388d287bf 0x63c058805f01f9)) (q (w 0x15b451088468aef 0xeec0fd88888aff 0x28e051807f010a 0x63c2c0c0ff0029) (w 0x48a2d1c0a30b3b 0x3f41c9877917c6 0x3945d385a30282 0x1c2c107811c8b47))) (q (q (w 0x14cc1c0838301fa 0x28c05785a302fa 0xeec0b582f0823b 0x47402f80fd031e) (w 0x3f417840a38146 0x15dc02f83bb02d6 0x47a051c0a30162 0x3f4444811d81be)) (q (w 0x28e051807f010a 0xeec453893d0e15 0x1cf40518033006a 0x15b442340a38afe) (w 0x208a051c0a30adb 0x28e05183df87be 0x15de3ff81ad11a5 0x3f409140a38146))))) (q (q (q (q (w 0x234c3b0859d0282 0x214444457f8ada 0x37c39e85a380fe 0x15fe092856d0afe) (w 0x2bc0588ba717c5 0x5ac07d88888b77 0x17c07e811f01be 0x3ee46987610ada)) (q (w 0x5cc2e0c255070d 0x504057838d0fba 0x28c3b080fd00fe 0x15fc08c80fb0ada) (w 0x31c1ed40fd91a6 0x50c1b28b1509a6 0xe342e3818f11a2 0x2e9c38588e10ec2))) (q (q (w 0x9dc1078439137a 0x28c47380af0162 0xb8407d857f061a 0x15b407e811f01ca) (w 0x3ec2d1876081f7 0x15b407e811f01be 0x3d446140fb91a6 0x234c19c87610b46)) (q (w 0x48207ec56d039e 0x234c3b085a301ea 0x1c2c071817305be 0xe1207ec56d01fa) (w 0x14444480d101b2 0x28401a803301fa 0xf5c38040d181f6 0x176446f88e10b26)))) (q (q (q (w 0x48207ec25d14ea 0x236c07e870b0666 0x5cc0ba87890b36 0x37c45a8a3311ae) (w 0x1fc04583bb01ea 0x234c3b085a30112 0x15b405188e701a2 0x29c03780350066)) (q (w 0x22607d80a1014a 0x1672050c2df0671 0x15b446987610776 0x15dc04480fb0066) (w 0x28e15082f48113 0x304a052c08907bd 0x2e9c0a940a780da 0x29c2ae81a881a3))) (q (q (w 0xbac00a863d13a6 0x15741be88f481f7 0x16dc07d85050a1a 0x54036863f0c7a) (w 0x3f656b850481f7 0x3f40538ad70351 0x29e175863d01f6 0x1a5c06480d109f5)) (q (w 0x3462db848515ae 0x189c06480cd02a5 0xe7a064cad71692 0x7c49f831900f6) (w 0x1b4c1a287170e66 0x188a07dc3c90552 0x95417c81810726 0x324283835d097a)))))) (q (q (q (q (q (w 0x344053829d0e2e 0x118c094819481fb 0xd1407d80fd0632 0xbac14e84bd0da6) (w 0xe0c1be835d014e 0xaa41e480c90a0e 0x181c1df40fb81a2 0x10940fb801e81fb)) (q (w 0x29c15480fb121a 0x324283838306ba 0xe0c1be804301a2 0x3ee06880c90a0e) (w 0x62425e82f1094d 0x26444281bf024e 0x1254246815305a6 0x161c1f9875d0762))) (q (q (w 0xe0c12780fb0b16 0xf34283835d06fa 0x2662db80d10192 0x202a064c55f1225) (w 0x124a068c321035a 0x123c25c40fb80de 0x15f45d380ff0242 0x16dc0a982d30f8e)) (q (w 0x72c0e783390706 0x27a458e411985d6 0x1a4c000855d077a 0x4642db85070d2e) (w 0x5208cc099002a 0x109406b4129840e 0x117c15484bd107e 0xa7436980430252)))) (q (q (q (w 0x54c0af8393003e 0xd7404c80a70b6e 0x7412a83830af6 0xe0c169811906fa) (w 0x1a5c09d8014814f 0x54c14c815f15c2 0x16dc04c8119014e 0x1c4249409989fe)) (q (w 0x35e51082d2814f 0xc3a08cc19d0021 0xe6c03d412984ca 0x626510857c80f7) (w 0x9aa094c63d0251 0xc7436281d504fe 0x91c1344185830a 0x65619f82d106ea))) (q (q (w 0x87428b828b0bd9 0x1ca40ca8345084a 0x7740ed86c70f0a 0xbf40998183025e) (w 0x1c2415481290492 0x29f414e86d30e2e 0x4be339863d055e 0xb544e389cb0bd9)) (q (w 0x1b1c0c2878505a2 0x12f4171821d043e 0x3c407781810a8e 0x1c2438b8a7d025e) (w 0x19cc31e829d055e 0x34c28e40ef8552 0x28a069c4c90326 0x12b446e40a38c0e))))) (q (q (q (q (w 0x4be2d5841a81e3 0xaba099c2d90581 0x10b4507418194fa 0x61652382ce8307) (w 0x64e14e8733073d 0x6561b88b171229 0xc1a0d4c53109c5 0x9dc24941f78eaa)) (q (w 0x29e14280a6848f 0x9a64d380830891 0x21cc13fc10315e9 0xa2e4df88a2850b) (w 0xb0604189bd0861 0x9fe13f8c2d0509 0x13e027805902e9 0x203a142c4990029))) (q (q (w 0xb563ff880d08de 0x6560ca837111d1 0x12644de828d0761 0x22aa146c0150796) (w 0x162a18ec1bb037e 0xfc4029842f0dc2 0x40406a83cb063a 0x1d1a18ec0150932)) (q (w 0x10dc1f8833f8232 0x126406a8101063a 0xa3457d828d002a 0x10dc0288c04851b) (w 0x4043fb833f07e2 0x122c24780d515f6 0x5424c828d08ee 0x540808448851b)))) (q (q (q (w 0xa344f08af501aa 0x2af2146c0150932 0x163a18ecb390986 0x9c18e81bb037e) (w 0x3541468abd07da 0x1122146c0150932 0x2bea18ec0d5004e 0xc7421b433f8202)) (q (w 0x1faa18ec0150932 0x14540ee88810a9a 0x2de443c8ac10166 0x21ec3fc887d1346) (w 0x20521a2c3c910d2 0xa4c2a6836d0bc2 0x29c40782d50a2a 0x7741e482af0fa6))) (q (q (w 0xa7438b81dd143a 0x67440640a78792 0x67405380a4833b 0x9443d683450336) (w 0x1d9c00f809301e2 0x228c18e80050582 0x126413f845d01d6 0xbb419e83c908ce)) (q (w 0x119c1f0828d002a 0x9c2a840a7802a 0x29c24c80d50e8e 0x10da078c28d002a) (w 0xf2c0788499137e 0x2de4249419b802a 0x1bc0488087003e 0xc343308880810f)))))))) (q (q (q (q (q (q (q (w 0xbec149854d0123 0xe2c00f81dd08de 0x298c2f882a910d6 0x3c4043819b0622) (w 0x35422e80eb10fa 0x1f4c14e871710f6 0x21e431f82af14fa 0x29c14f827f10d2)) (q (w 0x16443484087851a 0x2bb454d85791106 0x193404840f1859e 0x77423782fb0a9a) (w 0xf4421b8095003e 0x298c245836d01e2 0x21ec22e84770622 0x1f4c14e871710ea))) (q (q (w 0x24614f863f055e 0xa2c4f489b50e8d 0x21e404380910796 0x5424c80d501d6) (w 0x9fc43480a7051a 0x246162814e810f 0xc1a078c3cb029d 0x82450c86610ba2)) (q (w 0x74c0fa853f04d6 0xd741ad414f803e 0x1d94441815b09c6 0x1ebc2e884691452) (w 0x11340598411081e 0x53c2a4854d0762 0x24c5bc834706d6 0x14404a8053003e)))) (q (q (q (w 0x24400280f100de 0xf2c4f489bd10fa 0x21a4053829f01aa 0x10e4146887b04fe) (w 0x5404384990652 0x25626c82d28123 0x11444d340f188b6 0x1d9c02c80f1029f)) (q (w 0x26ac263802d0126 0x11dc19e848f0916 0x9fc04383290122 0x29c14680150932) (w 0xebc0a78bb0805b 0x16404a408788ee 0x21c22d8083086e 0xebc14684c71762))) (q (q (w 0x126423b848b091e 0xb4a043c0a7002a 0x2563b38091809e 0x5d40278049086d) (w 0x6641328a9481e3 0x3c409589ff02e2 0x14459740f1814a 0xc043688bed01e2)) (q (w 0x11740758095003e 0x122c247802d053e 0x2374053849908ee 0xcf400a80871356) (w 0x2b9204ac27f051a 0x223428a82af0552 0x2945d687d70ebe 0x26ac46e829f08ba))))) (q (q (q (q (w 0xfec13f833d010e 0x5424c8477075e 0x29c06a8095051a 0xfec5d68448810f) (w 0x126423b83af01aa 0xcdc1468015014e 0x11dc247848b010e 0x21e00a80a70932)) (q (w 0x140a04ac9bf0581 0x2544d340a781b6 0x5404383cb0932 0x35419f8118812b) (w 0xb600a8095005a 0xb44de84990869 0xb600a80870796 0x354016802704d1))) (q (q (w 0x26da016c10b004f 0x58c44682af0552 0x7740dd80eb071a 0xe4c00f802d014a) (w 0x2332043c02701aa 0x14242408a0f137a 0x21e04380d5037e 0xa145b285d30029)) (q (w 0x52043c027010e 0x21c04ac75f0126 0x6fc0138393005a 0x18fc04a408781aa) (w 0x3541c981bf010e 0xa9c01680a5004e 0x123c0274087804e 0xea42be83b102ba)))) (q (q (q (w 0xb40888499086e 0x16040138087011e 0xeb40004027804e 0x21e384829c805b) (w 0x19e0338b9102f1 0xec204ac41b0761 0x65c1fc40d581ca 0xebc277802c81e3)) (q (w 0x4463a784d08217 0xe8c00f8221047d 0x23ac2b88313074e 0x1c7401387fc8233) (w 0x25fc09882ee8257 0xc04167875715da 0xe2c475831300da 0x4c62b883a30742))) (q (q (w 0x1b418080730b19 0xe4c475831310de 0x20141d183a10716 0x1ce2b88131052e) (w 0x94c098c38d10dd 0x4640adc757029f 0x7c1d183a10602 0x67c437415d80e6)) (q (w 0x1b4475838d02c7 0x57648b890102ba 0x74c2a283470649 0x1d64384807d04d6) (w 0xe8c1d0886f04a6 0x176c5d388048333 0x278c0cc82770502 0x24041c68357069a)))))) (q (q (q (q (q (w 0x246c04c89df0aca 0xf2433a82b5124e 0x5741898669008e 0x15c448b8073003e) (w 0x576095891880e7 0x67c480407380e6 0xe9c3398ad48333 0xe8c2d8419b874a)) (q (w 0x664098419d874a 0x4440e78b4c8263 0xe4c18483b10b56 0x247c181819910de) (w 0x1ce48c813100e6 0x18f4088c1810335 0x23aa039c0730ce6 0x6644378073071a))) (q (q (w 0x60633c819c80e7 0x24042a580310e19 0x60433c81848337 0x23ac437819b1236) (w 0x18fc48c83930716 0x4420c2c073123a 0x247431f81118ce6 0x23aa0c2c073030a)) (q (w 0x23aa0c2c1850716 0x153407e419b8222 0x16a413b85d70eba 0x2494493891b04ce) (w 0x7433686790686 0x1c443740fd91d6 0x1144587880502ae 0xe8421c897f122e)))) (q (q (q (w 0x3f2038c06f0746 0x1f3c4d283070262 0x1c5c17b87091316 0xe841d3853b0f26) (w 0x18fc0c288bb03ba 0x201207ec073123a 0x16a40af89010502 0x1c40f7415784ee)) (q (w 0x55c493866b1236 0xc1c13689c300de 0x1e444d287090eae 0xe840ee853b0f26) (w 0x1cc48e863f074e 0x1c41c588ba80e3 0x14ec0ad879080e3 0x245c1c588bb03ba))) (q (q (w 0xe9c1d183a100e2 0x1c6039891d0c7e 0x1e443ab83a3029d 0xe9c45d81dd0a76) (w 0x1cc48e863f0742 0x199c22183b0829f 0x249403289270cbe 0x1bac18689010632)) (q (w 0x53c038821b122e 0x77429d89a5060e 0x22ec31f83a1074e 0xe2c07e8073123a) (w 0x1f4c272853480cb 0xc64492801d055e 0x247431f83a70742 0x194480830d00e6))))) (q (q (q (q (w 0xaac202406581fa 0x277c0a789170426 0xad4493891b0132 0xc1c33480470cea) (w 0x7741b3853b134a 0xd440c288bb0232 0x247431f8065123e 0x11e1d383a100e6)) (q (w 0x1961d383a1155d 0x1c61d183a11301 0x1a441038485144d 0x1d4457685790b22) (w 0xe9c1d183b700e2 0x23ac2b38927122e 0x248445d82830262 0x6426b4071808e))) (q (q (w 0x147c1818927094a 0x24041418071123e 0x29c31e8639124a 0x11c49082eb0d46) (w 0x107409888eb1176 0xc1c3aa89808033 0xe8c1d0891b0cf2 0x24743a9806480e3)) (q (w 0xe8403880d30606 0x248445d82eb0746 0x46448f88eb008e 0x6408881310032) (w 0x66a00cc13111d6 0x6448c40718262 0x1ce0ae80a68033 0x6448b813105d6)))) (q (q (q (w 0xc0c37c80928133 0xbb41f68ad88127 0x19e407ec9271236 0x1944d28307078a) (w 0x247c48c8093123a 0x22ec175811900e2 0x4c447580471242 0xbac0398019122e)) (q (w 0x1ce00c89170262 0x2fb41e2818101f9 0x24740328791134a 0x1c448f89190256) (w 0x1cc43780990232 0x4c44758019122e 0x6602389211176 0x64480839302c5))) (q (q (w 0x6641c8886e8033 0x294200cc01911aa 0x11e18181cd0562 0x11c25081eb057d) (w 0x28ea023c303034a 0x292032c905040e 0x199c5ac40718c7e 0x1ce2968667018a)) (q (w 0x6ea049c6730085 0x11ac070409987a6 0x13dc245849e818b 0x243430484e681c3) (w 0xe5c4898907122a 0x44618184e881fb 0x26208cc1ab1229 0x9041f5849f13ee))))))) (q (q (q (q (q (q (w 0x11941d88a2b0b5e 0x15840f140998606 0x4c6181800b07a6 0x11e15f8543008d) (w 0x11c27481cd1659 0xec4515840b046a 0x11e4181851b0796 0xec2023c9f70262)) (q (w 0x312c023414f8ac6 0xc0c2d584790816 0x11e4fb8131029e 0x14020abc3870a01) (w 0x55c15882f3164e 0x1342aa80470722 0x8dc12084110e96 0x6ec02b805b045e))) (q (q (w 0x28ac1d789f70262 0x13b2023c303029e 0xc0c0a783eb0046 0x1382011c099008e) (w 0xadc13981f50396 0xae40bd8201034a 0x8c0dd83d3057a 0xc0c0a78a2b13ee)) (q (w 0x13e420780628047 0x26f41b940478002 0x16e0fb8496809b 0x37c18f82150241) (w 0x259c04389d68133 0xe7403d4087803e 0xe4c037801f0386 0x63a03dc019031e)))) (q (q (q (w 0x18f421d41318116 0x55e1e980dc829f 0x1d02001c0190005 0x6435e415b8032) (w 0xfe00c803e82bb 0xc520afc0191645 0x6405e41638032 0x6600c80ee817b)) (q (w 0x243c0cf838d10f9 0xa1c051824881df 0x29e17580a68147 0x2dc2018c38b0061) (w 0xb4548417b8c6e 0x6060e78256805b 0x2f4a0c2c63d087d 0x12f446941998662))) (q (q (w 0x554169419b91d2 0x4820a5c8e50296 0x67624782bb16c2 0x1fda0d2c3ef11c9) (w 0x69404780830d92 0x1440a5408f87de 0x133a028c3ef011e 0x1564116408f85da)) (q (w 0x85c31d82508297 0xda412583e4834b 0x72e01a811e8387 0x2a8a0e6c3030a35) (w 0xcd409241e3852e 0x88c31581b883d7 0x3d408e41b996de 0x2f61e780bc81eb))))) (q (q (q (q (w 0x8b208ec29b0341 0x23a20d0c2290a32 0xab20f7c907026a 0xcc17041f589b6) (w 0x45417e41f78202 0x456154863d138e 0x81e19d863d01e1 0x17b40ae852b0d89)) (q (w 0x6cc154821d043e 0x4a456f830e82bb 0x1ac06a41298c7a 0x8260b380b48367) (w 0x802109c60705e5 0xaec24f420188ba 0x142c14340e981d2 0xde01b831e842b))) (q (q (w 0x8060df8201002d 0x9401782bb0759 0x54c0a180070946 0x85e084802b031e) (w 0x87617f893b057d 0x112c1488aab0369 0x10043878591012e 0x32427483bf0d2e)) (q (w 0x6d61d88153100e 0x30ec03a8743002d 0x10e4535844a80eb 0x19640048075045a) (w 0xdac0da8271066a 0xc043ab83b10c0e 0x201c12887cf0f5a 0x4ba0dac30d08ba)))) (q (q (q (w 0x8cc21c844b07a2 0x1a541a88075045a 0x5ac0b681b505e6 0x11741708123023e) (w 0xc043ab821d005e 0xecc1e18025014e 0x54c09380a5000e 0xec400080d1100e)) (q (w 0x6b440640758ac6 0x1d4251412f9216 0x7c0a98143042e 0x63c1c683910726) (w 0x1d6084802b0772 0x154c16680bf007d 0xbec0db8525177e 0x14ec4e1853905ee))) (q (q (w 0x80c4ae403f83ba 0x64c01f892d1296 0x1c2438b87d3088e 0xde414e82af17da) (w 0x9dc3bc80c7003a 0x8f454280cd0872 0xec42dd80b1015e 0x29740b5830d0286)) (q (w 0x3a422e82bb0766 0x7dc25182f10246 0x49c00980070972 0x7c03a8033031e) (w 0xe3405383b90726 0x4240158391014a 0xc36c80f28027 0x2dc20980ae8007)))))) (q (q (q (q (q (w 0x4e37c8012803b 0x241c486844505d1 0x28dc4748803121e 0x25c201fc09700de) (w 0x4c1e48c59030a 0x49c1c68391014a 0xac1c9801f031e 0x4c2d240758212)) (q (w 0x2c540ac83f6816f 0x15f40a180bf8946 0xee403a86fb016e 0xac0c78393071a) (w 0x4c084800508be 0x1405f40758df2 0x63c009857d0286 0x2fe08480850772))) (q (q (w 0x162c1ae853712e1 0x604106823918d6 0xebc0358411003a 0x31642be801f08aa) (w 0x3a61e5802e818f 0x1ac0588ba7018d 0x1ec401280e90762 0x50c2888001017e)) (q (w 0xee409380a70afa 0xe4c1c6818f014a 0x42400280850722 0x2dc03a86f90026) (w 0x1421e89a6800b 0x2bd2009c00515ea 0x6cc08f4025800a 0x9408089a70066)))) (q (q (q (w 0x1416980050026 0x9600289a68027 0x14012803315e9 0x12d419880a4804b) (w 0x19a421380290c7e 0x162c5f0403395ea 0x1a5c5bd803300eb 0x8f44fb832d0872)) (q (w 0x95455f82770822 0x7dc091820f0012 0x2f5c01583b1003a 0x40408f80e5174e) (w 0x4c1698af5004a 0xec40858005134e 0x3944de8007005e 0x2bd40128101023e))) (q (q (w 0x4c00289a705a6 0x11d40a384cc800b 0x1c5618448800f 0xb4a003c2d3000a) (w 0x2dea003c0070f12 0xb4c23a8147064a 0x2441f480d48013 0x245bd844909e2)) (q (w 0x1c1698af5000a 0x5e407185c08027 0xec200ec05f09b2 0x2bd402f83e909d6) (w 0x96a012c9a705a6 0x3743c4817705b2 0x9422480df08ea 0x19ec1698af5000a))))) (q (q (q (q (w 0xb4c003801301ee 0x41451a4007800a 0x9642282328027 0x1d5c01283d10d91) (w 0x63c44a806f0602 0x18412f863d0262 0x6ac06980a50022 0x283c0df8391035a)) (q (w 0x460038013000a 0x3fc0c780550d91 0xc3463185b2804b 0xaa431e82070186) (w 0x2cfc22a80b08057 0x198c5e9845d184a 0x81c2d9830d0056 0x1c5c08a81dd1216))) (q (q (w 0x18f4103829d062e 0x171c075805f00fe 0xe4c00f80610b4a 0x1e24047402b80a2) (w 0xe44052802b005f 0x14008802518b2 0x1fc0c14011800e 0x15f40a980ff031e)) (q (w 0x1c00980050022 0x5540a181828023 0x1400380130022 0x36425c857c800f) (w 0x1ea008c00702ca 0x1c5c0d3884110aa 0x318426e40138da6 0x2fb413080131096)))) (q (q (q (w 0x2ec0a78301053a 0xe4405281830b32 0x10c00380050022 0x1372008c57d01fe) (w 0x17c2009c84b18da 0x76c289815d08c2 0x21644e38ab903aa 0x4c0d3835f0732)) (q (w 0xabc5f6871714fa 0x12f41718301053a 0x49c0c282a90c7a 0x964de84328027) (w 0x1f6c5f683e50de9 0x94418081950c5e 0x2fa403685ab0b6a 0xec420d859117de))) (q (q (w 0xce29b83628057 0x11a434b85cd06ba 0x21641ee886080a3 0xcc0d3809f01b6) (w 0x162c02881950fd2 0xac5d383b10822 0x158c0238025154e 0x10c00385990026)) (q (w 0xe440528393003e 0x15c0258059024e 0x54c008807f031e 0x1ea008c57d01fe) (w 0x22343eb8185026e 0x2274507872b035e 0x1b4c24f846b0796 0x1c002829d0e2e))))))))) (q (q (q (q (q (q (q (q (w 0x702009c393003e 0x961d785cd0c7a 0x6fc3eb81850611 0x4c093813f1422) (w 0x141c9801f004a 0x4e0088391014a 0x3fc3dc803d0add 0x1e0c3d683c08057)) (q (w 0x196c5cd82510a9a 0x162419c85911642 0x12340df81bb0392 0x18f425c803508d6) (w 0x39408f8121003e 0x29400283930ac6 0xac1d783f70722 0xf45368a0e8067))) (q (q (w 0xac00980331086 0x4e0088007000a 0xcac24d847b0eed 0x10ac186890b17a6) (w 0x45415482f903ba 0x125417a4033814a 0x41e5853301da 0xf414e87170066)) (q (w 0x94421806118b2 0x17c00f80eb01fe 0xe4c0a085c700fe 0x29400380130016) (w 0x28a009c0110722 0x68c1918913095e 0x7741aa890a8067 0x1c5c019811503a6)))) (q (q (q (w 0xf400f8025053a 0x210c0308c590726 0x3ac07f80270056 0x22c1c880a5000e) (w 0xc3417b40258026 0x39409082a90e2e 0x77401e8309053a 0x227450781bf003e)) (q (w 0xe4c3af80a71422 0x171c3fe818f06a6 0x14009808b004a 0x441c880a5000e) (w 0x88430a87d68027 0x7c0ee80450762 0x29c0938a11141e 0x63c1a983930ebe))) (q (q (w 0x29400285c70ffa 0xec2012c08b0722 0x9401589bd00c6 0x84401c4025800e) (w 0x39a019c0b1016a 0x103c01940398282 0x17c01c818909ee 0x1407f802b00fe)) (q (w 0x17c439289708057 0x29f424f845d08fe 0x105431e82a9055e 0x240c26a859b0002) (w 0x127a01cc843007a 0x62c01c8175019e 0x316401e8033141e 0xe4405280051086))))) (q (q (q (q (w 0x4c012802b0b8e 0xce008806b000e 0x80201cc13f03f5 0x297c3038045842a) (w 0x30417985cd0f9a 0x49c1ae8387097a 0xe44052817502fa 0x6fc5078007113a)) (q (w 0x112023c005111a 0x2942e687cd14be 0x8c11087d6808b 0xf1c26d83650692) (w 0x11426f84a3141a 0x7c00281bf141e 0x22741c882130726 0x71c0de81c9037e))) (q (q (w 0x171c0358039038a 0xeb425c4045800a 0xe44468007008a 0x9400285c700d6) (w 0x64431e82f2808b 0x106c11085910d16 0xe1c51583fd0fae 0x71c022812702f2)) (q (w 0x223444a81c9037a 0xe444e81bf0376 0xe440528007000a 0x7c03585c7004a) (w 0x10943eb40458726 0x28342c482a906ca 0x283c0df81bb111a 0x1b4c03d404b8c7a)))) (q (q (q (w 0x22944ab829d0e2e 0xaa4212863d121a 0x11fc47b40518c7a 0xf9c02888ed11e2) (w 0xd7409980dd08ba 0x2ec09f80df02e6 0x13d420a863d0096 0x11426a859b0002)) (q (w 0x140198393003e 0xac2e38391014a 0x1ac0038013004a 0xe462c40338022) (w 0x14400f4045911a 0x32c1c9835d07ce 0xf2025c0bb027e 0x227450783ad0972))) (q (q (w 0x29400380050096 0x1a5a01ec5c70722 0x1bc506818f02da 0x7c14182e90ace) (w 0x16240238b8f0726 0x6f40e381c50f06 0x6fc0dd88950392 0x1c002889d141e)) (q (w 0x10ec2e38391014a 0x2e9c2088045007a 0xcc21c840f080e 0xac2e3800500d6) (w 0x440038013004a 0x9400983b0804b 0x960a084208027 0x7c249812b025d)))))) (q (q (q (q (q (w 0x176c10c80f48057 0xac13b809713d2 0x4fc0c7899b00de 0x941c880a504f2) (w 0x3fc0028393003e 0x4fc04d402b8b4a 0x3fc0028279000a 0x42c25c40338b4a)) (q (w 0xcc0058a2101c2 0xae2d280ff0056 0xecc18087570341 0x64a01ec4a30c7a) (w 0x148c06485d10632 0x16d404b803f007a 0x9741c3800d0b5e 0xe4c00f800b02fe))) (q (q (w 0x1bc1c880a5100e 0x5d40bc82e506ba 0x169407f818f0092 0xcc0a080070056) (w 0x52a01ec0110026 0x174401fc3010eae 0x294403817f058e 0x106c21c806f0722)) (q (w 0x63c0248055007a 0xcc2d280ff0282 0x4c00380110056 0x169407f803e808b) (w 0x2b84053403f900e 0x2942e0803f0b9a 0x5e4172806f0722 0x106c22c843902ea)))) (q (q (q (w 0x63c0248055007a 0xcc2d280ff0282 0x4c00380110056 0x11418884b8807f) (w 0x106c22c803f15fa 0x12402a800b007a 0xac2d280ff031e 0x4c0198141000e)) (q (w 0x5d407283b10022 0xcc0a0818f0092 0x4c01585a501fe 0xec2019c0070022) (w 0x3fc002849f033a 0x9dc2ec8096807b 0xfc07d8432807f 0x10642098a15025e))) (q (q (w 0xf413c8039081a 0x9400f8391014a 0x3fc01580330726 0x1400880130b4a) (w 0xd40504011800e 0x2122009c121023e 0xe6410340258082 0x1d940e8402b897a)) (q (w 0xf5c3a88a47052a 0x7ec1d640339556 0xe61d7840f0826 0x41c07284d90891) (w 0x1401c83b101c2 0x2bd408189a705a6 0x105c02d8764807b 0x7c2ad84b50c6a))))) (q (q (q (q (w 0xeb41d7838f08aa 0x2f84011803d01b2 0x10e433d83650066 0x296c0038b4f0042) (w 0x40c00283c70766 0xf622e801115ea 0xc441d78acd08a9 0x3645fb403f875a)) (q (w 0xfc0114041863e 0xe0c1c0800c807f 0x1d4452384bf008b 0xfc5f08aab07ae) (w 0x2884020844900be 0x11744a0803d16f6 0x2d3c4d382d30872 0xf1c1d98a5b000e))) (q (q (w 0x4457a8103000a 0x4457a8103093e 0xb2c3b287c2807b 0x1f1454086d30fb6) (w 0x117415486090bde 0x18e41b2849f0046 0x7341b2823a807f 0x2bd401f80f90932)) (q (w 0x2940038b4f0042 0x6e201fc01116f6 0x10441d884550b5a 0x2e9c259852e808f) (w 0x14c08b812c8093 0x103c3c784d9003a 0x54422b804908aa 0x269c169805f15ea)))) (q (q (q (w 0x3e424c8449039a 0xf401f84b5008e 0x2bd400283c7000e 0x3641d640498022) (w 0x156c22a83af0072 0x12d4024849f0046 0xf1c1698af5007e 0x44003803d000a)) (q (w 0xe61eb89e48047 0x4d425b84e310f9 0x1b45238a290072 0x2aac10180330ea2) (w 0x2dec1b2802317c2 0x1c5a780210872 0x2941d9801114b6 0xb1c25a4023807a))) (q (q (w 0x542019c6390c7a 0x11c64c865716d6 0x11ea01cca210cba 0x14f4239839503c6) (w 0x2f8401c81510606 0x29451080330406 0x2d3c52d84390766 0xb4c4d38005078e)) (q (w 0xe6003801115ea 0xe420885a908a9 0x2884019820317c2 0xecc01e80a505a6) (w 0x1c5a78a5b0872 0x126a011c0230022 0xeac01540398796 0x128c24d80eb0916))))))) (q (q (q (q (q (q (w 0x2e9c01ec0e50072 0x17c57a8c9d014a 0x131201fc9a705a6 0x15c0c9827d04ee) (w 0x5840ba835d02ce 0x57a023c2510e5a 0x149c0ff836103b6 0xa3c059839f003e)) (q (w 0xe52024c03b04ee 0x45c02480af0102 0x2bd45eb804701c6 0x269c169805f0042) (w 0x74c12482510e5a 0x3ac25a831905f6 0x10e414e8717014a 0x2b408787d4808f))) (q (q (w 0xb5c5f04049851e 0x7cc13a83d703f2 0x5d4208812700ae 0x2bc01a811708aa) (w 0x296c57a80810092 0x12e4d382d300be 0x7c42cf84890179 0x1c7c27982830166)) (q (w 0x63443b887d0eca 0x2dec1b2804b003e 0x2fb40238641058e 0xc043ba87ad0da2) (w 0x296c5a7843904a2 0xfc57a8c9d0226 0x3ac01080050892 0xb423b845d0946)))) (q (q (q (w 0x1c01180110936 0x1d941ff81e8808f 0x2dec1b2819f10fa 0xb402380a70066) (w 0x296c0038b4f08ee 0xfc57a8c9d014a 0x117401080050892 0xf401180110936)) (q (w 0xb4c002844900be 0x32740528021134e 0xb60088af50046 0x8c01680f90945) (w 0x5d2011c01115ea 0x2ac1d8840f164a 0x2bd406f80f9063e 0xb600889a705a6))) (q (q (w 0x1c5c11381fd05f9 0x90c14e820305a2 0x4a4171863d01e2 0x40c052819b0552) (w 0x24241d6849f01d6 0x44436800703de 0x111c5ba8064807b 0x1d4426d8a4716f6)) (q (w 0x2f841018aab05b6 0x101c208803d0482 0x10e41d983c70762 0x2d3c01082d315ea) (w 0x21b400381ef14b6 0xb4224803b0046 0x2f8201fc0050022 0x10441ae824107fe))))) (q (q (q (q (w 0x45c1d8804f02c2 0x7c0378049015e 0x1dbc373818d02e2 0xcc5bd84db0b42) (w 0x296c5a780211476 0x2e9c487886d03de 0xb4224805f0046 0x2944d382d3000a)) (q (w 0x40088af5193a 0x117425180eb000e 0x163a023c03f0936 0x7c181823507a2) (w 0x2fb453c844703e6 0x2d3c0238301061e 0x8c436800703de 0x44002802d0892))) (q (q (w 0x126c22e84a301d6 0x144c1524047807e 0x107c025858f096a 0x7cc00f823507a2) (w 0x2fb43e98a79088e 0x36c18082af061e 0x126c075845d008e 0x2d3c01080010946)) (q (w 0x2e9c436800703de 0x112452d8023134e 0x32740528005005a 0x11dc0088af5007e) (w 0x582016c007007e 0x1c169800b0276 0x11ac56e403f8022 0x66c1ae803f0892)))) (q (q (q (w 0x7bc00283c7193a 0x2bd4072886d000e 0xf6201fc01105a6 0x3ac23084ab0ad2) (w 0x16840c381f1096a 0x135406b84b301c2 0x11e4fc86d1169e 0x117424f81030335)) (q (w 0x21b40108af50b42 0xd414d812c8093 0x12426d8b7b008a 0x5840ba835d02ce) (w 0x1c0f78b4f15ea 0x14224805f10da 0x12e00889a705a6 0x12cc02383410969))) (q (q (w 0x2d3c010804b01ae 0x1c0f78909111e 0x292023c01110da 0xb3c31e844f0332) (w 0xfc4cd8047148e 0x39424183af14b6 0xfe00882d315ea 0x181c2218a3b09e5)) (q (w 0x2dec5fc810306ba 0xf2c2b1899b02c2 0x115401f800108fa 0x8c01683af01ca) (w 0x1c57a82d3169e 0x1ce2011c4390022 0x153c25583590e6e 0xb240fe8326805b)))))) (q (q (q (q (q (w 0xa8415f824905fa 0xb425a844305ea 0x1c5c4f281f10386 0x27e45028a290f5a) (w 0xb3c128829d17da 0xec05280db0602 0x3ac2c1810309b6 0xf2c2b1899b16f6)) (q (w 0xb4c20e843908fa 0x120c0898b4f0042 0x2424447832d137a 0x243c436800703de) (w 0x269c2288af50256 0x582016c0230022 0x136c131835d07aa 0x84537899b16f6))) (q (q (w 0xb4c57a80e5169e 0x18ec436800703de 0x279201fc011065a 0x2d3c5bd80fd1786) (w 0xc7a023c32d0c76 0x28840b0817d0156 0xd742c8821b008e 0x2940cd83e305c6)) (q (w 0xfc25a81e50a9e 0x69418087ad17da 0x7bc487802d0c76 0x10e4003800510da) (w 0x26f407284510042 0x269c095832d05a6 0xb6008802315ea 0x1a6c5fc80270025)))) (q (q (q (w 0x16443038b7b1442 0x12ac1f1817b02c6 0x13043d687cf0a16 0x2a64243854f04a2) (w 0x3944d384b503ca 0x218c43b82d315ea 0x4e1968bd7033e 0x9e1b2813909e5)) (q (w 0x18ec04481030ac5 0x9c5bd403f8c7e 0x2d3c002801314de 0x2bd4095832d007e) (w 0x8422889bd005a 0x10e40088007134e 0x266c22940138046 0x1b941378449016a))) (q (q (w 0x269c04682d3000a 0xf4c03184488047 0x145418485570762 0x108c2c8858717c2) (w 0xe3c011827504ee 0x11b45ed81d30a26 0xecc0188bd70a9e 0x1eb4002808d086a)) (q (w 0x269c15787d304a2 0xcb425a86370026 0x1dc1ca40238022 0x12d40118011000a) (w 0x8e0088af50022 0x230a013c01115e9 0x161c1f58449178e 0x7d42c8858509fa))))) (q (q (q (q (w 0x9c002817b061a 0x1f3c5a782d308be 0x8c1968007034a 0xb600884b50c12) (w 0x4c0168b1d17ad 0x12d45bd81f50b22 0xb60088007169e 0xaa400f838f0149)) (q (w 0x145412685ed0442 0xb3c54f8aed17c2 0x2dec01684b50c12 0x2d3c0118a5b065a) (w 0x442908021000e 0x182c365815a805b 0xaa40ec85ed0c1a 0xecc1da8c9d014a))) (q (q (w 0x14542ca859717b6 0xabc3e9854f130a 0x10424e40318a52 0xfac2248bc7078e) (w 0x142c284fd0b0e 0x15e201fc9a705a6 0xc628a83d70062 0x2f8401f859114d1)) (q (w 0x2d3c22f854f0062 0x2bb40d287ad096a 0x296c19682cf153e 0x9c010802d0a42) (w 0x2f5c00380110046 0x164458e40318022 0x2f8428a83d70af2 0x117c06b84bb0aea)))) (q (q (q (w 0xcb41678aed169e 0xb4018852114b6 0x8c0098011000e 0xc607c8260805b) (w 0xfe00280231641 0xa3c0378493003d 0x45c05c80b104ee 0x5a020c05f01c6)) (q (w 0x18dc5a7845d09b6 0x2eec5bd84b5065a 0x59c0588035008a 0x1040ba817d024e) (w 0x17c01f8103014a 0x144d3832d0892 0x400882d30026 0x9c0168031000e))) (q (q (w 0xcc403840238046 0x15ac30386630806 0x22dc5bd8a3117ae 0x2f8401a800d1442) (w 0x2bd404183730a1e 0x135419689a705a6 0x9c0188448804f 0x2bd4002800102de)) (q (w 0x334199800e805b 0x3e406f899b0242 0xec431585dc807f 0xfc224802700c6) (w 0x1451083d50b4e 0xb457a89a705a6 0xcac5dd40278276 0x40c0528207061a)))))))) (q (q (q (q (q (w 0xb60028b2101d6 0x3e44cd81df093d 0xb657a82d3005a 0x127c1d880d9117d) (w 0xfe07c80df1336 0xc441d98bf30cb5 0x11e31d849f0946 0x58417380450b81)) (q (w 0x11c08d81170cbe 0xd428a82af0fa6 0xdcc28780b517c2 0xfc224826900be) (w 0xb4c002863b005a 0x9c57a832d134e 0x4400980230042 0x2a41d8402d800e))) (q (q (w 0x5f40f6825901ca 0xd42e0801d001a 0x9a402f850f016a 0x269c1698af50892) (w 0x13642e08208808f 0x292025c05f02c2 0x72027c1030082 0x7605c80b102ce)) (q (w 0x11c025804f1641 0xb1c0b780310892 0x1c0028027005a 0x2bd419689a705a6) (w 0x8e01180110026 0x1d200ec05f0039 0xe3c052863d08fe 0x170412780b5013a)))) (q (q (q (w 0x3640b982df001e 0x127c090803508ba 0x2c0098005063e 0x1c5a780df01f2) (w 0x4ac000801114b6 0xec403584150812 0x8c4cd80071442 0xda013c03f09aa)) (q (w 0x3e400280270132 0x292013c01105a6 0xb626582dd097a 0xb401bc4170969) (w 0xd9426a8b4f026a 0x45108b7b0042 0xb4c01180070256 0xa24113402d8022))) (q (q (w 0xd2c122860f0506 0xa8c27981a90166 0xb740528b090552 0xd9426a84cb0a9a) (w 0x12cc5eb857310ee 0xd940168417096a 0x112401d8b4f0042 0x2dec26a8005004e)) (q (w 0x1c09580011442 0xb600882d30046 0x1b4422e879702e1 0x4341a0801700f2) (w 0x223c43684b5089e 0x14f42c4403f9212 0xf8c24d83d10b22 0x1eb422e8be1030e))))) (q (q (q (w 0x5c238821b17da 0x18f4171830104a2 0x132c2a682dd014a 0xfc2598bd70962) (w 0x2dec016886d03de 0xb4c26a80011442 0x296c0038b4f0042 0xb600880230256)) (q (w 0xecc0be80e50079 0x1174024849b06ba 0x84180801717da 0x17c01d8a5b169e) (w 0xb4c00280270892 0x1c0f7802d134e 0x4ac258801110da 0xb7433140178046))) (q (q (w 0x9ec00f403d8662 0x59c0718019016a 0x5c280817d09b6 0x24240f7819b06ba) (w 0x84009886d111e 0x17c0b48007169e 0xb4c00280270892 0x18f4008802d134e)) (w 0x17814a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,995415378846400626),(1,10276976379467807206752262),(2,1761415),(3,120410953171066),(4,986406526498529404),(6,98967590600843),(7,98967590600851),(8,118209983537274),(9,118211527262330),(10,214),(11,4868310675315059531306454748110912),(14,2810193379723431028579318333088167203429245064),(15,1425454),(16,12483543098),(17,126458267123834),(18,837756402579021882),(19,968376184734900346),(20,4501550551669362262064),(21,47454581463777563367391254),(22,995413727632367738),(23,986406526431477874),(24,118207768846450),(25,1139531662607966263),(27,9150296698028257148988),(28,118211795796082),(30,1121523315238166681),(32,34563112607570880476555191991879393335),(33,12483526714),(34,1139514620849135755),(37,2810193379723431028585967462007551309397500043),(38,1058462474557333643),(48,1245208),(51,61964384996719718646792331),(57,16912441459),(67,4868357713407561149992679969783822),(71,990912328974418034),(72,990903529056141451),(73,102265051373683),(74,8707854111271122714764),(82,1490998),(98,64987621918987124745617555),(104,119859250856059),(106,112160723378325),(119,16107659376),(136,76171477279255116050219122),(140,16912449561),(142,1085494517749325969),(149,15503909071),(158,8892267487368790024334),(171,64986330538815023928729714),(176,544759510679549846363074363538),(179,8043618172539877081231),(203,102265118482547),(229,761192459732680849),(235,8892253978219175354504),(240,4612231017211802509372),(243,6936818031167041331340),(245,1121489226216669320),(258,8670956121169920614514),(261,119859250970747),(274,12322906976431257542670),(291,6530696897876260675598),(308,932331994083352710),(327,810745251450986635),(353,819754100241612915),(361,1294492),(372,264946674421302480245042307086),(380,11437499272096421175318),(386,1135041810500321395),(389,8744747577974642131084),(397,842271545871089778),(399,968360241816297608),(400,119859250683968),(406,15436333158),(407,1062978718434410635),(411,990894732963119243),(439,24181431311148993462222862),(470,981901281160478835),(506,1053962173599563979),(532,14020088513050675347516),(548,86871217619078),(574,9335020892325443477618),(584,237502632714331),(596,1058472919582457970),(602,16644292728),(606,517946946456313882),(620,8117274542246028517515),(640,990895282718982284),(648,119859250921595),(654,120410952876146),(664,25569476726),(672,71334740861516985543000203),(702,1278104),(732,136902889373845),(733,524942495896400049667514138760),(734,9298240007368015487118),(736,1135011022429913265),(737,981870488928608284),(739,716158662482206859),(786,14020088508102268903484),(811,136904701190297),(863,37783101309053563100954672),(907,3547447),(932,1085496716705276043),(946,1135026963468754974),(1004,11437526296992653131814),(1124,76171182131344440615600298),(1132,39216688545572550453213186462703657100),(1184,824251650810232977),(1235,1294480),(1246,116562259992721),(1300,3416445),(1325,13825720398),(1331,959367886237016200),(1343,792727552393306248),(1358,102262836715584),(1397,32644945066126123295170586),(1402,1294488),(1437,16712106153),(1440,8043618165941666365563),(1447,14631026778),(1449,73752592532275843088703636),(1469,16912728188),(1491,132505379938449),(1515,16107421808),(1520,15704768618),(1580,12483493946)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2242575 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x5f424f80e50759 0x12f4015835d01d6 0x7408b849e8033 0x5e40728045075a) (w 0x5c00c812709b2 0x1c32b803d014a 0x112402f80210026 0x269c1698005004e)) (q (w 0x440118bd7005a 0x6c400d80028057 0x1f6417c8135026e 0x5c15483190032) (w 0xec0108113014a 0x14013844900be 0x1c5c01689a705a6 0x440038b4f0922))) (q (q (w 0xb7c022804a8007 0xeb4072812102c2 0x1c0818941093e 0x11244d382d30026) (w 0xb40028011004e 0xac00184b4802f 0xe00b801117ae 0x4f42ec81670615)) (q (w 0xd7425e40198532 0x6e0ba8161024e 0x6c071811d0019 0x8400980030032) (w 0x14013844900be 0xb400889a705a6 0x5c0528023000e 0x5e5a980388007)))) (q (q (q (w 0x16f45758297003d 0x5c1d8841b0b22 0xf5c17382df0242 0x9545f08045001a) (w 0x2c405a84a9006a 0x49c0b3805706ba 0x4c0ba809102c2 0x296c0038b4f0042)) (q (w 0x112402f80230256 0x269c1698005004e 0x5e001802d0022 0x2f84043844105d1) (w 0x11400f84a90536 0x1bc02a80530066 0x2c400e8277051e 0x40c08b80a50172))) (q (q (w 0x1c5a780210026 0x17c011812b14b6 0x269c00280270892 0x5c0718003005a) (w 0x48a001c01105a6 0x6601a80b9041e 0x170412e85410169 0xec400c8045001a)) (q (w 0x112402f80130006 0xb44d38005004e 0xb4c00b80e501c6 0x96446c40038022) (w 0x2d401a800d0762 0xc28081670162 0xb400b80e301ca 0xb4c4d3844900be))))) (q (q (q (q (w 0x4c0088007000a 0xe0088af5004e 0x19b404784f10231 0x15f462c8143032e) (w 0xc57a851100c2 0x171c2e18042800f 0x69c06880311682 0xc002851d0642)) (q (w 0x24a003c00701fe 0x1e0018007032e 0x65c33980251539 0x2f8410284488023) (w 0x82c33686770012 0x1c00882d30042 0xba001c0050006 0x1e00182d3029a))) (q (q (w 0x13402f800102f1 0x55a004c0030292 0x112418d814501be 0xb4c57a8003000a) (w 0x2f5c014832c8023 0x2e9c13b84b50222 0x16ec05784390b72 0x62009c9a70162)) (q (w 0x17141968ba70082 0x4c02a858b0952 0xcdc1c480a500be 0x2dec335804d0002) (w 0x3401a8b4f06fe 0x1c004837b06ee 0xb4c1c589a715ea 0x4e0018011046e)))) (q (q (q (w 0x1bc19682470171 0x162c02e84a90822 0xe2c00f801307d6 0xe24052823700be) (w 0xdfc5bd866b0292 0xddc0068035169e 0x1c008800906f6 0x269c57a800305a6)) (q (w 0x269c0038009069a 0x2600182d30022 0xdec1f887491191 0x11f419b81730002) (w 0x2bd411b800901ca 0x17c0018149000e 0x264d382d30022 0x419b80e50129))) (q (q (w 0x2c002805d04d2 0x4402f8149000e 0x269c57a800305a6 0x1d4451486248027) (w 0x16fc0098439044a 0x245f08b4f01de 0xdec1ae8a5b00de 0x4280837f16f6)) (q (w 0x2c002805d04d2 0x4402f8149000e 0x4e1698003134e 0x4c5d3829b0171) (w 0xddc072800d006a 0x4280833706f6 0x2bd4002805d04d2 0xc0a4800b000e)))))) (q (q (q (q (w 0x269c169801100be 0x38c1bb81728027 0x1d9435f8b7a802f 0x140403e835d06fe) (w 0x296c00083d706de 0x3bc09280e5137a 0x9dc14d820f0872 0x3401a8a7f0162)) (q (w 0x8ac1188053003e 0x2f840038b4f0436 0x269c02f80170012 0x2bd416980110292) (w 0x299c4de40018006 0x2c405783f5041e 0x19c06a4019806a 0x64006837b02e6))) (q (q (w 0x5c000801300aa 0x440a4805f0012 0xb4c57a8003000e 0xb0c1ad4001934e) (w 0x52411580078712 0x1a41bd81e70892 0x2bd40018005039e 0x2600089a705a6)) (q (w 0x1e0018017000d 0x10a2008c29b03ad 0x2f8419785910a62 0x12d2009c60903c2) (w 0x29431e80131676 0xd400880ef0002 0x269c004800d15ea 0x2502008c00305a6)))) (q (q (q (w 0xc1400840138206 0x40398b7b075e 0x269c004800d0026 0x135401b401195ea) (w 0x2bd401a833703d6 0x2dec00880d5134e 0x4003835d06fe 0x52400b800d0016)) (q (w 0x240018af505a6 0x103c1a785008003 0x83c09280e50762 0x40298a7f0162) (w 0x52400b800d006a 0x269c1698af50006 0x72c00740018012 0x51407c80df002e))) (q (q (w 0xc00280010892 0x244d382d315ea 0x3c15980c48003 0x51407c80350762) (w 0x17c0358449063e 0xb4c4d380090002 0xe34001800515ea 0x150006)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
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
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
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
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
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
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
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
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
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
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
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
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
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
  intro h16 h43 h48 h55 h95 h96 h97 h100 h108 h114
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u112 := (R u48 Z2435 48)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2242575 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3902,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u18 Z981 18),(R u34 Z1910 34),(R Z2962 u123 123)⟩,⟨⟨Z329,Z3979,Z329,Z329⟩,Z1190,(R Z2115 u97 97),Z3198⟩,⟨⟨Z547,(R Z4065 u96 96),Z547,Z547⟩,Z1370,(R u63 (R u48 Z2390 48) 63),Z3538⟩,⟨(R u16 Z725 16),Z1545,Z2732,Z3764⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3922,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1038,(R Z1979 u55 55),Z2997⟩,⟨⟨Z380,Z4005,Z380,Z380⟩,Z1235,(R (R Z2220 u108 108) u123 123),(R u63 Z3235 63)⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4095,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,Z1412,(R (R Z2538 u97 97) u114 114),Z3594⟩,⟨(R u16 Z789 16),(R u34 (R u1 Z1663 1) 34),Z2768,Z3806⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3941,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z1077 18),(R u48 Z2019 48),Z3071⟩,⟨⟨(R u1 Z421 1),Z4024,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1283,Z2300,Z3319⟩,⟨⟨Z646,(R Z4120 u43 43),Z646,Z646⟩,Z1464,Z2630,Z3641⟩,⟨(R u18 Z891 18),Z1791,(R Z2802 u114 114),Z3839⟩⟩,⟨⟨⟨Z276,Z3960,Z276,Z276⟩,Z1129,Z2083,(R (R Z3121 u108 108) u123 123)⟩,⟨⟨Z489,Z4046,Z489,Z489⟩,(R u82 Z1328 82),(R u48 Z2341 48),Z3447⟩,⟨⟨Z667,Z4155,Z667,Z667⟩,Z1502,Z2673,Z3706⟩,⟨Z937,Z1880,Z2914,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3907 u43 43),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z998 82),(R u98 Z1936 98),Z2966⟩,⟨⟨Z334,Z3984,Z334,Z334⟩,Z1200,(R u34 Z2131 34),Z3220⟩,⟨⟨Z556,(R Z4071 u96 96),Z556,Z556⟩,(R u95 Z1379 95),(R u63 Z2402 63),Z3543⟩,⟨(R u95 Z762 95),(R u127 (R u95 Z1592 95) 127),(R Z2749 u119 119),Z3784⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3926,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1053,Z1985,Z3004⟩,⟨⟨Z391,Z4009,Z391,Z391⟩,Z1248,(R u48 Z2236 48),(R u63 (R (R Z3247 u31 31) u55 55) 63)⟩,⟨⟨Z621,(R Z4103 u43 43),Z621,Z621⟩,Z1423,(R u34 (R u18 Z2560 18) 34),Z3603⟩,⟨(R u48 (R u16 Z795 16) 48),(R u34 Z1720 34),Z2781,Z3817⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3945,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u18 Z1089 18),(R u48 Z2028 48),Z3079⟩,⟨⟨(R u65 Z434 65),Z4030,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1288,Z2320,Z3327⟩,⟨⟨Z652,Z4125,Z652,Z652⟩,(R Z1471 u31 31),(R (R Z2645 u119 119) u123 123),Z3651⟩,⟨(R u82 Z903 82),(R (R Z1796 u97 97) u100 100),(R Z2880 u55 55),Z3848⟩⟩,⟨⟨⟨Z287,Z3964,Z287,Z287⟩,(R (R Z1153 u31 31) u55 55),Z2093,(R u63 Z3126 63)⟩,⟨⟨(R Z510 u66 66),(R Z4050 u96 96),(R Z510 u66 66),(R Z510 u66 66)⟩,(R u82 Z1334 82),Z2361,Z3488⟩,⟨⟨Z671,Z4159,Z671,Z671⟩,Z1509,Z2691,Z3735⟩,⟨Z950,Z1887,Z2926,Z3881⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3914,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z1008 82),(R u98 Z1943 98),Z2977⟩,⟨⟨Z342,(R Z3988 u96 96),Z342,Z342⟩,Z1212,(R u98 Z2160 98),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z562,(R Z4076 u96 96),Z562,Z562⟩,Z1397,(R u48 Z2456 48),Z3574⟩,⟨(R u16 Z778 16),(R u127 (R u95 Z1598 95) 127),Z2753,Z3791⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3932,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1063,(R Z2006 u111 111),(R Z3016 u114 114)⟩,⟨⟨(R Z401 u80 80),Z4014,(R Z401 u80 80),(R Z401 u80 80)⟩,Z1265,(R Z2247 u43 43),(R u63 Z3268 63)⟩,⟨⟨Z631,Z4110,Z631,Z631⟩,Z1430,Z2602,Z3617⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R (R u98 (R (R Z1745 u66 66) u97 97) 98) u100 100) u114 114),Z2788,Z3828⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z3950 u43 43),(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1108 82),Z2047,Z3092⟩,⟨⟨(R u65 Z443 65),Z4034,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u18 Z1299 18),(R (R Z2326 u111 111) u125 125),Z3337⟩,⟨⟨Z657,Z4130,Z657,Z657⟩,Z1478,Z2653,Z3682⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z1852,Z2897,Z3860⟩⟩,⟨⟨⟨Z308,Z3969,Z308,Z308⟩,Z1158,Z2100,(R u63 Z3136 63)⟩,⟨⟨Z529,Z4055,Z529,Z529⟩,Z1350,Z2365,Z3495⟩,⟨⟨Z716,Z4163,Z716,Z716⟩,Z1516,Z2700,Z3745⟩,⟨Z962,Z1894,Z2938,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3918,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1012 82),(R u98 Z1950 98),Z2991⟩,⟨⟨Z347,(R Z3996 u43 43),Z347,Z347⟩,Z1224,Z2211,(R Z3228 u125 125)⟩,⟨⟨Z594,(R Z4081 u43 43),Z594,Z594⟩,Z1401,Z2512,Z3582⟩,⟨(R u48 (R u16 Z784 16) 48),(R u16 Z1618 16),Z2761,Z3800⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u100 100),Z3937,(R (R Z191 u66 66) u100 100),(R (R Z191 u66 66) u100 100)⟩,Z1070,Z2011,(R u63 Z3025 63)⟩,⟨⟨(R Z405 u80 80),(R Z4019 u96 96),(R Z405 u80 80),(R Z405 u80 80)⟩,Z1274,Z2285,(R u63 Z3273 63)⟩,⟨⟨Z638,(R Z4114 u43 43),Z638,Z638⟩,(R Z1442 u96 96),(R Z2619 u55 55),Z3633⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z1768 u43 43),Z2795,Z3832⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3956,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1115 82),(R (R Z2062 u100 100) u112 112),Z3112⟩,⟨⟨(R u65 Z450 65),(R Z4039 u43 43),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u82 Z1319 82),(R u48 Z2331 48),Z3427⟩,⟨⟨Z663,Z4145,Z663,Z663⟩,(R u95 Z1487 95),Z2664,Z3688⟩,⟨Z926,Z1867,(R (R Z2909 u119 119) u128 128),Z3868⟩⟩,⟨⟨⟨Z318,Z3975,Z318,Z318⟩,Z1184,Z2109,(R u63 Z3140 63)⟩,⟨⟨Z542,Z4061,Z542,Z542⟩,(R Z1364 u31 31),(R Z2377 u112 112),Z3521⟩,⟨⟨(R Z721 u80 80),Z4167,(R Z721 u80 80),(R Z721 u80 80)⟩,Z1533,(R Z2721 u55 55),Z3760⟩,⟨Z967,(R Z1901 u97 97),Z2958,Z3897⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z3903 u96 96),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z983 18),(R u34 Z1911 34),(R Z2963 u125 125)⟩,⟨⟨Z330,Z3980,Z330,Z330⟩,Z1191,Z2117,Z3199⟩,⟨⟨Z548,(R Z4067 u96 96),Z548,Z548⟩,(R u95 Z1372 95),(R u63 (R u48 Z2392 48) 63),Z3539⟩,⟨(R u16 Z726 16),Z1546,Z2736,Z3765⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3923,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1043,(R Z1982 u55 55),Z2998⟩,⟨⟨Z383,Z4006,Z383,Z383⟩,Z1236,(R (R (R Z2221 u108 108) u111 111) u123 123),(R u63 Z3237 63)⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4097,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,Z1413,(R (R Z2539 u97 97) u114 114),Z3595⟩,⟨(R u48 (R u16 Z790 16) 48),(R u34 (R u1 Z1666 1) 34),Z2776,Z3808⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3942,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z1081 18),(R u48 Z2020 48),Z3073⟩,⟨⟨(R u1 Z423 1),Z4026,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1285,Z2302,Z3321⟩,⟨⟨Z648,(R Z4121 u43 43),Z648,Z648⟩,Z1465,(R (R Z2641 u119 119) u123 123),Z3642⟩,⟨(R u18 (R Z900 u2 2) 18),Z1792,(R Z2804 u114 114),Z3840⟩⟩,⟨⟨⟨Z277,Z3961,Z277,Z277⟩,Z1130,(R Z2086 u43 43),(R (R (R Z3122 u108 108) u123 123) u128 128)⟩,⟨⟨Z497,Z4047,Z497,Z497⟩,(R u82 Z1329 82),(R u48 Z2343 48),Z3462⟩,⟨⟨Z668,Z4156,Z668,Z668⟩,Z1503,Z2678,Z3725⟩,⟨Z938,Z1881,Z2920,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3908,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z999 82),(R u98 Z1937 98),Z2968⟩,⟨⟨Z335,Z3985,Z335,Z335⟩,Z1202,(R u98 Z2148 98),Z3221⟩,⟨⟨Z557,(R Z4073 u96 96),Z557,Z557⟩,(R Z1391 u123 123),(R u48 (R u16 Z2448 16) 48),Z3551⟩,⟨(R u95 Z764 95),(R u127 (R u95 Z1594 95) 127),(R (R Z2750 u119 119) u125 125),Z3786⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3928,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1057,Z1991,Z3007⟩,⟨⟨Z392,Z4010,Z392,Z392⟩,Z1251,(R u48 Z2240 48),(R u63 Z3265 63)⟩,⟨⟨Z622,Z4104,Z622,Z622⟩,Z1424,(R u34 (R u18 Z2561 18) 34),Z3613⟩,⟨(R u48 (R u16 Z796 16) 48),(R u34 Z1723 34),Z2782,Z3823⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z3946 u96 96),(R u65 Z225 65),(R u65 Z225 65)⟩,(R u18 Z1094 18),(R u48 Z2031 48),Z3085⟩,⟨⟨(R u65 Z437 65),Z4031,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u18 Z1290 18),(R (R Z2323 u111 111) u125 125),Z3328⟩,⟨⟨Z653,Z4127,Z653,Z653⟩,(R Z1473 u31 31),(R (R Z2646 u119 119) u123 123),Z3661⟩,⟨(R u82 Z906 82),(R u34 Z1801 34),(R Z2881 u55 55),Z3849⟩⟩,⟨⟨⟨Z288,Z3965,Z288,Z288⟩,(R (R Z1154 u31 31) u55 55),Z2094,(R u63 Z3127 63)⟩,⟨⟨Z512,Z4051,Z512,Z512⟩,Z1341,Z2362,Z3489⟩,⟨⟨Z702,Z4160,Z702,Z702⟩,Z1510,(R (R Z2696 u100 100) u114 114),Z3738⟩,⟨Z952,Z1888,Z2933,Z3882⟩⟩⟩,⟨⟨⟨⟨Z88,Z3915,Z88,Z88⟩,(R u82 Z1009 82),(R u98 Z1944 98),Z2978⟩,⟨⟨Z344,Z3993,Z344,Z344⟩,Z1214,(R u98 Z2161 98),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z565,(R Z4077 u96 96),Z565,Z565⟩,Z1398,Z2488,Z3575⟩,⟨(R u16 Z780 16),(R u127 (R u95 Z1599 95) 127),Z2755,Z3792⟩⟩,⟨⟨⟨Z172,Z3934,Z172,Z172⟩,Z1064,(R (R Z2008 u111 111) u119 119),(R Z3017 u114 114)⟩,⟨⟨Z402,Z4016,Z402,Z402⟩,Z1267,Z2276,(R u63 Z3269 63)⟩,⟨⟨Z632,Z4111,Z632,Z632⟩,Z1436,Z2608,Z3619⟩,⟨(R u18 (R u1 Z836 1) 18),Z1746,Z2789,Z3829⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3951,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1109 82),Z2053,Z3093⟩,⟨⟨(R u65 Z446 65),(R Z4035 u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,(R u18 Z1303 18),(R (R Z2328 u111 111) u125 125),Z3339⟩,⟨⟨Z658,Z4131,Z658,Z658⟩,Z1479,Z2654,Z3683⟩,⟨Z917,Z1854,Z2898,Z3861⟩⟩,⟨⟨⟨Z309,(R Z3970 u43 43),Z309,Z309⟩,(R u95 Z1166 95),Z2102,(R u63 Z3137 63)⟩,⟨⟨(R Z534 u43 43),Z4057,(R Z534 u43 43),(R Z534 u43 43)⟩,Z1356,Z2374,Z3496⟩,⟨⟨(R Z718 u80 80),Z4164,(R Z718 u80 80),(R Z718 u80 80)⟩,Z1521,Z2705,Z3756⟩,⟨Z963,Z1898,Z2946,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3919,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1023,Z1955,Z2992⟩,⟨⟨Z349,Z3997,Z349,Z349⟩,Z1227,(R (R (R Z2217 u108 108) u111 111) u123 123),(R Z3229 u128 128)⟩,⟨⟨Z599,Z4083,Z599,Z599⟩,Z1402,Z2513,Z3585⟩,⟨(R u16 Z785 16),(R u16 Z1620 16),Z2762,Z3801⟩⟩,⟨⟨⟨Z194,Z3938,Z194,Z194⟩,Z1072,(R u48 Z2013 48),(R u63 Z3029 63)⟩,⟨⟨Z406,Z4020,Z406,Z406⟩,Z1277,Z2294,(R u63 (R u48 Z3274 48) 63)⟩,⟨⟨Z639,(R Z4116 u43 43),Z639,Z639⟩,Z1447,(R Z2620 u55 55),Z3635⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z1770 u43 43),Z2799,Z3833⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3957,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1119 82),(R (R Z2063 u100 100) u112 112),(R (R (R Z3118 u108 108) u123 123) u128 128)⟩,⟨⟨(R u65 Z452 65),Z4040,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u82 Z1322 82),(R u48 Z2332 48),Z3428⟩,⟨⟨Z664,Z4147,Z664,Z664⟩,(R Z1498 u125 125),Z2665,Z3697⟩,⟨Z934,Z1874,(R (R Z2910 u119 119) u128 128),Z3873⟩⟩,⟨⟨⟨Z319,Z3976,Z319,Z319⟩,Z1186,(R Z2111 u97 97),Z3177⟩,⟨⟨Z543,Z4062,Z543,Z543⟩,(R Z1366 u31 31),(R Z2378 u112 112),Z3524⟩,⟨Z722,Z1534,(R Z2722 u55 55),Z3761⟩,⟨(R u18 Z971 18),(R Z1903 u97 97),(R (R Z2959 u123 123) u125 125),Z3899⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3904,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z985 18),(R u34 Z1922 34),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z331,Z3981,Z331,Z331⟩,Z1192,(R u34 Z2119 34),Z3200⟩,⟨⟨Z551,(R (R Z4068 u43 43) u96 96),Z551,Z551⟩,(R u95 Z1373 95),(R u63 Z2396 63),Z3540⟩,⟨(R u16 Z729 16),(R Z1547 u96 96),(R (R Z2747 u119 119) u125 125),Z3773⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3924,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1044,(R Z1983 u55 55),Z3001⟩,⟨⟨Z385,Z4007,Z385,Z385⟩,Z1242,(R (R Z2222 u111 111) u123 123),(R u63 Z3239 63)⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4099,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,Z1415,(R u34 (R u18 Z2551 18) 34),Z3596⟩,⟨(R u48 (R u16 Z792 16) 48),(R u34 (R u1 Z1668 1) 34),Z2778,Z3813⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3943,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z1083 18),Z2021,Z3074⟩,⟨⟨(R u1 Z424 1),Z4028,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1286,Z2307,Z3323⟩,⟨⟨Z650,(R Z4122 u43 43),Z650,Z650⟩,(R Z1469 u31 31),(R (R Z2642 u119 119) u123 123),Z3644⟩,⟨(R u82 Z901 82),(R (R Z1794 u97 97) u100 100),(R Z2805 u114 114),Z3841⟩⟩,⟨⟨⟨Z281,Z3962,Z281,Z281⟩,Z1141,(R Z2088 u43 43),(R (R Z3123 u108 108) u128 128)⟩,⟨⟨Z498,Z4048,Z498,Z498⟩,(R u82 Z1331 82),(R u48 Z2345 48),Z3465⟩,⟨⟨Z669,Z4157,Z669,Z669⟩,Z1504,Z2680,Z3726⟩,⟨Z941,Z1882,Z2921,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3912,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1000 82),(R u98 Z1938 98),Z2969⟩,⟨⟨Z336,Z3986,Z336,Z336⟩,Z1203,(R u98 Z2151 98),Z3222⟩,⟨⟨Z558,(R Z4074 u96 96),Z558,Z558⟩,Z1394,(R u48 (R u16 Z2450 16) 48),Z3553⟩,⟨(R u95 Z767 95),(R u127 (R u95 Z1595 95) 127),(R Z2751 u125 125),Z3787⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3929 u43 43),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1058,Z1997,(R Z3013 u114 114)⟩,⟨⟨Z398,Z4011,Z398,Z398⟩,Z1259,(R u48 Z2241 48),(R u63 Z3266 63)⟩,⟨⟨Z628,Z4108,Z628,Z628⟩,Z1428,Z2594,Z3614⟩,⟨(R u48 (R u16 Z797 16) 48),(R u34 (R Z1729 u2 2) 34),Z2783,Z3826⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3947,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z1103 82),Z2040,Z3086⟩,⟨⟨(R u65 Z440 65),Z4032,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u18 Z1293 18),(R Z2324 u111 111),Z3333⟩,⟨⟨Z654,Z4128,Z654,Z654⟩,(R u95 Z1474 95),Z2647,Z3665⟩,⟨(R u82 Z907 82),(R u34 Z1802 34),(R Z2883 u55 55),Z3854⟩⟩,⟨⟨⟨(R Z298 u66 66),(R Z3966 u96 96),(R Z298 u66 66),(R Z298 u66 66)⟩,(R (R Z1155 u31 31) u55 55),Z2096,(R u63 Z3128 63)⟩,⟨⟨Z518,Z4053,Z518,Z518⟩,Z1343,Z2363,Z3491⟩,⟨⟨Z703,Z4161,Z703,Z703⟩,Z1513,(R (R Z2697 u100 100) u114 114),Z3739⟩,⟨Z953,Z1892,Z2934,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3916,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1010 82),(R u98 Z1948 98),Z2989⟩,⟨⟨Z345,Z3994,Z345,Z345⟩,Z1215,(R u98 Z2163 98),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨(R u16 Z571 16),(R Z4078 u96 96),(R u16 Z571 16),(R u16 Z571 16)⟩,Z1399,Z2499,Z3577⟩,⟨(R u48 (R u16 Z781 16) 48),(R (R u95 Z1600 95) u96 96),Z2756,Z3794⟩⟩,⟨⟨⟨Z184,Z3935,Z184,Z184⟩,Z1065,(R (R Z2009 u111 111) u119 119),(R u63 Z3019 63)⟩,⟨⟨(R Z403 u80 80),Z4017,(R Z403 u80 80),(R Z403 u80 80)⟩,Z1268,Z2281,(R u63 (R u48 Z3270 48) 63)⟩,⟨⟨Z634,Z4112,Z634,Z634⟩,Z1440,(R Z2615 u55 55),Z3620⟩,⟨(R u18 (R u1 Z838 1) 18),Z1752,Z2793,Z3830⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3953,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1113 82),(R (R Z2058 u100 100) u112 112),Z3094⟩,⟨⟨(R u65 Z447 65),Z4036,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u18 Z1306 18),Z2329,Z3341⟩,⟨⟨Z659,Z4132,Z659,Z659⟩,(R u95 Z1484 95),Z2655,Z3684⟩,⟨Z922,Z1855,(R (R Z2906 u119 119) u128 128),Z3864⟩⟩,⟨⟨⟨Z310,Z3971,Z310,Z310⟩,(R Z1178 u119 119),Z2103,(R u63 Z3138 63)⟩,⟨⟨Z539,Z4059,Z539,Z539⟩,Z1357,Z2375,Z3500⟩,⟨⟨(R Z719 u80 80),Z4165,(R Z719 u80 80),(R Z719 u80 80)⟩,Z1526,Z2706,Z3758⟩,⟨Z964,(R Z1899 u97 97),Z2947,Z3895⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3920,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1025,Z1958,Z2994⟩,⟨⟨Z352,Z3998,Z352,Z352⟩,(R Z1229 u96 96),(R (R Z2218 u108 108) u111 111),(R u63 Z3232 63)⟩,⟨⟨(R Z612 u80 80),Z4091,(R Z612 u80 80),(R Z612 u80 80)⟩,Z1403,Z2525,Z3589⟩,⟨(R u48 (R u16 Z786 16) 48),(R u16 Z1623 16),Z2763,Z3803⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3939,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1074,Z2014,(R u63 Z3031 63)⟩,⟨⟨(R u1 Z417 1),Z4022,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1280,Z2297,Z3317⟩,⟨⟨Z640,(R Z4118 u43 43),Z640,Z640⟩,Z1452,Z2623,Z3637⟩,⟨(R u82 (R u65 Z864 65) 82),Z1789,(R Z2800 u114 114),Z3835⟩⟩,⟨⟨⟨Z244,Z3958,Z244,Z244⟩,(R u82 Z1120 82),Z2064,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z455,Z4044,Z455,Z455⟩,(R u82 Z1323 82),(R u48 Z2333 48),Z3441⟩,⟨⟨Z665,Z4153,Z665,Z665⟩,Z1500,Z2670,Z3703⟩,⟨Z935,Z1875,(R Z2911 u128 128),Z3874⟩⟩,⟨⟨⟨Z320,Z3977,Z320,Z320⟩,Z1187,(R Z2112 u97 97),Z3194⟩,⟨⟨Z544,Z4063,Z544,Z544⟩,(R Z1367 u31 31),(R Z2379 u112 112),Z3525⟩,⟨(R Z723 u80 80),Z1535,(R Z2724 u55 55),Z3762⟩,⟨(R u18 Z972 18),(R Z1904 u97 97),(R (R Z2960 u123 123) u125 125),Z3900⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3906,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z997 82),(R u98 Z1932 98),Z2965⟩,⟨⟨Z333,Z3982,Z333,Z333⟩,Z1197,(R u34 Z2125 34),Z3201⟩,⟨⟨Z554,(R Z4069 u96 96),Z554,Z554⟩,Z1375,(R u63 Z2398 63),Z3542⟩,⟨(R Z750 u31 31),(R Z1548 u96 96),(R (R Z2748 u119 119) u125 125),Z3774⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3925 u96 96),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1046,(R Z1984 u55 55),Z3003⟩,⟨⟨Z386,Z4008,Z386,Z386⟩,Z1247,(R u48 Z2235 48),(R u63 Z3242 63)⟩,⟨⟨Z618,Z4101,Z618,Z618⟩,Z1420,(R u34 (R u18 Z2557 18) 34),Z3601⟩,⟨(R u48 (R u16 Z793 16) 48),(R u34 (R u1 Z1669 1) 34),Z2779,Z3816⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3944,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u18 Z1087 18),(R u48 Z2025 48),Z3075⟩,⟨⟨(R u1 Z426 1),Z4029,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1287,Z2309,Z3325⟩,⟨⟨Z651,(R Z4123 u43 43),Z651,Z651⟩,(R Z1470 u31 31),(R Z2644 u123 123),Z3649⟩,⟨(R u82 Z902 82),(R (R Z1795 u97 97) u100 100),Z2859,Z3847⟩⟩,⟨⟨⟨Z282,Z3963,Z282,Z282⟩,(R (R Z1151 u31 31) u55 55),Z2091,(R u63 Z3125 63)⟩,⟨⟨(R Z509 u66 66),Z4049,(R Z509 u66 66),(R Z509 u66 66)⟩,(R u82 Z1332 82),Z2354,Z3467⟩,⟨⟨Z670,Z4158,Z670,Z670⟩,Z1507,Z2682,Z3733⟩,⟨Z949,Z1886,Z2922,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3913,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1007 82),(R u98 Z1942 98),Z2972⟩,⟨⟨Z341,(R Z3987 u96 96),Z341,Z341⟩,Z1211,(R u98 Z2152 98),Z3223⟩,⟨⟨Z559,(R Z4075 u96 96),Z559,Z559⟩,Z1395,(R u48 (R u16 Z2453 16) 48),Z3560⟩,⟨(R (R Z772 u80 80) u111 111),(R u127 (R u95 Z1597 95) 127),(R (R Z2752 u119 119) u125 125),Z3789⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3930,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1059,(R (R Z2005 u111 111) u119 119),(R Z3015 u114 114)⟩,⟨⟨(R Z400 u80 80),Z4012,(R Z400 u80 80),(R Z400 u80 80)⟩,Z1260,(R u48 Z2242 48),(R u63 (R u48 Z3267 48) 63)⟩,⟨⟨Z630,Z4109,Z630,Z630⟩,Z1429,Z2597,Z3615⟩,⟨Z830,(R u98 Z1739 98),Z2787,Z3827⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3949,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1107 82),Z2041,Z3087⟩,⟨⟨(R u65 Z441 65),Z4033,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u18 Z1297 18),(R (R Z2325 u111 111) u125 125),Z3335⟩,⟨⟨Z656,Z4129,Z656,Z656⟩,(R u95 Z1475 95),Z2652,Z3680⟩,⟨(R u82 Z910 82),(R u34 Z1813 34),(R Z2884 u55 55),Z3858⟩⟩,⟨⟨⟨Z300,Z3967,Z300,Z300⟩,(R u95 Z1157 95),Z2097,(R u63 Z3135 63)⟩,⟨⟨Z524,(R Z4054 u43 43),Z524,Z524⟩,Z1345,Z2364,Z3493⟩,⟨⟨Z704,Z4162,Z704,Z704⟩,Z1515,(R (R Z2699 u100 100) u114 114),Z3741⟩,⟨Z961,Z1893,Z2935,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3917,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1011 82),(R u98 Z1949 98),Z2990⟩,⟨⟨Z346,(R Z3995 u43 43),Z346,Z346⟩,Z1218,(R Z2166 u108 108),(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z593,Z4079,Z593,Z593⟩,Z1400,Z2511,Z3579⟩,⟨(R u16 Z783 16),Z1617,Z2757,Z3799⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u100 100),Z3936,(R (R Z190 u66 66) u100 100),(R (R Z190 u66 66) u100 100)⟩,Z1069,(R (R Z2010 u111 111) u119 119),(R u63 Z3023 63)⟩,⟨⟨(R Z404 u80 80),Z4018,(R Z404 u80 80),(R Z404 u80 80)⟩,Z1271,Z2283,(R u63 (R u48 Z3272 48) 63)⟩,⟨⟨Z637,Z4113,Z637,Z637⟩,(R Z1441 u96 96),(R Z2616 u55 55),Z3632⟩,⟨(R u18 (R u1 Z840 1) 18),Z1765,Z2794,Z3831⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3955,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1114 82),(R (R Z2059 u100 100) u112 112),Z3096⟩,⟨⟨(R u65 Z449 65),Z4038,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u82 Z1316 82),(R u48 Z2330 48),Z3422⟩,⟨⟨Z660,Z4143,Z660,Z660⟩,(R u95 Z1485 95),Z2656,Z3686⟩,⟨Z924,Z1866,(R (R Z2907 u119 119) u128 128),Z3866⟩⟩,⟨⟨⟨Z314,Z3973,Z314,Z314⟩,Z1182,Z2106,(R u63 Z3139 63)⟩,⟨⟨Z541,Z4060,Z541,Z541⟩,(R Z1363 u31 31),(R Z2376 u112 112),Z3505⟩,⟨⟨(R Z720 u80 80),Z4166,(R Z720 u80 80),(R Z720 u80 80)⟩,Z1532,Z2708,Z3759⟩,⟨Z966,(R Z1900 u97 97),Z2948,Z3896⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3921,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1037,Z1971,Z2995⟩,⟨⟨(R u16 Z361 16),Z4003,(R u16 Z361 16),(R u16 Z361 16)⟩,(R Z1230 u96 96),(R (R (R Z2219 u108 108) u111 111) u123 123),(R u63 Z3233 63)⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4093,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,Z1404,(R (R Z2537 u97 97) u114 114),Z3591⟩,⟨(R u48 (R u16 Z787 16) 48),(R Z1628 u31 31),Z2767,Z3805⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3940,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1076,(R u48 Z2016 48),(R u63 Z3036 63)⟩,⟨⟨(R u1 Z420 1),(R Z4023 u43 43),(R u1 Z420 1),(R u1 Z420 1)⟩,Z1282,Z2299,Z3318⟩,⟨⟨Z645,(R Z4119 u43 43),Z645,Z645⟩,Z1455,Z2624,Z3639⟩,⟨(R u82 (R u65 Z866 65) 82),Z1790,(R Z2801 u114 114),Z3837⟩⟩,⟨⟨⟨Z275,Z3959,Z275,Z275⟩,(R u82 Z1121 82),Z2070,(R (R (R Z3120 u108 108) u123 123) u128 128)⟩,⟨⟨Z486,Z4045,Z486,Z486⟩,(R u82 Z1325 82),Z2339,Z3445⟩,⟨⟨Z666,Z4154,Z666,Z666⟩,Z1501,Z2671,Z3704⟩,⟨Z936,Z1877,Z2912,Z3875⟩⟩,⟨⟨⟨Z328,Z3978,Z328,Z328⟩,Z1189,(R Z2114 u97 97),Z3195⟩,⟨⟨Z545,Z4064,Z545,Z545⟩,(R u95 Z1368 95),(R u63 (R u48 Z2385 48) 63),Z3536⟩,⟨Z724,Z1536,(R Z2726 u55 55),Z3763⟩,⟨(R u18 Z974 18),Z1905,(R (R Z2961 u123 123) u125 125),Z3901⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
