import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s2568945 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 12482887738) (lf 155655) (lf 155655)) (lf 11879653513) (lf 133605092909203) (lf 3326211)) (node (node (lf 43433863536651) (lf 133056611369066) (lf 43433863536651) (lf 43433863536651)) (lf 864788446912512144) (lf 14966939803) (lf 3293509)) (node (lf 1253401) (lf 68723839311931) (lf 16712081641) (lf 83572547584016)) (node (lf 53328528793629) (lf 13490512009) (lf 7718330419) (lf 786462))) (node (node (node (lf 2617434119) (lf 128655746220096) (lf 2617434119) (lf 2617434119)) (lf 129204361715851) (lf 16443482325) (lf 3490077)) (node (lf 114910844559501) (lf 7852171315) (lf 16980353237) (lf 3277145)) (node (lf 972865490711134356) (lf 105565801365660) (lf 131407546245323) (lf 131951059927056)) (node (lf 106113677893777) (lf 128656552321162) (lf 139104664576213) (lf 1335363))) (node (node (node (lf 92919001391241) (lf 827470) (lf 92919001391241) (lf 92919001391241)) (lf 1360113478899417102) (lf 972895731106496662) (lf 3326247)) (node (lf 14161207443) (lf 12282380454) (lf 1859683) (lf 3359083)) (node (lf 12550643867) (lf 598083) (lf 68727060930637) (lf 128653061865496)) (node (lf 10773348927599370633250) (lf 14832738445) (lf 8121131065) (lf 16644333688))) (node (node (node (lf 13624270987) (lf 1876064) (lf 13624270987) (lf 13624270987)) (lf 35737416622097) (lf 119311441764505) (lf 3473723)) (node (lf 30238650327059) (lf 1531963) (lf 16040927399) (lf 3342709)) (node (lf 103914386137229) (lf 14430052551) (lf 1974385) (lf 10469810204)) (node (lf 11745419399) (lf 53331750395921) (lf 139104664527069) (lf 138550143057966)))) (node (node (node (node (lf 1204359) (lf 15369453626) (lf 1204359) (lf 1204359)) (lf 1400875) (lf 6241853525) (lf 3547567)) (node (node (lf 96216999387275) (lf 136355548954736) (lf 96216999387275) (lf 96216999387275)) (lf 1466419) (lf 122060556288154) (lf 3342663)) (node (lf 84628054144109948558278664) (lf 68723570860061) (lf 16712016041) (lf 10939924496)) (node (lf 35736342749201) (lf 15638143177) (lf 133605898215603) (lf 16107044894))) (node (node (node (lf 13355786375) (lf 138551351017536) (lf 13355786375) (lf 13355786375)) (lf 1053937981793255562) (lf 5973401623) (lf 3473695)) (node (lf 7674638256168252850316) (lf 4094074901) (lf 16980353181) (lf 3408225)) (node (lf 1269787) (lf 1581121) (lf 131407411962027) (lf 85772107743256)) (node (lf 105563922071696) (lf 7315497035) (lf 1135041812513980628) (lf 14362632278))) (node (node (node (lf 1138699) (lf 16241279054) (lf 1138699) (lf 1138699)) (lf 131403519221927) (lf 53332287348821) (lf 3408175)) (node (lf 1220629) (lf 100617260679318) (lf 1876069) (lf 3539307)) (node (lf 1286173) (lf 11953940565911115726914) (lf 132507057873101) (lf 138548666662936)) (node (lf 1368103) (lf 1504246261309063182) (lf 66527500640313) (lf 102266258800686))) (node (node (node (lf 7453250302387237781643) (lf 16643981408) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 62126769446953) (lf 136903762026649) (lf 3350935)) (node (lf 47832447049751) (lf 1414162721943142426) (lf 15235342503) (lf 3309943)) (node (lf 8117414157133615939724) (lf 117661167575174) (lf 1657386792527724592) (lf 133051376877596)) (node (lf 3288670247) (lf 132505178579089) (lf 139104597410012) (lf 12214452278)))) (node (node (node (node (lf 1335443) (lf 136351925076026) (lf 1335443) (lf 1335443)) (lf 32438747488267) (lf 7852433429) (lf 3326217)) (node (node (lf 95667176464518) (lf 138555109113976) (lf 95667176464518) (lf 95667176464518)) (lf 102816619585683) (lf 68725987057749) (lf 3359055)) (node (lf 119307280507029) (lf 68723839311917) (lf 132506789159081) (lf 105562780467216)) (node (lf 35736342732817) (lf 58829174317131) (lf 133605831098546) (lf 11677319203))) (node (node (node (lf 11208417415) (lf 1876035) (lf 11208417415) (lf 11208417415)) (lf 4094042157) (lf 119311441748167) (lf 3195173)) (node (lf 1543675923) (lf 31339772698647) (lf 1827031) (lf 3539297)) (node (lf 32437539397643) (lf 1441187618644951072) (lf 1071986469458690218) (lf 100065759117336)) (node (lf 417827) (lf 14027432139) (lf 991287) (lf 1335397))) (node (node (node (lf 2885902347) (lf 14362124374) (lf 2885902347) (lf 2885902347)) (lf 1071953480082866318) (lf 66526426882073) (lf 3162419)) (node (lf 117108525703317) (lf 66524816023607) (lf 958565) (lf 3375473)) (node (lf 51131384569883) (lf 1745101) (lf 1135037413930598604) (lf 95667980976156)) (node (lf 100617059377319) (lf 53331750412365) (lf 16712106200) (lf 117659421818926))) (node (node (node (lf 112710479126669) (lf 16108003440) (lf 112710479126669) (lf 112710479126669)) (lf 132503030849705) (lf 14967087315) (lf 3473729)) (node (lf 100615582834823) (lf 103366643826858) (lf 1071984269831225510) (lf 3219847)) (node (lf 1288047087694594070) (lf 7047028807) (lf 1085498367919587536) (lf 1335326)) (node (lf 3288670217) (lf 131955422757008) (lf 1139544861982818492) (lf 15369420854)))) (node (node (node (node (lf 4764803079) (lf 117660629778496) (lf 4764803079) (lf 4764803079)) (lf 90067113590792198824411146) (lf 14295916693) (lf 3424537)) (node (lf 82209907429036952849072140) (lf 837769598262853778) (lf 68725987057693) (lf 3539279)) (node (lf 119307280490633) (lf 106115557187741) (lf 1630362445917470794) (lf 9664462864)) (node (lf 53330676293657) (lf 15772262603) (lf 68727329169461) (lf 12482723875))) (node (node (node (lf 9740205152083657170950) (lf 16643981379) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 7315365933) (lf 119311441649815) (lf 3326245)) (node (lf 10134659219) (lf 3691405335) (lf 1585320401323098144) (lf 3178857)) (node (lf 102814874558611) (lf 12953452704) (lf 1941613) (lf 10201186328)) (node (lf 1466531) (lf 14832771277) (lf 1684412238985347126) (lf 16107462768))) (node (node (node (lf 11476770955) (lf 133055269191766) (lf 11476770955) (lf 11476770955)) (lf 35737416622125) (lf 53332287234073) (lf 3211577)) (node (lf 17044108140551) (lf 35737953443865) (lf 2007269) (lf 3506545)) (node (lf 103914654638235) (lf 1630279) (lf 16175194287) (lf 10469531676)) (node (lf 12282306727) (lf 62128917192783) (lf 1711436585663037532) (lf 128654538260526))) (node (node (node (lf 25840603766799) (lf 16644874360) (lf 25840603766799) (lf 25840603766799)) (lf 106114751733905) (lf 14832787611) (lf 3178821)) (node (lf 118209782145159) (lf 1548349) (lf 1908841) (lf 3473789)) (node (lf 1318945) (lf 5973286921) (lf 1085497268139327664) (lf 12885426206)) (node (lf 7046766601) (lf 133605092925651) (lf 3187075) (lf 136351656640566))))) (node (node (node (node (node (lf 548871) (lf 117660227125306) (lf 548871) (lf 548871)) (lf 15637815465) (lf 16309182611) (lf 3350935)) (node (node (lf 43432789794823) (lf 136355146301546) (lf 43432789794823) (lf 43432789794823)) (lf 1080969475564880040) (lf 122060556353738) (lf 3342661)) (node (lf 48932092846103) (lf 33539064504349) (lf 16175145161) (lf 85771570872336)) (node (lf 18144022437905) (lf 14564335817) (lf 134706483716307) (lf 827422))) (node (node (node (lf 4764917767) (lf 131954281152576) (lf 4764917767) (lf 4764917767)) (lf 129205167022219) (lf 16443416725) (lf 3359007)) (node (lf 6493974569610265067656) (lf 4094107701) (lf 14832803997) (lf 3244381)) (node (lf 972861642219094152) (lf 138551351550138) (lf 131407546245291) (lf 133050571571216)) (node (lf 106113677861009) (lf 1679437) (lf 139104933028053) (lf 639011))) (node (node (node (lf 110511187435657) (lf 1876046) (lf 110511187435657) (lf 110511187435657)) (lf 1360113478899384334) (lf 999917878962077846) (lf 3162411)) (node (lf 12013756563) (lf 12282380438) (lf 13060808269526108487714) (lf 3391851)) (node (lf 12550627475) (lf 630851) (lf 110016824868412175078228012) (lf 131951596797976)) (node (lf 1384611) (lf 15906480269) (lf 8121032793) (lf 16912449571))) (node (node (node (lf 11476885643) (lf 15704342624) (lf 11476885643) (lf 11476885643)) (lf 62126769446959) (lf 136903762043081) (lf 3506491)) (node (lf 47830836371475) (lf 1414163272303001642) (lf 15637995687) (lf 3162487)) (node (lf 121508719730837) (lf 118210990497927) (lf 1657386792527921232) (lf 15369207836)) (node (lf 12282290311) (lf 62128917192777) (lf 139104664527037) (lf 102266795671606)))) (node (node (node (node (lf 1335431) (lf 128655343566906) (lf 1335431) (lf 1335431)) (lf 32438747504683) (lf 5973385237) (lf 3383707)) (node (node (lf 96216999387271) (lf 138554572243056) (lf 96216999387271) (lf 96216999387271)) (lf 32439284441139) (lf 120960373571738) (lf 3162443)) (node (lf 84628054252200188107210772) (lf 35738221977629) (lf 15638012073) (lf 95667175669776)) (node (lf 53328528793617) (lf 14564270217) (lf 134156727894226) (lf 16241279006))) (node (node (node (lf 10134610055) (lf 639043) (lf 10134610055) (lf 10134610055)) (lf 1053944578863022218) (lf 5839052823) (lf 3490079)) (node (lf 7674638256168252850312) (lf 7852236853) (lf 139103053717661) (lf 3473761)) (node (lf 17044376608787) (lf 1441187618913452080) (lf 131407411765419) (lf 10200793112)) (node (lf 1335331) (lf 5436448781) (lf 1135043461982748884) (lf 786467))) (node (node (node (lf 1006739467) (lf 16643981390) (lf 1006739467) (lf 1006739467)) (lf 792729753094504590) (lf 53332287348809) (lf 3457327)) (node (lf 29138736029715) (lf 35737953558581) (lf 827491) (lf 3309933)) (node (lf 33537051025429) (lf 1679561) (lf 139104127639757) (lf 10469228572)) (node (lf 30239724216359) (lf 1504246261309030414) (lf 136905641238745) (lf 105564793733166))) (node (node (node (lf 86321394720907) (lf 16912449632) (lf 86321394720907) (lf 86321394720907)) (lf 62126769446929) (lf 136903761928345) (lf 3375425)) (node (lf 84023517546404981246148614) (lf 103916399648939) (lf 16040648871) (lf 3342711)) (node (lf 8117414155484147122316) (lf 1646665) (lf 1657386792259289136) (lf 136349911810076)) (node (lf 3825541159) (lf 132505178546321) (lf 139104597409980) (lf 117659958689846)))) (node (node (node (node (lf 89070240874630) (lf 138550948364346) (lf 89070240874630) (lf 89070240874630)) (lf 58827831894059) (lf 14564368595) (lf 3457297)) (node (lf 95667109314694) (lf 133603213631667) (lf 53332555767837) (lf 3408207)) (node (lf 88520954929289) (lf 68723839311901) (lf 136904835670185) (lf 9664225296)) (node (lf 53328528777233) (lf 58829174300683) (lf 2007157) (lf 11678277678))) (node (node (node (lf 13355901063) (lf 15704342595) (lf 13355901063) (lf 13355901063)) (lf 3288702989) (lf 119311441748119) (lf 3227941)) (node (lf 1812111379) (lf 3825655847) (lf 53332555800657) (lf 3162467)) (node (lf 32437673615379) (lf 106115557105825) (lf 1071986469458493610) (lf 102264782405656)) (node (lf 811043) (lf 14832738507) (lf 942167) (lf 1876131))) (node (node (node (lf 5033385995) (lf 15369683030) (lf 5033385995) (lf 5033385995)) (lf 1071953480082833550) (lf 66526963769429) (lf 3309875)) (node (lf 116558702747794) (lf 66524279136281) (lf 1876195) (lf 3408241)) (node (lf 51131384569877) (lf 1876173) (lf 1135039063399366860) (lf 100066027552796)) (node (lf 96218610196615) (lf 62127843434573) (lf 136905574121688) (lf 11677728814))) (node (node (node (lf 112159850864778) (lf 16241279077) (lf 112159850864778) (lf 112159850864778)) (lf 106114751783057) (lf 14967087307) (lf 3506497)) (node (lf 118207768879239) (lf 103366643826842) (lf 127558517047462) (lf 3375485)) (node (lf 1288047087694594062) (lf 5973352521) (lf 1085498367919587504) (lf 11677319198)) (node (lf 7046832169) (lf 131955422724240) (lf 1958111) (lf 128655075131446)))) (node (node (node (node (lf 1543626759) (lf 12885688384) (lf 1543626759) (lf 1543626759)) (lf 90068884478223274941366282) (lf 14832836821) (lf 3522841)) (node (lf 82209907429036952849072136) (lf 1089971177395601554) (lf 68725718556701) (lf 3359063)) (node (lf 119307817394313) (lf 139101174472891) (lf 1630362445917470762) (lf 9664503824)) (node (lf 53330676293649) (lf 13758980235) (lf 112434528969722038816768052) (lf 12483584058))) (node (node (node (lf 84122371432583) (lf 16912449603) (lf 84122371432583) (lf 84122371432583)) (lf 1433647) (lf 118211661586583) (lf 3162407)) (node (lf 12013707411) (lf 3691307031) (lf 1585320401323032608) (lf 3211625)) (node (lf 10537361555) (lf 581699) (lf 68727060930667) (lf 117657945423896)) (node (lf 1859747) (lf 15906513101) (lf 2039929) (lf 16241279011))) (node (node (node (lf 13624254603) (lf 136353804124246) (lf 13624254603) (lf 13624254603)) (lf 62125695688749) (lf 66526963769369) (lf 3277113)) (node (lf 30238650343447) (lf 66524816023593) (lf 16040927459) (lf 3539313)) (node (lf 121506840682651) (lf 47834058006599) (lf 1958123) (lf 10469621788)) (node (lf 11342766215) (lf 53331750412305) (lf 1711436585663037500) (lf 131953073193006))) (node (node (node (lf 43432789811215) (lf 16912449637) (lf 43432789811215) (lf 43432789811215)) (lf 132504104607913) (lf 14832722075) (lf 3195205)) (node (lf 819738705199775878) (lf 35738222026805) (lf 66528037642313) (lf 3506557)) (node (lf 18144022470681) (lf 14027399367) (lf 1990771) (lf 548894)) (node (lf 11879653543) (lf 16309199059) (lf 3195139) (lf 138550679928886))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 12483035194) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 15637749897) (lf 1089988771796639890) (lf 3482023)) (node (node (lf 43433863536647) (lf 138554169589866) (lf 43433863536647) (lf 43433863536647)) (lf 1080961229026295952) (lf 999920077649821850) (lf 3211591)) (node (lf 48932092846089) (lf 68723570860085) (lf 16175145129) (lf 9663922192)) (node (lf 35736342749209) (lf 15638077641) (lf 134706483716275) (lf 1875998))) (node (node (node (lf 10134560903) (lf 133053792796736) (lf 10134560903) (lf 10134560903)) (lf 837765199679471754) (lf 1761367) (lf 3408159)) (node (lf 7674566190327676371080) (lf 3825639445) (lf 16980353229) (lf 3318163)) (node (lf 972865490711134344) (lf 138551150198940) (lf 130307900334283) (lf 136349106503696)) (node (lf 88521156264080) (lf 5436448843) (lf 1135043461982863588) (lf 1335374))) (node (node (node (lf 900812294115631238) (lf 15704342606) (lf 900812294115631238) (lf 900812294115631238)) (lf 1360112928808026126) (lf 999917328870719638) (lf 3244331)) (node (lf 14161240211) (lf 100617260679318) (lf 16309379299) (lf 3457387)) (node (lf 12550627467) (lf 696387) (lf 110016824881924623227781164) (lf 133051108442136)) (node (lf 1876137) (lf 8707854109071898132620) (lf 8121032761) (lf 16912769148))) (node (node (node (lf 13624369291) (lf 16107044960) (lf 13624369291) (lf 13624369291)) (lf 62125695688721) (lf 119311441666201) (lf 3522875)) (node (lf 30238650327047) (lf 1414163272303001626) (lf 16040878279) (lf 3252619)) (node (lf 8117288054694580748428) (lf 13490512007) (lf 1657386792527921200) (lf 128653330300956)) (node (lf 6715398561535624495238) (lf 53331750363153) (lf 139104664395965) (lf 105565330604086)))) (node (node (node (node (lf 1204363) (lf 131953878499386) (lf 1204363) (lf 1204363)) (lf 58827026571307) (lf 7852499029) (lf 3211529)) (node (node (lf 79174434898054) (lf 136355683172466) (lf 79174434898054) (lf 79174434898054)) (lf 32439284424723) (lf 122059885199514) (lf 3244363)) (node (lf 84628054252200188107210760) (lf 68723839311925) (lf 136905372803273) (lf 100065222246416)) (node (lf 53330676293663) (lf 8560262142083443769480) (lf 134156727894194) (lf 16643981342))) (node (node (node (lf 11208351879) (lf 14362001475) (lf 11208351879) (lf 11208351879)) (lf 4094009387) (lf 12617969311018801217558) (lf 3522847)) (node (lf 7674638256168252833928) (lf 1499191) (lf 139103053652125) (lf 3490145)) (node (lf 17044376608779) (lf 1441187618913452064) (lf 129207851638955) (lf 10939990040)) (node (lf 319523) (lf 7315628109) (lf 991347) (lf 1335392))) (node (node (node (lf 1812062219) (lf 16912449614) (lf 1812062219) (lf 1812062219)) (lf 1071953480082866342) (lf 66526963769431) (lf 3506479)) (node (lf 46731190542357) (lf 35737953558569) (lf 860261) (lf 3342701)) (node (lf 33537051025421) (lf 1745097) (lf 139104396091597) (lf 10469269532)) (node (lf 30239724199943) (lf 1504245711217672206) (lf 136905574121688) (lf 11677491246))) (node (node (node (lf 112709673787531) (lf 15705350250) (lf 112709673787531) (lf 112709673787531)) (lf 106114751783081) (lf 977398781112287384) (lf 3408193)) (node (lf 100615582834835) (lf 103916399648923) (lf 130857454813382) (lf 3449251)) (node (lf 8117414157133615890572) (lf 5436416071) (lf 132507057856721) (lf 138548935098396)) (node (lf 7046766631) (lf 131955422757064) (lf 139104597278908) (lf 12214599734)))) (node (node (node (node (lf 1105927) (lf 12885450816) (lf 1105927) (lf 1105927)) (lf 58827026554891) (lf 14832804051) (lf 3490065)) (node (lf 1187857) (lf 133602945163411) (lf 68725987057741) (lf 3457359)) (node (lf 119307817394327) (lf 68723570810909) (lf 9150666052578913616040) (lf 9664315408)) (node (lf 53330676293661) (lf 12175202411205714526218) (lf 68727597867123) (lf 12214255651))) (node (node (node (lf 13356032135) (lf 16107044931) (lf 13356032135) (lf 13356032135)) (lf 7315267629) (lf 122610110881991) (lf 3260709)) (node (lf 1812127763) (lf 3825655831) (lf 53332555735073) (lf 3309923)) (node (lf 32437673615371) (lf 12953551024) (lf 1062978719843958954) (lf 105563317338136)) (node (lf 1368227) (lf 15906480331) (lf 942135) (lf 15704809578))) (node (node (node (lf 9597722763) (lf 128657222615126) (lf 9597722763) (lf 9597722763)) (lf 1071952929991475342) (lf 53332287332377) (lf 3359031)) (node (lf 1237015) (lf 35737953542169) (lf 1908965) (lf 3457393)) (node (lf 85837127663781805736280084) (lf 1876181) (lf 16175194347) (lf 102265050841116)) (node (lf 11745435815) (lf 53331750412361) (lf 16712007896) (lf 11677769774))) (node (node (node (lf 112160656171146) (lf 16242221170) (lf 112160656171146) (lf 112160656171146)) (lf 132504104607919) (lf 14967087259) (lf 3522881)) (node (lf 118209782161559) (lf 103366643761306) (lf 130857454583974) (lf 3391869)) (node (lf 1288047087694561294) (lf 7047094345) (lf 1085498367919390896) (lf 12214255646)) (node (lf 3825541129) (lf 1728595) (lf 1949918) (lf 131953610063926)))) (node (node (node (node (lf 2617368583) (lf 12885729344) (lf 2617368583) (lf 2617368583)) (lf 102816082649227) (lf 16443449557) (lf 3244315)) (node (lf 97316511015053) (lf 1089973376418857106) (lf 12839366271999003951132) (lf 3178841)) (node (lf 720660063086346376) (lf 139100906021021) (lf 1630362445917274154) (lf 15369109520)) (node (lf 88521223381137) (lf 129206375243915) (lf 139104933028083) (lf 12885426211))) (node (node (node (lf 92918464454791) (lf 14362001486) (lf 92918464454791) (lf 92918464454791)) (lf 11142049619144025096206) (lf 999917878962176198) (lf 3211559)) (node (lf 10403111059) (lf 11437233557518980268054) (lf 1585320401054597152) (lf 3309929)) (node (lf 102814874558603) (lf 614467) (lf 62129722712141) (lf 10201333784)) (node (lf 368681) (lf 14027432077) (lf 8121131113) (lf 16241680498))) (node (node (node (lf 10403045515) (lf 138552827412566) (lf 10403045515) (lf 10403045515)) (lf 35737416622121) (lf 103972048106303450790821912) (lf 3359035)) (node (lf 47830836387863) (lf 66524816023577) (lf 15638225095) (lf 3277173)) (node (lf 86322065875085) (lf 47834057990151) (lf 16040943791) (lf 117658213859356)) (node (lf 100617059360903) (lf 62127843434513) (lf 1711436585662906428) (lf 133052584837166))) (node (node (node (lf 43433863553039) (lf 16913309820) (lf 43433863553039) (lf 43433863553039)) (lf 132503030800529) (lf 14967005387) (lf 3227973)) (node (lf 963853893275631750) (lf 35738222026797) (lf 66528037642281) (lf 3539325)) (node (lf 18144022470673) (lf 14564270279) (lf 7852679267) (lf 639006)) (node (lf 11342766217) (lf 16309215443) (lf 3227907) (lf 105565599039546))))) (node (node (node (node (node (lf 1138823) (lf 12483076154) (lf 1138823) (lf 1138823)) (lf 1044931881915957384) (lf 1744981) (lf 3514795)) (node (node (lf 43433863667727) (lf 133057014022256) (lf 43433863667727) (lf 43433863667727)) (lf 1080969475564830864) (lf 122060556353690) (lf 3293511)) (node (lf 84626873552489231146975240) (lf 68723570860077) (lf 16712016073) (lf 9663963152)) (node (lf 53328528793625) (lf 14027399305) (lf 134706483585203) (lf 15704342558))) (node (node (node (lf 11208302727) (lf 136352327729216) (lf 11208302727) (lf 11208302727)) (lf 1053944579064422562) (lf 5973401671) (lf 3440927)) (node (lf 7674638247921714299016) (lf 7852204085) (lf 14832738461) (lf 3375457)) (node (lf 972865490711117960) (lf 138551351550108) (lf 130307900137643) (lf 138548129792016)) (node (lf 105563922071704) (lf 6241755211) (lf 1117027414004498644) (lf 14362001443))) (node (node (node (lf 900812294652502150) (lf 16107044942) (lf 900812294652502150) (lf 900812294652502150)) (lf 97318524510375) (lf 1777753) (lf 3359023)) (node (lf 14161436819) (lf 12282282134) (lf 1089999767986790562) (lf 3506539)) (node (lf 837755303000948874) (lf 696393) (lf 139104396091627) (lf 136349643374616)) (node (lf 15302197410) (lf 1504246261309063238) (lf 8120901689) (lf 100067235512366))) (node (node (node (lf 13624500363) (lf 16241279072) (lf 13624500363) (lf 13624500363)) (lf 62126769446957) (lf 136903762043033) (lf 3277117)) (node (lf 47830836371463) (lf 1414163272302936090) (lf 16040878247) (lf 3277175)) (node (lf 8117414157133615939732) (lf 14430036103) (lf 13577312604388730732592) (lf 131951865233436)) (node (lf 1384489) (lf 62128917192721) (lf 139104127525053) (lf 12214362166)))) (node (node (node (node (lf 1335435) (lf 133053390143546) (lf 1335435) (lf 1335435)) (lf 58827831877675) (lf 6241820693) (lf 3260681)) (node (node (lf 95667176464522) (lf 138554706460786) (lf 95667176464522) (lf 95667176464522)) (lf 92487031301390908245950482) (lf 1810525) (lf 3342667)) (node (lf 84122774184073) (lf 35738221912093) (lf 136905372803241) (lf 102264245534736)) (node (lf 53328528777241) (lf 1663051) (lf 134156727763122) (lf 16912449566))) (node (node (node (lf 13355835527) (lf 786499) (lf 13355835527) (lf 13355835527)) (lf 7315234859) (lf 122610110882003) (lf 3178789)) (node (lf 1204243) (lf 3825655859) (lf 1135028616360984732) (lf 3514795)) (node (lf 32437673631771) (lf 1441187618913386528) (lf 1071986469458690250) (lf 95667712540696)) (node (lf 352291) (lf 6241755149) (lf 991319) (lf 1876003))) (node (node (node (lf 2885804043) (lf 14362083414) (lf 2885804043) (lf 2885804043)) (lf 8781442908838841073806) (lf 53332287348761) (lf 3522863)) (node (lf 86321931657363) (lf 35737953558553) (lf 893029) (lf 3285391)) (node (lf 51129237069837) (lf 1876169) (lf 1080994218402152652) (lf 10940022812)) (node (lf 10846928731713944436742) (lf 1712209) (lf 16712106216) (lf 11677581358))) (node (node (node (lf 112710479093899) (lf 16107044965) (lf 112710479093899) (lf 112710479093899)) (lf 97318524493969) (lf 1117012018828214424) (lf 3440961)) (node (lf 118207768879251) (lf 102816351084699) (lf 130857454813350) (lf 3187075)) (node (lf 17044242358287) (lf 5973286983) (lf 132507057856689) (lf 286750)) (node (lf 3825606697) (lf 114912656949392) (lf 139104060407996) (lf 12214640694)))) (node (node (node (node (lf 1006706695) (lf 12885540928) (lf 1006706695) (lf 1006706695)) (lf 58827831861259) (lf 16443416787) (lf 3162391)) (node (lf 82208726765350394861289480) (lf 133603213598867) (lf 53332555702301) (lf 3490127)) (node (lf 119307280507017) (lf 95509714816837451367415836) (lf 1925227) (lf 117657408552976)) (node (lf 53328528744465) (lf 12175328511995280900106) (lf 68727329415221) (lf 12215148598))) (node (node (node (lf 9740205152083120300038) (lf 16241279043) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 4094009357) (lf 122610110881943) (lf 3309861)) (node (lf 3422773267) (lf 3691405351) (lf 1585320401323098192) (lf 3342691)) (node (lf 10404224881745549475850) (lf 12953551008) (lf 1071985919098699946) (lf 10201096216)) (node (lf 1400995) (lf 13758980237) (lf 712759) (lf 16107044899))) (node (node (node (lf 10403029131) (lf 131955757547606) (lf 10403029131) (lf 10403029131)) (lf 1450033) (lf 66526963769417) (lf 3178809)) (node (lf 17044108140563) (lf 66524816023605) (lf 1941733) (lf 3482023)) (node (lf 85837127663781805736280076) (lf 125358554317000) (lf 1974511) (lf 105563585773596)) (node (lf 100616656707719) (lf 62127843434569) (lf 2072701) (lf 15369355310))) (node (node (node (lf 1171471) (lf 16643981413) (lf 1171471) (lf 1171471)) (lf 132503030849681) (lf 14832787659) (lf 3547567)) (node (lf 118209782145171) (lf 102816283967642) (lf 130857051930790) (lf 3416479)) (node (lf 1288046537603203086) (lf 7047159881) (lf 1085498367650955440) (lf 12482723870)) (node (lf 7046897705) (lf 14430150867) (lf 3162371) (lf 133053121708086)))) (node (node (node (node (lf 4764852231) (lf 15369502784) (lf 4764852231) (lf 4764852231)) (lf 129205167055019) (lf 14564368533) (lf 3391773)) (node (lf 114910844559503) (lf 3825639475) (lf 12839492372788570325020) (lf 3211609)) (node (lf 7969714099905612644488) (lf 139101174472861) (lf 1630361895557480490) (lf 128652524994576)) (node (lf 106113677893785) (lf 15772246155) (lf 136905641320661) (lf 12886237248))) (node (node (node (lf 92919001325703) (lf 786510) (lf 92919001325703) (lf 92919001325703)) (lf 1360113478899417126) (lf 999917878962176150) (lf 3309863)) (node (lf 12013723795) (lf 100617327796375) (lf 12986944727638820388896) (lf 3342697)) (node (lf 10537361547) (lf 811075) (lf 62129722712109) (lf 15369175064)) (node (lf 434217) (lf 15906611405) (lf 8121131097) (lf 16643981347))) (node (node (node (lf 11476787339) (lf 827488) (lf 11476787339) (lf 11476787339)) (lf 62125695688745) (lf 136903762043093) (lf 3391803)) (node (lf 47832447000599) (lf 94300641405253634983526424) (lf 16040927431) (lf 3309941)) (node (lf 121508719763613) (lf 12027664485213765386246) (lf 1958063) (lf 10469769244)) (node (lf 12282355879) (lf 62128917192781) (lf 1711436585126035516) (lf 136351119769646))) (node (node (node (lf 43432789794827) (lf 131957099724906) (lf 43432789794827) (lf 43432789794827)) (lf 132504104607889) (lf 14967005339) (lf 3260741)) (node (lf 963870385950048390) (lf 35738222026781) (lf 13282196222757233557544) (lf 3383707)) (node (lf 35736342749213) (lf 15638012103) (lf 7852679219) (lf 14362001438)) (node (lf 15637749927) (lf 14430134419) (lf 3293443) (lf 12482797626))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x224e38c82650fa5 0x1f2a2a1c4cf0a85 0x1c4244ac26504d6 0x1c2e44a870b04c6) (w 0xd5a44ac3d9078d 0x1e412048978706 0x226e37f86229133 0x227e0b8889d8cd6)) (q (w 0x1d0a450c6ff0cd5 0x228e444886508b6 0x19ca33ac6090ce9 0x229631583310c0e) (w 0xd5a453c4c509d9 0x1bfc32348a988ca 0x22b60c684bc9157 0x5d4457c89b0d4d))) (q (q (w 0x197637f865c9163 0x1452450c8a10c8d 0xec444b48b383fe 0x22de37f86d0916b) (w 0x185245cc6090c59 0x87c12a46158d5e 0x4a410482f49177 0x188c32381730482)) (q (w 0x77416346238c16 0x22ac36848bd81e2 0x23061318330917f 0x230e32586d70c51) (w 0xb0a462c2ff0ecd 0x16bc3e848c781aa 0x16dc3fc48c98fbe 0x16c43f548cb8b5e)))) (q (q (q (w 0x902466c8cb10b6 0x1dcc3bb88cf8426 0x6340c4871891a3 0x12f42e4856a91a7) (w 0x19ac35386d10662 0x6e414b80128b93 0x18bc377865091ab 0xcaa328c1c1051e)) (q (w 0x18429948d78602 0x13ac22148d984a2 0x230c0b948db8bea 0x61c06d817491bb) (w 0x238632e866a91bf 0x634180832d05c6 0x23962a3857091c7 0xd2435186e50cf9))) (q (q (w 0x77c277449d893a 0x1f942ab850111cf 0x23a641388230f96 0x163a475c4670ba9) (w 0x22740ba48ed8b3a 0x1bdc35448ef865e 0x1ea400948f18dea 0x23d635786ac91e7)) (q (w 0x1b5c34a48f78ce6 0x23e613d83388d2b 0x193434bc6af0d2d 0x23f645784ba91f7) (w 0x23fe37a86f70cd9 0x240609d813f0025 0x1894481c6f70cbd 0x5043cd8900920b))))) (q (q (q (q (w 0x241e3e280129203 0x4a3cfc79f0025 0x1e6c00947ad8f5a 0x242619283368f37) (w 0x18e41a486030d05 0x118623088a89217 0xcba454c3fd0879 0x1814325490d91ee)) (q (w 0x243e33882430c97 0x182e30586470485 0x1952323c7b30025 0xa2417246558dfe) (w 0x135c26c85e88f67 0x1a6e37f869a9223 0x244e42e85af1121 0x24562b586090db5))) (q (q (w 0x245e42585b10fd1 0x1f9248cc0bd01fd 0x247640c891b8b6e 0x1dd448fc5b70efd) (w 0x1e5e3cb80129243 0x216a491c6090c9d 0x249640c87eb05a2 0xb22493c5b70ff5)) (q (w 0x12941ab492983be 0x1a6e34d86a69257 0x18aa37ac6f70de9 0x7fc0e346078c0e) (w 0x196437886308c57 0x16bc43446598382 0x1ea40e3492d909e 0x19e41a447a990a6)))) (q (q (q (w 0x135c26c85ea925f 0x21f43e281c69263 0x200c2d788108f8b 0x1dfc2d7878c9267) (w 0x24de2d8878c926b 0x180c31c49398eea 0xa9434186038382 0x16742e842a58692)) (q (w 0x24ee13681c68c73 0x17442ea84d90c55 0x13642c6462b836a 0x18c178493d89a6) (w 0x22ac353493f85e6 0x1eb24a1c2431283 0x10fa4a2c7d3043a 0x6e4164494787fe))) (q (q (w 0x87c1264949836a 0x209c2d688249297 0x1f942d88826929b 0x1fb42d88868929f) (w 0x20642d9882492a3 0x2556061801292a7 0x14c24abc59d0b19 0x243c1974959898a)) (q (w 0x256e37f8690921f 0x257e1e5895d8d4e 0x17324b0c5011115 0x1a5431449638b3a) (w 0x215a4b3c3cb12cb 0x15342ba49698a02 0x6d40dc82c092d7 0x25be4b3817492db)))))) (q (q (q (q (q (w 0x214a49dc96d1275 0x13d24b6c8790b5e 0x9524b8c1df0abe 0xbfc3b6497383be) (w 0xbfc40749758602 0x22940ba49778ed2 0x196632c82de914b 0x1e4c009497990ee)) (q (w 0x25264a4801292f7 0x4a4bec6950795 0x129c0b247a58f4a 0x134c26c858a92ff) (w 0x90c46181749303 0x26160ff85769307 0x261e0e8826d04a5 0x262626a84d90b9d))) (q (q (w 0x262e07682910585 0x26361c183890aed 0x15ac4c7c6050da9 0x1f4422687de9323) (w 0x135c1dd85529327 0x1b0637f86c0932b 0x1bfe184821305cd 0x6924cbc2610661)) (q (w 0x17c05149998282 0x23fc196499b80b2 0x267e1fb8356933b 0x17da4d0c4d70aa1) (w 0x1431789a38dde 0x83410a89a58382 0x26a61098244934f 0xcba4d5c38b0089)))) (q (q (q (w 0x124d6c2411142 0x1b4a2fbc5f90bee 0x1bdc32445f98dea 0xb443a3465f8cbe) (w 0x238417349af859e 0x26c6192833491c3 0x26ce40882130fbd 0x1bca304c6090cc9)) (q (w 0x12642ec46658cba 0x18c0328536936b 0x17c0308536936f 0x1a4645b86909373) (w 0x181636a86050ce1 0x24aa36ac5470bd1 0x24ae24188b78942 0x1b124ddc143090d))) (q (q (w 0xb9c33086c58dae 0x1bdc36149bd8a3a 0x26fe20b84048d87 0x15c24e0c5390bdd) (w 0x22fc12049c38a06 0x271629c8570917f 0x1a2a4e3c4210bdd 0xe5433c868b8dde)) (q (w 0xc6c2f649c98692 0x27362d185ec9397 0x81a4e7c2570ad1 0x208a4e8c38106fe) (w 0x98439049d38aee 0x8ec13189d58fb6 0x275638589d493af 0x209a4ecc53b0bbd))))) (q (q (q (q (w 0xff424642d385a6 0x277629d856893b7 0x11124efc3090ead 0xd5a4f0c031006a) (w 0xed41d049e38836 0x279e03283a093cb 0x17324f4c2130ff9 0x17524f5c4f90b26)) (q (w 0x245432749ed89f2 0x1cb639680128c9f 0xd2400289a30cf1 0xa2c14689a4922b) (w 0x268e2f285aa851b 0xb220e1c1c30025 0x13e42e749ef8526 0x27ce14982f693e3))) (q (q (w 0x17a2485c90b0381 0x144c2e649f5883a 0x27e61be836893ef 0x12f2486c90d0971) (w 0x1abc36c49fb87ce 0x27fe1fe843e93fb 0x121c500c4210b15 0xdf421f4a0387f6)) (q (w 0x156c4ac4a05888a 0x5c445784b892b3 0x281e2418129091e 0x28261fe84b113b6) (w 0x282e24683b3090d 0x1642506c0dd02e1 0xdec27a4a0f8526 0x24141734a11870a)))) (q (q (q (w 0x120a509c12f141a 0xcb24f3c48713ce 0x161c2d34a158626 0x15461df8550942f) (w 0x146250cc27b0ae5 0x14042bb4a1b8a76 0x12e250fc5f3143b 0x67c19b4a218852)) (q (w 0x15462a885709447 0x5cc512c8af0979 0x28a603d83db144f 0x14ba515c12f02e1) (w 0x27f43564a2d8a96 0x27f6149858c8d5b 0x17cc517c39f0a6d 0x88c14c4a31898a))) (q (q (w 0x1e4c2628a310b22 0x25741e34a31801a 0xbe417a4a33897a 0x28de5128170946b) (w 0x13ba51cc3d90ac5 0x28f60ec8a3b8a0a 0x162c2d081c70aa6 0xd443eb8793098a)) (q (w 0xf5425e4a3f8be6 0x290e13c83389483 0xcda518ca3f1461 0x23541124a3f863e) (w 0x13142f985910a6e 0x1f1a522c7931462 0x1e4c00982950b62 0x162c2c8859f0fbe))))))) (q (q (q (q (q (q (w 0x14965188a450a4a 0x288a518c1d7058d 0x1a0c1a44a458632 0x291e18f8a228d07) (w 0x71c2a981db1475 0x13142c585a11477 0x17cc2928a4986a2 0xb02292c7d70f26)) (q (w 0x23fc2ef4a4b8b0a 0x293e03b8174949b 0x892528c22311a9 0x5c2529c299001a) (w 0x19d450a4a55915e 0xcc21f4a578d62 0x295c25c4a59887a 0x158c35684b694af))) (q (q (w 0x2254348856294b7 0x9ec19a4a5d87b2 0x120c032895494bf 0x162c2c884211406) (w 0x1e4c262855b1492 0x1752292c5250fae 0x22bc0b94955888e 0x29861ec85689493)) (q (w 0x294a531c4470971 0x13bc01a81d914a2 0x71c2d5850909da 0x156c2c585910a6e) (w 0xd5c1da854b098a 0x14963eb87930a4a 0x19e2529c0e902e1 0x19e61a486b30dde)))) (q (q (q (w 0x1752359c0c10585 0x7642774a658a12 0x1f1c0e38a678a12 0x1e4c1fe87d10b6e) (w 0x156c26285250fae 0x19f633e834894d3 0x29ae277803506d1 0x22cc27b4a6d89da)) (q (w 0xff446448b389da 0x1732292ca690a4a 0x16742f44a698a02 0x8241c7853294df) (w 0x29ce07c82c694e3 0x11ba53ac8b714dd 0x29de21e844501ea 0x162a340c6810691))) (q (q (w 0x18b40ba4a798b56 0x12ea316c67701aa 0x29f61e48a7b92ba 0x257c25e4a7f80f6) (w 0x2a0e23485d09503 0x17a2542c1450919 0xc641794a878942 0x296405f80129513)) (q (w 0x1e4c46484b1087e 0x162c20e859f00ce 0x131429789590b22 0x17723c9c55b0a4a) (w 0xe641ab4a8b8cca 0x14bc3eb8793151b 0x1e4e29284c50ab6 0x5ca547c5010ae1))))) (q (q (q (q (w 0xb3c1984a9180f6 0xb0c01882c09527 0x1ec4b38172952b 0x2ee05d80d292cf) (w 0x79214ec1b90539 0x13642d341e5836a 0x16a626c85a88b4f 0xa6a263c1bb098d)) (q (w 0x6dc112429b8372 0x89e0db8226844b 0x8a2115c1b70455 0x13642d24229836e) (w 0xa660dc82988b4b 0x153a2d5c4d90b55 0x135428a454f89ae 0x154e26b85528a2b))) (q (q (w 0x27524edc4b113b5 0x136450b49d58652 0x268e21089a2942f 0xd7a10dc1af0435) (w 0xcf41cb435f8676 0xe5619e8394872f 0x166a27fc4cd09fd 0x6c4147459b89a2)) (q (w 0x15162678544851f 0x73a10cc1af0431 0x6cc26141cf835a 0x130e0788a308367) (w 0x25e2328c1b10ca1 0x6bc4d349798f7e 0x28c60058a3a934f 0x122ffc5ff0009)))) (q (q (q (w 0x17ec00246018c02 0x162fe80048bf7 0x7022fec62f0381 0x18cc0e0462f8c62) (w 0x18ce31a81c08c63 0xd220e0c6370381 0x19fc1a446358cf6 0x18de37385b88693)) (q (w 0x16e233dc6e90b71 0x1b8c2dc467f8dd6 0x187e37b861e8b73 0x184a30cc6ed0c31) (w 0x1abc31046138dae 0x186e33b861a8c43 0x18ea30bc6ef0c2d 0x1bbc321463b8dde))) (q (q (w 0x16e637785b88c87 0x18ba2fdc6f10bf5 0x1bc431a462f8de2 0x1637280048c6b) (w 0x19f2318c6e50c61 0x1b3c30746778dca 0x18ce36786328c1f 0x1a1a1a4c6cf0691)) (q (w 0x1a942ff467d8d4a 0x1a0635286808bff 0x1902308c6690c21 0x19a430046418cd2) (w 0x6d60da80128c03 0x4a0ddc1bb0025 0x6dc00941ab8356 0x6e60dc8012836f)))))) (q (q (q (q (q (w 0x4a334c7a10025 0x1dc400946878f62 0x1abe3de80128d4b 0x4a367c7b90025) (w 0x1f0400946d78e9e 0x1b963da80128dc7 0x71a009c7090025 0x3c0e3400b8016)) (q (w 0x4600881c6801f 0x6ce265833f0365 0x285a0e3c4d3098d 0x13644d144c7882e) (w 0x1b9e0bd8a128997 0x28c2374c18b1451 0x19942ed46eb89ae 0x3c00581b88ddb))) (q (q (w 0x1bc617f832c8ddf 0xbda37bc0630451 0x3406287098452 0x1dc630285688e9f) (w 0x28023d0c1c9058d 0x105c2c847b1882a 0x25940b947b58b1a 0x17d23dec3cd0f73)) (q (w 0x26842b847c18aae 0x39c07186009347 0xc443014a0182ea 0x285e2cf8a689427) (w 0xd761ae835b1229 0x28a61808605065d 0xcba518c98f0ad1 0x1dc41974a3b949a)))) (q (q (q (w 0x293612b832e8ee3 0x3c008800b12f5 0x2a660e484f4952f 0xf743dcc7b90791) (w 0x14042a84a9b80f6 0x14e412b8a3a8aa3 0x28ee28085710aee 0x27ca54ec31b0bdd)) (q (w 0xd9c2224a9f8452 0x2a8e1ac83c69543 0x110a4e7c539139d 0x14e42b14aa581aa) (w 0xb40da4aa78bd2 0x2aae34086bc9553 0x121c05e806512f5 0xfdc21f8a590906))) (q (q (w 0x2abe1428338955b 0x5c2558c53b0ac5 0x153c2f44ab38252 0x4a42444ab58b46) (w 0x120a55cc38f156f 0x164c2e84abb871e 0xcc4302856a957b 0x2b0606386b2957f)) (q (w 0x17a2561c02f0889 0x1f5c54b4ac58b4e 0x2b1e0ca890c952f 0x245200fc01f06bd) (w 0x12b41ab4ac98106 0x81409244ab8956 0x27d620d89f49597 0x1762566c1990659))))) (q (q (q (q (w 0x140c2764acf8a76 0x2b4e1b0855715a3 0x15c256ac36109d9 0x15ca56bc37f06f6) (w 0xf1a56cc575070a 0x229a00fc3c9003e 0x9fc2bb43c78ab6 0x2b6e2628a78914f)) (q (w 0x156c56ec4c50a5d 0x16841fc858a95bf 0x2b8e0ec82c695c3 0x1f5c1ab83fb0f25) (w 0x19dc351849e95cb 0x15241cc852e893f 0xffc09f897a8d47 0x2b9e25884830912))) (q (q (w 0x292574c27f0671 0x15544724aeb876e 0x2bb607c8aa091cb 0x164422284e90589) (w 0x2bb44bd80c301ee 0xff4241848700ca 0x16c42d687c70fba 0x2324258848f0fbe)) (q (w 0x2bbe1ff897a858b 0x2b92578c6030d7d 0x15542fa4ae58732 0x177447884b895e7) (w 0x2bde25887c095eb 0x2be619688f70971 0x1f5c56d834d0f25 0x158c2de85d895b7)))) (q (q (q (w 0x1bd456d87d90a76 0x12dc35586a9131e 0x175c57b87db07b2 0x16b43ee83fd058a) (w 0x10f22dec8c90fbe 0x1e4c1b083c70712 0xe3c5518a7695b7 0x279c241834b06a2)) (q (w 0x19c4f94a778962 0x28ac50481290f92 0x1dcc4bd818702e2 0x118406a80f70e5e) (w 0xd843a8843d088a 0x29dc45b84a50952 0x1a9c45c895b15b6 0x1f6c1ec84b70d62))) (q (q (w 0x2bb42de87e115ee 0x16b43e387dd07fa 0x1f5c46484b10b62 0x17da162c2c50fbe) (w 0x3d44ff45bd8092 0x16c42d687c70fba 0x264c22d84b10e5e 0xb163ef82c5088e)) (q (w 0x1f260a2839f0915 0xf223efc0bb0245 0xd2c2a948c9871e 0x264e2ad8add0a4a) (w 0x17d2504c5930b19 0xdfc2774a778ab6 0xc6c17a4aa389ee 0x2bee0a082f295b7)))))))) (q (q (q (q (q (q (q (w 0x5c257ec3670885 0xe244724aff91fa 0x4f417a4b018706 0x1012582c2231607) (w 0x1eca583c489018a 0x2c26243858f0252 0x158a3a7c0c70e9d 0x140c4d14b0b8a82)) (q (w 0x1222586c34b0aae 0x340628b0f8742 0xb02588c9e7080a 0x13045044b138526) (w 0x49c05c80d29413 0xb143e940b9824a 0x129c251835681a7 0x14bc1df8552858b))) (q (q (w 0x2c5e2c985ce962b 0x12ec35486f50bba 0x86a51dca3b079e 0x28ea58cc6310c8a) (w 0x2aac27f4a3b8a02 0x2c6e34885689557 0xc2425d88f10bbd 0xd40f24b1d8932)) (q (w 0x2c862a685e8963f 0x2c7e2778b1f09d9 0x1f6c2a8c5570aa1 0x1f5c1e783d91647) (w 0x2c741628750964b 0xe4c27f821906d6 0x286c28d86bf0c8a 0x165c2be86030c62)))) (q (q (q (w 0x17642ef81f30462 0x1f5c29d85630ad2 0x1a9c36087910faa 0x1aa437a86ab131e) (w 0x110a10cc48f0976 0x1742318c36108c6 0x117c1ab4645888e 0x141c56a46bf88c6)) (q (w 0x2c9e07c8afc95ab 0x2ca62488449096d 0x2cae276837d14d9 0x11a6235846906ad) (w 0x12c4596c5b30fa1 0x2b22597c7dd14ee 0x14042ea4ac980fe 0x106c1dc88969663))) (q (q (w 0x2cce28685d4912f 0xb1459ac5070ba9 0x2cde3eb81810ea2 0xd5a583cb070905) (w 0x2bbc21e4b398a96 0x29741ab83590736 0x17541c784f90a0e 0x12c43eb8aad15ce)) (q (w 0x2ab6180832c94bb 0x12ec24c8a5d0ea1 0x12c42da87c7164e 0x1f841ec85b30fa2) (w 0xb1a52ec7dd01a6 0x3d42ea844309c6 0x2cee0c3872f15df 0x1aac4c789ed0ac5))))) (q (q (q (q (w 0x16d43e38b3b14ba 0xf642d987d10962 0x1f740698b310fb6 0x2cee09d848694bb) (w 0x2b9c1cd897b07fe 0x14ec52e4ae78962 0x34c3f08b310fb6 0x2cf6180832e94bb)) (q (w 0x155c2808af71655 0x1f640e38a5d01a6 0x10c455d8a32967f 0x2aee258844706b2) (w 0x12645a0cb170bb1 0x13cc0f18ae70ea2 0x158c35f84f91576 0x263c37a87d10f8e))) (q (q (w 0x1aac35485b30b6a 0x34c3f087d7097a 0x2cb2573c3d9088e 0x34c0c3872f08ce) (w 0x1f6c29d8ae7165b 0x71c3ee8a5d167e 0x1dcc3e987e10fb2 0x142454b4a5d965e)) (q (w 0x175459fc0d315cf 0x22d42b84b4381a6 0x1afc22f84830a9a 0x13b459584310962) (w 0x12f25a2c5570a02 0x2cb61ec8447165a 0x2a9e27c85cb154d 0x13cc54bc1d9152d)))) (q (q (q (w 0x1cbc0c38abb154e 0x16d43e887c708ce 0x2cb4355898f0b66 0x1f5c5a287db07b2) (w 0x1f7452e8b4301a6 0x2cbc0e387730fa6 0x2cdc10c87da94bb 0x34c2dd8b251662)) (q (w 0x2a9e3f087d90fba 0x1cbc0c382191645 0x2c942d987d108ce 0x1f843ec80d30b76) (w 0x1f7455387d7112e 0x1f4435f8b348433 0x86445b84a50b66 0x34c3eb8b2f14ba))) (q (q (w 0x8663b987d30fba 0xa6a516c3991459 0x297617882f50186 0x1102553c2910591) (w 0x1744163841709c6 0x158a20bc0f50baa 0x1aac4c785d913d6 0x1752220c6a90dea)) (q (w 0x10409244e38a1e 0x28a6514856a93d7 0x2b7a591c03313f1 0x149420983570732) (w 0x2c963eb83890f26 0xdf459584310f25 0x2c941e384c50ab6 0x26742ee44318432)))))) (q (q (q (q (q (w 0x26765328b1e8f27 0x14042838ae51325 0x2b9620185909327 0x34c21889930ba9) (w 0x149453a44318432 0xe241e345258fae 0x141c2e6499386fa 0x10c42ce85251326)) (q (w 0x296a218c0d30432 0x28ea292c3d90a76 0xe0c5864b258602 0x149428087da965b) (w 0xd1c27f4b2f89f2 0x18bc36e86bb0b36 0x7cc15582310c66 0x1bd42b485d90bbe))) (q (q (w 0x12dc35586a9131e 0x15ec1ec853b0a4a 0xaae06d817083e7 0x14961df83b50905) (w 0x7cc36ec7c10fb5 0x1f642dd87910faa 0x86425880d3088e 0x1e462528a6e83e7)) (q (w 0x1afc29281f30fc2 0x34c3eb83fd0962 0x1bd45a041f38432 0xf6429d84b70d52) (w 0x2a5c16044b7888e 0x2cac2e787d58b0a 0x86425b87db0aae 0x1f8459785b70f8e)))) (q (q (q (w 0x1f6422381f30fa2 0x7ce06987d30862 0x29bc1ec853914b5 0xe2428088b70fb6) (w 0x173c22387d709f2 0x1f4c06981f30b3a 0x35422241f38432 0x111c55d8a37096f)) (q (w 0x1f6625884870252 0x61c3ec83d90db9 0x12c4233872f0ee6 0x19e40d946dd87fa) (w 0x3c40f182c68cf3 0x34a3ecc97b0e5f 0x1f6423647db8b9e 0x121c1a5813f0276))) (q (q (w 0x2caa3ecc59f13ce 0x1f6c3ec85f30faa 0x1b743e885b70f8e 0x7cc24784990ea2) (w 0x1f4c06982190862 0x11ac07e4431967e 0x4fc244839b06ae 0xb0c16081e312f6)) (q (w 0x160c2c38b2b0be6 0x10c420984030b9e 0x1f442db87c70fae 0x123c24c87510dba) (w 0x1f4c069821903e6 0x1afa0f9c7e1167e 0x10c61fe84b10a4a 0x7cc2ce8ae70b9d))))) (q (q (q (q (w 0x2ada069c21901a6 0xa4c17941f3891e 0x34e0698b428433 0x1e4236ec3d91561) (w 0x2712218c6bf0862 0x156c56a4751879e 0x1c07d4791898a 0x1f562a483568fa7)) (q (w 0xd5a3ebc5a30ba1 0x4b450047d9956a 0x1ab42b447db82e6 0x271616284888fc3) (w 0x177254bc0d502e9 0x9a430145958b2a 0x3a40ba4ab184ce 0x2aee14f8650956b))) (q (q (w 0xcd427c82570ac9 0x68419b4ae78b9e 0x1a0436f859a965f 0x2cde1d989e28dbf) (w 0x2cfe20080f7087d 0xfe45a0c59f0b15 0x100c0a1848c9687 0x2d1e1da8570968b)) (q (w 0x151c58089f506ad 0x2d1e5a389a29603 0x12f25a4c29705ed 0x2d362b18b4b8d5a) (w 0x14625a7c44d0979 0x85c28f4b51872a 0x2cee2018b3a96a7 0x22ce27683891165)))) (q (q (q (w 0x2b161a8854d1589 0x173a10bc2171349 0xd442a74b558a12 0x2d66356856a96af) (w 0x5d25adc3e713f6 0xa241604b5d81ba 0x34e06987ce96bf 0x1f3e2f488970b99)) (q (w 0x15342f485cb0ae1 0x2d8e12b833496c3 0x173c5b2c41d0b51 0xf9c3f089fa96cf) (w 0x12640c98af48fc3 0x2dae5ac84bc96d3 0x6d25b6c4f90ad5 0xbd25b7c0310182))) (q (q (w 0x102c1524b71843a 0x5540f782330756 0x6343ba423382ae 0x102e1048240854b) (w 0x243252bc49914ad 0x1fe25b9c3130932 0x1ac425d4b7585ba 0x19ac4ad83ca96ef)) (q (w 0x18c0db4b7986b2 0x2df6262853696f7 0x27725bfc20904a1 0x21c3f44b818c0a) (w 0x2e1645082409707 0x2e1e09981350c01 0x17725c4c30d0659 0x2e2e186832d054e))))))) (q (q (q (q (q (q (w 0x2e3612c825d0bf9 0x2e3e18088e11679 0x2e4617d82d50659 0x7024b5c3e912d5) (w 0x1e5a5c9c25904ba 0x2e563f88011001e 0x2e525cbc14105e9 0x104c2c54b958016)) (q (w 0x22c1294b99883a 0x2e6e2628b988117 0x9525cec6a71159 0x3142414b9f8456) (w 0x23c42ed4ba18912 0x123c25c4ba3897a 0x25764ae83c8974b 0x1fb25cac7f11729))) (q (q (w 0x59a5d3c775030e 0x1fa209cc31d0272 0x154c56e4ba987b2 0x2eae1c4835695bb) (w 0x2b963cb88d515c9 0xbc25d6c1d50499 0x1d2a5d7c2f50186 0x19944ec4bb18326)) (q (w 0x121a332c3090dfe 0x7241214bb3916e 0x14e42b44bb59246 0x8244918240976f) (w 0x277410988be9773 0x2eee1d883ee917f 0x2ef61ab841b090d 0xbda470c8e1065d)))) (q (q (q (w 0x2fc0dc4bbf857e 0x2f0e14c85909783 0x26925e2c3fd0b21 0xff45e1422d845a) (w 0x2ef65058bbc978f 0x2e061358b811679 0x200a5e4c1df058d 0x2f2e17c830105e6)) (q (w 0x2f360db81b504a9 0x13b427b81ff03c9 0xbfc0c8832e979f 0x2f4632f82e28323) (w 0x13d25e9c2250a6d 0xd841ab4bd58712 0x277435684be97af 0x2f66132870e897f))) (q (q (w 0x17325edc98910f1 0x2f7e2c98bdd888e 0x8fa549c2631525 0x15545e948a19142) (w 0x2f8e2f285a897c3 0x13da5f2cbd10489 0x2ef25f3c02d005e 0x2ef6222843f06c2)) (q (w 0x1ac25f4c3610885 0x10542444bb99772 0x2d7a5f5ca85080a 0x8fc1718b5f8392) (w 0x2fbe491860917db 0xb8a5f8c50109dd 0x1f52145c28b060a 0x2eac2e747d5931a))))) (q (q (q (q (w 0x14d417582989757 0x152c2f485eb0766 0x11dc175853497e7 0x2eaa29ac5e90bd6) (w 0x16342c580c717e6 0xa625d5cb990b3a 0x31c5d584d70a6a 0x17442ce858d0b16)) (q (w 0xed429b45358b3a 0x21c3824bab8a62 0x1e438a4bf380fa 0x15aa5facbf30efa) (w 0xf645a64bf787ba 0x59419c8326969b 0xf644ae84bc97f3 0x1de40c5871092bb))) (q (q (w 0x21c3bf4bfb9036 0x1df4097875a97fb 0x4bc3b34bff9002 0x12e2600c80d0f12) (w 0x14243774c038932 0x11f456f8b2b09ae 0x31c53b855b085e 0x10be2e8858d0b16)) (q (w 0xf2223ec3fd0b15 0x6543a54c0587b2 0x205c0438778980f 0x14e458d88949813) (w 0xf6429b8531071e 0x3c00586ae9637 0x123c54e4c0b90ea 0x9b40054c0d8a72)))) (q (q (q (w 0x30461368c0a981f 0x1e6a609c26d0ddd 0x1e6e404800f0016 0x2c0db81b50499) (w 0x1e140074c15801e 0x30663c2800a982f 0x305e60c8c170d49 0x944126805d1551)) (q (w 0x1e6e008879a9553 0x305a60ac0111829 0x1dfa60bc7850022 0x443cf4c198962) (w 0x306e40f800b001e 0x30760ee80f10591 0x15cc2bb83bb1341 0x307e55183689343))) (q (q (w 0x13ba610c4c509ed 0x271c2d34c23898a 0xefc2ac854e938f 0x30962f685eb0452) (w 0x17bc2a785590451 0x309661283510842 0x211a2d2c9c70b49 0x26324e3c3db07ce)) (q (w 0x151c2b94c278aae 0x123450583a09853 0x30b62ad84f49857 0x276a617c59d0bd5) (w 0xefc2a74c3180c2 0x22ee2ae88ba9867 0x17b261ac53b0f0d 0x3ea61bc5eb1866)))))) (q (q (q (q (q (w 0x94a61cc43f14b2 0x22a61dcbe703c2 0x15b41f641d383a6 0x94a2b6c3bb070a) (w 0x17cc61ec02b0062 0x30fe16382c11782 0x1222620c8b70bdd 0x31161cf8c43827e)) (q (w 0xfc61f8834b07e5 0x8aa1f9c3d90975 0x47a115c25300be 0xc745cb4c478086) (w 0x312e18d83349893 0xe2626c5b30f15 0x12f41e583790032 0x270a00cc3db0136))) (q (q (w 0x155c2b949c38aae 0x12a40d24c4f8a02 0x314e032814698a3 0x31563c585b50ee9) (w 0x1c1262bc50f0b9d 0x10dc1634c5984c2 0x1dd42ab81d90bea 0x1e2c2d985b50efe)) (q (w 0x1e2a62dcc570b3a 0x316c2ea4c5d8b6a 0x1dd262dcc170a1e 0xfac1ab4c5f8b6e) (w 0x318e280893498c3 0xa3a632c141090d 0x18fc32981cf037e 0xb9c00e80b70bfe)))) (q (q (q (w 0x197411f824105c6 0x84c195866b1156 0x90402682e6837f 0x19ac147c8ab0cba) (w 0x6fe109832b037e 0x146a147c213051d 0x345e9432b8426 0x305c0ec81d50532)) (q (w 0x13142ad859114a2 0x2f4e28484ee8ca7 0x75414c800d17c1 0x305c28284ef03b2) (w 0x156c29b8add14a2 0x12c45de4add898a 0x2a8c633c36917c3 0x1e1460b822503aa))) (q (q (w 0x2fc03384c50ab6 0x31a600480c70186 0x31a435283671269 0xd9c48f4c6980ce) (w 0x31a414988d50eea 0x1004352491f80ce 0x100c3524c6986ce 0x16443da8a8d06ca)) (q (w 0x13143c28067123e 0x100c1cf86a4923f 0x1de41318b1a951b 0x7543b983350f02) (w 0x178c3c48c1703f6 0x2a342c58a790a8e 0x1e141a683651546 0x247c298877d06b2))))) (q (q (q (q (w 0x319a58dc4c50ab6 0x319e00480c3017e 0x168463386eb0d49 0x14c41cf83fb0b16) (w 0x2eac58d83570f6a 0x13143c2855b123e 0x1ed45708adc8dd7 0x29e248fc4c506a2)) (q (w 0xd9c634891f1672 0x1bac56f84c50f0a 0x14dc49a89db00c6 0x1bae262855b0dd6) (w 0x8fc5fa8257014d 0xf6c3c0491f848a 0x29c3828bf30796 0x1bac1b0893495bb))) (q (q (w 0xdf45328c168dd7 0x305a59cc6eb1637 0x2ce45f9ca6d0a12 0x1bac262855b18d2) (w 0x13bc01a86529673 0x13142ad8c170a12 0xd5c5d583990dd6 0x1bac2cf855b0f0a)) (q (w 0xa5462f4653898a 0xd841b2877f0d4a 0x131459c85910ca6 0x1a941b28bf28ca7) (w 0x162c2c68c69018e 0x1bac262855b0ca6 0x2ce65338c168ca7 0x2fce262855b0a6a)))) (q (q (q (w 0x13142ad8b390dd5 0x2eac58d83569673 0x1e142cf829914a2 0x3400384c50ab6) (w 0x10bc59c86eb0ca6 0x247a528c6eb098a 0x7ec0fe8add11f6 0x16460b89950ee6)) (q (w 0x7243be82090442 0x156c5468536923f 0x29442c88653000e 0xd6448f4995898a) (w 0x13bc0338adf1372 0x194c4ca8c170a12 0x156c26286eb17e6 0xd5c4c68a64923f))) (q (q (w 0x13bc0fd891f0a92 0x19c56f8c170a12 0x194c52887b5132a 0x13142ad87850dd6) (w 0x194e24785ee8a93 0x156c27b81ff182d 0x15262a483c7098a 0x1e32375cbab0aa5)) (q (w 0x247e223844d0baa 0x2656430844d17b5 0x114622684510e79 0x11443a3844f10d1) (w 0x213c22d873a88a3 0x294622d872a9373 0xa72546c26d0671 0x2c6e2c38add818e))))))))) (q (q (q (q (q (q (q (q (w 0x114622889b910b5 0x26e639c844f1079 0x2ce63a2844f10cd 0xa725f9c05f0499) (w 0xb1c1608c67817e 0x31ae2ae85f498d3 0x94a46cc22111b1 0x29c43c34bf397e6)) (q (w 0xf6c46882410792 0x1dcc382877d17ea 0x29c613d8c1691a3 0x1e2a636c5011271) (w 0x10743ea4c6f8a92 0x1f562ea89a10b9e 0x31c610181ff04a5 0xaaa639c50f1341))) (q (q (w 0x175422842ab82f6 0x75460a4c75888e 0x11b42e64c7789a6 0xd3c26c835509aa) (w 0xbd410e8bc098f3 0x157c2fa4c7b85e6 0xcec1ad8aaa98fb 0xc0e7435b899a)) (q (w 0x1ae435d863b0c6a 0xe26681ed09fe 0x11235dc319066d 0x110c09280350702) (w 0x1c140cd87808703 0xf6c3f4419b91a6 0x31fe13d8b9491a7 0x2e525d4cba90fe9)))) (q (q (q (w 0x62c3f64c8184f2 0x21c1ec8a269907 0x321e1ec84bc990b 0x11b2641cc830ee9) (w 0x2f8a644c34b06a2 0x12c44544be38842 0x1a8e2aa86a29153 0x2fea547c557151d)) (q (w 0x16845434bfb8336 0x1bbe00886ee950f 0x30a25d6c55f1759 0x157446c4c298aaa) (w 0x29e64c08a7891b3 0x2dca268c4d10dbd 0x117c20b46df832a 0x117e2ab8a3a882f))) (q (q (w 0x23e04780070121 0x1632048c8090f35 0x2b0a3cdc7b50b56 0x157c4b94a3b8056) (w 0xf1c2628a6a9587 0x2dce1dd83ee94d7 0x1c9a645c8f50971 0x1d6a646c84d07b6)) (q (w 0x932647c70307b6 0x2c7442e4c918456 0x15ca649c75d109e 0xb1a64ac4d509ae) (w 0x1bd44ec4c978056 0x14ec28d4c998d52 0x327600781b49937 0x327e2778aa30a29))))) (q (q (q (q (w 0x892650c3d90ef9 0x14c42978ca380ce 0x25646518ade994b 0x2bc657884fe9947) (w 0x20fa653c1fb18d1 0xb02654c71907ba 0x1bac2984cab83be 0x2f360088bcc8dd7)) (q (w 0x32b61368c0f001e 0x2c00780110dc5 0x307c27b4caf90f2 0x71c2c4848c983f) (w 0x32ce45b85ec9963 0x11b265ac3c300e9 0x2f41794cb7886e 0x1bde37b82f29973))) (q (q (w 0x2c4a65dc0f50585 0x12c42fa4cbd83b2 0x3c00881ba997f 0x6d2660c4d30016) (w 0x33160078cc38022 0x1fa2663c1d11829 0x18cc3334cc980f6 0x199e13683348c67)) (q (w 0xfca665c3fd14b1 0x12c43f54ccd9932 0x334606c8600999f 0x305a669c1410911) (w 0xbda66ac33904f2 0x33543824cd7828a 0x6543bc81790326 0x262c45e86a48327)))) (q (q (q (w 0x27642fc89dc99ab 0x156413b82508bf3 0x336e37782f699b3 0x1bba66ec55b0a65) (w 0xa4c1784cdf84f2 0x338e01982c699c3 0xa4c58980310585 0x339e37782c299cb)) (q (w 0x3f2674c03103ae 0x12c42224ceb8872 0x16962d285ea99db 0x10fc222837d13c5) (w 0x33be1be846e93c7 0x169a678c3b50911 0x169e61b85a516ae 0x2d5e2af836709e9))) (q (q (w 0x1742679c5250a9d 0x48a67ac5a30836 0xb464b4cf781e2 0xe141c185d4805b) (w 0x325e14985a8870b 0x1a9267cc2650e09 0x3dc1614cfb817a 0xb1c0ec86ee99fb)) (q (w 0x1b444ee4cff8586 0x340e0ec8c1e9a03 0xb1c08a843701f9 0x1bbc10181fb0baa) (w 0x10de1798335066e 0x1652682c1d9182d 0xb02478c4b911e2 0x2d9c2ea4d079a0a)))))) (q (q (q (q (q (w 0x2992685c50f1a13 0x1e34686c50916ce 0xa4c60b878b0b5a 0x16b43c64d0f8636) (w 0x341e6878d069a23 0x343e18c81930e95 0xbe42b985390bbd 0x1aa437a8c1704f6)) (q (w 0x126468783cf0976 0x1d2c18d878f0f02 0x343e6838c6d0632 0x341c6878c6d0aed) (w 0x31b62ab8c1704f6 0x343e3c585490f0d 0x14240c98a630ba9 0x276437d88f51272))) (q (q (w 0x317424c85490f0e 0xbe43c08c6d0f12 0xc6c3c783190e96 0x64e6838775182e) (w 0x148e2af85230451 0x276a531c4b106d1 0x1cb262ec06300ce 0x2c39f800f0022)) (q (w 0x10ac0ba472d8e7e 0x30ee2f98c3a98db 0xebc11b81f51215 0x26c19783310976) (w 0x184c33586a70132 0x18a444d844b0892 0x1ec1ed8a910dd2 0xde4224890a9a0f)))) (q (q (q (w 0x12ec1d7823703ea 0x26c1978331115a 0x184c33586a70132 0x1b9211bc6291136) (w 0x21b4008800f0016 0xebe0e882c686f3 0x242e008800b036d 0x44007800b0f49)) (q (w 0x15341f74d139086 0x173a68ac5730aee 0x345e19a85eb0ade 0x2c7a63fc2c118fd) (w 0x16d463f4d198a02 0x3c0058c0b036a 0x13642ce86ef0022 0x297e19a8a5f1a2e))) (q (q (w 0x302a58bc4f9162d 0x330437789570b6a 0x31fe2dd8bdb0022 0x6d463f82c11729) (w 0x3c37780110016 0x2e8263fc5bb17b6 0x28642bc88b50be6 0x17542f285e30b46)) (q (w 0x297c28781c50b9e 0x173a68bcc7f04f6 0x17cc4954d1b8b3a 0x2eec2ea8467137e) (w 0x178c50c8579070a 0x346c68b81c50b9e 0x9ec2878339034a 0x286652f831f18fe))))) (q (q (q (q (w 0xd5a4dec2131379 0x168c2bc838507d2 0x9ec0e28a5f0bc6 0x31fa2bccc7f0a1e) (w 0x15e650c857918ae 0x2c7a50cc5b51729 0xc6c1784a5f8aae 0x297e2808a5e98ff)) (q (w 0x1cea68bc2090499 0x1fca68ec0e901b6 0x1eb268fc7e30426 0x348600780110016) (w 0x1ccc3bb80dd1005 0x1cc406e87ea9a47 0x61c38c4d1d9a3a 0x3c00941838306))) (q (q (w 0x34864308d209a4b 0x302a4a0c9410481 0x23ec1e44c0b8022 0x155c27748fb8482) (w 0x12c41fe8bbc9a4f 0xdfc1c488a8977b 0xdec1c188a886ff 0x1ec426e88a88707)) (q (w 0x276c1bf8357166e 0xff425884871416 0x34ae04388b09a53 0x21c1e64d2d87e6) (w 0x8fc027822c9a5f 0x5fc3c0404f8486 0x34ce043883e9a63 0x98c1974d358f02)))) (q (q (q (w 0xb3c0c2832c9a6f 0xb94028821a9a73 0xf0c2a9421b85c6 0x34f60f684fe9a77) (w 0x256269fc0871305 0x192c2054d418a72 0x350e258884e8817 0x351613080791149)) (q (w 0x12c43c080e9109d 0x16d42db88589a8f 0x12e42c986449a93 0x13542e646458bba) (w 0x1c2c4114d4b89b2 0x14ec195470b93ae 0xbec16b81be93af 0x20f26a6c5ad0b62))) (q (q (w 0x6343bf4d4f87b2 0x354e40c884f1aa3 0x2b326aac4910d01 0xc345094d5785ba) (w 0x2c2e1ef8b0a9427 0x27626accab10dc1 0x9bc3d44d5b896a 0x124415384d09abb)) (q (w 0x27642ed832d092a 0x12443414d5f8a76 0x35642cd4d61892a 0x12ec2ed8491054e) (w 0x1b6436988f50dea 0x115c52042a78ac6 0x290624a8d5488af 0x1ada6aac57b18d1))))))) (q (q (q (q (q (q (w 0x7dc5784d599562 0x359606884049ac7 0x8fc120801d039d 0x2e5e1048b969acf) (w 0x12442be83e30cf1 0x27642ed89dd092a 0x19b433886f5131e 0xddc25e457d865e)) (q (w 0x15f21f1c3e30ac6 0x8bc2a1457d8a76 0x13bc6388c9e845f 0x19e6602883c8a87) (w 0x19e2638c1d10f51 0xcc60f4679871e 0xf644e44d6989ee 0x27741f184950922))) (q (q (w 0x1bd44c788f513b2 0xcbc33686710ce6 0x21c41e49c98a76 0x35b655183569ad7) (w 0x22b26b7c0d502e1 0x8bc6b34d71888e 0x1a0c34086410d96 0x13f427d8453075a)) (q (w 0x15ac2b484bd0976 0x19c4339898f11ea 0x114e2628d48845f 0x12f227dc4031375) (w 0x263c47a856b0b86 0x48227ec6710ce6 0x1acc2c846cb81e2 0x62c3bf46b3852a)))) (q (q (q (w 0x1804344835e9ae7 0x35d61c78c048d13 0x27646bbc4990eb9 0x5ca6bcc2f90632) (w 0x171c6454d7b810e 0x322e2ee87930df6 0x322c2e085bf15f1 0xb9c55c851e8b83)) (q (w 0x17da55cc65d0d82 0x14042e74af9826a 0x35f65a6883c9917 0x13145e9c1d517a5) (w 0x36063d48d7f8aba 0x1fac6a48855119a 0x13146bf879a9b07 0x3616097875c9aff))) (q (q (w 0x361e42b89691341 0x357a6c4cc8b10ad 0x23d436886f307c6 0x1b2436386c10cea) (w 0x6346c4853b0a36 0x16c44278209105a 0x1fac2c684c1119a 0x360c3bf88190602)) (q (w 0x1ea26afc57b1006 0x215c6c38d8984e2 0x356446b4d878abe 0xa2c28d82af0366) (w 0x19d430486c105c6 0x14ec2ed86fd0de6 0x357c2c988cd1b0e 0x175c3f587a710a2))))) (q (q (q (q (w 0x145c10488190602 0x35242bd88031b06 0x264c59a428b8fd6 0x114c5d587b506ae) (w 0x15743f58853119a 0x35243f547b590aa 0x29a23dac7b511af 0x1c5c2c983db1ae2)) (q (w 0x15dc29c82770bb6 0x2cd6280855f151e 0x176c29c8d89189d 0x22b42238a690b26) (w 0x22b259acb35079e 0xf642ed84f917be 0x2cd442b853b0dba 0x263c47a883d17bf))) (q (q (w 0x19b433886730dea 0x213c0c6832d119a 0x166a6acc77f0602 0x36242bb459b8dc2) (w 0x122a370c5010abe 0xf3c45a8a370252 0x111c59585830dc2 0x322c2ea848f0b3e)) (q (w 0x157c429850108be 0x111c6be4d5f831a 0x6342e785d109f2 0x6cc1ca8a1a9afb) (w 0x1adc3478a391616 0x99c558804d15e2 0xcbc0ba817107c6 0x22e4360898f11ea)))) (q (q (q (w 0x1bcc37c86fb0cea 0x35f42c985db0dfa 0xad46af88570a76 0x1e9c428884f031a) (w 0xb34168857b0602 0x1fac6ac89250596 0x35243da877f1032 0xa2e40187eb0516)) (q (w 0x2dfa168c18d109d 0x1a3e0b982e700ee 0x1ea23dac5590be9 0x67c19c492584da) (w 0x2dfe0d083389617 0x8ac5d64d598e2e 0x1ea46bf81d50457 0x31f42eb89250be6))) (q (q (w 0xf9c2fc428b8516 0x2c2e4928b0a9abf 0x1cea145c28b11ad 0x6040c3875d1616) (w 0x5de48281769afb 0x114c3754d7f85ce 0x175c5ef8b3510aa 0x2cd6466883d0abe)) (q (w 0x13b26c1c0e50bed 0x11a41bd85cd0b0a 0x313c28083bb07de 0x2de41e34d87943e) (w 0x28a442a832f09f2 0x361c42b8b8104d6 0x17d441e807b07b6 0x213c1808853119a)))))) (q (q (q (q (q (w 0x82412743c78e2e 0xaf417180770392 0x195432e855f02ea 0xb3c69c866b1136) (w 0xc043f5873b1a3a 0x1bd459a87ea849f 0x23d4338898f0cda 0x197417182090ce6)) (q (w 0xc0412b832f0cd6 0x213c401828b0512 0x11a450b8356857b 0x195650f83e907d6) (w 0x15a41048d4110a9 0x263c47a82e317be 0x19c4339865d0dea 0xc04197866b0cda))) (q (q (w 0x35d429b4b3587b2 0x2154128845300ee 0x23d41718bdf0412 0x19744ad86f5131e) (w 0x19ac33686710ce6 0x2f7c10d4b798602 0x240c37a898f0d4e 0x8ec31286291136)) (q (w 0x20c2fb421b8602 0x5c40ba8133026a 0xad42fe86430436 0x9a45bc832d0596) (w 0x195442b8b3504ce 0xf1c46685f5107a 0x1e9c4298851105a 0x1dfc18082890fd6)))) (q (q (q (w 0x200c15e828b0abe 0xb4442788190efe 0x93a10dc77f1032 0x86c39d8185057a) (w 0x206414582891006 0x86e3f58d490efe 0x2c400d83731229 0x17741d5804b0822)) (q (w 0x5cc0b884b90976 0x23d4379815702aa 0x198c32e86210c0e 0xc24097849905ca) (w 0x8245d687a88037 0x237c312890305c6 0x1fac41e892500f6 0x6c3ae8b0b0e76))) (q (q (w 0x20b442887a71afa 0xa2c144821b0efe 0x9cc5bf404b9006 0xbe449283348163) (w 0x1d7405887170096 0xa2c1448d7d0036 0x20b442887a71006 0x12e427877f0436)) (q (w 0x194a058c5051851 0x23d42b484bb0a72 0x5563388673131e 0x346a0abc4710b1d) (w 0x151c627421b8a02 0x143c23485d4849f 0x4bc172428b8a9a 0xb462848d1a857b))))) (q (q (q (q (w 0x235c46683ab8f52 0x11a2025c04b10ba 0xf1e2ce85d1094a 0x85a208c06111e5) (w 0x16742f6420f841e 0xc042be89d6842f 0xf3c547457d84c6 0x111c2ed88ad0a72)) (q (w 0x25a464585d50b26 0xadc171462190ae 0x114c3758209047e 0x15842be88550ab6) (w 0x1b0437a88f50c42 0x19b433988ab0cba 0x20b412b8b3d0cd6 0xc043e887eb10a2))) (q (q (w 0x20643bf818d10ba 0x313c2ab87d48c87 0x194e429885712d2 0x82441e80871359) (w 0x164c2ed853912b2 0x15f442a8453085e 0x19b46a486c10dea 0x194c1318b3d0cd6)) (q (w 0x213c0c688cd0c86 0x1f443f58851105a 0x1dfc42e88190602 0x5d22bec04b1006) (w 0xf2441e46438562 0x5d456f84b5071e 0x176c2ee82b90a72 0x1bd4303869705c6)))) (q (q (q (w 0x235e324864d1206 0x13bc492c5090f51 0x114c46b82450392 0x10bc2c98d6b0ab6) (w 0x12c3e8880308a6 0x176a46bc7eb10ba 0x194a4acc32b1412 0x256429d885704fe)) (q (w 0xae40ba818b0e2e 0x1bd430382e30512 0x192432689030d86 0x275c32942b990ba) (w 0x198435b86c50366 0xadc6bf82e3170e 0x91412b81cd0576 0x1e9c41682b90482))) (q (q (w 0x21546b5857b10ba 0x200c02587d111ae 0x299215cc7eb0afa 0x4cc57c46c59656) (w 0x235c0bb82e891af 0xaec15b81cb0bfa 0x288c39d4959839a 0x914326860711be)) (q (w 0x1e9c428882d12b2 0xc1c17c87eb0fa2 0x35ac184875d060a 0x217402587d10572) (w 0x267215cc57d1006 0x2eac1ab85071326 0x114c217855b0b3e 0xae4104821310aa)))))))) (q (q (q (q (q (q (q (w 0x1f443f5880310a6 0x23346a4884f0096 0x360a025c77f0fd6 0x72c14642b981c2) (w 0x72e1058211039a 0x14d20e6c2650bf1 0x12a410b420b898a 0xa3612b82428423)) (q (w 0x352446683ab0095 0x31c14c404b8fd6 0x30bc6198216860f 0xdd427f43ab8416) (w 0x8c411c85690aca 0x151c2aa857486eb 0x13142d08d6c885f 0x34743bf44538ab6))) (q (q (w 0x30b40e384f28a6b 0x15f646182408aab 0x235c12b8209171d 0x2f9c00a8c3b1586) (w 0x200c3d3882d183e 0x235e2af804b03be 0x5c40ba8083170d 0x123c208848a92b3)) (q (w 0x4a45c38ac3002a 0x162447182e50412 0x3541648289052a 0x358449788d712b2) (w 0x124463e883d08ae 0x23d42e081df092a 0x19ac339889b0cba 0x2144416818d065a)))) (q (q (q (w 0x200c180884f0f4e 0x10463bf804b10b6 0x9141e68213072d 0x2e1c34580210046) (w 0x5d46b0892f026a 0x20f4043845702e6 0x23d42e084950922 0x19cc44d88ab12b6)) (q (w 0x20b40c6832d0cd6 0xc0442787a710a2 0x10443e8885b1006 0x21621cbc77f10ba) (w 0x216c1cb84118b5a 0x1a2e2628c1e872f 0x122c03380611585 0x2f0460f813f0b12))) (q (q (w 0x77c5e48cab01e2 0x170424784990eba 0x200c1808c7d0be6 0x12c42d82dd0e76) (w 0x235e427877f031a 0x2cf422b8a411725 0x1ea222bc66b0d4e 0x5d406a82c703b2)) (q (w 0x20f404384571136 0x63446b87d10b82 0x1e9c428882d0efe 0x200c42e8301109e) (w 0x12c42d839705ae 0x21642d6885a85af 0x2f7216bc2d7072f 0x28e425e859309f2))))) (q (q (q (q (w 0x1bd44c788f50bb6 0xf6433686710ce6 0x1c5c13b857488af 0x215c1e783db0a72) (w 0x1bd41f984bb0bbe 0x170633988f50cda 0x15dc46bc50f0f51 0x235c2ea48e3879e)) (q (w 0x362447184bd088e 0x30fa46bc67311ea 0x18da4acc8d90c56 0x15ac1bb86378692) (w 0x14e4223895904ae 0x215c1ec8457097a 0xab4428882d11ae 0x19c44c7857b0b76))) (q (q (w 0x124424a867311ea 0xb0a46bc5f30b82 0x1c5c58d807b152e 0x15d41d883e90916) (w 0x14342ed83570a72 0x17442ea85930b3e 0x4a447184bd088e 0x12c4298d890d1e)) (q (w 0x1bd4335865d1136 0x123c33988f50cda 0x115a286c8030b82 0x215428688570a76) (w 0xc04196850d91ae 0x12c16b880310ba 0x17cc41e884f031a 0x143402545c198fa)))) (q (q (q (w 0x1584329450d8be6 0x143459e82570d1f 0xc0416b883d18fa 0x200c427818d10ba) (w 0x18d434f845c91af 0x23640ef8c3e8d3f 0x175427c82a70a72 0x1e9c42884bd088e)) (q (w 0x1704025857b0b76 0x31f42868b3d04ae 0x63442e830105ae 0x235c42b83d91006) (w 0x30fa471c83d109e 0x176a46cc8d918e2 0x14e451c8959962e 0x1aa44c786f511b2))) (q (q (w 0x2cf412b88e30d56 0xc0441e8c7d0a1a 0x200c427818d10ba 0x12c16b88d710ae) (w 0x111c2c98ba291b3 0xa9c27c85d50b9e 0xf6446c88550a76 0x143459e88d710ae)) (q (w 0x214441e8c7d0b82 0x200c42e83010f4e 0x6342bd82d70b76 0x1472153c84f0efe) (w 0x84c29d828f1392 0x98c197866b0d82 0xfa4630450d8602 0x19e40f983f28b83)))))) (q (q (q (q (q (w 0x226c4ad88f502e6 0x98c197866b0ce6 0x20f404387c110ae 0x1dfc0c682a70fa2) (w 0x200c427885d0602 0x22ac3d0824283e7 0xcbc477866b01aa 0x20f404382570f43)) (q (w 0x1dfc0c682a70fa2 0x12c427885d0602 0x1a3c16b48d79006 0x19e4299468f91ae) (w 0x82442a895b0a72 0x26b445f866b08ae 0x215c13183d9065e 0x21c0f985f30d1e))) (q (q (w 0x63415387d1107a 0x2174180884f0efe 0xb8a0f9c2d71006 0x9f43d442a78426) (w 0x95c4d6807d0e2e 0xb8c05b8aba88af 0x23d4310467985ce 0xcbc33686730dea)) (q (w 0x2174180884f04ae 0x31a2310c2d71006 0x12c3e881f303be 0x2fcc61e8bc083e7) (w 0x1a3e0ef8bc90582 0x194c3bf86211031 0x1e8216bc81905ae 0x200c42e83011ad6)))) (q (q (q (w 0x7cc16b82630096 0x194a0f9c77f1032 0x35440f942d784ae 0x30fa0f9c84f1032) (w 0x3624347462197e6 0x2d6a46bc8570096 0x13f419885c50b8e 0x95c6ae871707ce)) (q (w 0x2064025885b0d1e 0x13f63e888d7109e 0x20f419883d902a9 0x85c1c484aa91b3) (w 0x31a2471c6391a36 0x267602581df1b02 0x1c5a4e4c44713d9 0x357422384f916b6))) (q (q (w 0x282612b86391a36 0x1a3c50481c71ad1 0x13f44ce81df1792 0x213c02587d111ae) (w 0x214c45b44fd83e6 0x10442a38ca291af 0x7cc27e885b0476 0x22ac6a7822e933b)) (q (w 0xab4428882d0cd6 0x114a117c5170096 0x12ac2f785ed0a96 0xcbc17c82ff0eba) (w 0x1ea40ec8aa3045e 0x98c2eb880310a6 0x215c42d804b098a 0x2064427899d0822))))) (q (q (q (q (w 0x8be42d84fd03e6 0x23d425e87510655 0x19ac33985c70d82 0x1512229c32f037e) (w 0x1b0c195851f0752 0x1b3431e8d670c92 0x114c17e86030c5e 0x14140ec84ef0982)) (q (w 0x20b46a687a903ce 0x213c15687a710a2 0x200c109885b0bae 0xea62bd85610096) (w 0x19ac16d865d0cf1 0x114e109832f037e 0xea642d83a90821 0x28441b4803d040d))) (q (q (w 0x14140ec857709ea 0x140c1f58576807b 0xf601e87a887d7 0x95c13087170096) (w 0x15921d4c8550752 0x114c0df853f0b8a 0xcbc33885ad131e 0x2e942f741bf84c6)) (q (w 0xcac19885390b8e 0x22ac36188f50cd6 0x6cc6b386490c9a 0x180c31786b70c7a) (w 0x552229c57b0426 0xb6c46c453f9a9e 0xbf417c826308a6 0x216c42b81bf05f6)))) (q (q (q (w 0x1e9c401804b055a 0xea4208882d10a2 0x206442d822f10aa 0x6fe27e81f3109e) (w 0x8242ea88b50a65 0x214c41e82f908ae 0x8bc1c28c40845f 0x239461487cf0b46)) (q (w 0x8be28088530a8e 0x18040e3857b0cfd 0x72400e80b709de 0xa3c11f82e705c6) (w 0x26b433588ab0cba 0x1c5a1d4c213065e 0xea412b8261007a 0xab440187a7105a))) (q (q (w 0x215402585010b76 0x71c53387a8807b 0x84617f875d0422 0x200c117803d05f2) (w 0x14e4537403d8096 0x13e44868565091e 0x8be31c8d1b088e 0x29942238d4f0979)) (q (w 0x19cc47a823b0506 0x215c13182f9065e 0x213c0f984fd007a 0x1c5a141c1bf1032) (w 0x27444fd846d0082 0x13d4103844713ea 0x213c28481d914ca 0x19cc47a82830f52))))))) (q (q (q (q (q (q (w 0x215c13182f9065e 0x20640f984fd007a 0x1592141c04b037e 0xa0c29c85e313e2) (w 0xbe41978671131e 0x6fc01e885704c6 0xa0e40c84fd03e6 0x13d2229c53f109d)) (q (w 0x764532845786fa 0x17bc46b87a90a0e 0x115c236453f8096 0x1ea42d1846903b2) (w 0x115e42985cf0baa 0x141c1ab84ab1399 0x1d7429f854b08ae 0x214c229832f05fe))) (q (q (w 0x98c141804b1006 0x7cc0df803d10ae 0xe52141c4fd1032 0x15ac28f853d07b2) (w 0x19ec27c85810aca 0x17fc002868d0752 0xb9c171801d016e 0x1b04147898f047e)) (q (w 0x19ac33888ab0cba 0x20b417c832f135a 0x12c2dd82ad0f4e 0x200c42a821304c6) (w 0x22ac32e8bec803b 0x84c131832f0cd6 0x844025880310aa 0x12c01e8857003a)))) (q (q (q (w 0x175200ec803109e 0xf8c6b1403d9656 0x19ac36883310aca 0x84632688ab11ea) (w 0xa3e11f81c918d1 0xa0c00e42118422 0x7cc40c84fd037e 0x141c23585d4803b)) (q (w 0x213c6a8801c837f 0x157c3e8401d9032 0x200c5fe88ce8507 0x98c1ec85c91156) (w 0xa0c2ab8857107a 0x213c2ad885510b6 0xe562af801c8507 0xddc29e84091229))) (q (q (w 0x15a41f984bd016e 0x23d417182e70ad6 0x204042865d131e 0x26b433586710ce6) (w 0x20f413183d9065e 0x20b417c855710ae 0x1f4410987a710a2 0x156c42a8803072a)) (q (w 0x20640c884f003a 0x16ec2f785390421 0x248c147408584c6 0x21424783f30d62) (w 0xbfc17d875d11c6 0xf640aa832f05fa 0x155c42b883d04c6 0xe543e882130102))))) (q (q (q (q (w 0x21442ad88550506 0x12c40187a710a6 0x740f98819109e 0x7640c884f1aa2) (w 0xb1a040c1d118d1 0x2160ba81c901aa 0x2de2d18521160d 0x84c467865f05cd)) (q (w 0x8463ea857283e7 0xa0e2d785b31119 0x12f2147c3db1095 0x1ec42543959162) (w 0x77432386ee8753 0x35416182c7075e 0x8f2229c98b02ea 0xbd416382090392))) (q (q (w 0x5d417c812901aa 0x248c45c832f02e6 0x20c4002423d8cea 0x4dc66d861d0f5e) (w 0x38c024821d075e 0x5d422980d501ce 0x5040a482e102e6 0x336c10e87a488af)) (q (w 0x210c31081d103ba 0x226c35384bd07b6 0x115e0a0898b08ae 0x34c27ec2610479) (w 0x1ec25e84570d62 0x209c3c6884b07b6 0x77431044578b5e 0x14fe10e8b0283bb)))) (q (q (q (w 0xf6c42382711a25 0x1e922a2c9fb097a 0x14fc66a845300f6 0x952229c8bd1316) (w 0xebc10e80d5149e 0x306c3bc879f03f6 0x22e422982f9065e 0x262c2a286b10cea)) (q (w 0x23ba229c8bd04ae 0xebc12a80d500ee 0x14fc66d82f903f6 0x212a1d7c21d027a) (w 0x12f41ed853f8b5e 0x95c03c823d0d62 0x114c212893501a6 0x16bc413445388ae))) (q (q (w 0x336a229c45308af 0x1b8c0e8821d027a 0xf2a0eec1dd0c42 0x212c1ed8545884e) (w 0x98403c823d0d32 0x1e344ca81dd01a6 0xebc37141dd889a 0xebe12b898b117a)) (q (w 0xf6c1e5835909e9 0xa04425820303f6 0x34c03c823d0d32 0x1e340ee8257075e) (w 0x114c2268995104e 0x5e40d488cb1316 0xebe2d7872483bb 0x113414741dd83ba)))))) (q (q (q (q (q (w 0xbca147c4b90976 0x187409b4453864e 0x21c4254005800a 0x7443778cd6826f) (w 0x158610e808904aa 0x1aba2e4c7630dae 0x16540ef8b1317e6 0x12e412b86a90dea)) (q (w 0x172424c83130dbe 0x241a2cac8bd1316 0x11342ca887d0ac2 0x2aca2b0c8bd1316) (w 0xb0c17b889b01aa 0x95c19786ef0cd6 0x22412a825103a2 0x1e343718313043a))) (q (q (w 0x158443c88910ed6 0x9122b0c98b117a 0x8242cac1751186 0xb0c17b81c901aa) (w 0xc9c17a45c98582 0x1722323c2230c3b 0x34c1418293026e 0x6742d7878d0ac2)) (q (w 0x2934053456182f2 0xf3c02e80570cd6 0x5c457f86e31136 0x5e406a811301e2) (w 0x1b8a32fc1290f1a 0x197c163814503c6 0x1dac24c83130ac2 0x262c0ce85af1122)))) (q (q (q (w 0x7760ee88cb08ae 0x72413080791305 0xb0c160894501aa 0xbdc69084c31316) (w 0x197e44e81728ac3 0x3c44a28d330b91 0x19fe4c582f70586 0x1ade07881450f59)) (q (w 0x24b2366c98b0586 0x1fd20eec42503ba 0x1c323a8cb950a1e 0x1bd432247af91a6) (w 0x191644d86a70c4a 0x21123e7c50f0aed 0x34c10f871f00f6 0x31b41e547d197ea))) (q (q (w 0x1ac435388b912b6 0x10a4213896e8fab 0x1ec44ec7d5097a 0x1ebe38687af0fd2) (w 0x16dc3ba88bd8b6e 0xc5a461c19d02f2 0x2f2406943178c66 0x5cc0b8807901aa)) (q (w 0x1cbc35746338252 0x7fc37748d38b66 0x173c08a88d7858e 0x2a46cc9890ba2) (w 0x1640b548e58986 0x2fd4477405985ea 0x35412680d313aa 0x7fc101850f058e))))) (q (q (q (q (w 0x16417c82eb0dde 0x3442ea88e50372 0xa4c46c8c9716ca 0x262c4c4819d02f2) (w 0x7fc00781b680b3 0xb0408a80f10baa 0x50402c82f70586 0x230c0ee898b1312)) (q (w 0x25be1498c4c922b 0x45460b81ff0ba9 0x24544b782c30582 0x23ba461c1dd1186) (w 0x16cc3fb491580f2 0xc4c3ad49958b6e 0x1fd43a88210933b 0x8424e6c25704c6))) (q (q (w 0x25842ea49d18a1e 0x27d625c83f3088e 0x2e2c0f782670cb1 0x19d437a8a15065e) (w 0x1fd41f986b10d52 0x1fbc2dd87e908be 0x1d4c18984990f2a 0x5e450ac5b71413)) (q (w 0x293646181dd0202 0x293e2c9844716d1 0x1d2a54bc5cf0baa 0x29344934abb8932) (w 0x2b7e67288d2949b 0x234a57cc98b0dae 0x5c406a82c30526 0x1264094898b0c8a)))) (w 0x2be60a28af90626 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,36271648783038509220282407),(2,163425615864559321056148537350),(5,15302197383),(7,15302197387),(8,15302197395),(9,657604719695413264),(12,3925385817382702699704222881551757502893400078),(13,20771215915279992755492794126762762269),(14,117660630597718),(15,100957333602311148436799560),(22,12282093703),(30,1121527164670066902),(37,117660227911766),(39,3367548648892260790728930442054176270729756678),(44,23021427554724308896170395758455688204742753263647),(64,1089973376687399081),(66,10552361790336296804366),(69,8781442908838572466311),(71,11678122127),(72,12483625018),(88,1139543212647907497),(91,42041886293353041827052630464945422550),(92,7969948290934929301640),(93,116560246309013),(105,1425454),(155,1116958681439920143),(156,76472675500278829288685715),(170,794833976715789493584905240608),(171,1099011914708263090),(187,1418650926796947470),(193,79167052046361),(200,11806208973588706598929),(201,106115557187614),(205,9664208929),(213,80273610948643),(217,23757471843),(218,91819019944070),(219,94018043199622),(220,98416089710726),(221,124804368777350),(223,16711753881),(224,14905419600110310195234),(225,92918531571846),(227,16242262243),(229,2028404386284037923464322595741730),(230,309519165923766788923020664849),(231,1324087979945549830),(233,8781442908838773792903),(238,5111781310319020875172311242842199),(242,819750800968704134),(249,32340979549718945017839630),(261,1139547611231772854),(263,17780452848009533727295386665674227718),(264,76171514199768713014313136),(267,1139547611231649980),(268,1094478076094898330),(269,139104933011697),(274,102266259726474),(275,128655344124075),(276,128654538793098),(277,71939720181063231424766118),(278,16616688737389691836617105506075492358),(279,61149619872303440003254394609966907424),(281,212523165492200682788326650029407069528578917757329434),(283,214768032062890090241803503869556212477074084810858510),(286,8782746403266620566089461848596494),(295,1139547611097555120),(321,16644980823),(325,76473745654671820283256985),(326,1360184397399375886),(327,106394622148047674540294161),(332,102266796662930),(333,133053122240658),(334,133053390676114),(338,819708462857895969),(339,11585037196439035723823),(341,10551785325185745502233),(348,117570471175457090184601610),(350,11584825526706189361181),(354,125359158263965),(360,139104933011625),(361,9150449786876590481433),(363,9298280527112090337329),(387,116010960470195),(395,2515266397298923014271456770277404),(405,13355929156955920621615),(420,14794739153262386675778),(429,297137346941367964621597106216),(430,16617114724944771795730637837180223498),(431,1468220762355195910),(442,111234457600773036735569960),(444,15704850538),(447,133606300901577),(448,4503229787093603780879239726940304),(449,133605092892873),(450,16711819465),(458,29319698112917294823948302),(459,136355683942486),(468,1116958680366063631),(469,9335174031211018813622),(471,136349106233360),(483,9335174031210213777561),(497,111234162421339913628229664),(501,1085498365570318481),(504,16107839632),(505,12987016787981905813536),(517,1914123853098246158),(520,133055269249110),(523,1121514519010926745),(535,1139543212648169648),(536,9335174031210213744855),(539,41376846310374734253881708647967506566),(544,874060931337305936670510252112),(552,136353804386393),(553,9298023807094353002650),(555,136352327458880),(559,616566981956874076480680198176),(560,1026940026482163865),(564,1121521666105114777),(574,134156727894231),(590,247617025508219547944967749660),(591,307039356319737415769300418588),(597,1139536064882999453),(603,999917328870719511),(607,2535581007247682056356713288040480),(609,100616656593031),(611,136355885244595),(613,136355885326525),(616,297140974714950986839901093940),(625,136905372663977),(637,1094496770007195795),(638,8782746403266620561577615816794126),(639,1621361843598065704),(646,20771479611373918284407259527203119136),(650,1117024664621220008),(657,131407545720970),(658,130307027779789),(666,963870386016665623),(671,16643711054),(673,74962256325243357290086542),(674,12322825909438941618190),(676,16309379102),(679,131957302051020),(680,76171514199766513722564816),(681,138554573168844),(682,133056477839526),(688,31074416523183080059600681323978809361),(694,15906709713),(700,139104932995265),(702,1292559484488859662),(714,14206428078128464511811598),(717,15053083660431359901748),(722,1139547061408858300),(723,9335169527061636006076),(724,138554908754132),(725,138555110105300),(732,1751966233395904566),(734,14352192925980401221638),(736,1085492868750647441),(740,463044889616714062520901689358),(763,14351864145614343323654),(764,37783101309053563100954672),(765,14499438098204019736582),(766,14315123789751604543522),(767,14942159955973048975366),(768,15089733908562725388294),(769,15089887040847405711394),(770,3023169),(771,3514655),(772,3547451),(773,1860013037537509390),(775,3285257),(776,3350793),(777,3481873),(778,3514641),(779,3186967),(780,3449113),(781,3547417),(782,9298023807093816131738),(783,3416349),(784,8781654582419776725158),(785,1022595298862544476828044877838),(789,16711876775),(790,1950141653927059470),(791,14499591230488700059682),(792,1121518367435989142),(793,10552361854107971215377),(794,14499591248083033849922),(795,2434171432993476226266909538533430),(796,139104933011672),(797,3186983),(800,3350823),(801,86440299278989811010232334),(802,86749614598901636551639072),(803,76170997470230224758325387),(805,3481903),(807,1364652816480206896),(808,282280554095039643588122443794),(809,9298280527116385517654),(810,616567590700018552472530526353),(812,2434136757675242939008448914014232),(814,3383611),(815,1445673074652561422),(818,309519165923766777377276010522),(819,106115489980585),(820,80273610948675),(826,3547457),(827,14647165200672710262850),(828,52174511276858908223245567086349860904),(829,1819520227806462006),(830,3318087),(831,463044889616714120799312936991),(832,14942313105852063088706),(833,15052993570294320398402),(835,80273610948709),(836,212947450041573385342862573574),(837,8966189605741135184006),(839,130854166069423),(840,3023183),(842,3481935),(843,3514703),(845,2892119),(847,2434136767347830231678982132613144),(849,132506923581645),(850,80273610948638),(854,3023201),(855,1089951383434608754),(857,133605830877331),(859,56524034273456956629991520),(861,106115422748829),(863,1121521666105204940),(864,3383659),(865,3416427),(866,9187550532977188061353),(869,7969817686545534189703),(870,6899906540166119104608),(871,1080944184179867760),(874,1139544862318485724),(875,702641815480746012),(878,111225787599529900205940815),(879,4612122915974116933661),(880,9187564033879257243734),(881,1116972981198831736),(882,1053922586415644778),(883,26296350451642499535708185),(884,3579064710499651502097),(885,9298240007917839073450),(886,1418702609883955260),(887,15302287528),(888,11806208973589243494429),(890,3416445),(891,8633923006042299809963),(895,94905289007684416478355482),(900,8633918497494601515146),(901,8855301942176215605295),(918,11275534360),(919,12282175623),(935,1053958323832209555),(936,1121524412534620214),(952,34156139261156903793066016),(968,1121529913650372809),(969,37783211921949166198521888),(971,819735405792378934),(973,1135043461848514738),(975,864771402066083904),(976,453105701636843405805099409422),(978,80273610948686),(980,14362673238),(982,80273610948704),(983,55011437891655852034883615),(984,133605831188693),(985,1414228693312036890),(986,16175055023),(988,24181431311140196295327758),(990,23879015370781403396653070),(992,1974494),(994,16912810108),(996,1058466872805515403),(999,9187564047073396785321),(1000,6899852478275603652623),(1001,819738705199775883),(1002,106690913674791253176475662),(1003,139104932790485),(1004,626472924366164552817562976456),(1005,8296213655892576140887563882962958),(1007,65289816484907333759189128),(1008,34156139337730741036646417),(1097,783705507583754289),(1098,12322934001327489499206),(1099,125359158403281),(1100,11142049619144025038865),(1101,3383583),(1102,29319661219454985995280398),(1103,1445673074652561430),(1104,1445681871819456550),(1105,1117024659184681049),(1106,19647110820264355939139598),(1107,8892402627796627103889),(1108,133605160050886),(1109,3383599),(1110,12986944725439260139551),(1111,2892063),(1112,1589788262728384526),(1113,74962256325244460224684230),(1114,1026940026280878283),(1115,139103523545288),(1116,3547423),(1117,1058448728514674830),(1118,6715263414508770820127),(1119,309519165923712734181814820878),(1120,11806425149669892284448),(1121,2810217880884860237293549267878609263992168513),(1122,8855139778499468304443),(1123,12282380311),(1124,1504313881341321230),(1125,16644489303),(1126,16644751542),(1127,11142315338119512449038),(1128,55501394701051332684372751736346378270),(1129,8929048374529670332503),(1130,1094477525801844870),(1131,1049464069785280662),(1132,9187577527633762853017),(1133,999917878961823894),(1134,1364608281359892494),(1135,10551974489564368805902),(1136,19647258443765338347929626),(1137,9335174031210213507229),(1138,125356607742087),(1139,1071984269831102639),(1140,68311392898444385069744174),(1141,136904768675993),(1142,1139547611231568050),(1143,19647258394216945615552526),(1144,309521584070576447957808676896),(1145,963850593868234838),(1146,3514721),(1147,2892097),(1148,132504104542368),(1149,24181431311148993462222862),(1150,1292586425543950368),(1151,3121473),(1152,86322065752122),(1153,3416379),(1154,2580767),(1155,1134987379708313724),(1156,1135013221453004956),(1157,125355802558602),(1158,29319845722916825407553568),(1159,19647258394225192422604814),(1160,16980418780),(1161,138555109851260),(1162,160950340765492773027376709649),(1163,16644489294),(1164,963870386218524806),(1165,105565330792512),(1166,117660630564928),(1167,1044888445837303838),(1168,14362787870),(1169,3547439),(1170,136904835776598),(1171,138550679928919),(1172,100617260753046),(1173,9335079444071958790344),(1174,16644751456),(1175,14315123807345938333762),(1176,16980418748),(1177,136353804664890),(1178,16644751390),(1179,16643448862),(1180,16644489246),(1181,1026926830194925743),(1182,16309330098),(1183,103366643826827),(1184,1589797059895312398),(1185,1589797059895279630),(1186,6899852479376994861102),(1187,999917878961684627),(1188,824241204979908742),(1189,8781708627814328426662),(1190,136355683762240),(1191,136352328237120),(1192,16644489312),(1193,133055269830720),(1194,16712007769),(1195,1139547611231699122),(1196,14020646961053199835196),(1197,3383631),(1198,34155733468823776722681870),(1199,1589814654229069838),(1200,1135044010932404336),(1201,1139547611231748312),(1202,2744607),(1203,24181431293125797785845777),(1204,1121524414682103894),(1205,9335137999662871871633),(1206,16644874454),(1207,842273747645423646),(1208,127556637876399),(1209,1071957328373563534),(1210,1134992872366907451),(1211,8929061886975671803965),(1212,614054529363309102598229131288),(1213,783706608773414958),(1214,1914073827399745550),(1215,7563885732483294199948),(1216,16309330130),(1217,14508844000472858901004302),(1218,8892402614600339890343),(1219,8781519474430888452238),(1220,2040037),(1221,102816619372691),(1222,1085498366644265136),(1223,3481969),(1224,1914091971019407408),(1225,133606435135689),(1226,16241836119),(1227,11806208971939372072977),(1228,842261651407437968),(1229,6494024117452704669832),(1230,702630266581557309),(1231,1026938926702100680),(1232,9298244511517399384240),(1233,76171219038350535755956428),(1234,2028404384168011861222355525255174),(1235,2170465435547780508135207559380998),(1236,11142315338119445266446),(1237,977373487780929670),(1238,19647258394225192691040270),(1239,1116976274834137143),(1240,1135013221453136028),(1241,9150422825756194070571),(1242,14020088509751603503133),(1243,1071985919098314891),(1244,963853889651286094),(1245,999920077649698963),(1246,32644945066126123295170586),(1247,1103514963975757970),(1248,139102986403949),(1249,132506990543049),(1250,8412715207792929251482),(1251,131947905556497),(1252,16710967385),(1253,1139544860908855483),(1254,5111783786199283868270524472107055),(1255,1657454966879428688),(1256,76171514199768712745451689),(1257,71939646493174924548374592),(1258,1080959577744744497),(1259,109412398870107956040917039),(1260,14020088508102268911676),(1261,133605092835482),(1262,13577366650333239574576),(1263,7084252354570109820987),(1264,999917328870465671),(1265,68916963067816319242567830),(1266,130307833028746),(1267,1053964373361049804),(1268,7084387452663326171179),(1269,7969754636150751019153),(1270,16711876713),(1271,1094477526070509718),(1272,16712106089),(1273,1094477526070542490),(1274,871585959170580483560629198880),(1275,1121530462131003561),(1276,119311374540934),(1277,12987016787981636993041),(1278,1099011914909311159),(1279,1094496769738989718),(1280,8296213655892576140887563882840074),(1281,1094498969164882074),(1282,999917328870744214),(1283,4503214927883643511930915215630358),(1284,5050770648636284901856795659862040),(1285,122059885224090),(1286,10551929440923711389721),(1287,1094498968359362743),(1288,130855911104678),(1289,123617277192009961460531234),(1290,5050770648636284901868891025965080),(1291,1121529914053034197),(1292,12215189619),(1293,13356005721448725102666),(1294,1121528814340014256),(1295,1121528813333381296),(1296,12986944727638752886807),(1297,106115489833113),(1298,1292586425275514912),(1299,29319698112917294823981070),(1300,309519165813032273038830600224),(1301,10551803340134145040406),(1302,1139541563380875469),(1303,1071985919098437771),(1304,1914091971287842864),(1305,29319698112943136233275424),(1306,102815746965565),(1307,29319698112917294823981078),(1308,13577312604388730871887),(1309,999917328870269063),(1310,1085498367248097449),(1311,139101174235293),(1312,122408351372412926619615298),(1313,106114214789265),(1314,106115422724249),(1315,139101174210713),(1316,1589788262728417294),(1317,1103515514603757734),(1318,2810217880884860237293550042659874758302818369),(1319,74054712901327310658183185),(1320,684613670324084766),(1321,10551929453568162258970),(1322,1589788262728417302),(1323,37782510927659966457446429),(1324,999917878962176135),(1325,34156139369260889183813712),(1326,1089974476467519658),(1327,9187564040474582171816),(1328,13577312604388260962352),(1329,122608969900166),(1330,16711876777),(1331,1121527164267061417),(1332,136905574195416),(1333,8966189605742343536840),(1334,1071984269831356616),(1335,1139547611231781084),(1336,132504104607774),(1337,118209782268039),(1338,9335174031210750705864),(1339,1925342),(1340,9298276039463033012434),(1341,1508759207657734176),(1342,29319845686895725909377038),(1343,240188175867049786649616834577),(1344,29319698112943135964528654),(1345,136905573965977),(1346,999914579554689163),(1347,139104530301141),(1348,869297544366366874),(1349,1418702609883824188),(1350,106114617516192),(1351,136905372827856),(1352,10551893412126692425745),(1353,96718234826095207838384153),(1354,12282380423),(1355,75264192123264151119437841),(1356,130857454583847),(1357,34155069322960886986653713),(1358,1139540462862344379),(1359,73450877460088965743984778),(1360,999917328870326407),(1361,130857051955366),(1362,999917878962077719),(1363,842273746773524627),(1364,8781442908838840983698),(1365,297137347420983308888509530152),(1366,11806479192865622130720),(1367,8855306445777454497936),(1368,123616834470152191827386402),(1369,1288114707726852118),(1370,10551929453568162258958),(1371,122060556288027),(1372,1022605575949762050458300932138),(1373,702630267856855070),(1374,16711876725),(1375,34155991687204313848217632),(1376,14161469587),(1377,100617059385486),(1378,9335169527061703000269),(1379,29319845722916825407553565),(1380,16617053865335653605904364094353457167),(1381,8597155608787634299030),(1382,11806353092076122865689),(1383,14020088509751939129436),(1384,1085498367248244934),(1385,132506319511753),(1386,1121527164267323593),(1387,1085498367919333575),(1388,1085498367919333552),(1389,1139516821147566234),(1390,133055068455091),(1391,56524034264445908212047959),(1392,1139544311555875029),(1393,12282306710),(1394,73450582312183234219262006),(1395,111230362982079015997546604),(1396,132504104468625),(1397,62871706699349633019265160),(1398,999917328870596743),(1399,9187478466586318659737),(1400,297137347420929252496962289698),(1401,16175161566),(1402,37783211944482009621430304),(1403,1974487),(1404,2776697338836774286377645985602862454252240927),(1405,103366643826845),(1406,999917878961684615),(1407,29319845686869884500394006),(1408,9335137998015148269772),(1410,1058449279075721355),(1411,8929224051753341321418),(1412,777500098112332844916797833275),(1414,1135039612953690313),(1415,8634076146573316931722),(1416,73148646162831639058219212),(1417,133603213631654),(1418,76171182144862937690120394),(1420,2150183021712667094620374800023562),(1421,134704335896755),(1422,37782916796570231252451357),(1423,8781695138456325701800),(1424,1139544862318362829),(1425,119311374540951),(1426,5050916750343899878843975983390752),(1427,999917878961954951),(1428,12987070831177098764368),(1429,1071984269831381206),(1430,1135039612953764041),(1431,106115489833105),(1432,16712081624),(1433,136905372664009),(1435,1026942225639629000),(1436,1089954680358510679),(1437,1094496770006950035),(1438,11806479192865622065184),(1439,8966117537701804040339),(1440,1121529913046376658),(1441,1121529913046393045),(1442,1094496768799236243),(1443,76171219038350535755956427),(1444,1094477525197996179),(1445,1661881594719895584),(1446,34156139369260888915304480),(1447,12987052816778589241376),(1448,896368328807712184896575864842),(1449,13355924648406880313355),(1450,16712106153),(1451,1044953322795352199),(1452,1589832797848731696),(1453,34155991763778151360233489),(1454,10551929440923711381518),(1455,12281339943),(1456,626472924403076050965243756749),(1457,12953550897),(1458,138554908754137),(1459,1135044011537268953),(1461,34155991763778153507848224),(1462,1657452763560935472),(1463,116009685147786),(1464,846779546028163211),(1465,130306155282576),(1466,9150404751430072582169),(1467,1945608371512672288),(1469,94018647244934),(1470,1094505567106973866),(1471,106114684526737),(1472,309519165923712737481087778833),(1473,819684822149750799),(1474,1445681871819456526),(1475,123615100291544634567647238),(1476,11806479192865420779552),(1477,114859759342597481028821024),(1478,117269494144196338226946082),(1480,11806208973589042167833),(1481,122105197422654854925770786),(1482,12215189558),(1483,103366643654699),(1484,133605831155925),(1485,133606435135701),(1486,15200554014284406333471),(1487,71939720181062681064751242),(1488,122060556288147),(1491,100059182276633),(1492,1080963972637270070),(1493,1071985919098724522),(1495,103366643761299),(1496,702614870398582801),(1497,9335079444071958773914),(1498,1950150451093954574),(1499,1657454962584191024),(1500,1589864679927570446),(1501,114912589840528),(1502,1094500068206264470),(1503,6899906535768877908119),(1504,98416425255046),(1505,8966135548799832473746),(1506,133605831139506),(1507,8966135551548611543186),(1508,12282355862),(1509,64684099083895969310842941),(1510,71939498770590350747713670),(1511,8781668101465398689926),(1512,1364623676401926186),(1513,1121527164266995881),(1514,1071976021816295590),(1515,1026938926769209543),(1516,6862837375892594237487),(1517,1876088),(1520,1026938926634582166),(1521,134706416558269),(1522,18136064235225958058344462),(1523,130857051480199),(1524,999917878962102422),(1525,599230082293228958457462407307),(1527,130872971751863002314694698),(1528,1121528814340161702),(1529,1071953480082833547),(1530,9664061455),(1531,13577312602188029493265),(1532,623988277693572444521661366412),(1533,12886081569),(1535,102265051004955),(1536,1080966175620202523),(1537,12987070831177165439005),(1538,12322934001327489499150),(1539,702614872546091038),(1540,105557411618831),(1541,133056209158258),(1542,1139516821147066461),(1543,1026926829792256135),(1544,8929093423722029793394),(1545,8412584590757808431250),(1546,1071982067452338344),(1547,1376286),(1548,14965981214),(1549,12886278208),(1550,824256600088977543),(1551,1071980970490773638),(1552,1094505567106941094),(1553,1094505567107219622),(1554,76473376688251951876759690),(1555,132505715417264),(1557,1053964372689502346),(1558,129208187142310),(1559,1139547611231781052),(1560,1094492917286953099),(1562,1053911039865626654),(1563,1139544862251368636),(1564,67103352950441142543122578),(1566,1071953480082710663),(1569,999920077112582283),(1570,1058467972987986059),(1571,65289410570967669760229521),(1572,139100771664029),(1573,139101174456496),(1574,16241057822),(1575,136905372827824),(1576,1139532212565377168),(1577,914332989407846546),(1578,16241836062),(1579,136905574195369),(1580,648554083757973534),(1581,139104932995102),(1582,133605092581515),(1583,12214525982),(1585,132506789265438),(1586,999920077649698973),(1587,133053390676119),(1588,133053390708902),(1589,15772401839),(1591,15771516958),(1593,76171514199768713148104873),(1594,127557711364185),(1595,1071981517696524455),(1596,136904567341208),(1597,6936818041062713122950),(1598,1818799),(1599,1139516821147631786),(1600,869294795520090166),(1601,100059182276625),(1602,279803768576604364068803043354),(1603,12987016787981637378080),(1604,119311374590104),(1605,16712106225),(1606,1134986279256858705),(1607,702640713217220636),(1608,8781704123664945242278),(1609,623986463087051628251510693920),(1610,132507124932784),(1611,9298262511619103187123),(1612,13023964328121953124412),(1613,13356005721448725102634),(1614,1026913085225582726),(1615,9150666055327558205606),(1616,62128917192734),(1617,1094504467595215022),(1618,8781713157805590397102),(1619,1089973376687415465),(1620,79172421288017),(1621,12282380463),(1622,8781677105915538825358),(1623,16644374648),(1624,8634098665670831399066),(1625,1139544861445783740),(1626,130302598029450),(1627,8228225254555254980759),(1628,846779546229465235),(1629,118209782366361),(1630,133603213631657),(1631,1949911),(1632,1859752),(1633,1026913085225517190),(1634,125355601223814),(1635,8781677100417913577639),(1636,819684821075894287),(1637,1094496769738989703),(1638,309519165923789313519502458912),(1639,122607761014838),(1640,1012654900665982928595003260938),(1641,999920077112828061),(1643,102816283967627),(1644,1085463728873414798),(1645,1026923530787553434),(1646,129758144315562),(1647,1026926829926490257),(1648,1094478076094898346),(1649,109413689245831),(1650,133603213631623),(1651,125356607864982),(1652,125356607856775),(1653,8006783227888810475654),(1654,118211594469526),(1655,1117012018828206232),(1656,1067475172243120282),(1657,1080994218402103506),(1658,139104932831445),(1659,7969817682696907849863),(1660,648580472037040158),(1661,698140964632444958),(1662,118209782366355),(1663,15302320278),(1664,15200680128819680116784),(1665,8781668110261558780038),(1666,12282290206),(1667,9135466937891663127740337780236323776850680823825),(1668,138555177189608),(1669,1135044011537342633),(1670,138555177189545),(1671,7651278878),(1672,16643940382),(1673,1376334),(1674,76473450493253091390259344),(1675,1071953480082833451),(1676,75264524673635162472693928),(1677,139104933011688),(1678,963870386016215063),(1679,8633913996085943459883),(1680,1376352),(1681,963872585039691799),(1682,8412471982622967382032),(1683,132506722255014),(1684,1094502817858248858),(1685,13023757126250176700438),(1686,279803768724178316658479456278),(1687,12322780866295170981919),(1688,52780920479773),(1689,52779712503823),(1690,6442835983),(1691,11806425149670160719904),(1692,11806208974138932191257),(1693,138554573168781),(1694,1621361843598065703),(1695,23878056036510077672480790),(1697,14966063190),(1698,19647110815760756311769105),(1699,122601989398551),(1700,16242098231),(1701,16711983320),(1705,117660629778465),(1706,102266863665267),(1707,11806461196059701379097),(1708,7896075755043330637840),(1709,940872212958198065235281543201),(1711,309519165923789313518227292177),(1712,123315045737123898500644930),(1714,73147908243494456064647314),(1719,1288112508703596570),(1720,12987485162342346924063),(1721,963823652342865937),(1723,7895909093815544946774),(1724,63142670713340669229180433065040420950),(1725,10551893420373096783898),(1728,9187573052623786729558),(1730,7895909072372517560347),(1732,1085485169820164182)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568945,get4 s2568945 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568945 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2be40a28adf0d49 0x114a56fc98b02f2 0x117c4434af98526 0x6e401d8cf69607) (w 0x262c2e88c970846 0x2c2e2d987688847 0x8744b94b178626 0x21c3ea49738112)) (q (w 0x25cc1ec83f301a6 0x234c3c588491606 0x25ce4c581790b66 0x25cc581c4991615) (w 0x2b7c57c8b170352 0x514397890692e7 0x223a56fc9731316 0x2b7c57c8b0b8b66))) (q (q (w 0x7744618a4d12e6 0x306a48dc91b1187 0xb0408a85d503fe 0xa4c4a949738586) (w 0x7742128973149b 0x27e20eec8c31236 0x98448a48c3805e 0x246e2db87ec922b)) (q (w 0x3c43d6497383ba 0x262c2b082c3027a 0x2b7e2d988668ac3 0x1e042b08af98526) (w 0x25cc0ee881b02f2 0x15860ee87190352 0x2be416186b708a5 0x7742b0819d1316)))) (q (q (q (w 0xccc12841dd92e6 0x5e445e456185ea 0x25ce62f81a30d6f 0xa3c25c844d0e49) (w 0x1dac6478b4e962f 0x22446468b4e966b 0x2c5e58b8b350932 0x84259ac27b13a1)) (q (w 0xf643904b6984ae 0x34a4e3c9c70e2a 0x2fd43e881290ac2 0x5e455a8a5300ee) (w 0x1f4628786ee8ac3 0x12e44e384470baa 0x7fc1634b798976 0x17442e78115171f))) (q (q (w 0x10dc17c85dd0b26 0x26244c586ef0986 0x2fd460780d29747 0x5140b983350026) (w 0x2e8c09482ed0c66 0x1ac435488b90dea 0x262c0d1817916f2 0xa4c0cf8b031312)) (q (w 0x3272319c2931616 0x45407885d503fe 0x262c31982c30582 0x18ce0ee89731312) (w 0x34c4c38cad1829 0xa0a4c3c07700f2 0x8740da4b038526 0x2fd409480d305ee))))) (q (q (q (q (w 0x1ac445c817502e2 0xb0c06a82c1162e 0x2c0c16180f11617 0x68c0cf81790c66) (w 0x18ce0ee89731316 0xbcc17880f116f5 0x18cc0c9896f0586 0x18ce0ee89731316)) (q (w 0x246a4b7c44d1111 0x17244a24b178c66 0x2184366898705ee 0x2be44c582c301e2) (w 0x18cc38c8781162e 0x7760bc81dd0346 0x1f92319c50909e9 0x4040bc85b71412))) (q (q (w 0x232c49386b7033a 0x56c17946b798be 0x108464b415b82be 0x77435b88d90d9b) (w 0x1ade35b82930506 0x1adc0ad847508a5 0x45467f415b83ba 0x1b3458185d11312)) (q (w 0x1ade0ad897303ba 0x3c40c9862b1615 0xb0c16082f3022a 0x25cc23a898b0d6e) (w 0x5e40ad819f0346 0x2be43f6415b83ba 0x1b360ad86b78b6e 0x1b3423a867f1235)))) (q (q (q (w 0x7740ad878102f2 0x106c1c4846c82b7 0x1cc20eec5d10b9e 0x1614595467f8b6e) (w 0x23665c187748d9b 0x2516422895d10fd 0x25ce4d78b750e61 0xb4e4d782d30e69)) (q (w 0x109468e80df0e55 0x261e16a8b9281bf 0x374585c08702e9 0x2dd62d68878962f) (w 0x1ca485c00f1215 0x33c114816b0a96 0x85c2f7829b001a 0x2ec05f812280e7))) (q (q (w 0x174431c85a30536 0x48e6a586ef0082 0xbd40e38a671215 0x17cc469813d160a) (w 0xa4c09ec98b1312 0xd5c2a685ee960b 0x9f437744ab8956 0x2e0e4c0887496f3)) (q (w 0x504039c07305e5 0x6a462484a9063a 0xcbc17c82169747 0x159436d8675116e) (w 0x173c31c84f908d6 0x98c2ce853909ae 0x2e942db87f4974b 0x167437785cf0a1e)))))) (q (q (q (q (q (w 0x2eba5d6c4d702f2 0x2f7614d800d0452 0xa6c1da80c70915 0x2f7417685e70a9e) (w 0x2f7623481228bcf 0x6745d685e70a9a 0x135c2f9815b01a6 0x179c2a58bdc8bcf)) (q (w 0x17cc0ad819d09ae 0x48c4c084688bcf 0x26545378471094a 0x56c5d1819d0bce) (w 0xb4466041238be6 0xbc22f3c95708e3 0x179c4ca4bad8dee 0x48e09185f302b6))) (q (q (w 0x179e2f7847505e5 0x55e2ce815714dd 0x17cc287827d0ae5 0x2f7e43a8c0a97bb) (w 0x2fb66898bdd108d 0x17cc660890b0a61 0x1094091891c97fb 0x8244a084ba8247)) (q (w 0x302e2f782f5091e 0x303e130807d1359 0x8a260ac28b17b9 0x131c24580670a4e) (w 0x5042f682f30bde 0x131e62484a9063a 0x18a2614c3d90fe9 0x5544604a319462)))) (q (q (q (w 0x232a619c26307b2 0x149c4f241238246 0x17bc4df848b00ce 0xc740a085ed042e) (w 0x21224f2cc490952 0x5e45d28c3b8b66 0x31063778bac987f 0x211c624cc150a8e)) (q (w 0x30fe0698989187e 0x1b3a530c26314c1 0x18a44c78a6111ca 0x2624094814502e6) (w 0x1b6a630c0871316 0x21c1318a61047a 0x12944df848a98db 0x88c033854f186e))) (q (q (w 0x1bbc2618c6d0d9e 0x318417a82f30526 0x318629c898b1312 0x31843c48ba50f15) (w 0x1bba630c4250b66 0x31246304c71982a 0x34c4c48179187e 0xb1c0ff8ce6987f)) (q (w 0x178c2e885cf022a 0x1bba61fc989187e 0x11a41ab85d50a26 0x179c25284211312) (w 0x14ca2f3c5ef0bd6 0x8bc61d4c49873e 0x98c1978671131e 0x272425e422f97da))))) (q (q (q (q (w 0x19cc4c788f50ad6 0x98c1ec832f0ce2 0xbb454a86ce97db 0x17cc6244cd5828a) (w 0xa4c2d988869893 0x1e240438cd50b92 0x6d41604cd59316 0x2c67bc00f19cf)) (q (w 0x33545ee8d418dde 0x179c17c822f17da 0x262c4c48179187e 0x2624472422f81a6) (w 0x51452685c897bb 0x1de46048bdd0f3e 0x262c2128179045e 0x2be449f422f81a6))) (q (q (w 0x29364c58bdd0f5a 0x305443282630f41 0x21c52682f91a42 0x8bc3c0881b107e) (w 0x27940d4898902f2 0x34c21281231316 0x15ca117c5f302b6 0x33a40e1428b8516)) (q (w 0x15ce16182c70dde 0x3c4526c5af0dc5 0x24c44c581450ae6 0x15cc58182f28ae7) (w 0xbb454a8a4c8ae7 0x21c2e44a4d828a 0xa4c29f8935187f 0x2934141842502f2)))) (q (q (q (w 0x17cc0ad80d30ae6 0x48e091822f1316 0x169a117c86119fd 0xfca2b9c2f50446) (w 0x3022526ca610d5a 0x2d641f94d4d84c6 0x161429b4b5987b2 0x354632281729a9f)) (q (w 0x1ac26aec26316b1 0x242c17b4d638c5a 0x90a6b4c6ef1acf 0x248c45c89970c86) (w 0x1a7a321c2610cea 0xe9c248899786de 0xf241e584bb097a 0xf6c32186990d62))) (q (q (w 0x21743bf87171ad7 0x214440c883d0fd6 0x5e408084b1105a 0x34c5fa85bb0246) (w 0x114a6b6c1231a86 0x35744b44d758dde 0x357624c85d509f2 0x1b7c12b82630ca5)) (q (w 0x194e42e8d5d088e 0x12c440c883d0eba 0x35b40ce8d431abb 0x35b6069812302f2) (w 0x35b46bec4b11199 0x2dda5d1cba31adb 0xbd25bbc3db0c86 0x6a2039c31d00e6))))))) (q (q (q (q (q (q (w 0x2e8e6b68ba3098e 0x19aa6bfc4b11031 0x30543d446238c46 0x248c0274d8390a6) (w 0x1ac407080e50562 0x13e1ec84bb1a5a 0x17bc0b985391461 0xcbc027848f02a2)) (q (w 0x30cc0aa82cb059a 0x13e13183d9010e 0x7241ac84f909e9 0x263c12183cb0ad6) (w 0x19ac33888ab12b6 0x98c02782f9065e 0x21c6c1885707b2 0x20f43f5877f0eba))) (q (q (w 0x20b442887a71032 0x5e4258804f8be6 0xcc20aacd43033a 0x124c34142b18c46) (w 0x5546be4623892e 0x48c0698d6d1746 0x3d446b88ea82ab 0x2624091883d1976)) (q (w 0x123c25d48d782aa 0x30fc02c86b11463 0x17cc3bf814109fa 0x1f442783db02f2) (w 0x16640c87170352 0x119c2e88417192d 0x55409180591976 0x6a202cc8d701a6)))) (q (q (q (w 0x164258898b13ca 0x111c598405982aa 0x20640bc8652882f 0x194e069819d0eba) (w 0x14e42f784751815 0x2fb4636826305f2 0x194c6c1885707b2 0x206441e877f010e)) (q (w 0x48c0698179109e 0x166258805902aa 0x1ac4329cbb5058d 0x1046149841091af) (w 0x262c47981450b92 0x21c0bc87a90986 0x20f442d80d30efe 0x16602c812302aa))) (q (q (w 0x17cc13e8985058d 0x16625880588247 0x201418080e91229 0x55643587ed0e32) (w 0x1d54406831308bd 0x22f40aa49859026 0x22f448d4155803a 0x7462f801d02f2)) (q (w 0x16dc3f14ba380b2 0x16dc50487fa976b 0x21fc32a88809413 0x82c12788869867) (w 0x316c3c4420b9866 0x82a62fc26318b7 0x98c17385b30426 0x240c335832f04ae))))) (q (q (q (q (w 0x4bc0b986251136 0x1dd43a9808705fe 0x2ed42db87f10fd2 0x34c0bc81011412) (w 0x745d1891b033a 0x16400e88cb00b2 0x235c456420b923a 0x8da46bc447022a)) (q (w 0x204c48a8175061a 0x203c45686390852 0x1ddc46b85b30faa 0x98440083db00fa) (w 0x7406981790e1e 0x201c3ff87990416 0x7fc0484ba380b2 0x111c2ea863918d2))) (q (q (w 0x12e41ea8622976b 0x181c47a87db115a 0xc3c0f58658992f 0xcbc19882430616) (w 0x26126b6c64d0ce6 0x204c24c831317da 0x98c40649858eaa 0x167464b8c8b1ada)) (q (w 0x16cc4078985176a 0x1d543bb8801010e 0x1ffc4038ba3033a 0x34c0bc81010f32) (w 0x16ec1568059003a 0x2d6c4b049858416 0x17540ba84f90852 0x1c9c64688d7046e)))) (q (q (q (w 0xbec41d887b0f86 0x2fd40bc87a10602 0x287c5b98c4e8f87 0x1f0c12b89d5037e) (w 0x12645108a2a8f87 0x21343ad889b11ea 0xcbc043866b0ce6 0x2c9246bc9750f42)) (q (w 0x21343ad88470932 0x12646a84a218be6 0x1d9c4458c0116e7 0x1a9c32289f49747) (w 0x19543b449f59136 0x29ac6194d519312 0x25844478213037e 0x3544097849905ce))) (q (q (w 0x17cc312890313ea 0x22b24b0c9751312 0x287c1e787d58faa 0x2e8c4b081750852) (w 0x21c12b89750b66 0x235e46b82631442 0x34c0bc87c3033a 0x5d421487d48f87)) (q (w 0x21cc3eac3db046e 0x212439187bb106e 0x16cc17c82fb042e 0x34524b0cbf50f42) (w 0x45423582c30fa2 0x258412b89d51662 0x5e42f981a90952 0x26143e180d31312)))))) (q (q (q (q (q (w 0x1f4602c801d0416 0x28ac06a87b30585 0xcbc335889b0cba 0x1ece3ad8bff05fe) (w 0xbe44bb83c7042d 0x1ecc04387a10b66 0x195442443c79312 0x262404388470b66)) (q (w 0x255a3d9c26304ae 0xa24443887f098a 0xb9c17285b30426 0xbfc0b986251206) (w 0x25da4fac7671802 0x93c61949778436 0x354409782e70426 0x93e4c486251206))) (q (q (w 0x5cc097821b0ed1 0x27d42d98977049e 0x95c13187b301a6 0x1f440ce821b878e) (w 0x7406981790f86 0x1ece4c2820b00b2 0x346c22384f916b5 0x343a3e1cc4d0c72)) (q (w 0xc044d685b30426 0x31640bc878f17ea 0x2fb459287888fa3 0x1d2c3be878f0932) (w 0x17cc3e8819d12ea 0x1f0c62d47d182f2 0x1f440bc870518be 0x34c00e89850f66)))) (q (q (q (w 0x2fb462d47c380b2 0x6743a5877d05fe 0x26143d987d10f86 0x16400e80d302f2) (w 0xcb414f86588f67 0x226c481866b05ca 0x1d7c09781730c4a 0x98412e8719033a)) (q (w 0x40418087a104b2 0x1eac42f82ad02f2 0xbe447188668f87 0x6a413087a10b66) (w 0x6a64c481790e32 0x98c43285b3049d 0x4bc3d0817304ae 0x6a40ce875f05fe))) (q (q (w 0x20fc04387c310d6 0x16ec00e80d302f2 0x1643d988050416 0xa020d4c7b30f02) (w 0x764634424f8406 0x35445884b88503 0x72430182c70c46 0x90c185830f05b6)) (q (w 0x212a16dc32f0662 0x21dc3df87250faa 0x2fd42d782fb1072 0x1ece5fa81790f42) (w 0x743d98261075d 0x34c10581a91266 0x16bc3b543af80b2 0x1eca3e1c2ff0f67))))) (q (q (q (q (w 0x19ac44d8173025e 0x21c29f47b3865e 0x1ece3e187b30fa3 0x25e414fc29f05c9) (w 0x226c481866b065a 0x1dac09781730c4a 0x9743e187d10b5e 0xebc0ce87b304b2)) (q (w 0x34c0bc81011266 0x82c1568059003a 0x24d40d4892d0352 0x6c41441a98352) (w 0x1c441ed889c875f 0xeba3d9c81b02f2 0xb0408a82890c72 0x90c41281c9058e))) (q (q (w 0x20543ce881d0b66 0x4bc0b986290c96 0x195441143af82f2 0x207c4a9889d07b2) (w 0x6743ab83af04ae 0x5e440b8c090f66 0x206c105801d01a6 0x115c02c81a90ffa)) (q (w 0x1de402c81a9003a 0x2b645dd40598352 0x17cc2a38533085e 0x82e1448cba8353) (w 0x196202cc4b100b1 0x6343d043af8fde 0x1f0e03c82610f67 0x4f23e8c18d1179)))) (q (q (q (w 0x17243e1829305f2 0x34c0a0883d031a 0x2fd438a87d10a7e 0x12e209ec0d3107a) (w 0xf9431186810892 0x8dc30181c107c2 0x1a9c185830f059a 0x3a444d89151a8a)) (q (w 0x1d6c3f48ab504c2 0x1e8c4208bf50e2a 0x34c0c6883d1056 0x7d401c4237827a) (w 0x26404b860d07ca 0x53409680e70bf6 0x5cc0ba82b10256 0x1f0c30a860705f2))) (q (q (w 0xab408085bb1ada 0x21043d1882b107a 0xe60c680d304c2 0x226c325866b05b5) (w 0xf9431187db0c52 0x212c147844d115a 0x98427e86b10072 0x21045fa87150eb6)) (q (w 0x8dc41e882b0f46 0xe60c680d3027a 0x111c2598b6d0ba9 0x210c60a8d12812f) (w 0x4b62db87e88257 0x7ec051413d907a 0x107c05d42378082 0x2a54147c125023a)))))))) (q (q (q (q (q (q (q (w 0x8da166c03b01e2 0x2c4c17b890b00be 0x30ec11bc06b0526 0x210c41e8bdd0f4a) (w 0x20f429f898b0282 0x5140a187a485b7 0x114c1498c3a861f 0x2e940ab43e1907a)) (q (w 0x4ac4238c3b0526 0xb6c166830f07c2 0x63401c813d107a 0x20f429f805901a6) (w 0xf2c4cb88ac8073 0x1fac6b5885c8257 0x63441688510e2e 0x34c2dd87d1010e))) (q (q (w 0x4f646680390202 0x50426384a900e5 0x5046b44073827a 0x17cc4e6413d9312) (w 0xc441d742db9312 0x82415889ad0546 0xebe3ca818d05ea 0x226c0b980510009)) (q (w 0xf9607183e18cd6 0x1fec2dd82db075d 0xcbc07383e4875f 0xf960c689ad11de) (w 0x1f9c1d782f905b6 0x4f40f385b70f2a 0x52404382e10202 0xad40ba413d8282)))) (q (q (q (w 0xac4120864d0c0e 0x215a16dc087031a 0x17cc12b826313a2 0x82416d43af9312) (w 0xf8216dc0d305ea 0x26b4477832f01c2 0x63400a82db05f2 0xb6e069808705c2)) (q (w 0x47402480cf11e5 0x181c0ba80d50572 0x904188864d0bfa 0xac410482cb135a) (w 0x2144416818d05ea 0x3941f042b98f4e 0x26b4477832f01c2 0xebc16d82b905f2))) (q (q (w 0x21743d481e70082 0x4f441687a70fd6 0x34c04382e1031a 0x4e2070c1410292) (w 0x38425489e5019e 0xe402c8073119a 0x1c1c2de801280e7 0x6405a80e70e26)) (q (w 0x181c307817302ea 0x193432b865b0c2a 0x1a6435882a305be 0x8f415889ad0482) (w 0x661568087031a 0x34c0a08b05187d 0x143c5b440e1831a 0x1c4c383872107ca))))) (q (q (q (q (w 0xbe43e18bed0dde 0x21c17085f301c2 0x30fc2dd8bdb0292 0x3860c680d30282) (w 0x22b40e0836f1481 0xc340f383cb0976 0xc4437786990d62 0x21741ed84fd0f86)) (q (w 0x20b442887a70e2e 0x16ec5ed808701c2 0x6340698141187e 0x1bba070c98b13ca) (w 0x39e2dd80e597b6 0x5d409cc0d519fd 0x634120864d0c0e 0x2d9a09ecbdb010e))) (q (q (w 0x266c36784230a1e 0x82409e825704c6 0xa4c4c585bb05ea 0x4f6020818d187e) (w 0x122a11ec0870f65 0xe141628bf91aca 0x1ac05180ad00c2 0xbe411e82570386)) (q (w 0x30fc149898b13ca 0x2f6c0a088e5031a 0x39c09e80410b76 0x30fc4f280e111ca) (w 0x6342dd8bdb1316 0x30fa070c14101a6 0x4f6069818d1606 0x284c6b042b18282)))) (q (q (q (w 0x6342088c3e8573 0x384158885b0597 0x34c02c814100e6 0x4469240738072) (w 0x124c09540e18016 0x2ddc34c86b1092e 0x1fac3ae83db0c86 0x1f4441688510e2e)) (q (w 0x34c043818d0202 0x4ae2dd80730072 0x2852158c8ed1329 0x1d4216dc101031a) (w 0x22743fd8d1b07b2 0xb6c16fc5b7132a 0xe40698087031a 0x13c6ae42db80e6))) (q (q (w 0x34c0c6812b05b6 0x35b2027c8cd00e6 0x4c0d5868704c2 0x9c147412b8dae) (w 0x9e0788a95058e 0x5140b986070255 0x1f0a095c18d0252 0x1b5c00981ab8626)) (q (w 0x95c63989d4851f 0x191c6ba81e70032 0xbd410489890be6 0x21c15685bb0256) (w 0xa3c48342db81a6 0xa3c19382da851f 0x143c145428f81a6 0x64145c25713aa)))))) (q (q (q (q (q (w 0x34c08085f303ce 0x8244c4898b0b76 0x34c61f86ef05ea 0x8f200cc989031a) (w 0x1bbc00c82f90516 0x17cc0958c3f051e 0x34c043818d0202 0x262c2dd82ad0072)) (q (w 0x1cc02780271312 0x283c469401980b2 0x262c23f81450376 0x79e1018d088257) (w 0x262400780411336 0xa4c4c581b90c3a 0x634013812b187e 0x179c6388c608517))) (q (q (w 0x6340698c3f1312 0x2fb460a8cd4851f 0xa2c14782f91ad2 0x262401380190256) (w 0xe4069818d00b2 0x4aa00cc04f00e6 0x6409e8059004e 0x6601c8073009e)) (q (w 0xc4c11e8bed05ad 0x5ca095c18d10ba 0x181c25d8099029e 0x13f46b686b10c2a) (w 0x21c0c6826107b6 0xbe4605413d855a 0x31b41318bed0a72 0x1c5c60a885707b2)))) (q (q (q (w 0x51409587a9027a 0x16ec4c5802711e6 0x2144043818d0202 0x9e3ae87a710a6) (w 0x5140a188e511e5 0x9c42d82cb10a6 0xe4039804f0032 0x346200cc0d300b2)) (q (w 0x72013c5f31982 0x3fa01cc019025a 0x10c28981250016 0x17542e885a306ae) (w 0x9448c404f88d2 0x5742348121024e 0x30a444e402580e2 0x299466040738b6e))) (q (q (w 0x4ae14c85a90b22 0x34c04380730039 0x4f601c8019031a 0x53e2348b3306ad) (w 0x24a095c12b0ba1 0x2b4052827d0016 0x5b4068812b0232 0x138c013412b8646)) (q (w 0x4f409583e908d2 0x4ec23a847f004a 0x640c68155027e 0x1fc2012c05901a6) (w 0x634039412b8b6e 0x4f6191816880e7 0x344039c14f00e5 0x4f4038832302ce))))) (q (q (q (q (w 0x128c0394169810e 0x940438169094e 0x63402c81550256 0x6400e803901a6) (w 0x11fc14c82b0804b 0x80c05640398276 0x55c2b681191982 0x265468d863912ae)) (q (w 0xa64027807112fe 0x49a027c4a91222 0x594020807108d2 0x13c039c0cf0022) (w 0x1f4401c84a91222 0x6400e8059004a 0x3440228126804b 0x2624234814f069a))) (q (q (w 0x262423484e30073 0xe406886ca809f 0x130c4c48469029e 0x93c2b84039809e) (w 0x59a027c5f30aea 0x6fc1ab80d10842 0x262423483230ba2 0x34c3e187148233)) (q (w 0x4ae42688010602 0x53e25180d102c9 0x4fc09d84c30385 0x1e920aac1191a26) (w 0x4f409f813b11ca 0x4ac0aa84a700e2 0x944c4801900b2 0x168c0df83568257)))) (q (q (q (w 0x5564c484690ba2 0x175431c81ff18d1 0x3c00581b482af 0x262431c815718d2) (w 0xa740ff8d1a82d3 0x59408882c3058e 0x350426181c300de 0x5a6256898902d2)) (q (w 0x4416381fd0239 0x5b60b480cf01da 0x2582039c07302d1 0x5a60c6871504c2) (w 0x1cc09f813b0f49 0x5540b48d130986 0x16409588010952 0x262400c801d01a6))) (q (q (w 0x271c44e4073804a 0x34c043818d0072 0x4ae0dc8ce68073 0x35020b4c13f0276) (w 0xbe40b380cf0386 0xef4027870b047a 0x129c09e806f0786 0x23940b480d30072)) (q (w 0x129c09e40399312 0x5a401c811900e2 0x5b201cc98911ca 0x55447281691312) (w 0x1cc01c804f9312 0x6400e8059004a 0x740c68a08804b 0x4b404382de8073))))))) (q (q (q (q (q (q (w 0x34c08080390bae 0x9400c801d031a 0x1c3c0d587548073 0x4bc5b940739026) (w 0x25d43e187030e4e 0x6340698bf500e6 0x63446b880080e7 0x6ae280821082db)) (q (w 0x2fb411e880d04ae 0x17cc40987550626 0x235c0698989031a 0x634069807302da) (w 0x341c0a884ba80e7 0x1f0c6b6830b11ea 0x1c3c3aa826107b6 0x1e643ff88071002))) (q (q (w 0x5b65fa82ad031a 0x15340fec3210bdd 0x27540aac155094a 0x34c080816d078e) (w 0x20320b6c5bb031a 0x325c6b6826302aa 0x20043aa8087176a 0x4043cc87ff100e)) (q (w 0x34c15685bb031a 0xe4039816d0436 0x740c680d3004a 0x26cc44140258032) (w 0xbf417d89788073 0x34fc47788a503d6 0x32ba039c087031a 0x222403980d50246)))) (q (q (q (w 0xf3c1ed83d90e4a 0xab40c68101113a 0x1ce069884b010e 0xf3c2bb8505195d) (w 0x95c1318889113a 0x17cc425808700e6 0x16bc0698933031a 0x6400e8025119a)) (q (w 0xacc15a8d3e8033 0x19ac15d860a804b 0x48e2d6884880e7 0x55619d833d0f79) (w 0x620b6c5f312d5 0x24fc3d640198962 0x16cc433872f0526 0xbe42db87ed1316))) (q (q (w 0x86e00c884f0032 0x6411ec91b109d 0x245457c88c6849f 0xa3e57c8c3e8517) (w 0x34c41f884f0282 0x1eb40a2828e8533 0xa2c38c8299059a 0x34c41f898b109e)) (q (w 0x86c00c8059049e 0x25fc088822e8437 0x53c2d485d108d2 0x23943d6806b046e) (w 0x93c4c589e50282 0x86c0bf819b0ebe 0x64430805910d2 0x24fc54a81b68437))))) (q (q (q (q (w 0x16bc10d422f85e2 0x29210dc019109e 0x195438c423780d6 0x95c131826110ca) (w 0x13c435424f90c2 0x1e8417f83010ebe 0x24b42d98867049e 0x201441f891b010e)) (q (w 0x34c00c884f0436 0x17cc0d5424f80b2 0xb8c5af82448357 0x4f403881188517) (w 0x6fc39782c502d2 0x66c3af892d009e 0x16448d824f02fe 0x6410d884f10c2))) (q (q (w 0x17cc2628d028033 0x17cc21a88b28233 0x6625880188337 0xf04052421b9242) (w 0xa3e1418396849f 0xa6607880ed0d49 0x211a158c5b518dd 0x2db2159c8450a76)) (q (w 0x249c42e42cb8da2 0x2c00886d6859b 0x15465a42d7801e 0xb6e2ba80ad0156) (w 0x2c4a10dc4b10435 0x1dfc2d9878b1a0a 0xb443c542df8962 0xb7a17dcc170b66)))) (q (q (q (w 0x643bb821b0032 0x2c00886ce8437 0x17cc65242df801e 0x162c183858c8617) (w 0xc4662f8934861b 0x1e1449a81ab0f11 0x1dcc12b82630622 0x1b405141ab8032)) (q (w 0x2e92036c11708d2 0x1e240278a75180e 0x1e14170859d1916 0x13e4908935037e) (w 0xf3c1f48bfb0979 0x11a42ed8539151e 0x322c48f85d50b26 0x45e49a878518c6))) (q (q (w 0x276428684b513b9 0x1b6c37e81170f12 0x1e3c1808bef0d62 0x15243c38213009e) (w 0x1dec3c189210f16 0x1dcc00e85b30356 0x86c17080590032 0xd644be404f8962)) (q (w 0x64027878080b3 0x64258891c8033 0xf62f9803c809f 0x1d5a08bc5850b9d) (w 0x3d467f41ab8302 0x346c2848c1a8437 0x13d40ec8c1a8623 0x6402785f30a02)))))) (q (q (q (q (q (w 0x5a466d87fc870b 0x9143ab82090426 0x1b6c44e89230302 0x307c27c81c90dba) (w 0x207c2f98a67007a 0x1de425888190e5e 0x205c1ec87cb1812 0x1b741c8835a807b)) (q (w 0x1b4460283cb1652 0x1b1c360869711ea 0xf6445f89d704be 0x1e7c0ec800e82d3) (w 0x5a43fe898b1626 0xe14411803d0982 0x30244a983111052 0x207c2588a631032))) (q (q (w 0x6fc2dd87cb1036 0x208440b804f0e5e 0x46460d403d8032 0x207c10d803d12a6) (w 0xf6027872f0032 0x2062027c617125d 0xf40b4c8270b5e 0x1aba00cc4b10032)) (q (w 0x2c00780110b6a 0x2ee456d403d972a 0xc4624784750972 0x5ca1adc4b110ad) (w 0xe5e0c08385825e 0x67c19c82790121 0x26542da8cce875f 0x1fdc2588d488787)))) (q (q (q (w 0x21c1cb43c38786 0x202c42287870eca 0x642bc8d7c872f 0x2c7c0218514878f) (w 0xce405c8201155e 0x16742d088cd0336 0x17cc18f830d09b2 0xcdc1e383c30032)) (q (w 0x22f449040b98032 0x18e4233819b8096 0xc360bc81a31afa 0x35f21e3c5091981) (w 0x6418680b908e2 0x7ec27740b98786 0x62c381430d8406 0xc6c19b43e18302))) (q (q (w 0x312c13d8c4087cb 0xc321f4c31b1262 0x2eb461b82850b0a 0xfa418d8c4b0be6) (w 0xf0c05c83e50346 0x33e43c440b98032 0x9e13d8026861b 0x104600c8d7d0672)) (q (w 0x17cc19985011341 0x107c0138334883f 0x35f400c84110172 0x10462808a98804f) (w 0x107e19c85b71901 0x16dc45e818b0e19 0x64025841f1242 0x233c422441f8962))))) (q (q (q (q (w 0x84c43f44219002 0x22fc3904423901a 0x114e387871f0e4e 0x5e40d184b10335) (w 0x268a0cdc019083e 0xd3c1a984d507de 0x125e25887a888e3 0x224225ac5f318e6)) (q (w 0xbda263c7fb0b62 0x242c377859108fe 0x22f43f544fd9982 0x22e412181750576) (w 0x111c25e86b11246 0x271c5fa83e10baa 0x95c27e82790406 0x64c52289890672))) (q (q (w 0x9c46684b1066e 0x6406983c30336 0x12640e644fd8962 0x215c3ae871710aa) (w 0xcd417c84b1059a 0x1b342e741cd938e 0x2eb410188eb0baa 0x277228ac5f3050a)) (q (w 0xccc28a456d8db6 0x68c0ad8d7d039a 0x66c01384fd033e 0x34c00c85f30172) (w 0x1f445f40278786 0x2e641f87191952 0x9c3f685b71a85 0x7360ad8d42804f)))) (q (q (q (w 0x305c6a0812f0ec5 0xb8c14482c301da 0x21c60b43c385ce 0xf0c330864b0482) (w 0x344c1bc80910426 0x95c19b82f9148e 0x4bc37443c38672 0x1c7c42a8765089a)) (q (w 0x202c42288830f0e 0x84c5e888ce89fb 0x2fd427e85159266 0x31a407a82891a36) (w 0x80c0fd82c70582 0xbe412b83c31486 0xf0e52383370672 0x350227ec4b109f9))) (q (q (w 0x1f7c65d458d8022 0x44c10345bd81ea 0x44e0ec8ae30a0a 0x17262f98c950b1a) (w 0x9c00c80d30786 0x17ee4b6858c8bcf 0x15e42f3827b0962 0xfca2f3c019004e)) (q (w 0x1ba44c786a7012e 0x99409786291136 0x1c7c3b2839709fa 0x202c422887f0f0e) (w 0x55c08a8ae2812f 0xb8a0abc9890b1a 0xa24305c175120a 0x76457182c101aa))))))))) (q (q (q (q (q (q (q (q (w 0x84c4b689350b1a 0x5e404b80d31266 0x2fd42f3815705f2 0x291c06983c30346) (w 0x55e25880270032 0x30dc142859d194d 0x4bc214875c8c1b 0x23d40b98175097a)) (q (w 0x24d4467864d0c0e 0x25c307c0d31266 0xcd43068257148e 0x2fd42f389c702ae) (w 0x641e181790346 0xa1204bc0d3004e 0x3d4306c2c703f6 0xf0c0d185e7012e))) (q (q (w 0x9c0ab833501a6 0x68c57440978032 0x13f424c864482af 0xf0e4428765072e) (w 0x6401385c90671 0x11c62f9847089fb 0x17261f08bb10e09 0x22143b283090785)) (q (w 0x11c42c643c39016 0x9c0ab84fd04f6 0x15b227ec0970032 0x84c4388bef07b2) (w 0x163468983790f8a 0xcdc17c8a43075e 0xebe0d1833904ae 0x15b640080870eed)))) (q (q (q (w 0x2ffc60083d913b9 0xcdc1d783248bcf 0x6401380d30346 0x22721d7c4fd012e) (w 0x21143c388550316 0x1e3c45f87888c3b 0x62c1ca46238eee 0x14542ea84470c46)) (q (w 0xa245fa84530c3a 0xb1c16080d501ea 0xbe412b820303f6 0x67c5118339155e) (w 0xa2a28ac9c701a6 0x192c31289030426 0x2274401428b8c52 0x3d40ba828b1002))) (q (q (w 0x84c5f2461d81aa 0x190c5ec880c8c87 0xb0c16382890392 0x2fd44e3830d0c3a) (w 0x204c680880c8c8b 0x72412186431156 0x187416182c70512 0x2fd44e386450c46)) (q (w 0x10845fb880c8c3b 0x263c32584f9119e 0x5d430786290baa 0xcdc06a80f5022a) (w 0xcd412b862308a6 0xf0c5fa861d05f2 0x6401385150b92 0x25c27e83af138e))))) (q (q (q (q (w 0x5343b6442181a6 0x1b4404c81730bce 0x193445586150c0e 0x108416381c90486) (w 0xcd412b84530c46 0x17241e1861d05f2 0xebc4e3851517ea 0x9c069809709fa)) (q (w 0x3d414740978032 0x163465e81ff058e 0xce40ad89a1096a 0x2660ab84710be6) (w 0x11c404c827b0b19 0x64013815707d2 0x51421b4099812e 0x8bc49880f11782))) (q (q (w 0x169a0a6c98b0636 0x262c117814d0526 0x7ec377414d8636 0x534117c2c3058e) (w 0x9c18d8c4b1262 0xebe04c80970032 0x21c424c83d90bf1 0x1f141bc8d130ec6)) (q (w 0xce417c82570b1a 0x29140d18a43066e 0x20f424c8d2c8787 0x3d442b885d0eba) (w 0x21b467f442181aa 0x114e2588716886f 0x21721adc35b04ca 0x1bd425888571af2)))) (q (q (q (w 0x10dc1ad82430c92 0x64c21082c70392 0x17cc19c833502b6 0x29141e185c917ea) (w 0x3424581842086b7 0x7ec58982c70582 0x17240c982850406 0xebc1ad8a450786)) (q (w 0x34c01380970132 0x10843bf44378032 0x56c306847181ea 0x17241ad8437066e) (w 0x291404c83af0786 0x9c06985f3012e 0x2d8c46740978032 0xa2c325809985f2))) (q (q (w 0x4bc548435b8c52 0x5e40cf875f0f02 0xf0e13d8d20875f 0x1f41ad83af0672) (w 0x2e3a0abc1570e32 0x26844278d2101ea 0xf0c2f9833902b6 0x34c0ab880507d2)) (q (w 0xeba0abc8630032 0xbe438c8bf50516 0x20fc19c83350346 0xf0e5218d208517) (w 0xbe417343e98346 0x1d7c19b8903025e 0x233c52383af0c92 0x1f43c0886b06b6)))))) (q (q (q (q (q (w 0x95c1f487190172 0x6440282130516 0x20fc0ab886510c6 0xa2e04b80d3004e) (w 0x17cc62581cd0671 0x1adc16041cd8032 0x641f48aaf03f6 0xb1c0fd8d2087d3)) (q (w 0x213c1f4815b029a 0x55c14581cd0962 0x17cc0138097107e 0xd6461640278032) (w 0x25e31486950796 0x34b20a6c4d71215 0x55e07484990302 0x12a0e6c1811455))) (q (q (w 0x107c25887ed0b6e 0x18c2c1848a8517 0xfbc11286d5158a 0x10bc56c852d116e) (w 0x134c2bc85f30352 0x28420d4c5470616 0x8944e1800703ca 0x17bc23988b70a66)) (q (w 0x17cc0d4833304f6 0x6a62a3830b09a6 0x25a0f2c2b10ee9 0x15a414288470406) (w 0x72424785ef0a72 0x192c35382430976 0x5e4314889b131e 0x68c4e380d317ea)))) (q (q (q (w 0x26c204bc33304ae 0xb940e5824304ae 0x6a4435830905ce 0x1fb441787ab10be) (w 0x159a0d4c75f100a 0x14cc29c8c2d09f2 0xe3c10481c906b2 0x2a6c120824312ce)) (q (w 0x6a443288931952 0x18a4481898f0c96 0x1e041d7812f0c4a 0x20fc402875f0e32) (w 0x67c0d18bf50336 0x9c2f9828b02f2 0x359a0cdc01901a6 0x242c37785370902))) (q (q (w 0x9fc5218c951982 0x2cd20d4c5f30346 0x56c24b8d7d0be6 0x312c2f98c950672) (w 0x15bc54b80128397 0x3c69082d70f8a 0xbe45fe800b0022 0x15e44c48a450352)) (q (w 0x56c3d441a984f6 0x15e425881a9066e 0x35f40e5827b0be6 0x6a600c80270336) (w 0x1d8a0e5c5b70f51 0x242c3d4887102ae 0x34843e286eb0962 0x64c5ca8d131982))))) (q (q (q (q (w 0xa120abc5f30636 0x55c19b83350346 0x640698027148a 0x290a0abc1a90336) (w 0x29ac5b2428b8346 0x80c2ea85cf08d6 0x72410342b18be6 0x248c2ea82430236)) (q (w 0x12ec5ac86b109f2 0x20f438b849904ca 0x56c42b875d10ba 0x2fd42f982b10672) (w 0xa2c52285c9138e 0xac624c83f28237 0xc6c08dc11b1199 0x34c01384b1047a))) (q (q (w 0x640ab819b0352 0x8244a084bc847b 0x346c2ea8a5d088e 0xcd412b833702f2) (w 0x1f8418889c08667 0x1e34382877f089a 0x1582188c4b10f12 0x17cc3fa8857012e)) (q (w 0x353c2f640978a2e 0x297417884750902 0x302a1d7c5f315b6 0x5cc2b481290a72) (w 0x5e41998311012e 0x181c4e384b1066e 0x90445586d10c9a 0x34c5fa83af0412)))) (q (q (q (w 0x12c408d833504ae 0xa2c11e83350406 0x34c0cd81a902ae 0x18a204bc019004e) (w 0x56c2b083af0816 0x25c3f68781109e 0xcdc19a82570962 0x55c1458bf5047a)) (q (w 0x642f980d30336 0x1d7a04bc0270a2e 0x135c2c6411b82fa 0x200a0abccc10616) (w 0x32fc536417d9b0a 0x1634660834f09aa 0x34fc352419b8be6 0x3540e4830f12f6))) (q (q (w 0xb0454a82f3127e 0x66c04b41a98586 0x8f608c8c688337 0xb02187c39f0385) (w 0x130c11e433383b2 0x9c04b84b103b2 0x3d4571423d8336 0x9ec0898338875f)) (q (w 0x312469d80688227 0x44c0e181450446 0x130c4c5830f0636 0x12f44b788568227) (w 0x226c4c786a70ad2 0x2fd418881750c52 0x15ca188c0d3138e 0x14e418887ad028a))))))) (q (q (q (q (q (q (w 0x11c442743118b4a 0x1754188815b01a6 0x2c4c16380d5022a 0x95c13d820303f6) (w 0x44c19b833502f2 0x8f44c58a45075e 0x66c261828b011e 0x642f98027012e)) (q (w 0x9e13d8c4a8033 0x25e0c681870e69 0x44e0c681990e55 0x1fd40adc5b11111) (w 0x16740ee82168333 0x1dfc49a85b30f16 0x8f60c3872c8337 0x7642848d1b18d1))) (q (q (w 0xebe2c6831b0623 0xcdc0d282790b19 0x16321d7c3af066a 0x24d40cd81930622) (w 0x61c0c087288337 0x1cac0c7874a87d3 0x9fc0d2440b87d2 0xb7a20fc337066a)) (q (w 0x26cc37342df90e2 0x2892217c5af1266 0x1d6a21bcb1707b2 0x16bc3a3442f885e) (w 0x11d621b853e88e7 0x11d4240c5af1111 0xf640978a2688eb 0x1d0c39c8733010e)))) (q (q (q (w 0x114423a84978e52 0x321223ac23b0032 0x11d441e885702fa 0x11d611d801908a2) (w 0x21c58b835b1265 0x8ec00c8473085e 0x17cc2828576885f 0x5f46bd44b584f6)) (q (w 0xe5c217883d09fb 0x12f435888b90162 0x11d413d84b5079e 0xbe411d801908a2) (w 0xd6c58b40b18636 0x244396808706f2 0x2c468987a902ae 0x2c611d80190636))) (q (q (w 0x337c1618cb90351 0x17ea0abc33504ae 0xcdc19a81a504f2 0x2c611d80190162) (w 0x640588c79075d 0x116c42540b18476 0x12c405841a98e72 0x66e3c2819a8163)) (q (w 0x16b43c543af8962 0x64058819a885f 0x6420584b10476 0x16bc41e40b18476) (w 0x10dc444419b9096 0x11d6228874710b6 0x145665785af0f51 0x248c45c80850485))))) (q (q (q (q (w 0x16342548910810b 0x17bc5db88a28a5b 0x12ec223848f0baa 0x9ec10189c7097a) (w 0x21435886db0a5a 0xcd40d0825717ea 0xc7c11d8019066e 0x5e419b452d8162)) (q (w 0x2c418f852d0a67 0x8ec00c83ae8163 0x2c5c6bf40b18162 0x35fa296c8b9075f) (w 0x159e25e8561889e 0x17cc1e783d913a5 0xd5c203849e8adf 0x9f42b7816d0a22))) (q (q (w 0xf6c1ea88230e22 0x12f425c83d107b2 0x205440f88170bae 0x643bc8097103a) (w 0x306c29686b10ac2 0x25c39a88170292 0x8ec00c80b10ef2 0x15bc10282da82db)) (q (w 0xf6c411871104fa 0x159c2f983cf07b2 0xebc44d86a71836 0x1cd404b816d034e) (w 0x640588779102e 0x271c25e40b18476 0x38638e80e082db 0x8163a4845b1121)))) (q (q (q (w 0x1d1a16dc4b11079 0x10942d78935162e 0x1d2458b878e875f 0x1ac445c83ae880f) (w 0x16bc5978724875f 0x12c4228449f87b6 0x12c427e877e8a23 0x35dc42e44fd85b6)) (q (w 0x2ffc506452d8962 0x2c5c39445618e72 0x6420384991576 0x12643b545678476) (w 0x1d6c24c884c8adf 0x16960428c188ae7 0xebc3be8b5d0e71 0x1ac445c8bf50b4a))) (q (q (w 0x10421d7c23b0032 0xf2c142824306b2 0x214382877d07b6 0x95c11d85f317ea) (w 0x1a9c4ad83af1246 0x114a1d7c2570d62 0x14fa208c2db07b6 0xcdc0d08411093e)) (q (w 0x8ec00c8511097a 0x1632208c33702f2 0xebc20884539312 0xcd419b81790342) (w 0x222c24c8766875f 0x125c2b984370823 0x2aec1f9449f8972 0x16963c7877d0f12)))))) (q (q (q (q (q (w 0x6424f844f0e59 0xfcc16f449f8476 0x169424f852d05b6 0x2140438560893f) (w 0x328c3c545619172 0x12fc2d98539072e 0x2aec22783d90ad2 0x1e3c395877d0f12)) (q (w 0x95c11d80190ac2 0x22e44c784fd1172 0x107c24f86b10d56 0xcdc19a8179075e) (w 0x14421cbc23b0032 0x8ec00c84470baa 0x234429c87e0875f 0x2fd404287050f12))) (q (q (w 0x107e49185f30476 0x5b435886a712b6 0x9e413d8203075e 0xcdc19a817904ae) (w 0xf6c38e4397872e 0x14421d7c58d1a26 0xebc25e84471662 0xebe11d8019050a)) (q (w 0x15cc0ab83d910e1 0xcdc0d084bd0972 0x55a24fc33504fe 0x127c22385111a96) (w 0xe5c11d8019075e 0x113c42e43af866a 0x15bc448449f8e92 0x2143c2858c89fb)))) (q (q (q (w 0x21c042456197ea 0x8ec0ab87851086 0x95c2b0833504ae 0x2c5c3d44085866a) (w 0x305c3968d130962 0x1ce406e82da82af 0xb6e0b98171010e 0xe5c1d780850d61)) (q (w 0x248c5cb8240810b 0x6428884bd0d62 0x34245fa89c70476 0x7ec10181a51626) (w 0xcd412b827904f6 0x8ec00c8085066e 0x12e2042c533072e 0x1d0a1cbc9b90ae6))) (q (q (w 0xfca158c7290562 0xac422788570a5a 0xd6c0ab43af893e 0x135c043830b06f2) (w 0x305c66080911a26 0x8ec00c823b0b1a 0x116c478887482af 0x1d8c5ed89fd0932)) (q (w 0x1f143968cc109b2 0x640ab83190b1a 0x55e04282f90476 0x640ab823d182d) (w 0x9ec3e741578476 0x2dfa1adc5f3047b 0xf3c11e449f84f2 0x8f62f984bd02da))))) (q (q (q (q (w 0xc3c4c686431289 0x122c691846d071e 0xa540af85f30962 0x342419c841d1636) (w 0x7ec14485d50b9e 0xb0c0e481ff03ae 0x5d409480d5058e 0xbe411d801905b6)) (q (w 0xb6e24f8bf50632 0xb6c59a830d083d 0x1ac435388b912b6 0xc640e285f3047a) (w 0x8f60ab849f010a 0x12c424588c91371 0x271c11d80190d2a 0x1cac2278c1885b7))) (q (q (w 0x2c6c16d862902ea 0xb040af815901aa 0x7fc2878339058e 0x111c2e885d50406) (w 0xc6411d8019047a 0x55c24f8bf5010a 0xf3c25a815682b3 0x640ac8511097a)) (q (w 0x55c24f816d0476 0x8ec00c81590a22 0x5d406a8ae282bf 0x2fd40af86b11172) (w 0x12c449a8157093e 0x2c4c684415982b2 0x10420afc1fb0406 0x12f41ec83cf06b6)))) (q (q (q (w 0x15ca0b6c3970972 0x213211ec52d0ace 0x2d5216dc85d080e 0x8f416d85dd0b26) (w 0x1ac435488b90dea 0xbe411d801902da 0x12c4042815702b2 0x21c6b182c682db)) (q (w 0x26e40ff850f075e 0x64258816d18ea 0x56419281930476 0xa3a0b6c08502ae) (w 0xc94258823d997a 0x5b4042815702b2 0x6a41ec88a2810b 0x1caa0acc4b90976))) (q (q (w 0x1c020b6c18b032e 0x65e0b68705030e 0x55c042840b093e 0x2f7a042c23b0032) (w 0x120442b41578b5a 0x213415985de85b7 0x2c40428c1a861f 0x7a60f481ce86b7)) (q (w 0x7645338a4b16a9 0x17cc4a985af104e 0x2c4042835b084a 0x21605880851afe) (w 0x2c62fa855705bd 0xd6e3c687c108e9 0x12f468983d90161 0xb0c0f180fc8163)))))))) (q (q (q (q (q (q (w 0x29dc3c343978582 0x344c58b8c16875f 0x2c605886b11172 0x2c4203c187182d) (w 0x222c21b884c8163 0x107e0c385f50aae 0x11d619480850f81 0x12065fa89c70729)) (q (w 0x120413c849f1361 0x2c406e818708ea 0xca4042844f0bae 0x143e18f8b2e896b) (w 0x144666086ef12ad 0x61c4248437110d 0xd6c0cd4437889e 0xca404280b086b7))) (q (q (w 0x21420f40b1889e 0x10da20fc44f0652 0xb462d9857905a2 0x404194808506b6) (w 0x107c2d78425030e 0xe5a058c4b50162 0xe5e4c482930022 0x2141cb87c1086d)) (q (w 0x16cc21281010652 0xca4042835b0162 0x16bc21281870202 0x283c2948a9e86b7) (w 0x3456080bd1692 0x33942fa82c301fa 0xb44686441f8526 0x2c41ad823d083e)))) (q (q (q (w 0x40419480850476 0x33045cc40b1884a 0x346c31c838908da 0x1bbc48582f0847b) (w 0x17ba168c31b1262 0x2c6c0d284a919e6 0xcdc19a8c3704f2 0x9e413d848086b7)) (q (w 0xca40428a76883f 0x5c44578158886f 0x12d62418129091e 0x14a616084e70b21) (w 0x22a208bc4db022d 0x111226fc5d509be 0x13ca296c2c709d6 0x137c2e582bf0872))) (q (q (w 0xff4294811708fa 0x12d625a848c822f 0xff44c086ef0a51 0xca404285f50f52) (w 0x5c40438bfe89bf 0x2e6453c453382ea 0x137e05884de8ac3 0x324c12b82651ab1)) (q (w 0x10dc42a853b117e 0x20f442b808707b2 0x1f040c3885d1006 0x159e19480850162) (w 0x21c5fa849f17fd 0x1ac445c817502e2 0x194243848f02b2 0x35408b84b51782))))) (q (q (q (q (w 0x17d4576852d0a52 0x159c194808507fa 0xca404284df0f82 0x22fa26fc1870202) (w 0x159e03c83e704ca 0xcdc19a82790349 0x139c3cd456f864a 0x11122d2c2c109cf)) (q (w 0x2c6c2e745e789d2 0x9e45bf856e8bf3 0x17ee1a8846e8adf 0xe5e2fa8117072d) (w 0xa4c1cb8cc10f35 0x183614982c2872f 0xe5e1498333072e 0x404194808509be))) (q (q (w 0x17d42708d0889bf 0x185604385948c1f 0x199230ec129146d 0x281a322c499025e) (w 0x32ba323ca0b0736 0x16b443a465582ae 0x3dc64e865797b6 0xc426f80b10f52)) (q (w 0x196e26f8c670582 0x1ade42483db0e45 0xca4042860f058d 0x224400d876a8d97) (w 0x204441c87bf10ee 0x11bc1aa86ee8d9b 0xd56222843f06c2 0x1b56161829d018e)))) (q (q (q (w 0x15ca36bc5ad110d 0x1b9e25c84bd07b2 0x1b5238ec08712b9 0x1b2c1478329010a) (w 0x196e08084df0cb6 0x1c9444185671111 0x196a365c8111122 0xe5232dc4df0502)) (q (w 0x1b56043839587b2 0x33da3a8c857107a 0x3dc32b87738dde 0x2c406a875101f2) (w 0x1e8626f8475030e 0xc64491828d0669 0x2abc25e81a50d62 0x69611d8bf5138e))) (q (q (w 0xb0c32bc6570ddd 0x48e091884a8f47 0x1e8626f87a10f45 0xb0236bc6d71111) (w 0x16b444447b38dde 0x48c45c8b0a8f87 0xc6436b86e70d62 0x3542408279066a)) (q (w 0x1b9e0e28d0d19fe 0x1f3e24c8c990971 0x1e84373c4750dcd 0x1e8626f81870cb6) (w 0x2144c4860f0f65 0x2324244460f8652 0x13f431489010d2a 0xb846968175091e)))))) (q (q (w 0x25223e8c3d9010e 0x1264002804907fe 0x22e4353817302b2 0xd641e5869912b6) (w 0x35c06c843f0886 0x21c1ec87d101aa 0x1efc44481a9164e 0x183c10284511072)) (q (w 0x61c0808329010a 0x111c32d82e109be 0x1623a87a108b6 0x35407c87d11095) (w 0x299467f84511112 0x1423a81c5088e 0x21432d87a108b6 0x160c381010652))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,36271648783038509220282407),(2,76169447903146151170531353),(5,15302197383),(7,15302197387),(8,15302197395),(9,657604719695413264),(12,14966702233),(13,20771215915279992755492794126762762269),(14,117660630597718),(15,100957333602311148436799560),(18,23878388113937700028153887),(19,1139543209829425321),(22,12282093703),(28,9150639005139001606187),(30,133056209273000),(37,117660227911766),(39,10293733599277256081474),(44,1914139248408780814),(54,41376846295514314814552975067329970315),(57,11843057419692470886414),(64,1089973376687399081),(66,1004403328727646255),(69,8781442908838572466311),(71,11678122127),(72,12483625018),(75,864774697848676383),(76,91281020306035653770338318),(88,58337422741633831140581401),(91,42041886293353041827052630464945422550),(92,356564514415498574931662602287),(93,116560246309013),(105,1425454),(111,819738700904062999),(112,11275468816),(114,12013863032),(115,16711573672),(137,83569393803297),(139,9187573054822877159575),(140,73450914515723742782759046),(141,702614320642777105),(145,16644980814),(149,100615112966278),(150,12214526030),(155,1116958681439920143),(156,15302320151),(158,623988277804297944960393756812),(166,15906201768),(167,7859033637662647066764),(170,2914887322415409610766),(171,16241721465),(172,106394622792095407274688544),(173,136355548889143),(175,9298280512273448837289),(180,136353804714048),(182,83569393541137),(187,1418650926796947470),(190,7896044218846057586715),(193,79167052046361),(200,11806208973588706598929),(201,106115557187614),(203,83572548182049),(204,136355549462640),(205,16644751438),(210,326703143662725825700829929077011353223200),(212,1116976276981882958),(213,7084252339176946802719),(217,23757471843),(218,91819019944070),(219,94018043199622),(220,98416089710726),(221,124804368777350),(223,16711753881),(224,14905419600110310195234),(225,92918531571846),(227,16242262243),(229,14362673207),(230,10551974491763392094230),(231,1324087979945549830),(233,8781442908838773792903),(238,1121530462466654360),(242,15772074014),(243,1135044011536818345),(244,1324087980549529606),(249,32340979549718945017839630),(254,9335115471768258035868),(261,118209782161459),(263,17780452848009533727295386665674227718),(264,76171514199768713014313136),(267,1139547611231649980),(268,1094478076094898330),(269,125358755471513),(274,102266259726474),(275,128655344124075),(276,128654538793098),(277,71939720181063231424766118),(278,16616688737389691836617105506075492358),(279,125356607938710),(281,212523165492200682788326650029407069528578917757329434),(283,62870046285209169762017416),(286,9335174031209273819288),(295,66800826302568819349110920),(320,133053390708905),(321,16644980823),(325,106114214731921),(326,1360184397399375886),(327,16644980950),(332,824242854582894622),(333,133053122240658),(334,133053390676114),(335,11584825526706659303450),(338,819708462857895969),(339,11585037196439035723823),(341,10551785325185745502233),(344,7140002438857960309933614586658840),(345,1080992561818869838),(348,20771215915288153484462613428554760226),(350,11584825526706189361181),(354,125359158263965),(357,1855611147165237296),(358,138552827887740),(360,139101174456488),(361,1116998270905163831),(363,125355601133596),(365,136355549724784),(367,16107503728),(381,139104931733534),(387,116010960470195),(389,8707921672963121168558),(390,1080943078694838302),(391,114857251103395480815124540),(392,1139547607406141609),(395,2515266397298923014271456770277404),(405,13355929156955920621615),(409,12282380457),(420,14794739153262386675778),(426,614085362801583034303583027350),(429,42041703724425881771321217642088702104),(430,16617114724944771795730637837180223498),(431,1468220762355195910),(442,111234457600773036735569960),(444,15704850538),(447,133606300901577),(448,4503229787093603780879239726940304),(449,133605092892873),(450,10551803340134145040398),(458,279803768576604355822398652430),(459,9298253509917406584984),(468,1116958680366063631),(469,9335174031211018813622),(471,14899036190),(481,106113610686560),(483,16712016099),(496,702640713216827423),(497,111234162421339913628229664),(498,139101174456480),(500,702645111263338527),(501,1085498365570318481),(504,16107839632),(505,12987016787981905813536),(515,92365486563353),(517,85772108308513),(520,9298239962829606887517),(523,16712081497),(527,3914943335359374359850123952119830),(528,343044506408246759654765398597418505994271),(529,8855491099955487432747),(535,16241336350),(536,9335174031210213744855),(539,1058452027585863727),(544,874060931337305936670510252112),(552,136353804386393),(553,16711606440),(555,136352327458880),(559,616566981956874076480680198176),(560,1026940026482163865),(564,1121521666105114777),(568,41875550098662934528169604320973938720),(569,136349643104280),(570,1085473625350086703),(574,134156727894231),(576,594254743765553351509401657366),(587,39880612788016990415061760581847736344),(590,247617025508219547944967749660),(591,106114214764689),(597,76473450448206100000374941),(602,41210936197346121962327582546363408406),(603,999917328870719511),(607,2535581007247682056356713288040480),(609,100616656593031),(611,138555109589116),(613,136355885326525),(616,297140974714950986839901093940),(625,136905372663977),(627,9298276039463905149095),(637,1094496770007195795),(638,9298275991627162722397),(639,1621361843598065704),(646,20771479611373918284407259527203119136),(647,139101174210705),(648,1139547611231715496),(650,16644751528),(657,131407545720970),(658,130307027779789),(660,1094506115184910514),(662,8818543584562036269206),(665,86445058993828788485480470),(666,963870386016665623),(671,16643711054),(673,74962256325243357290086542),(674,12322825909438941618190),(676,16309379102),(679,131957302051020),(680,76171514199766513722564816),(681,138554573168844),(682,133056477839526),(688,9298276039463033053394),(691,309519165923789295375412879377),(694,102258474082319),(695,9298028310143620546705),(697,1134992874514653262),(700,139104932995265),(702,1292559484488859662),(710,15302320296),(714,14206428078128464511811598),(717,15053083660431359901748),(722,9298276039463905190066),(723,9335169527061636006076),(724,138554908754132),(725,138555110105300),(732,1751966233395904566),(734,65289927314005407328051336),(736,1085492868750647441),(740,85771571437601),(755,8375821726793006899350),(763,14351864145614343323654),(764,1121523864725569715),(765,1117012018358452376),(766,14315123789751604543522),(767,14942159955973048975366),(768,15089733908562725388294),(769,15089887040847405711394),(770,3023169),(771,3514655),(772,3547451),(773,148570638214948524917793144846),(774,133603213631638),(775,623997044361196096235378581551),(776,3350793),(777,3481873),(778,23878019120503932116525078),(779,3186967),(780,3449113),(781,3547417),(782,46849454574777929994330134),(783,3416349),(784,8781654582419776725158),(785,5111761487558076504993050994655246),(789,16711876775),(790,1950141653927059470),(791,14499591230488700059682),(792,1121518367435989142),(793,1121527162387898534),(794,14499591248083033849922),(795,2434171432993476226266909538533430),(796,139104933011672),(797,3186983),(800,3350823),(801,32340979549720044529565710),(802,309519165923789295375412879389),(803,4503214928789747580831528391008278),(805,3481903),(807,1364652816480206896),(808,282280554095039643588122443794),(809,15975704609030874193934),(810,16644980904),(811,16241811624),(812,2434136757675242939008448914014232),(814,3383611),(815,1445673074652561422),(818,309519165923766777377276010522),(819,106115489980585),(820,80273610948675),(826,3547457),(827,14647165200672710262850),(828,52174511276858908223245567086349860904),(829,1819520227806462006),(830,3318087),(831,100065759387672),(832,14942313105852063088706),(833,15052993570294320398402),(835,80273610948709),(836,212947450041573385342862573574),(837,8966189605741135184006),(839,130854166069423),(840,3023183),(842,3481935),(843,3514703),(845,2892119),(847,2434136767347830231678982132613144),(849,132506923581645),(850,80273610948638),(854,3023201),(855,1089951383434608754),(857,133605830877331),(859,1089950282312065105),(861,106115422748829),(863,1121521666105204940),(864,3383659),(865,3416427),(866,9187550532977188061353),(869,41875712499088503491002428818951888927),(870,5111781294600513032167596247744543),(871,1080944184179867760),(874,279803768576604364068803043350),(875,136355684155504),(878,111225787599529900205940815),(879,4612122915974116933661),(880,9187564033879257243734),(881,1116972981198831736),(882,1053922586415644778),(883,343044838918146563270293752263171700424735),(884,3579064710499651502097),(885,9298240007917839073450),(886,1418702609883955260),(887,15302287528),(888,11806208973589243494429),(890,3416445),(891,8633923006042299809963),(895,94905289007684416478355482),(900,8633918497494601515146),(901,8855301942176215605295),(910,279803768576604378913216659487),(918,11275534360),(919,12282175623),(935,1053958323832209555),(936,4868308172532913184452136126373910),(952,34156139261156903793066016),(953,1026921331629899910),(968,1121529913650372809),(969,37783211921949166198521888),(971,819735405792378934),(973,1135043461848514738),(975,864771402066083904),(977,133053189259414),(978,80273610948686),(980,14362673238),(982,80273610948704),(983,55011437891655852034883615),(984,133605831188693),(985,125356607864998),(986,16175055023),(988,24181431311140196295327758),(990,23879015370781403396653070),(992,1974494),(993,136355548913776),(994,16912810108),(996,1058466872805515403),(999,309519165923789311319203905565),(1001,819738705199775883),(1003,139104932790485),(1004,626472924366164552817562976456),(1008,34156139337730741036646417),(1097,783705507583754289),(1098,12322934001327489499206),(1099,125359158403281),(1100,11142049619144025038865),(1101,3383583),(1102,29319661219454985995280398),(1103,1445673074652561430),(1104,1445681871819456550),(1105,1117024659184681049),(1106,19647110820264355939139598),(1107,8892402627796627103889),(1108,133605160050886),(1109,3383599),(1110,12986944725439260139551),(1111,2892063),(1114,1026940026280878283),(1115,139103523545288),(1116,3547423),(1117,1058448728514674830),(1119,309519165923712734181814820878),(1120,11806425149669892284448),(1121,119311374540943),(1122,8855139778499468304443),(1125,16644489303),(1126,16644751542),(1127,11142315338119512449038),(1130,1094477525801844870),(1132,100059182391311),(1133,999917878961823894),(1134,1364608281359892494),(1135,10551974489564368805902),(1136,19647258443765338347929626),(1137,9335174031210213507229),(1139,1071984269831102639),(1140,68311392898444385069744174),(1143,19647258394216945615552526),(1146,3514721),(1147,2892097),(1148,132504104542368),(1149,24181431311148993462222862),(1150,1292586425543950368),(1151,3121473),(1152,86322065752122),(1153,3416379),(1154,2580767),(1155,1134987379708313724),(1156,1135013221453004956),(1157,15302221992),(1158,29319845722916825407553568),(1159,19647258394225192422604814),(1160,16980418780),(1161,138555109851260),(1163,16644489294),(1165,12214599767),(1166,117660630564928),(1167,1044888445837303838),(1168,14362787870),(1169,3547439),(1170,136904835776598),(1172,100617260753046),(1173,9335079444071958790344),(1174,16644751456),(1175,14315123807345938333762),(1176,16980418748),(1177,136353804664890),(1178,16644751390),(1179,16643448862),(1180,16644489246),(1181,1026926830194925743),(1182,16309330098),(1183,103366643826827),(1184,1589797059895312398),(1185,1589797059895279630),(1187,999917878961684627),(1189,8781708627814328426662),(1190,136355683762240),(1191,136352328237120),(1192,16644489312),(1193,133055269830720),(1194,16712007769),(1195,1139547611231699122),(1196,14020646961053199835196),(1197,3383631),(1199,1589814654229069838),(1201,1139547611231748312),(1202,2744607),(1204,1121524414682103894),(1206,16644874454),(1208,127556637876399),(1209,1116992773347090489),(1210,1134992872366907451),(1213,783706608773414958),(1215,7563885732483294199948),(1217,14508844000472858901004302),(1219,1000285777286411089550051131417),(1220,2040037),(1222,1085498366644265136),(1223,3481969),(1224,1914091971019407408),(1225,133606435135689),(1228,842261651407437968),(1230,702630266581557309),(1231,1026938926702100680),(1232,9298244511517399384240),(1233,76171219038350535755956428),(1234,2028404384168011861222355525255174),(1235,2170465435547780508135207559380998),(1236,11142315338119445266446),(1237,977373487780929670),(1238,19647258394225192691040270),(1239,1116976274834137143),(1242,14020088509751603503133),(1243,1071985919098314891),(1245,999920077649698963),(1246,32644945066126123295170586),(1247,1103514963975757970),(1248,139102986403949),(1250,8412715207792929251482),(1251,131951059804241),(1252,16710967385),(1253,1139544860908855483),(1255,1657454966879428688),(1259,109412398870107956040917039),(1260,14020088508102268911676),(1261,133605092835482),(1262,13577366650333239574576),(1263,7084252354570109820987),(1264,999917328870465671),(1265,68916963067816319242567830),(1267,1053964373361049804),(1268,7084387452663326171179),(1269,7969754636150751019153),(1270,16711876713),(1271,1094477526070509718),(1272,16712106089),(1273,1094477526070542490),(1275,1121530462131003561),(1276,119311374540934),(1277,12987016787981636993041),(1278,1099011914909311159),(1279,1094496769738989718),(1280,8296213655892576140887563882840074),(1281,1094498969164882074),(1282,999917328870744214),(1285,122059885224090),(1287,1094498968359362743),(1289,123617277192009961460531234),(1291,1121529914053034197),(1292,12215189619),(1293,13356005721448725102666),(1294,1121528814340014256),(1297,106115489833113),(1298,1292586425275514912),(1299,29319698112917294823981070),(1300,309519165813032273038830600224),(1301,10551803340134145040406),(1302,1139541563380875469),(1303,1071985919098437771),(1304,1585388571379499040),(1305,29319698112943136233275424),(1306,102815746965565),(1307,29319698112917294823981078),(1308,13577312604388730871887),(1309,999917328870269063),(1310,1085498367248097449),(1311,139101174235293),(1312,122408351372412926619615298),(1313,106114214789265),(1314,106115422724249),(1316,1589788262728417294),(1318,279807093454708262015361998880),(1319,74054712901327310658183185),(1320,684613670324084766),(1321,10551929453568162258970),(1322,1589788262728417302),(1323,37782510927659966457446429),(1324,999917878962176135),(1325,34156139369260889183813712),(1326,1089974476467519658),(1327,9187564040474582171816),(1328,111225344855148633803726895),(1329,122608969900166),(1330,16711876777),(1332,136905574195416),(1334,1071984269831356616),(1335,1139547611231781084),(1336,132504104607774),(1337,118209782268039),(1339,1925342),(1340,9298276039463033012434),(1341,1508759207657734176),(1342,29319845686895725909377038),(1343,240188175867049786649616834577),(1344,29319698112943135964528654),(1345,136905573965977),(1346,999914579554689163),(1347,139104530301141),(1348,869297544366366874),(1349,1418702609883824188),(1350,106114617516192),(1351,136905372827856),(1352,10551893412126692425745),(1353,96718234826095207838384153),(1354,12282380423),(1358,1139540462862344379),(1360,999917328870326407),(1361,130857051955366),(1362,999917878962077719),(1363,842273746773524627),(1364,8781442908838840983698),(1365,297137347420983308888509530152),(1366,11806479192865622130720),(1368,123616834470152191827386402),(1369,1288114707726852118),(1370,10551929453568162258958),(1371,122060556288027),(1372,1022605575949762050458300932138),(1373,702630267856855070),(1374,16711876725),(1375,34155991687204313848217632),(1377,100617059385486),(1378,9335169527061703000269),(1379,29319845722916825407553565),(1380,16617053865335653605904364094353457167),(1381,8597155608787634299030),(1382,11806353092076122865689),(1383,14020088509751939129436),(1384,1085498367248244934),(1385,132506319511753),(1386,1121527164267323593),(1387,1085498367919333575),(1389,1139516821147566234),(1390,133055068455091),(1391,16241131607),(1392,1139544311555875029),(1393,12282306710),(1394,73450582312183234219262006),(1395,111230362982079015997546604),(1397,62871706699349633019265160),(1398,999917328870596743),(1399,9187478466586318659737),(1400,297137347420929252496962289698),(1401,16175161566),(1402,37783211944482009621430304),(1403,1974487),(1405,103366643826845),(1406,999917878961684615),(1407,29319845686869884500394006),(1408,9335137998015148269772),(1411,8929224051753341321418),(1412,777500098112332844916797833275),(1413,10551893420373096783894),(1414,1135039612953690313),(1415,8634076146573316931722),(1416,73148646162831639058219212),(1417,133603213631654),(1418,76171182144862937690120394),(1419,86441406191725022686732313),(1420,2150183021712667094620374800023562),(1422,37782916796570231252451357),(1424,1139544862318362829),(1425,119311374540951),(1427,999917878961954951),(1429,1071984269831381206),(1430,1135039612953764041),(1432,16712081624),(1434,76171514199768712745590953),(1435,1026942225639629000),(1436,1089954680358510679),(1437,1094496770006950035),(1438,11806479192865622065184),(1439,8966117537701804040339),(1440,1121529913046376658),(1441,1121529913046393045),(1442,1094496768799236243),(1443,76171219038350535755956427),(1445,1661881594719895584),(1446,34156139369260888915304480),(1447,12987052816778589241376),(1448,896368328807712184896575864842),(1449,13355924648406880313355),(1450,16712106153),(1451,1044953322795352199),(1452,34155991763780352463994912),(1456,626472924403076050965243756749),(1458,138554908754137),(1461,34155991763778153507848224),(1463,116009685147786),(1464,846779546028163211),(1466,16644874355),(1468,1085492866535792785),(1469,94018647244934),(1470,1094505567106973866),(1471,106114684526737),(1472,309519165923712737481087778833),(1473,15369650290),(1474,1445681871819456526),(1475,123615100291544634567647238),(1476,11806479192865420779552),(1477,114859759342597481028821024),(1478,117269494144196338226946082),(1480,11806208973589042167833),(1481,122105197422654854925770786),(1482,12215189558),(1484,133605831155925),(1485,133606435135701),(1486,15200554014284406333471),(1487,71939720181062681064751242),(1488,122060556288147),(1491,100059182276633),(1492,1080963972637270070),(1493,1071985919098724522),(1494,1053945679448522926),(1495,103366643761299),(1497,9335079444071958773914),(1502,1094500068206264470),(1503,6899906535768877908119),(1504,98416425255046),(1505,8966135548799832473746),(1506,133605831139506),(1507,8966135551548611543186),(1508,12282355862),(1509,64684099083895969310842941),(1510,71939498770590350747713670),(1511,8781668101465398689926),(1513,1121527164266995881),(1514,1071976021816295590),(1515,1026938926769209543),(1517,1876088),(1519,16241721458),(1520,1026938926634582166),(1521,134706416558269),(1523,130857051480199),(1524,999917878962102422),(1525,599230082293228958457462407307),(1527,130872971751863002314694698),(1528,1121528814340161702),(1529,1071953480082833547),(1530,9664061455),(1531,13577312602188029493265),(1533,12886081569),(1535,102265051004955),(1536,1080966175620202523),(1537,12987070831177165439005),(1538,12322934001327489499150),(1540,105557411618831),(1542,1139516821147066461),(1543,23878683284360327426474001),(1544,8929093423722029793394),(1545,8412584590757808431250),(1547,1376286),(1549,12886278208),(1550,824256600088977543),(1551,1071980970490773638),(1552,1094505567106941094),(1553,1094505567107219622),(1554,76473376688251951876759690),(1555,132505715417264),(1557,1053964372689502346),(1559,1139547611231781052),(1560,1094492917286953099),(1562,1053911039865626654),(1563,1139544862251368636),(1564,67103352950441142543122578),(1566,1071953480082710663),(1569,999920077112582283),(1570,1058467972987986059),(1571,65289410570967669760229521),(1573,139101174456496),(1574,16241057822),(1575,136905372827824),(1576,1139532212565377168),(1577,914332989407846546),(1578,16241836062),(1579,136905574195369),(1582,133605092581515),(1586,999920077649698973),(1588,133053390708902),(1589,15772401839),(1593,76171514199768713148104873),(1594,127557711364185),(1595,1071981517696524455),(1597,6936818041062713122950),(1598,1818799),(1599,1139516821147631786),(1600,869294795520090166),(1601,100059182276625),(1603,12987016787981637378080),(1604,119311374590104),(1605,16712106225),(1606,1134986279256858705),(1607,702640713217220636),(1608,8781704123664945242278),(1610,132507124932784),(1613,13356005721448725102634),(1615,9150666055327558205606),(1616,62128917192734),(1618,8781713157805590397102),(1620,79172421288017),(1621,12282380463),(1622,8781677105915538825358),(1623,16644374648),(1624,8634098665670831399066),(1625,1139544861445783740),(1627,8228225254555254980759),(1628,846779546229465235),(1629,118209782366361),(1630,133603213631657),(1631,1949911),(1632,1859752),(1633,1026913085225517190),(1634,125355601223814),(1635,8781677100417913577639),(1636,819684821075894287),(1637,1094496769738989703),(1638,309519165923789313519502458912),(1640,1012654900665982928595003260938),(1641,999920077112828061),(1643,102816283967627),(1644,1085463728873414798),(1646,129758144315562),(1647,1026926829926490257),(1648,1094478076094898346),(1649,109413689245831),(1650,133603213631623),(1651,824256598142697606),(1652,125356607856775),(1653,8006783227888810475654),(1654,118211594469526),(1655,1117012018828206232),(1656,1067475172243120282),(1657,1080994218402103506),(1658,139104932831445),(1661,698140964632444958),(1662,118209782366355),(1663,15302320278),(1665,8781668110261558780038),(1666,12282290206),(1668,138555177189608),(1669,1135044011537342633),(1670,138555177189545),(1671,7651278878),(1672,16643940382),(1673,1376334),(1675,1071953480082833451),(1677,139104933011688),(1678,963870386016215063),(1679,8633913996085943459883),(1680,1376352),(1683,132506722255014),(1684,1094502817858248858),(1685,13023757126250176700438),(1686,279803768724178316658479456278),(1687,12322780866295170981919),(1688,52780920479773),(1689,52779712503823),(1690,6442835983),(1691,11806425149670160719904),(1692,11806208974138932191257),(1694,1621361843598065703),(1695,23878056036510077672480790),(1698,19647110815760756311769105),(1699,122601989398551),(1700,16242098231),(1701,16711983320),(1702,864753254150823951),(1705,117660629778465),(1706,102266863665267),(1707,11806461196059701379097),(1709,940872212958198065235281543201),(1711,309519165923789313518227292177),(1712,123315045737123898500644930),(1719,1288112508703596570),(1720,12987485162342346924063),(1721,963823652342865937),(1726,16644825270),(1728,9187573052623786729558),(1732,1085485169820164182)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568945 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x330a102c0870c85 0xb4226fc00f0016 0x45c1634027804e 0x346c28484e1047a) (w 0x121c0328bc0822f 0x3541fe8529096a 0x1a9c25c848f01f2 0x120428785331136)) (q (w 0x17d408b80d50ea2 0x14b211ec329010a 0x17d43d484b587fa 0x21411e82c703b2) (w 0x7a4120423d8652 0x17fc491863f048a 0x1c7425e83930d62 0x364109808707b2))) (q (q (w 0x200c42a883d01ae 0x1e9c41688570ea2 0x2b8423741e9830e 0x10fc222837d09ca) (w 0x8f231fc3fd0bff 0x11d405881870202 0x33bc222465b800a 0xe4400f47a1887e)) (q (w 0x18a4497867d0d2a 0x7e0ba85b90cf6 0x7c06a88db058d 0x220c0d4808707b2) (w 0x228c228883910ee 0x17d42bd82ad022e 0xca40428a77088e 0x116422a81870202)))) (q (q (q (w 0x14058865b08b6 0x1384634401f88ea 0x191c0a341a98baa 0x118c21986bf1766) (w 0x3dc06a85f50352 0xf6409143919312 0x1a9c25e83910dae 0x21428785331136)) (q (w 0x1d4406a84810652 0x11d400280b1030e 0x17e21c8c0d5003e 0x7a42fa852d09c2) (w 0xca404282ad14ee 0xb1c16184750162 0xa041aa452d8722 0xb0c2968add0586))) (q (q (w 0x7a41c8801f0202 0x11d4194808514ee 0x17d20f4c2ad0162 0xa0465784470352) (w 0xca404281e908b6 0x1d3c3d0401f803e 0x27bc41e81e3036a 0x5c40b980d5010e)) (q (w 0x123c25c86b11172 0x148c6128a9d185e 0x2142fa823b14ee 0xbcc03181290652) (w 0x6a618d8ce10526 0x114459f8b270dc5 0x6a4617844708b6 0x17d40c381010a46))))) (q (q (q (q (w 0xbcc0318329010a 0x2c418d8ce10526 0x1d420d4c005003e 0x4e618d89310272) (w 0x3dc24082790ee5 0x4e467f80d501f2 0x4e618d8931066a 0x29942ea84e10f65)) (q (w 0x169c0f4c31b1262 0x29dc2fa8139088e 0x4e618d8329010a 0x337c0e481fb0349) (w 0x312a0d2c2c3058e 0x8be18d8931045e 0x11d405881870271 0x160d48005003e))) (q (q (w 0x95c1868b7f0e95 0x1e2429d89dd163a 0x1ddc1948085075e 0x1df43c483d90f1e) (w 0x7e355898f000a 0x11d43c483d9097a 0x305a058c0050efa 0x15bc60b41a9893e)) (q (w 0x5b438280050202 0x2c600281010162 0xc345fa8623075d 0xd563be878907b2) (w 0x14043c4801f07e5 0x111c22d878d0baa 0x7e002877d0162 0x12643a581a906a9)))) (q (q (q (w 0x1754280878f003e 0x2c4223845b0f1a 0x7e0028329010a 0x102c0b681a90e09) (w 0x7e0028101003e 0x1e2418687e10e09 0x5b628289a08163 0x45c2fa435584f6)) (q (w 0x45c1408c16822f 0xca40428101003e 0xbe41ad4117800a 0x14a414482a7182e) (w 0x29dc3c3877707fa 0x24d430485f50aae 0x116c08084bd0d62 0x1df41ec81170f1a))) (q (q (w 0x2142fa85570f12 0xd6e002801f0652 0xd6c0bc8a3f0815 0x1e2200fc01f0202) (w 0x7c217435b9942 0x7e00281170f1a 0xbc416180bd16f5 0xa4c672819305e6)) (q (w 0x164c17c8ae6822f 0x1bd41c8c5d913b2 0x12e435586a9131e 0x14ec0d4874b0932) (w 0x1e2429d80b11a22 0x45c3c7878b0f82 0x21400f8a770f0e 0x16a2058c0050652)))))) (q (q (q (q (q (w 0x123c3a58c6507ee 0x164c3c785d9136a 0x263c36e877c8353 0x1e2429d81a90df2) (w 0x17542e884f90a02 0x113c22d877f0f1a 0x29dc3c380b1088e 0x45c3c78329010a)) (q (w 0x102a058c005003e 0x40405881790d76 0x341427940b1803e 0x172c3bf81a50872) (w 0x169c0f485b3088e 0x29dc2fa8c37038e 0x312c3c28329010a 0xc6c19b81790f16))) (q (q (w 0x7c0588117004e 0x7ca002c0050202 0x1d9c390830900f2 0x222c406887f1802) (w 0x1e452489fa803f 0x202c3b2871f025e 0x1c3c32287028163 0x27ea0d2c53b0fc2)) (q (w 0x1c9c10980791282 0x7c05881a51026 0x2c60088ce6803f 0x696019843913f1) (w 0xb042e7858509e6 0x7645328509058e 0x1ca20f4c4530353 0x159c32287010342)))) (q (q (q (w 0x1d0419b87c10e86 0xf6444e41f394ee 0x1f0400f43af810e 0xcdc19a81a304ae) (w 0xca40428a771446 0x136423e896c803f 0x17d42d28cc10dde 0x10be194808503d2)) (q (w 0x1c0417c80790c15 0x1d042b7821303e6 0x35453b87330e92 0x7641608289058e) (w 0x67c20f833883e7 0x3540f9801f064a 0x1421781d9058e 0x1cb200fc329010a))) (q (q (w 0x107e38081f38ade 0x2772217c18b01c1 0x2fbc36d86fd1ab6 0xb7c04887c50426) (w 0xce412b82f906f2 0x10bc13f8179066e 0x1c5a13fc1790672 0xb1c36580f50b5e)) (q (w 0x9fc0ec827b04f2 0x5e40c58339083e 0x29dc0f48005003e 0x250a00fc329010a) (w 0x7a603c89fb04ca 0x222444186450ed5 0x107e2d6874684ff 0x10be00f828108a5))))) (q (q (q (q (w 0x1952240c1a31211 0x7e00f8281085e 0x1b8a217c5ad0ed1 0x3d41c045238276) (w 0x189448186fe8703 0x48420c80ba8a5b 0x2ee07a8cbb087e 0x7c2238a6508a5)) (q (w 0x21742b388028833 0x1d042b387008a67 0x159e39987490e86 0x215438b853310ad) (w 0x67c02285bc8a67 0xfe40ec838106c2 0x2c9c21f82c70886 0x11342b3853301ea))) (q (q (w 0x7cc022c4470d96 0x7c23a84370832 0x7ce1948085000a 0x14ec37e85bf0bb5) (w 0xb7c657821317de 0x9e41bc80910f8a 0x288c19c82f904ae 0x9fc40840918346)) (q (w 0x1914401427f9122 0x215442b875d10ba 0x24405d827f089a 0x21402281f30346) (w 0x7c22380050652 0x7e20c843708ea 0x106400f82810ca9 0x1165fa8240803f)))) (q (q (q (w 0x1c1436d83e713b9 0x29c413c8bef0f12 0xce417c8c1704ae 0x1cac0cf82131446) (w 0x15243c3878f000a 0x322a048c01f0eee 0x357a05dcb31149e 0x1c1405d8789061a)) (q (w 0x15243c384810932 0x1e3c3bb874b0612 0xa9c10589348177 0x1e244ec86fd0c12) (w 0x126418480bb0f82 0x15243c380910e96 0x143958329010a 0x24600f87770f1e))) (q (q (w 0x1dfa05dc46715dd 0x1e2c05d81f38b66 0x2443c5820b9a22 0x143958329010a) (w 0x193c467401f803e 0x29dc11e87410b86 0x1ccc19480850b5e 0xcd412b833702f2)) (q (w 0x1c041f3872b00f2 0x1d1c23a87430a1e 0x288c002873f11c6 0x1752048c01f063e) (w 0x90c22388ab0596 0x1e463481c903d2 0x2443a2841f07ce 0x143c0bc82570e02))))))) (q (q (q (q (q (q (w 0x1d0c3958337066a 0x7c18f8a2308ea 0x111c24b4091800a 0x1cac1f4801f0c72) (w 0x7a623a8091000a 0x5cc31480591151 0x111c39c808707b2 0xfa42d7873b047a)) (q (w 0x1cac0488729025e 0x7c23a87430e66 0x16600281e90e8e 0x16400282810e59) (w 0x7a6043873880b3 0x8f668d85090a21 0x216c13fc0f50969 0x212c04383d9113a))) (q (q (w 0x8f44448329010a 0x2142fa8bdb0f82 0x8f43b581810652 0x7c02c809117b6) (w 0x192c04c82e6847b 0x5cc31286291206 0x21540be80870426 0x9fc2fa40998336)) (q (w 0x5f404c893282fb 0x21402c8091086e 0x8f42d785bb0652 0x1d8c10d875c8133) (w 0x2442d780990302 0xb5a04cc23d00b2 0xebc424417d84f2 0x1ea211ec5b3110e)))) (q (q (q (w 0x2ec657427f8502 0x214140823d04fe 0x16404c84750652 0x914043812284ff) (w 0x72417486610c96 0x84c09782c70512 0x22043b480f51976 0x16ec2d6828f101e)) (q (w 0x244194808514ee 0x26613f809900b2 0xf8419c876302f9 0x24404c81790302) (w 0x2ec17d877e8123 0xca4042801f00b2 0x86c49a401f8122 0x24402c801f0f0a))) (q (q (w 0x1660d4872c803f 0xc6419a815f0c1d 0x246002801f00b2 0x35422386e70f45) (w 0xac41ec8d2d0882 0x1f043a1853b0e72 0x7c53b874100b2 0x1ca424c8329010a)) (q (w 0x1d1c00287490122 0x3c5b74059800a 0xb0c5ed85f50a52 0x24658981d90526) (w 0x291411e842119fd 0x2445ed87c1003e 0xca4042801f00b2 0x5e435d83e880b3))))) (q (q (q (q (w 0xce40af82d68123 0x1daa04cca451312 0x6040488099148a 0x16600f805902f2) (w 0x2142d683970e89 0x1402c801f0652 0x2c4c27385f48123 0x11c467f40998526)) (q (w 0x29142d685af10ea 0x2443e085bb0132 0xca4042801f00b2 0x76410184ee82fb) (w 0x8f646e82408353 0x10ba13fc76305ad 0x16ec04c8181148a 0x5f4194808500b2))) (q (q (w 0xa1202cc01f0122 0x4e2013cc4b004e 0xc6c19b81790b66 0x143a2801f00b2) (w 0x9c0fd827b1626 0x7c02c8c4b0476 0x8ec3e08284804f 0x1646258329010a)) (q (w 0x4545324091803e 0x24c453b8cff0b4e 0x2c4c13d831b066e 0x2140138c4b03f6) (w 0x16400f80910652 0x4a40f4823c804f 0x337c63f82f30412 0x95c0bc80270346)))) (q (q (q (w 0x24c40028c4b066e 0x9e02c801f0636 0x1e2c19480850415 0x7c002872b022e) (w 0x4541174005804e 0x7e18d83370baa 0x9e6468499191d 0x28c0548387008d)) (q (w 0x2462588cca80b3 0x34a208bc23b0e15 0x155c51e413989aa 0x7a62ad8b7c82fb) (w 0x239a06fc2ad01bd 0x155c1f5420b8abe 0xac626c800e845f 0x1a3a165c0bf1971))) (q (q (w 0x17cc31042d78abe 0xc362bc8d0a85f7 0x31da1bcc4cd15e1 0x6246a243818abe) (w 0x6e0c0801a870f 0xbd20dec1bd06e9 0x15e459a437588f6 0x84664a8210872f)) (q (w 0xe5a1d7c19514ad 0x4540364397838a 0x4560308bea80db 0x101420a8351161d) (w 0x14ec43143e19856 0xfae0a08a8887d3 0x24b220aca7710c5 0x14b40b94419800a)))))) (q (q (q (q (q (w 0x1086626877e883f 0x213a0bdc17b1455 0x3c058442f95be 0x16ec0af80e50016) (w 0x2e443140b19312 0x57e1ee88be8173 0x252a060c0c11855 0x6e221bc1d10aba)) (q (w 0x157c64f44418522 0x46c3c0447183be 0x14c208dc5c90e32 0x31f406944758aba) (w 0x1ec42444818832 0x12d61ac8aa4892f 0x21a2273c0790f11 0x1443444ef8d9a))) (q (q (w 0x16b4433450f81a6 0x34c296c0050a53 0x157c0d482d68a67 0x29dc0e3853308e2) (w 0x57e132815e8a93 0xe3c2b3c3fd0905 0x14ec33289bd091e 0x1e044318309025e)) (q (w 0xaf22b7c75f100a 0x142b745a58612 0x152453b809901a6 0x34c00288650902) (w 0x31f4069800510d6 0x26604c85328903 0x21944498a770171 0x12040d0880510d6)))) (q (q (q (w 0x120604c80d3000a 0x21ac43280b91009 0x34c53b833904ae 0x12041e180d3000a) (w 0x31f404c80d3000a 0x143a04ccc7d0a1e 0x40e740b98a66 0x6c431786510c7a)) (q (w 0x2663e080988003 0x26453b831b0b4d 0x120620c80d28363 0x143e14986f719c1) (w 0x26453b831b0362 0x1429488688363 0xba418180008a53 0x6843af812f05ce))) (q (q (w 0x90412f889304b6 0x189431489030c96 0x17fc06a81750b2a 0x20fc3c0808707fa) (w 0x2e42bd85f50436 0x2184402885f0426 0x1420c8865082a 0xab40bc81b101a6)) (q (w 0xf0c44940018132 0x5d406a863e8363 0x60a181c83f010e 0x193430383030786) (w 0x20fc04381b1119e 0x14b42fa821b0e7a 0x218440288690f02 0x1420c8865082a))))) (q (q (q (q (w 0x26400083e501a6 0x27ea000c7c118fa 0x91c17840998316 0x304a0d8c6ef0582) (w 0x77c16082d70522 0x9445548c308437 0x6dc375424798ba 0xc0e07b894684a3)) (q (w 0x25e04b81130ef1 0x44e11f8d4d0489 0x205a11fc8f5190d 0x87466b43e587b2) (w 0x106629c85f0882b 0xbd41798291036d 0x14ce450832e8a5b 0x15260a281430d9d))) (q (q (w 0xe5640b8c090729 0x1ac42e286751181 0x15be13184bd16d6 0x15ac2d3c6051181) (w 0x16a613185c30b8e 0x16e6067819d0239 0x211a0d5c1ab0ef1 0x88451745bd810e)) (q (w 0x170e07b8aa68b7f 0x6ac0ca818d0e95 0x17160c686a48357 0x1e7a2e4c4a9090d) (w 0x26ac08e45c58b8a 0x6343c641218242 0x17c60e8824c8bb3 0x1d5a296cb710a59)))) (q (q (q (w 0x16422fcc8290932 0x207a2ffc0c3018a 0x2fca305c785031a 0xa44384460f84ae) (w 0x340a28bea8c43 0x18be1cd84828c47 0x18f61a883b5160d 0x18fe1cd81450911)) (q (w 0x279a322c3ff1375 0x95c68b462f8c5e 0x193e109851e8c8f 0x57a06fc0df0a69) (w 0xfec4f3407d80fa 0x70c64f415f86a2 0x6ec1284535836a 0x1d603a80a484a3))) (q (q (w 0x22a2328c31313b1 0x194442e465597ae 0x196e3ae885510ae 0x140469381fb18e5) (w 0x4a4172466194be 0xb4e16987e48ccb 0x1c9a347c07b0e05 0x60c3c046bb80f6)) (q (w 0x20820c1c1970e7a 0x65e3c38863031a 0x1b2e69c80db113d 0x1b361ed88fd1521) (w 0x17362e684dd0b15 0x1b9e0c380db1a59 0x1f12375cc350f11 0xfa443246f78516)))))))) (q (q (q (q (q (q (q (w 0x206c698875e87d3 0x9dc12941ab8356 0x33c077811e8df3 0x1c0646288228dff) (w 0x34da385c99d1099 0xf6c53f471f91fe 0x5b62ab816c8e53 0x22a39fc6ef05e5)) (q (w 0xacc28d408b83c2 0x18ca28dc84d108a 0x13da319c55f03aa 0x1d062af836703c2) (w 0x21aa3a8c55f17a5 0x1c7c4ec476387d2 0x1d9606d8b0a8e3f 0x2292394c18b0e51))) (q (q (w 0x21923b9c07b04d6 0x21a23d1c767032a 0xa943f645d98bb2 0x1e9e45c86c8854b) (w 0x242a3d9c31b186d 0x18c67047d184f6 0x16d444647d58432 0x16b43fc47db8b62)) (q (w 0x1e323efc7db0fee 0xac42e844ef89de 0x17541018bf28563 0xac62f982b103a2) (w 0x37e68e80df0ee9 0x5d201ac03519c5 0x8e41bc47e180f6 0x32fa401c56b0ad2)))) (q (q (q (w 0x203e069880b8abe 0x98c46080731149 0x2206532803c90a3 0x1f6c6a48467055a) (w 0x94428488590ea 0x5c2428c08704c6 0x19d445c832f02a2 0x2d6455f86db056a)) (q (w 0xcc20a8c3d90ad6 0xf2a039c8a500e6 0x9ac47744b5896a 0xae4447489380f6) (w 0x22b453485a308b2 0xf3c35f83570976 0x313c2bb8d390776 0x97433586a7045e))) (q (q (w 0x226c2ab850104ae 0x2c2c44388a50e46 0x21d44288087070e 0x1f6c3dd883710e6) (w 0xb3c06d88491a92 0x219c4428745030a 0xeec35f8b308573 0x140413b8c4f0aee)) (q (w 0x157c6a487db10ea 0xab462a82b901a6 0x52c0b587688b47 0x34e408582f90192) (w 0x4a435886750c36 0x225c51b84bd077a 0x1f6c43a84470d7e 0x61416780db1a92))))) (q (q (q (q (w 0x41a064c8850e8a 0x2ac430080370196 0x115422c86830c22 0x237c456807f0106) (w 0x19cc44d861911ea 0xb3c06d866b0cde 0xde13483d9030a 0x32e22a84590d05)) (q (w 0x20c15480b31349 0x186c46f810b00fe 0x28dc25e86b11172 0x111c440410781b6) (w 0x9a401b8d39020e 0x20dc439887504ce 0x61416787db0f76 0xf6415688850e8a))) (q (q (w 0xde1d1884910ce 0x41e47a89551159 0xcc455f867309f2 0x61416787db006e) (w 0x219c1ec88850e8a 0x1afc53240379092 0xf46a487db10ea 0x221c01b82ad10ea)) (q (w 0xab462a80950b46 0x15dc0648b30806f 0x229444382570a02 0x1c8c35b807b0ee6) (w 0xae4069855f006e 0x1f6c167818510ce 0xab462a80db1092 0x12f201bc8850e8a)))) (q (q (q (w 0xc3401e4095882e 0x32615687db10ea 0x1f6c53288750079 0x2c2c407403d855a) (w 0xf6425e86b11172 0xf42238867030e 0x1d1406d88491a92 0x20940648887110a)) (q (w 0xde1568c55006e 0xf612b805700b1 0x95c02bc2d701a5 0x95c132805680b3) (w 0xcbc69b80588193 0x7ac151865880b3 0x90c19783310472 0x263c325866b0aca))) (q (q (w 0x52e13186291136 0x5ae097865f0321 0x256c134c4b502e9 0x21c42442b99136) (w 0x141318824861b 0xef643380370fee 0x12ec1d681f91555 0x1a9c2b4856b0136)) (q (w 0x18a444d898f0c26 0x125c1f3818b02ea 0x20dc43987230192 0x1fdc598888710ce) (w 0x8840e340c9806e 0xb040788bc1183e 0x157c0ef8ac31792 0x1fdc424808701a6)))))) (q (q (q (q (q (w 0x290c2c641f9806e 0x21d40bc818d104a 0x125e01b87f710ce 0x1419c893b01a5) (w 0x9bc5ef45a38346 0x184601b87f705ae 0xc15183df1005 0x260c0a588c103da)) (q (w 0x16430887dd077a 0x18a444d898f0cd6 0x221c3dd887302ea 0x168c41284971662) (w 0x21d401b87f710ce 0x52c03b81f88297 0x16bc3c584470192 0x219c224844f0896))) (q (q (w 0xa0c59c84250852 0x12ec1d685688193 0x52e1ef86a70da2 0x5cc01080b501d5) (w 0xc34075c1750486 0xd240a5889b1156 0x117434e86a10c2e 0x32441b88730202)) (q (w 0x1fdc0028825031a 0x16ec433878b006e 0x7e6186878a83db 0x70411c89ed0ac9) (w 0x34dc34082d505b2 0x19ac368814b1182 0x20943dd883710e6 0x219c01b87f7000a)))) (q (q (q (w 0x34f41ef89908297 0xcc435c892f0ce2 0x36408180510bee 0x90c0b9824101ae) (w 0x226c45581f902ea 0x16ec0f687450296 0x111c3dd883710e6 0x1fdc0028825031a)) (q (w 0x40e433878b006e 0x22342d483d91091 0x14412818d0206 0x219c3c580370fee) (w 0xae41d2804e8207 0x212404383cd01d6 0x226c455895b06b2 0x3d400c866b0886))) (q (q (w 0x116c2e387450662 0x111c41b8873111a 0x63411d80c910b2 0xdc3fb8005104a) (w 0xf2a027c8670f16 0x105c02740eb810e 0x31a2027c103110e 0x34c43a81df0436)) (q (w 0x1fdc4128867000a 0x9d416b4103806e 0x7b607b86ae8297 0x1a9c04d81050979) (w 0x226c13587730c26 0x1c8c35b88490c52 0x219c03b808902ea 0x2efc125409b8206))))) (q (q (q (q (w 0x3012082c21d028a 0x3e40f641f992ca 0xcc319800a83db 0x21d40ef82c11782) (w 0x2e7210dc0370fee 0x2240ba86b71136 0x71c1108ac300ee 0x3242af81df183e)) (q (w 0x63401b87f710b2 0x1c43381030f16 0x2cc421c89708507 0x87414e42b98a02) (w 0xae4443809b1586 0x1e2c0c681df0582 0x1d1400688670206 0x35410d828301ea))) (q (q (w 0x12f204dc0370fee 0x26c5e4421b8d6e 0x229204dc0370fee 0x1e2c04b874505ba) (w 0x219c5e480d501ea 0x223414781030652 0x93412b8ac300ee 0x1fdc04d81df0abe)) (q (w 0x25c4524283806e 0x1fdc06a80f50f16 0x40c1948867006e 0xdc5e487f6853b) (w 0xd260c6878a8573 0x212403d82770e45 0x95c16e88a508e2 0x1d1404b8081038e)))) (q (q (q (w 0x8741108bf30f16 0xae406a81ed01ea 0x22342af81df0506 0xdc3fb809b051e) (w 0x26e081832910ce 0x1e4110c57d02e9 0x26c18687dc8507 0xd2443342b98f16)) (q (w 0x34ac25e430d8206 0x219c2bb83cf1092 0xc3406a809b0fba 0x9f45ef43498f16) (w 0xa3c2ab85010692 0x21221a4c8590192 0xc343c580c90daa 0x219c04d87dd01aa))) (q (q (w 0xd2642c8349110e 0x219c22c8455009d 0x18da027c09b0fba 0x116c22c83a588aa) (w 0xf2425e84bb074e 0xe9622d83a4875b 0xa7408582a91725 0x1eec33d82dd1aae)) (q (w 0x186404d87dd0206 0xf441d2866b0c4e 0x226c35383ad07aa 0x3540ba86290d2a) (w 0x212418682b90f16 0x10943fb80f50e8a 0x20dc01b88670692 0x10cc598429d90e6))))))) (q (q (q (q (q (q (w 0xb7444684b10b92 0x223c3b4810b027e 0x1a045208493081e 0x221c1d284b9053a) (w 0xeb41ec83d507a2 0x219c41b88731092 0x1d140f684250206 0xdc3fb834901ea)) (q (w 0x18a434a86270c32 0xae40ba889b0d4e 0x7b63c5830d01aa 0x3d43a2804f0435) (w 0x98443380370fee 0x5d444d86a70206 0x1f740f6872300f2 0x1e2c18680d50136))) (q (q (w 0x2164064821a809f 0x226c3538867009e 0x1c8c186807902ea 0x1f7406a878b03da) (w 0x7ac116404f8136 0x90405a80510042 0x248c0ba81730486 0x2872010c2a31172)) (q (w 0x21d467f409b8aae 0xde02780370fee 0xde2027c5a90add 0x8419740c983ee) (w 0x5c2010c6750662 0x2ce06b810b0166 0x2a02081c0870f79 0xbe420c41eb87b2)))) (q (q (q (w 0x19d44c7832f14c2 0x98c25e86b10d56 0x11dc58a41ed87b2 0x8b613288988437) (w 0xb0c14880bd05ed 0x50c06042618522 0xa760ef84f68183 0x32da042c0851035)) (q (w 0x2c5e642b98032 0x25cc169430d801e 0xd2605e879e85a7 0xe962a6854713cd) (w 0x2ecc1c781290f79 0x61440d43ad8906 0x61436543bd812e 0x103e0e882fa87bf))) (q (q (w 0x13b220cc263157d 0x15a222aca6d06f6 0x32b4129445984d6 0x6c419a445b8be6) (w 0x2c8c2ea41b18cce 0x290c3d4445d858e 0x213a24bcd5302f2 0x125e24b87171ae6)) (q (w 0x2ac0ae802b023d 0x15da08fc03b015a 0x1fca0aec5050aae 0x349a276c8550b6e) (w 0x15be0fd85cf0b0a 0x96043802500e5 0x1dfc3f58497107a 0x15de6c0885480e7))))) (q (q (q (q (w 0x2cac09485851795 0x17542e78171059a 0xcc419782b51a36 0x1ac427c86751172) (w 0x125c41e83f316b2 0x1cc069855f119a 0x213c3bf87eb1a92 0xbcc2b782108afb)) (q (w 0xcbc17c8d1b0e7e 0xf3c370456f8abe 0x2aca2d1c4970976 0x22e4198856f056a) (w 0x25a42d186b10cea 0x125c025857d10ae 0x1fac6a488cd10a6 0x213c3bf807301a6))) (q (q (w 0x167462b87a88adf 0x15f46c489a08afb 0x23342af85011b02 0x1fac6a4807301a6) (w 0x41e08386d88afb 0x29bc16689dd0aed 0xf6424785690a72 0x1fac6a488cd107a)) (q (w 0x1d740a0873e8aef 0x1424197815105f2 0x1b6c083867509f2 0x15f442b83d90aee) (w 0x213c3bf856f107a 0x34c4668853092e 0x1ce3f5804b00e6 0x116a083c02f06d1)))) (q (q (q (w 0x7543198a651186 0x5464298c7d0f52 0x23d45858c031a8d 0x1d7437e86fb1172) (w 0x2eb417c83190bb6 0x125c41e8b2b0b0a 0x164c22380d30a2e 0xe5c42b853b0be6)) (q (w 0x299402581510be6 0x1fac6a48d1b059a 0x15a20a8c8cd0b9e 0x20f442783d91696) (w 0x5443e088570a76 0x299468d8447059a 0x35240398819092e 0x1dfc3d488cd0fd6))) (q (q (w 0x11b2039c8cd124a 0x142436243698032 0x2154262855b0f52 0x1fac6a488cd00e6) (w 0x13142ad86c480e7 0x233428487eb1a92 0xcd40a8819288b7 0x309c42b82631032)) (q (w 0x142412b804b06d2 0x34c22d8a6509da 0x173a0a8c8cd00e6 0x1fac6a481510b3e) (w 0x1b520a8c8cd0a12 0x31d40c9884f01be 0x1c5c19c83350346 0x98c132883d1032)))))) (q (q (q (q (q (w 0x34c0a887c110ae 0x1cc12b804b092e 0x2992025c8cd0a12 0x18cc129802f13f2) (w 0x12c2af87510702 0x1ea40398257119a 0x18e423481dc805f 0x1ce0ea82528097)) (q (w 0x98c46080871709 0x31e063829a82a3 0x15a2132c3e70975 0x9961f38265181a) (w 0x1d7442e84990cb5 0x13c41bd810687cf 0x14140ea815d04a6 0x2d9459841078ab2))) (q (q (w 0x112c341445b9916 0xaa44d2444b8892 0x42c0f880170462 0x5d408683310166) (w 0x120c6298486802f 0x4360bf86f08167 0x2b0a0f8c1450a59 0xcb2154c55f17ce)) (q (w 0x2241434017802e 0x13c610e8bf304aa 0x2192282c89f0659 0x77c589456f831a) (w 0x1b3a2bec6d70aef 0x18ca2d1c0f701f2 0x15f45e48a65034a 0x77c16088710dde)))) (q (q (q (w 0x2c605883388afb 0x5da2d4c9050b49 0x20ca0bbc5a5025e 0x171e19e833f0a32) (w 0x2baa302c60514c1 0x1d3c61546118762 0x34da309c00d0286 0x67462346058c0a)) (q (w 0x18de10488fa8c2f 0x196616780db1149 0x224a1c6c50b0719 0x299437741898312) (w 0x33ac2aa450b9312 0x39c6868509003e 0xafc14882930a16 0x71c3a8401f8056))) (q (q (w 0x2712073c4370526 0x14b468483270a26 0x7c02e80610056 0xac60e282b10526) (w 0x2d9407382030b9d 0x13c2073c2930562 0xa4c073855f08b6 0xce200fc01f057e)) (q (w 0xef43c040e799be 0x39c04bc0970e7a 0x1082073c1790306 0x1552158c89b02e2) (w 0xa4c2f984f7078e 0xc9e2208033057e 0xdc4a985b307cd 0x4a40a082b10de6))))) (q (q (q (q (w 0x354002855b07c2 0xa442fa898901ce 0x110407880f90526 0x39e19387c1064e) (w 0x12244df85210bd1 0x14ac24642b1890e 0x7742f2840505ea 0x3372158c2b119ea)) (q (w 0x7760ee85e108f6 0x7742f780b70bd9 0x2de15882ed05de 0xbb43ec863d0bdd) (w 0x13cc28383e1116e 0x39c3e080b7038e 0xa4414989890bea 0xcc07c80f1057e))) (q (q (w 0x277205bc441064e 0x16cc01b40e784c6 0xa4c05b842e83bb 0x31f205bc44101f2) (w 0x2de05b80d3064e 0x71c158c55717e1 0x2cc217ac2bf0526 0x151c66e839d1602)) (q (w 0x262405b82f50446 0x1afc23480fc85eb 0xa4c17a845a864f 0x10741c5846c85eb) (w 0x81e2ea85cf040e 0x22dc2f2843313ed 0x7c2448a85001e 0x1c29684b100c2)))) (q (q (q (w 0x18fa1c5c0b7028a 0x17542e7832717c6 0xe2c08286ef0406 0xa4c0a284b10a5a) (w 0x262405b80070522 0xa4405b800701fa 0xe2e0a28ada820b 0x7c2082c10501a5)) (q (w 0x7c606980b7000e 0x2dc10e801f1585 0x9542f98a0a803f 0xafc05b82ed043a) (w 0x18402a83c4873b 0x26fc5f185e3073a 0x17542e783f1064e 0xa44149820304de))) (q (q (w 0x41407a82f5000e 0x7c405b8989001e 0x92a00fc0d3003e 0x3c00f840f022a) (w 0xa4414981f105da 0x41407a8989057e 0x7e06980b7043a 0x12942f685cb0aa9)) (q (w 0x1560038327034a 0x41600c84b101f9 0x2dc4c480550a15 0x1561498291057e) (w 0x343208ac4331509 0x2624377829300aa 0xae408a862280ab 0xc9c20d83890766))))))))) (q (q (q (q (q (q (q (q (w 0x1c5f185d10b9e 0x299400741159312 0x1c082863f064e 0x8ec02a81151312) (w 0xa4c14880b7003e 0x2c2c4b28d2e803f 0x2de305886080ab 0x4564e38ca910c9)) (q (w 0x33fa0f8c01f058d 0x33fa10ec01f1312 0xa4c294424b803e 0x6c45ba8c108573) (w 0xa4414982b901a6 0x9b42f841b1866a 0x2e414985f30cae 0x2e614981b105d6))) (q (q (w 0x2e20d8c21f08e9 0x7442c640b9843a 0xb040ec845283a3 0x144bd421d8172) (w 0x24fc165821f8f5a 0xa4605c8a950586 0x9841048d330b29 0x34c0c98005020a)) (q (w 0x16340fd833902f2 0x72454a81d10522 0x2e416180d50582 0x134c4fe81568173) (w 0x2e443c81c509b2 0x9b420740b9843a 0x55e4578c02820b 0x204c3b683850f1d)))) (q (q (q (w 0x746258892c8327 0x87625881050a29 0x41610e810508a5 0xd2c1a883690ba9) (w 0xe5c160855303fe 0x642f980fd017e 0x26342a9421d820a 0x34242cf846d0696)) (q (w 0xb1c0ff85d50b9e 0x41400c85f3043a 0x8762dd8bdb0b1a 0x1c643c080790c85) (w 0xc2c0028863100a 0x7fc2e78d090b0a 0xb0c16382890392 0xbe405c810501a6))) (q (q (w 0x3f405f833280f3 0x127c00c821d00f2 0xc942dd8bdb0b1a 0x1e619a81050172) (w 0x1e40eb8509040d 0x2f6c2c681050032 0x16140d440798b76 0x80c0f382c10b9e)) (q (w 0x16342f9807903f6 0xc4425885bb17b6 0x16ec5ed80b90b1a 0x34c00281d100f3) (w 0x40c06941d7820a 0x79e1ee83ca8207 0x81e1b683710ac5 0x2c619b831b0161))))) (q (q (q (q (w 0x39210ec0c3036d 0xa4616085bb1486 0x20fa15cc5a91455 0x31f4176c0d3000a) (w 0xb0c0188cc485eb 0xbd408282ec8617 0x7c60f882c085db 0xb2e67082cb036d)) (q (w 0x2a8a17accbd1a25 0x1882192c55f03c2 0x179a193c00d0286 0x1e82199cbc507fa) (w 0x32ac00c43698962 0xe5e2e481aa86db 0x16fa1cec31d15f5 0x12c418143bd8aba))) (q (q (w 0xf1625885668607 0x308a1e3c59d0b15 0x12c432243e18ab6 0xd562ab835487cf) (w 0x22a202c4a51589 0x1f54165408b8abe 0x30600680c08597 0x1962210c00d0c41)) (q (w 0x62c3664185830a 0x10de0d78b18885f 0x47a0b5c17f02d5 0x9c4083411f833a) (w 0x13cc0d285d4820f 0x5fe28481d9058e 0x1982123c00d048d 0x119c04844418aae)))) (q (q (q (w 0x11d604380d288b7 0x5d2108c5010421 0x160c21e41f983f2 0x12c4082848089e3) (w 0xc4618880018002 0xc44240c4530001 0x142e35d878e8623 0xe2a289cc4b0621)) (q (w 0x7ec2dd8bdb1216 0xc44000851303e2 0x242c5d781e3043e 0x2f6c05c85f50492) (w 0x40f881fb0b76 0x2e6188831b0a26 0x1f438c81a10521 0x1d7c03c8a7710c6))) (q (q (w 0x3543c0808702ee 0x7c41638289100a 0x219400082ed0582 0x2e4069800510d6) (w 0x1e40ec848080f3 0x1e40828c7c80f3 0x1f629d8b1c80f3 0x155c4d040b987b2)) (q (w 0x14043c08d3f04ae 0x7240eb8af305da 0x354058817903e2 0x1e42bc824b0586) (w 0x2c600085bb17b6 0x2f6c2ac8275198d 0x40f880790b76 0x34c00280b0820b)))))) (q (q (q (q (q (w 0x2bcc03c40b1820a 0x2f6c0b6830a820b 0x403c85790b76 0x1e04102880482db) (w 0xbb40b6828910c6 0x724002833505f2 0x4160eb81050162 0x41403c827b0901)) (q (w 0x16ec13d80e4820b 0x1e02000c0790002 0xa9c33186071616 0xcd419c82f902f2) (w 0x35416082890002 0x4140588805058e 0x218a000c2ed000a 0x75c002800115e6))) (q (q (w 0x52c069400180f2 0x842000c0790002 0x167c2e640058aae 0x2c6191816680f3) (w 0x39620082970b21 0x233a082c1fb058d 0x34046414b9156 0x1764413408d8012)) (q (w 0x17bc4e7833482cf 0x20fc0a8886482db 0x45c11e41518f02 0xad4556411797ea) (w 0x68618083de82ef 0x74e13785f303a5 0x1bfa0ebc0ef0b71 0x16f43c4420588c2)))) (q (q (q (w 0x17cc1c0822a8423 0x6860d0881a843f 0x25d43aa83131025 0x92613886ee8457) (w 0x536297814d0a6d 0x2c1c66e854b0d7d 0x120c244841300c6 0x89466e424b873e)) (q (w 0x92c1cc854b044b 0x4017424b894a 0x12a4190401d803a 0x86e10d858a8523) (w 0x203215ac3e51045 0x19d469b42ed87b2 0xf546b0430b8d62 0x1e32188c4b9097a))) (q (q (w 0xb7665d872b05ba 0x10fa119c3730465 0x103a190ca5919f6 0xbfc40b432384e2) (w 0xf7422c43358eb6 0xe06131856886e7 0x77414781f10039 0x12ec11984b883bb)) (q (w 0x19ac353832f065a 0xbfc312889b0c3e 0xe2e06a8bc88467 0x1dac408812f02e2) (w 0x294c258801c87bb 0x204409783dd0ff2 0x4dc06943dd8ed6 0x1dac408838507ba))))) (q (q (q (q (w 0x313c1dd809a826f 0xf7626285fe8777 0x33021f2c8f700b1 0x2a2c173435586aa) (w 0x103e2ad8c208803 0x104e25883fd1475 0x297a22cca010895 0x12061588c4f03f6)) (q (w 0xd5a025c59d0095 0x205a289cb9b1326 0x139c390452180f6 0x14a62b7878889cf) (w 0x2962295c26316d5 0x7842a1452d8ac2 0x23dc64341e197ce 0x13c456945379182))) (q (q (w 0x12c44d1835706f6 0x258c1ab87910aae 0xeec35f8a1714d2 0x13c62808557192a) (w 0x150e26f8cc10561 0x16dc2a9ccbf005d 0x1e7a2aec557055a 0x1a1c33486e50a1a)) (q (w 0x2ca2b0c9070d9e 0x10f22b1c3fd0962 0x12c435f835700f2 0xa762af829c80f3) (w 0x29f22b3c69117ed 0x1234243838f091e 0x1a9c51884828adf 0x5cc3dc889b071e)))) (q (q (q (w 0x1be22d4c56f0252 0x7c44a645b98ab2 0x32ac00081df0526 0xd2602e83488b7b) (w 0xf8416b82031835 0x1bba2dfc1df0002 0x2040008cab103e 0x43e585bd0b7e)) (q (w 0x207c140890a8b7b 0x6a461e45bf8002 0xbbc37782c718f6 0x77c40f85bf05d6) (w 0x1f2c2de81c70abe 0x44a642eb8002 0x1f2c1758caa8b7f 0x3dc60f42eb8002))) (q (q (w 0x79a2e4c55f03be 0x22440b87110ace 0x16ec47485c90f3e 0x82c27c82ad0b7e) (w 0x71c154829d06b2 0x95c56180770b7a 0x157c0ef82eb049a 0x1f2c5e480010f96)) (q (w 0x92416b40898002 0x93640f82499956 0x2062154c0010f96 0x276c0f38099084e) (w 0x18a444d86950d4e 0x18440d8bfb0fc2 0xb409580d50692 0x23415488231792))))))) (q (q (q (q (q (q (w 0x2243e588170ef2 0x2062016c0010e22 0x174c41385af13b6 0x16140318067034a) (w 0x25c465580351782 0xa1c0d481050406 0xb41298ac30112 0x43e5855f03be)) (q (w 0xb600087cb049a 0x1c4400085210ef1 0x306a016c001005a 0xb400087cb04de) (w 0xb600087cb05ae 0x1f8201ac55b0d15 0xda044c07b096a 0x1afc32a408d881e))) (q (q (w 0xda04cc4a70946 0x127c3964105978a 0x1b443538264834b 0x79e664870c8353) (w 0x272a126c3a90e49 0xb42129c4790b0e 0x21a2132cc4b04da 0x9b63c687250316)) (q (w 0x15e418d80010755 0x312c13c8c50850f 0xaa618d833705a2 0xc6c19b899905e5) (w 0xbae1688c4b04f2 0x3411485270915 0xbac14d80c705de 0xa1c1548a9d14ba)))) (q (q (q (w 0x2334132831b0002 0x7ec16840c78002 0x642fa42879896 0x33ca154c0c704ca) (w 0x161427942eb8ab6 0xa1c00c82eb0bd6 0x94c14282030552 0x9940008a5d05e2)) (q (w 0xc6c19b81a31896 0x6a438a4253818e 0x1a54075883f108e 0x4540b986291136) (w 0x1df448f81ea850f 0x2fd414387890f02 0x34c017825306b2 0x4a40bc82570002))) (q (q (w 0xcdc0d182850406 0x31c62582650636 0x18c2ad822884a7 0x18e154826504a6) (w 0x312c031827b05a1 0x8b445581a880c7 0x3a45fa8220845b 0x22ac02242538e1a)) (q (w 0x1c143c487810352 0x94a022cadb0412 0x8240698001045a 0x3a411041a995b6) (w 0x40d487f509ce 0x6a656d820901a6 0x1fb438c80e90505 0x34c00080450352))))) (q (q (q (q (w 0x1f4456d820904ae 0x5e40d1806315b6 0x9940638c4b066e 0x4017831b1262) (w 0x18e697882a808b 0x2eb2063c591006d 0x136c68d41a98636 0x18da116c03712ae)) (q (w 0x94e2978531071e 0xb2132c4b115e5 0x101c0d24085810a 0x6962058183093e) (w 0xc32139c2730671 0x1f8213dc5f304de 0xba2141c3db11fa 0x44a84285856e))) (q (q (w 0xaa6528878c850f 0xda15bc3fd006d 0x163c01b42d18b16 0xbbe262803685d7) (w 0x71a179c8d5006d 0x161401b41c78af6 0xcde2c48036861b 0xa6a1a4c583006d)) (q (w 0x167401b429b8af6 0xeae2d080368753 0xda1fcc3f9006d 0x100c01b43fb87f6) (w 0xa4e149803687fb 0xda201c59f006d 0xa5401b4297852e 0x101e2bd8952852b)))) (q (q (q (w 0xda205c57b1299 0x283c01b440f93b6 0x122e501803688f3 0xda24fca79006d) (w 0x27bc01b44a394de 0x13165708036896b 0xda26dc7b1006d 0x2d0c01b44e7950e)) (q (w 0x149e45480368a43 0xda297c57b1621 0x2c2401b44318862 0x159e59f80368a63) (w 0xda2c1cb45006d 0x2cec01b45859732 0x16265e380368b0f 0xda2c5cae5006d))) (q (q (w 0x24401b458f8f36 0x11f623e80368123 0xda2c8cce5006d 0x2c4c01b459d93fa) (w 0x168665e80368b3f 0x34322decc2f006d 0x346c01b45bf8af6 0x17365e180368b93)) (q (w 0xda2e8cc5d006d 0xe0c01b41398272 0x17665de80368707 0xda1bfc37f006d) (w 0x18e401b4217842e 0x7a60f480368bc3 0xa3a27dc4fb006d 0x46401b428f8af6)))))) (q (q (q (q (q (w 0x48e2bd81228233 0xda040c57b0101 0x1acc01b45e58c1a 0x10162bd84048bcf) (w 0xa02123c247006d 0x17fc01b42818af6 0x17c62bd87de8bd7 0xda0afc15f006d)) (q (w 0x195401b43c5878a 0x15562bd85548bff 0xda305c9f3006d 0x15dc01b43c7878e) (w 0xf861f080368aef 0xda10cc219006d 0xb2c01b42f585ea 0xcce19980368597))) (q (q (w 0xda22dc45b006d 0x2d0401b460d927a 0x7762bd81dc8c3f 0xda288c511006d) (w 0x39401b450f8a1e 0x86e10d803681cb 0xda125c57b0495 0x12c01b45638ac6)) (q (w 0xf761ee80368097 0xda289c513006d 0x27fc01b407980f2 0x13c627880368af7) (w 0xda296c52d006d 0xd401b44138826 0xde04c8036806b 0x175204cc7011019)))) (q (q (q (w 0x9d4002462189c2 0xadc61540058af2 0x18de137800e8c47 0xbe43f2859315cd) (w 0x14ec4ec8651159e 0x2a3c3fa8a770fe6 0xefc44b87fb0962 0x1aac4c787f10d7e)) (q (w 0x63c25c86a90dea 0x123c3a984670e62 0x1afc25287ed088e 0x2e521dfc5f10fe2) (w 0x157c2fa84350c66 0x126422f44358be2 0x16fc5ca445f8626 0xf9c14d8bac8b7f))) (q (q (w 0x1fa2319c4b114ee 0x15342f187f503da 0xd9c0ed855483db 0x2e540f685e90b96) (w 0x1e5c0d487e50c66 0xf9c31f8a770536 0x1fb406984470962 0x1fd20d4c7f10d7e)) (q (w 0xefc0d441db8776 0x1cc43f6818f086a 0x17c42df875308ce 0x7b62a684808353) (w 0xa6e3fd85f1038e 0x19cc47a8c870fd1 0x65414d87f51a6e 0x1f8c3a982ff088e))))) (q (q (q (q (w 0xa6e3f680d30352 0x7f62a5832903f9 0x2b1c12b826303b5 0x1fb42f881fd091e) (w 0xbfc22380d30536 0x1fec0d487e30ea6 0x1afc2f841db9016 0x4c421b41fd8fe2)) (q (w 0xb94131826713b2 0x1fd430486f505c6 0x1ac435485970afe 0x300c57a81ef08be) (w 0x12641d786df0be2 0xbfc22387ef032a 0x76c0d487e30ea6 0x17ea098c7ed03fa))) (q (q (w 0xbe44e041db8696 0x7f63608ab90656 0xbe40948cf10bdd 0x7f42c082e305d2) (w 0x321c35886a70c12 0x31f40698d1f0fd2 0x1f8c22387f1116e 0x1f3a0fec4b10fe6)) (q (w 0x111c0fe87fb0612 0x1fb40c781a90fc6 0x118c3f886bf0ea6 0x11020fec7f30be2) (w 0x99e2bc83bb04ea 0x71c13381fd0fe9 0x1f942f887f10d7e 0x12c412541318262)))) (q (q (q (w 0x17c435f81a91016 0x1dd2098c1310fe2 0x2bd4304857f0b4a 0xc2460184990d62) (w 0x111c0c781310ff6 0x1fb40d487e30ea6 0x1cc423385f08263 0x16cc01741318262)) (q (w 0x2892098c131031f 0x1cc20d4cb17089e 0x320c38641fd974e 0x320415287e48497) (w 0x2ae0bc80ab04cf 0x9d615283390fc9 0x28a050c0a102f2 0x5e405580a104ce))) (q (q (w 0x28404f82748143 0x3204056409f82f2 0x27419c40a382f2 0x27c15287e50146) (w 0x2e5204ec0a102f2 0x276125809d0082 0x7f204fc28905d5 0xb4c00b409d813a)) (q (w 0xb4c55640a18fca 0x222051c09d0fca 0x176a044c89b12b6 0x7f633680ab8dea) (w 0x2b42125c4b10879 0x62c009426795ae 0xdf45ea40138f5a 0x144c3f885fe84eb)))))))) (q (q (q (q (q (q (w 0xa6e3f884a1094a 0x4142f580bf0bb1 0x2de405340bf8b12 0xf641ed87f50e1a) (w 0xdfc27942a58fe2 0x149c2c283c708de 0x5142c580f30062 0x11143f880bf090e)) (q (w 0x300a169c2b70962 0x1dd416987fb14aa 0x319424387530252 0x12c422280d5013a) (w 0x149c3f68447056e 0x17fa169c7f1017e 0xadc2588a0b0d7e 0x32040d342e98fe2))) (q (q (w 0xa40f380a5014e 0x5cc06a8077088a 0x226c3ba809d02e2 0x116c22384b90d4e) (w 0x162c1dc83c10122 0x4a40a08145095e 0x12c404e849f05d2 0x123c3f880bf056e)) (q (w 0x22e46b740a789b6 0x12e425286b113c6 0x24422387ed014e 0x2740a2858b0eea) (w 0x1fc405f82b70962 0xcc27940a7891e 0x176409c84b113c2 0xdd2194c2b70fe2)))) (q (q (q (w 0x132c19487970ba2 0xa5c23e840f05d2 0x136c3f880bf020a 0xba409480a685d3) (w 0xedc1528a32814f 0x22d41ab87e90fda 0xd8c01484470b0a 0xd642c584130122)) (q (w 0x121c169838f028a 0x41405f80a7078a 0xadc25887f1013a 0xa9617789e6814f) (w 0xadc169c4b11541 0xcc4f0808c85d3 0xce25882b705d2 0x1fa45478c870fe9))) (q (q (w 0xf3c152852503b6 0x226c3f686a7146e 0x354079877502e2 0x274048844705d2) (w 0xadc2438129014e 0x2e7c3e3408d8962 0x1ef4272807711b2 0xd5c1cc87e90666)) (q (w 0xbac1ac837d083a 0x30c3ba84450af6 0x2343cb84fb017a 0x121c1c7812900ca) (w 0x12c43f8809d078a 0x27a046c0a7056e 0xc2457a82e50b26 0x27e3fd809d0fc6))))) (q (q (q (q (w 0x1dd457f8367096d 0x27c2c181450376 0x2cdc3a9840f0252 0xadc25882c5116e) (w 0x18241ec848f014e 0x2343f68c870d62 0x27422387e90fe2 0x2d5c36a87c683b7)) (q (w 0x5140dd877513c2 0x1f4c31142a5813a 0x12bc14d80c1054a 0x1fb420d80a70292) (w 0x11941bf84470fd2 0x76c1a589e301aa 0x1fc415b84b1011a 0x286c28987f28537))) (q (q (w 0x5043fd840f071e 0x130414d87530952 0x321c35386c1014e 0x27422387e90fda) (w 0x76c3f8808d0696 0x286c17787f28537 0xa963fa84c10ff6 0x12a43a9817b0ee9)) (q (w 0x1ac445c80a7054a 0x1fb464386a70d82 0x1cc404e84470fd2 0xd2c4f180d508ca) (w 0xadc258808d03b6 0x1fd414d87e30fe2 0x4a457f877482f7 0x3540bd838f081e)))) (q (q (q (w 0xf640ed834b13c6 0xadc258809d0fea 0x1fc404687ed091e 0x27c3a9417b8fd2) (w 0x3544f184a7094a 0x12c4094877502e2 0x1ac430488b9056e 0x2743f887ed0972)) (q (w 0x27e046848f088e 0x12a445380a30ff5 0x28ac39487530e1a 0x11843ba848f013a) (w 0x282c06a838f0d7e 0x27c09c85d9081e 0x225c15b84b10fc6 0x12e435888b90cea))) (q (q (w 0x111c04e87f10fda 0x155c3f4808d091e 0x229c050409f82f6 0x1ca40ba804d0e1a) (w 0x118406a873102e2 0xecc09c85d90d7e 0x1e543f7838f08f6 0x22e433a88970fce)) (q (w 0x1fb425c86b10c36 0x123c223809d0fe2 0x155c3ba87e9011a 0x1be43e340a182f6) (w 0x104c4f0870d11b2 0x4a40dd842f02e6 0x2842078583150a 0x5ec2ab809f0eea)))))) (q (q (q (q (q (w 0x29c15b84b10fd2 0x1fb425c86b11172 0x2342478447013a 0x28617780a6813f) (w 0x1dd2051c6f50bb9 0x177437e88b91456 0x15ec06a848f013a 0xb143a983090962)) (q (w 0x149c1b088b70ff6 0x5ee04687f1013e 0xbac144801b0ee9 0x1fbc3f1817b0b26) (w 0x1d4c15b87e70f2a 0x22dc3fd87ed058a 0x1fc404f852706c2 0x9543e3417b811a))) (q (q (w 0x17441c7806100aa 0x3043ba8797150a 0x27405084e902f6 0xd6404880a7056e) (w 0x27c2bd80d50a4e 0x1fb2050c7e90962 0x1fd43e387751a5a 0x1fa405085570abe)) (q (w 0x123c04f857b01aa 0x23604e84b1011a 0x151c273826706ad 0xba04fc2ef0d46) (w 0x1fc42d985f10d7e 0x7dc15183168143 0x230469b852b0472 0x1ac433a83d914c2)))) (q (q (q (w 0x29e64386ab131e 0xe642a58c450449 0x4a4513417b895a 0x2744e2877511b2) (w 0xc2c3f241db8fe2 0x1fd417c831f190e 0xec41da8a8f0bde 0x1fd2112c4ad013a)) (q (w 0x8940ed83d903da 0x111c3f4817b038e 0x2841a587ed0262 0x63c25887fb0f8e) (w 0x263c0b6417b8be2 0x321c05386ab0fca 0x2743ca87ef07b2 0x1fd43f487fb05c2))) (q (q (w 0x1fc41a583510956 0x111c0a487ed0f8e 0x4c4256817b063a 0x16fa053c0a10ff6) (w 0x29e2f880a70bae 0x11b2098c2770775 0x2841a8834b1016 0x119c0c740a1814e)) (q (w 0x1e5a050c0a10be2 0x2562053c13b027e 0x1aac4c786dd0a76 0x4720a4c6a90dea) (w 0x277c414403f807e 0x21c3c2416d8456 0x6c4069855b04a6 0x1fc20bdc4d709a6))))) (q (q (q (q (w 0x134c2ce847d0396 0x2dd20d8c4d9038a 0x76e0d881cb9312 0x2cf20f6c27707dd) (w 0xc1c5c14225816e 0x7b464a42398c1a 0xd4c1a785590ae2 0x8920f6c4d709aa)) (q (w 0xa24153865d0cd6 0x71460d83010c1a 0x329443681cb01a6 0x135c2698c9504ae) (w 0x7143e281db1012 0x24420e5c55703da 0x24c20edc9310522 0x136417085e90522))) (q (q (w 0x214a0e5c1cb09ae 0x20240d885b315ee 0x123c1f941b18396 0x16d410587f08397) (w 0x134c2ad8ca483db 0x134c0f6422589ae 0x11f442941ed89aa 0x7b4105823884a7)) (q (w 0x89626a84d3044a 0x8e63f885b117b5 0x95626a84d30416 0x95406980b70a19) (w 0x76c3e2822510da 0x306c41884c91012 0x6c44388861038a 0xbe4498887c83b7)))) (q (q (w 0x19d44c78d3701ce 0x111c64386b10d56 0x5ec43680b71a96 0x16b443c884307b2) (w 0x218426c84d30b3a 0x71460d826303b6 0x94a05bc1b110e2 0x1fc42da817b8b6e)) (q (w 0x136426980d3016e 0x16740bd87f0816f 0x136426980b703da 0x411c40b783b6) (w 0x17143d640b7816e 0x16c032816482f7 0xb7 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1581239),(1,36271648783038509220282407),(2,136905372475567),(5,15302197383),(7,15302197387),(8,15302197395),(9,5387097863744825597983),(11,239478555724302879372056982676053456799775627191435274),(12,14966702233),(13,2535548817783202240660741470543901),(14,14362820694),(15,1121499123834839191),(16,71946493676246668789299004826024402958),(18,23878683261842879380979743),(19,9297861653862831333457),(22,12281446446),(23,14362787926),(25,129207045775474),(26,1058463571317407858),(27,9187505490932861739122),(28,9150639005139001606187),(30,3407841001077535926276414782881841),(31,6235720156976914792583),(34,139102583791803),(37,76473745596116228095180914),(39,36574175444396339576037408),(42,23879015370789649801011222),(43,12282363950),(44,11806740428032691372064),(45,8117481711128026448011),(49,12322758346097809547295),(54,5050884557557899726109563908374667),(57,1071953480082858126),(58,515044717463179285298995609736),(60,75264044954697659978416242),(62,309519165923789306921090285597),(64,837770147750289523),(66,122608432898112),(68,8377184876975509313405343580282897),(69,96768768483463),(70,118209714733110),(71,11678122127),(72,118761685311602),(74,12987629356696400953376),(75,12886147105),(76,8855301948774091194429),(77,136905372598448),(78,12214255649),(79,9335137999664885563506),(80,119309226369078),(81,1878069771875614780),(83,819741454247182390),(85,1878069771875745852),(88,623988277804297944960393756820),(89,8191345276106266869906),(91,229),(92,309519165923789306371334471709),(93,1121518367435841689),(95,8412733229337324994674),(96,1053964371145973907),(99,124258908258418),(100,36271648728984866989113378),(101,123314123386405014953541657),(105,1425454),(111,117659959230487),(112,11275468816),(114,1017931725836279922),(115,111225787599529898595065903),(117,12322785372643577421855),(129,52591188072104872689000474),(130,124259243802738),(131,1085491769372958889),(134,11806208973589243486237),(137,11142698173774585741350),(138,16107307089),(139,594269252609198019654694723610),(140,71032620114087275387732082),(141,10470162465),(143,534852967607865303783185719431),(144,50780788071051228687237254),(145,16643940430),(149,100615112966278),(150,12214526030),(152,1121528812125151377),(155,708176664100139236426242064415),(156,128107534303346),(158,623988277804297944960393756812),(164,874060927979944468760570224700),(165,15237492522483032907790),(166,1071985919098699944),(167,7859033637662647066764),(168,72539091244504667975401504),(170,2914887322415409610766),(171,10588994101594923728925),(172,106394622792095407274688544),(173,136355548889143),(174,132505111232681),(175,1053964373361074290),(179,136352327729185),(180,136353804714048),(181,19647221500728248306376718),(182,9298023806543120015419),(187,96718677547955176427749399),(189,864771402066083873),(190,132506319249577),(191,136904365760681),(193,10201727009),(194,2398324453952106733582),(196,34155069282443883503075345),(199,14362787955),(200,11806208973588706598929),(201,86447494099214436525146126),(203,128655746220065),(204,136355549462640),(205,16644751438),(208,475406757559489587491872391193),(210,106113073422369),(212,240186664709775253519741476889),(213,12886179873),(217,23757471843),(218,91819019944070),(219,94018043199622),(220,98416089710726),(221,124804368777350),(222,13578425000094364835885),(223,16711753881),(224,14905419600110310195234),(225,92918531571846),(227,15705333875),(229,12987503185538090393632),(230,10551974491763392094230),(231,1324087979945549830),(232,16644825184),(233,1004398935513636999),(235,7932807100959110078600),(238,117660026454131),(240,9150666055327558262919),(242,15772074014),(243,819734300642762767),(244,129206173646962),(245,34155733468823776454246414),(248,136901748514982),(249,14362239006),(252,279803768244540444497489870862),(254,1445724207648178236),(258,564565645203929936007949082760),(259,1657386792527667271),(261,127558516924591),(263,17780452848009533727295386665674227718),(264,131948911910927),(267,1139547609687883890),(268,846779546565034098),(269,623995533130337292228499316850),(270,806238351946498182),(271,70730536273670254154342569),(272,14508844018487257410486286),(275,128655344124075),(276,128654538793098),(277,1135009371148263485),(278,1139547610962870386),(279,132504641470609),(281,390660774542806199975480254115423709274138),(283,62870046285209169762017416),(286,14508844018487257410519054),(287,15827815375332908326944),(291,8781618549774399660146),(292,132506453467311),(293,118761685926086),(294,1116971880478400527),(295,66800826302568819349110920),(296,76171182144862932320731270),(304,102816619511955),(306,16175161559),(308,55501070142877549440903508809371344910),(310,136349106503713),(313,106114617442449),(314,130856447975590),(317,8412719697646983454862),(319,11275567132),(320,102266863689843),(321,29319845682366284872990737),(322,11584821020907001929754),(323,16644579424),(325,106114214731921),(326,1360184397399375886),(327,16644751475),(329,102816619585650),(330,100617327632498),(331,102816350888050),(332,824242854582894622),(334,124258102993071),(335,11584825526706659303450),(340,1116976276981882910),(341,10551785325185745502233),(344,136905372745894),(345,1080992561818869838),(346,1080969470195408960),(347,14430134386),(348,37781108803955435071840278),(350,11584825526706189361181),(354,125359158263965),(357,6936818045460558168178),(358,138552827887740),(360,134155586912370),(361,118211594076295),(363,12282364079),(365,136355549724784),(366,74961333740315296645193758),(367,16107503728),(372,118207567421554),(373,134154512908402),(374,8855274878243026100282),(375,15772442738),(377,842271545871089778),(378,102816619053134),(381,1004403334030155942),(385,118761685704851),(390,134705409581170),(391,114857251103395480815124540),(392,8276094665860160089353458796740640),(400,67103352950441140731068446),(401,1085490118025142441),(402,124258304254087),(403,1053945129424240787),(405,13355929156955920621615),(409,8191322740514668855410),(410,864776895597092923),(411,124808731189362),(420,134705409843314),(426,1135039612953845953),(429,131947905556510),(430,16617114724944771795730637837180223498),(431,1468220762355195910),(436,9150553451042148909206),(438,122607828877465),(441,13577312604387052888081),(444,36271648728982117673140258),(448,13577312604387119996975),(449,118211527385202),(450,10551803340134145040398),(451,2398328957001978265617),(453,12282355735),(454,7969930299079226892424),(456,7708226848519302078217482333413468),(458,3894502447669697258207946639400982),(459,9335052415875916447777),(462,139100771729565),(466,9335137999114257268946),(468,139104933027954),(469,139104664330354),(470,344403642825109284231253845879783929667598),(478,129207784300683),(481,106113610686560),(482,120960709116018),(494,129203019341938),(495,2398346975798534291481),(496,129208186880114),(497,111234162421339913628229664),(498,13024225536897521778720),(500,1080992561818869856),(501,106115422896285),(504,16107839632),(505,12987016787981905813536),(508,118211795902578),(509,14295916658),(510,14161174642),(512,37783211921946417352228890),(513,136905641074802),(514,1139547061341495411),(515,117660630016064),(517,136352327688256),(519,118211057238130),(520,9298239962829606887517),(521,118207097659506),(522,102816284008587),(523,16712081497),(524,34155991687204313848209440),(527,2535566137458255851763176300560398),(528,8633918500243380584595),(529,8855491099955487432747),(535,3579082724898160984081),(536,9335174022963138322546),(544,76171514199766513588027566),(549,123314123386405015691821122),(552,136353804386393),(553,16711606440),(554,1071984269831356625),(555,136352327458880),(556,3189142692455342283396361881810283811928391690),(557,1121514514984001650),(558,9187523501482006995110),(560,1026940026482163865),(564,1121521666105114777),(568,9150666048727602815144),(569,136349643104280),(570,95662813470735),(572,1017928977057505394),(574,134155586953330),(581,1017935575871864946),(587,14362001441),(590,247617025508219547944967749660),(591,9298276030116244635762),(593,1139547610761887858),(602,842273746773524594),(607,2535581007247682056356713288040480),(609,100616656593031),(610,1139534964968824946),(611,138555109589116),(616,297140974714950986839901093940),(621,124259646742642),(623,15302197415),(625,136905372663977),(627,139104060350578),(630,128657223237738),(631,76171477058537498595442720),(632,1121528812796248178),(638,9298275991627162722397),(639,1621361843598065704),(642,19647258430245742634549270),(645,1134986279256711183),(646,20771479611373918284407259527203119136),(647,8633923006042635354226),(648,1139547610224590962),(649,1058471271321927794),(650,16644751528),(653,109417084915129649931599914),(656,1121520566459342962),(657,9150292210922848043128),(659,118761685827698),(660,131948912058401),(662,623996741539576004203577925746),(663,70730351792734113755660403),(664,777500097337560581117741334587),(665,19647258394225192691089440),(666,74962256325243355343700102),(667,279803768576604373966018437152),(671,16643711054),(673,136905372762280),(674,12322825909438941618190),(676,1080966725309087856),(679,131957302051020),(680,76171514199766513722564816),(681,15973400662),(682,127556637737075),(686,1974327),(688,343044507442738779007729504566237886537760),(689,8117535768617138929778),(691,8191327264456335057010),(694,102258474082319),(695,549708851730272677939047038990),(697,1134992874514653262),(699,102816619552882),(701,999917878961684594),(702,1080966727188471920),(707,999920074092601458),(710,15302320296),(711,1135043460707270770),(712,102816619225202),(714,14206428078128464511811598),(717,15053083660431359901748),(719,102816619479154),(720,102816619503730),(721,8855405529915917942896),(722,11585118260681968443421),(723,13614206068893428342816),(724,549708849627267291789582917646),(725,138555110105300),(732,1085463728604979342),(734,1139547610761625714),(736,1085492868750647441),(737,968376736504135827),(739,199027308986435),(740,139104932921458),(742,8338874179505261527154),(744,118208976740466),(748,1026938922876452978),(752,139104932790386),(754,102816619348082),(755,124257096065138),(760,16644489331),(763,14351864145614343323654),(764,9298023790046486437952),(766,14315123789751604543522),(767,8412688193342796300402),(768,15089733908562725388294),(769,15089887040847405711394),(770,279807093454649707523289243680),(771,3514655),(772,3547451),(773,842273747041992818),(775,1071952929722818609),(776,7564079388915934544008),(777,1053964371146162323),(778,23878019120503932116525078),(779,65289410557456870878118033),(780,3449113),(781,3547417),(782,46849454574777929994330134),(783,1121520566325100658),(784,136905238446247),(785,8634076143821182287986),(789,16711876775),(790,1950141653927059470),(791,1053964373361049739),(792,1121518367435989142),(794,14499591248083033849922),(795,1026918033564770443),(797,3186983),(800,3350823),(803,1071952929722081323),(805,3481903),(807,13355924648406880313391),(809,15975704609030874193934),(814,3383611),(818,1414215499172503602),(820,80273610948675),(826,3547457),(827,14647165200672710262850),(828,52174511276858908223245567086349860904),(830,3318087),(831,100065759387672),(832,14942313105852063088706),(836,212947450041573385342862573574),(839,5756032712776511356943),(842,3481935),(843,3514703),(845,2892119),(847,2434136767347830231678982132613144),(850,80273610948638),(854,3023201),(863,1121521666105204940),(864,3383659),(865,3416427),(871,1080944184179867760),(874,279803768576604364068803043350),(878,111225787599529900205940815),(879,4612122915974116933661),(881,1116972981198831736),(883,279803768724178321057532600345),(884,3579064710499651502097),(885,1080992561818869790),(886,1418702609883955260),(887,15302287528),(890,3416445),(891,1135013219238289532),(892,8892402596457726746766),(900,8633918497494601515146),(901,1134992873239355453),(910,279803768576604378913216659487),(911,309519165923766780676683456544),(916,3579082724901046706193),(918,11275534360),(919,12282175623),(928,124259243778183),(935,1053958323832209555),(936,136904365695145),(945,1135039063197065312),(946,86441110935733452277014553),(952,34156139261156903793066016),(969,37783211921949166198521888),(971,819735405792378934),(975,864771402066083904),(976,74961592138866218084008086),(977,1080949679992610849),(978,80273610948686),(979,2973983),(980,14362673238),(982,80273610948704),(983,55011437891655852034883615),(985,9335151511563211907259),(986,16175055023),(990,23879015370781403396653070),(992,1974494),(993,136355548913776),(994,16912810108),(996,1058466872805515403),(1001,819738705199775883),(1003,139104932790485),(1004,626472924366164552817562976456),(1008,10551893412126692392977),(1029,1761455),(1064,34155069282441135797829663),(1098,12322934001327489499206),(1101,3383583),(1102,29319661219454985995280398),(1106,19647110820264355939139598),(1107,8892402627796627103889),(1109,3383599),(1110,12986944725439260139551),(1115,139103523545288),(1116,3547423),(1117,1058448728514674830),(1119,309519165923712734181814820878),(1120,11806425149669892284448),(1125,16644489303),(1126,16644751542),(1127,11142315338119512449038),(1132,100059182391311),(1135,10551974489564368805902),(1136,19647258443765338347929626),(1143,19647258394216945615552526),(1146,3514721),(1148,132504104542368),(1152,86322065752122),(1153,3416379),(1154,2580767),(1157,15302221992),(1158,29319845722916825407553568),(1159,19647258394225192422604814),(1161,138555109851260),(1163,16644489294),(1165,12214599767),(1166,117660630564928),(1168,14362787870),(1169,3547439),(1172,100617260753046),(1173,9335079444071958790344),(1174,16644751456),(1177,136353804664890),(1178,16644751390),(1179,16643448862),(1180,16644489246),(1187,999917878961684627),(1191,136352328237120),(1192,16644489312),(1197,3383631),(1199,1589814654229069838),(1208,127556637876399),(1215,7563885732483294199948),(1219,1000285777286411089550051131417),(1223,3481969),(1231,1026938926702100680),(1235,2170465435547780508135207559380998),(1236,11142315338119445266446),(1238,19647258394225192691040270),(1239,1116976274834137143),(1243,1071985919098314891),(1250,8412715207792929251482),(1251,131951059804241),(1252,16710967385),(1259,109412398870107956040917039),(1260,14020088508102268911676),(1262,13577366650333239574576),(1264,999917328870465671),(1265,68916963067816319242567830),(1267,1053964373361049804),(1268,7084387452663326171179),(1269,7969754636150751019153),(1272,16712106089),(1280,8296213655892576140887563882840074),(1282,999917328870744214),(1285,122059885224090),(1289,123617277192009961460531234),(1292,12215189619),(1293,13356005721448725102666),(1297,106115489833113),(1299,29319698112917294823981070),(1300,309519165813032273038830600224),(1301,10551803340134145040406),(1302,1139541563380875469),(1306,102815746965565),(1307,29319698112917294823981078),(1308,13577312604388730871887),(1312,122408351372412926619615298),(1313,106114214789265),(1314,106115422724249),(1318,279807093454708262015361998880),(1321,10551929453568162258970),(1325,34156139369260889183813712),(1328,111225344855148633803726895),(1329,122608969900166),(1330,16711876777),(1332,136905574195416),(1334,1071984269831356616),(1337,118209782268039),(1339,1925342),(1341,1508759207657734176),(1344,29319698112943135964528654),(1345,136905573965977),(1346,999914579554689163),(1350,106114617516192),(1353,96718234826095207838384153),(1360,999917328870326407),(1361,130857051955366),(1368,123616834470152191827386402),(1370,10551929453568162258958),(1371,122060556288027),(1372,1022605575949762050458300932138),(1373,702630267856855070),(1374,16711876725),(1377,100617059385486),(1380,16617053865335653605904364094353457167),(1381,8597155608787634299030),(1382,11806353092076122865689),(1383,14020088509751939129436),(1385,132506319511753),(1386,1121527164267323593),(1389,1139516821147566234),(1393,12282306710),(1398,999917328870596743),(1399,9187478466586318659737),(1402,37783211944482009621430304),(1406,999917878961684615),(1407,29319845686869884500394006),(1413,10551893420373096783894),(1414,1135039612953690313),(1419,86441406191725022686732313),(1424,1139544862318362829),(1427,999917878961954951),(1430,1135039612953764041),(1432,16712081624),(1443,76171219038350535755956427),(1446,34156139369260888915304480),(1447,12987052816778589241376),(1448,896368328807712184896575864842),(1449,13355924648406880313355),(1450,16712106153),(1456,626472924403076050965243756749),(1472,309519165923712737481087778833),(1475,123615100291544634567647238),(1476,11806479192865420779552),(1477,114859759342597481028821024),(1478,117269494144196338226946082),(1480,11806208973589042167833),(1482,12215189558),(1487,71939720181062681064751242),(1488,122060556288147),(1492,1080963972637270070),(1493,1071985919098724522),(1504,98416425255046),(1508,12282355862),(1511,8781668101465398689926),(1520,1026938926634582166),(1524,999917878962102422),(1529,1071953480082833547),(1530,9664061455),(1533,12886081569),(1535,102265051004955),(1536,1080966175620202523),(1537,12987070831177165439005),(1540,105557411618831),(1543,23878683284360327426474001),(1547,1376286),(1550,824256600088977543),(1551,1071980970490773638),(1564,67103352950441142543122578),(1569,999920077112582283),(1570,1058467972987986059),(1575,136905372827824),(1589,15772401839),(1598,1818799),(1599,1139516821147631786),(1600,869294795520090166),(1603,12987016787981637378080),(1604,119311374590104),(1605,16712106225),(1606,1134986279256858705),(1607,702640713217220636),(1608,8781704123664945242278),(1613,13356005721448725102634),(1621,12282380463),(1624,8634098665670831399066),(1625,1139544861445783740),(1632,1859752),(1638,309519165923789313519502458912),(1640,1012654900665982928595003260938),(1641,999920077112828061),(1644,1085463728873414798),(1652,125356607856775),(1654,118211594469526),(1662,118209782366355),(1665,8781668110261558780038),(1671,7651278878),(1673,1376334),(1680,1376352),(1686,279803768724178316658479456278),(1687,12322780866295170981919),(1690,6442835983),(1691,11806425149670160719904),(1706,102266863665267),(1712,123315045737123898500644930),(1720,12987485162342346924063),(1726,16644825270)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568945 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1960b6822b0ff9 0x6aa009c0130d49 0x20a202dc17900b6 0x208441187fd00fa) (w 0x10b20b2c7571036 0x25fa0b6c4bd0d36 0x2dc230806f033e 0x3ec07f8111027e)) (q (w 0xce2037c001000e 0x3ec0cf81118402 0x3a0d8c001000e 0x6c400741c5816e) (w 0x3ec0cf8127016e 0x3e0378001000e 0x40038a2301f5 0x7141b0838c824f))) (q (q (w 0x89c03441b187e2 0x6c41ab8c450736 0x2dc18c808f0032 0x1bc0cf80ff151a) (w 0x1c07d80d1021e 0x5840b181c50002 0x714521800f024e 0x400380fb033e)) (q (w 0x67c47c400f827e 0x1c07d800f038a 0x1afc61c400f8002 0x2dc1ab4069816e) (w 0x23e05b846080df 0x267a07fc0b7116d 0x2dc2a8410f816e 0x4605b8010824f)))) (q (q (q (w 0x1afa005c0b70015 0x2dc3ec4161816e 0x67e05b843082c7 0x11a20d8c0b70589) (w 0x2dc37741db816e 0x80605b892a83db 0x33a2112c0b717c1 0x2dc4f14227816e)) (q (w 0x8e605b85d88457 0x1b2129c0b70b19 0x2dc4e2406d816e 0x99e05b85fe84ab) (w 0x32ca13bc0b70b81 0x2dc1d64291816e 0xa9605b890a8537 0x1442153c0b709bd))) (q (q (w 0x2dc02542c5816e 0xb8605b85128097 0x150a03cc0b700f1 0x2dc01b4307816e) (w 0x9ee05b827a806f 0x18da124c0b70491 0x2dc102430b816e 0x2fe05b80be840b)) (q (w 0x154a04fc0b7013d 0x1fb405bc5b70abe 0x12c419943178002 0x2de00080b68633) (w 0xba18ec5b7005d 0x2dc3ba431f856e 0x89c0f840b78002 0x193434b8062844f))))) (q (q (q (q (w 0x1f9a031c33d0676 0x72406a82bb058e 0xca451a88ee8653 0x20aa194cadb102a) (w 0x90c194812902aa 0x90410488cf0ffe 0x16b42f2415580c6 0x35415d80030fce)) (q (w 0x22e436881750aca 0x14ec50d86c90d82 0x90c3ff81551076 0xcfc19e8063119e) (w 0x18e1a283410686 0x20b20aac3550881 0xca625882bb8b6e 0x34bc3bd43338f82))) (q (q (w 0xd0e0c6882e8683 0x1dea1a2c3411055 0x20aa1a1c8150686 0x20d41a1877b10a2) (w 0xd0e3e688150666 0xd0619e833b0681 0x139c252819f04cd 0x1b0c28c85390bd2)) (q (w 0xcf41d483410d26 0x20ca1a0c82b067e 0x1a4c3618a1b0ab6 0xccc41a833f067a) (w 0xcce19e833b068a 0x20e42ad83411065 0x20ec02285b50b62 0xca42fa43338666)))) (q (q (q (w 0x1f341a183330653 0xbbc32788328667 0x34bc34986c3017e 0x1ffc19f833d0676) (w 0x1f3419985b50ef6 0xaee41582bb055a 0x22541ec819514f5 0x123c254882f0eb2)) (q (w 0xca20cac33d0676 0x58a15dc2bb0abe 0x65425141638942 0x286c28c883b0a72) (w 0x1f9c0008815067e 0x225434986c30576 0xca619d833d105e 0x1bc199c3fb0c3d))) (q (q (w 0xe7c33481e31546 0x179c0bf814d0732 0xca4419855b05de 0x20b42d788391056) (w 0xca641a82bb0fce 0x159a1a0c19f0bc1 0x18bc334877b1ae2 0x20cc50d883b032a)) (q (w 0x1b0c1ec8001102a 0x2bb44ad86a70d26 0xcec19e882f112a 0x1f9c258833f106a) (w 0x65619482b70576 0x19a42e8839f03d1 0x2bb40ca82ef0bce 0xadc25882bb0fce)))))) (q (q (q (q (q (w 0x1f320cac82b0652 0x1ef404381e999b2 0x4a402e842f0e26 0x6340ca833d0676) (w 0x1f9c00088150ef6 0x7a2194c82f0576 0x184141871300aa 0xca411c840f01aa)) (q (w 0xcf419d877b031a 0xaec3f38001102a 0x20ac2e88195105e 0x31143e480b283d3) (w 0x340f4848f0c5e 0x1f9a0f4c2b70962 0x12c415b82bb15da 0x19a414a8cfc8507))) (q (q (w 0x7a415d87e70506 0xa0e3e0819483d3 0x6439b80dd00a9 0x20ac19e833b0f9a) (w 0x7a441682830492 0x20543bd818d032a 0x20bc15d87e70002 0x7a617f82bc832b)) (q (w 0x20b413182651069 0x21c2d986990ca6 0x65419e833b1a5e 0x1f9c00088150ef6) (w 0x152132c82b0576 0x1dec0c6833d0676 0xaec3f38001102a 0x99406a882b105e)))) (q (q (q (w 0x634131806284cb 0x1f9c00088150ef6 0x313a031c82f0576 0xac429c81c9051a) (w 0x248c36188350b8e 0x1a6434980631072 0x20ac69780870b5a 0xcec1328833038e)) (q (w 0x18e3bd8195067a 0x1b4428f86470ad5 0xf64349895b0d86 0xac441a882b112a) (w 0xcf419d85ad1072 0x157c0ef882f067e 0x145c0e3820b09f2 0x1f3415d87e7032a))) (q (q (w 0x1be4389426580c6 0x225403d8077106a 0xcec34c882b079a 0x77c3bd882f067a) (w 0x1f342af82bb0fce 0x204152428380c6 0x20cc03b8ac31176 0x18c3e681df04ca)) (q (w 0x2060ca82bb0fce 0x634040838b02e9 0x20bc00088150ef6 0x18c3e682bb0fce) (w 0x3342031c2831172 0x1a22040c06301ae 0x2d4011837100a6 0x1c7436a81eb144e))))) (q (q (q (q (w 0x8e03183d9010e 0x14e2448ba1028d 0xf8203ac1a700e9 0x117427a40d78a12) (w 0x51e28485f303b2 0x2fa20cac5090b91 0x996258806f05c2 0xb8413283f9087d)) (q (w 0x87408242658962 0x9945d585d10472 0x876177855b05d2 0x28e2132c4670e85) (w 0xa0e29c85e313e2 0xb417d825702d5 0x8ec2db87ed03be 0x1ec258801d0032))) (q (q (w 0x1c643c0875f100a 0x2d3c09b416b907e 0x1a644ad88b90d4e 0xa362d9801c826f) (w 0x151214ac5af0039 0x4bc1ed86e9026e 0x1e343b58725049a 0x46c258801d1022)) (q (w 0x12c400e85af02d6 0x205a09bc4b10336 0xb0c000828903d2 0x73452980d50fd2) (w 0x76a0cdc8b90c12 0x21342478b3116c2 0xf3c20b8c030972 0x2563ad85f3012a)))) (q (q (q (w 0x15cc152c5b30bc1 0x45425e84bb088e 0x2ffc0cd86b1012a 0x743be88010eb6) (w 0x4dc0b5811b0962 0x12643478aba812b 0x109c1e5819b8a16 0x12f425d8447054a)) (q (w 0xaee34c811b022a 0xaf634c85450979 0x76a013c19b004e 0x16cc1d485e11642) (w 0xaec08d848f004e 0x740b58137012a 0x138c07040278962 0x12ec22383db01c3))) (q (q (w 0x7415d80270972 0x4dc0b5811b0962 0xb0c0f34027812a 0xe141448a5301aa) (w 0x1c6c00d812f039a 0x323438787050e0e 0xaee0318c8f07b6 0x5cc09a84590979)) (q (w 0x12543b087550e9a 0x66c0c984991576 0x12c400e82bb0976 0x22e404a816b0236) (w 0xa92013c063004e 0x12c400e84bd088e 0x9c09b816b0236 0x76c07f8b608327))))))) (q (q (q (q (q (q (w 0x271c1ed80e108d6 0x17cc0138193079e 0x9e04a813702d6 0xb0c388828903d1) (w 0x294c06a81e70002 0x1c0c09781cd070a 0x1f8a070c70f0e0a 0x2ad41c280d51792)) (q (w 0x64209bc07b0fc2 0x8ec01682d704ae 0x1ddc00c84b11242 0x19d404a8019026e) (w 0x1ac445c860901c2 0x7408d816b004e 0x2f243a941378962 0x1ec3f08ab501aa))) (q (q (w 0x182407081370e96 0x25401386b11172 0x12c400e801902d6 0x9f418340278236) (w 0x68c13940958136 0x17540ff81f081c3 0x5ae031835c826f 0x3bc23384b1128d)) (q (w 0x1e240c088648323 0x1f0c1ee41938ece 0x164c2bf82ea8337 0x222c00d830915ea) (w 0xe640298201091e 0x10fc502844702c2 0x1edc00684b10336 0x31406180bd10de)))) (q (q (q (w 0x21940c08143101a 0x18c3c4813b0ece 0x215c2d983dc8037 0x7bc107401b8036) (w 0x4341978b9105ce 0x14e03186750c12 0x8041c789290205 0x14c35884b90822)) (q (w 0x1fd400088230132 0x1edc05780db01b2 0x30c05e812910de 0x6040a1880d018a) (w 0x14e3c4813b0ece 0x10442498ac90535 0xf4435384b9091e 0x5c451b889b07aa))) (q (q (w 0xd64223884700a6 0x21fc222843f140a 0x4a443787b7015e 0x60425880c5017a) (w 0x18c3c4813b0ece 0xf7a00dc8650036 0x1fd2029c8230132 0x8441c240af8b6a)) (q (w 0x108c17386630c0e 0x20343c4812907ba 0x1e8c0a180990ece 0x266069813b1046) (w 0x12c400d8265087d 0x2f42d987c310ae 0x15ea04cc099018a 0x66442b801b04ca))))) (q (q (q (q (w 0x43fa80bd0b6e 0x6e00087f50b6a 0x66442b84670af5 0x1fd402987430b6e) (w 0x6c04c8929015e 0x50c06180bd0252 0x1fd200dc13b0f12 0x12c442b85b70586)) (q (w 0x6e05e80c30036 0x12c416d814705bd 0x26617783a080a7 0xff42f38a0b091a) (w 0x892057c01b001a 0x30e42b83ff0b46 0x1fd402980af0b66 0x262029c01b001a))) (q (q (w 0x12c405f840f1416 0x16dc2da885707fa 0x6c0068053055a 0xcb40f7867880a7) (w 0x26633a8609065e 0x16d42d980c30fe9 0x1c22057c01b001a 0x12c431140c38afa)) (q (w 0x1fd42db8857018b 0xff406382ef0186 0x3400480af05e6 0x208a00dc0530036) (w 0x64c15c40538a52 0x8aa057c7890ece 0x18c4d340c381de 0x43603186008207)))) (q (q (q (w 0x19da0a1c0631401 0x18c340419b80c6 0x7a60318634839b 0x13420f7c0630bed) (w 0x18c24e41ff80c6 0x83e0318b868403 0x3582108c0631481 0x18c286422580c6)) (q (w 0x8603180208457 0x5a065c0630195 0x18c34f401780c6 0x9ce031844a84cb) (w 0x8ca14dc0630621 0xbe410c406380c6 0x8ce1cd8a848433 0x1394290806f056e))) (q (q (w 0x6e41b084b10bea 0x40cc829706ce 0x23c2198232852f 0x174414b82f68467) (w 0x8cc15b824b0a92 0x4258800d01f6 0xa5e00d86ce8467 0x152411c42338466)) (q (w 0x93a119c233054b 0x68c30883c50772 0x23c43286e90e42 0x211c04884470826) (w 0x12c415b84450052 0x17b41d587a08053 0x222c247831b033e 0xadc2588c030972)))))) (q (q (q (q (q (w 0x21941198091088e 0x1d0c155889b0d4e 0x8cc00087f50052 0x222c0cf815a8053) (w 0x226c35388651806 0x111c01480d502e2 0x1fd43b380910326 0x50409482330002)) (q (w 0x1a40cc40298f12 0xadc11c8a0b01e6 0x411980090052 0x1340b840098962) (w 0x22e430d801711be 0x12e44d786b10cea 0x123c03487f50e86 0x282c06a80f901e6))) (q (q (w 0x1edc4378239090e 0x111c00d82b70962 0x12e200bc18d0122 0x1864353810b02a6) (w 0xf7c15586271136 0xa60c682cf01b6 0x13614980f90591 0xa43a180f31541)) (q (w 0x5c09481410ece 0x111c43280091046 0x278402687f50122 0x5e3c484b1056e) (w 0x34c185855f048d 0x1c84125835900aa 0x14a407d8729011e 0x123c30588470f12)))) (q (q (q (w 0x282c06a85d1071e 0xa94367848d090e 0x12c443280170a92 0x6c15b80091046) (w 0x5e0008c808013 0x212014c4b10af5 0x34007404d8002 0x3e0c381a8801b)) (q (w 0x78202ac4b10231 0x2e0438640698abe 0x1fcc3f287e30ff6 0x12c416640858fea) (w 0x4640a387c48233 0x1bdc41441198962 0x61c0c687270e92 0x54e435878f0316))) (q (q (w 0x46625881191225 0x2fa0adc2b7090d 0xec308418781ca 0xc42af8b9e8317) (w 0x31ac00382e90056 0x4fc12a402b8962 0x167c0ec87c48063 0x164416582c28327)) (q (w 0x73435e41a98526 0xe4c5a941e189fe 0xb8c02882e48467 0x91e4f4882080a3) (w 0x17320f7c1ef0bf9 0x6343bb424f85de 0x63441442a58ffa 0xf642d442ab8f1e))))) (q (q (q (q (w 0xa8c1bb80c88573 0x1a9c1978331190e 0x8d42ef40c98cd6 0x2e2c50981c111de) (w 0x189437a889b0cd6 0xd9c27b423582ea 0x16d404e42a383c6 0xb260bc83388577)) (q (w 0x69416482791a41 0x340e142798306 0x5e452141c381e6 0x33042da80be8593) (w 0xfaa165c001013a 0xb2416582c903da 0x305c0c08d2083db 0x7b413c828b04fe))) (q (q (w 0x7b62d8826c8303 0xfe079803f0015 0x9e4077800d0025 0x472006c1810236) (w 0xfc00681210222 0x360c0827902f2 0x4e00581c50025 0x2b2a01fc36100dd)) (q (w 0x4c23385d50386 0x9e400680cf02f2 0x952006c1810236 0x7b404e40138736) (w 0x360c0800d0002 0x4460dd81b90b1d 0x25c5fd818b011d 0x2440068179078a)))) (q (q (q (w 0x119404b411b8826 0x6ac048811b0362 0x16b40b3411b801a 0x46c090c467023b) (w 0xec092800d012e 0x5e404b8bfb01e6 0xa94402411b801a 0xffc09d84848303)) (q (w 0x310c0bd418b8962 0x6ac08d84b10316 0x3d4318418b801a 0x16b42da8167013a) (w 0x5ec0d8813f081e 0x6ac04b811b0962 0x185a0e1c18b001a 0x3bc06781b1011e))) (q (q (w 0x25c0c584a70386 0x62e0068bfb0356 0xffc09d839702a5 0x54e00681ab0962) (w 0xaea0e1c2ab10d5 0x1bc021812501ea 0xe6c0ad80d1011e 0x5ec254805b027e)) (q (w 0x5e425881530386 0x2fec0d580970236 0x4f202dc18b001a 0x11dc21e40d180d6) (w 0x10c052837b01a2 0xe6c0a7808f00de 0x5e4258806b00c2 0x345fd81ab012e)))))))) (q (q (q (q (q (q (q (w 0x10c102406b8bae 0x33c05884a70362 0x46c0bc806b02f6 0x345fd81ab012e) (w 0x4ec0bd406b8bae 0x62c02d806b027e 0x16e08d800d0356 0x8da035c4b115dd)) (q (w 0x5ec021838300c2 0x103c50580c30362 0x12c40a082b702b6 0x6ac04b811b02f2) (w 0x10e02d800d17f6 0x16e00680970242 0x27aa021c2bb0085 0x2fec0e2804301ea))) (q (q (w 0x16c0bc800d012e 0x4402081d68087 0x25c08d804302f6 0x360068bfb0356) (w 0x34008c00109d9 0x80c27a4041832e 0x21c2d4404383f6 0x186247862e80b7)) (q (w 0x1e1a047c80b0021 0xadc43f83d900b6 0x4425885b50aba 0x211400087f30082) (w 0x1cb2008c08f01a6 0x12c4228844714ca 0x111c09b87a88083 0x104227802f003a)))) (q (q (q (w 0x299469084b108a2 0x1062588451088e 0xa9a02dc4b1051d 0x1c258803500aa) (w 0x15617e832e800f 0x1b8c36a806901a5 0x1c04f85e71112 0x1e3442585f305de)) (q (w 0x12c442d878d01ba 0x95c0ae8514800f 0x21c0078221079e 0x1c12480d30072) (w 0x1043c680dd1096 0x9ea034c4b110b6 0x5d416b872500ee 0x1ac406988b90fc2))) (q (q (w 0x1a44448c870daa 0x374425805b0082 0x1a6258885b0f1a 0x1a9c5c886030535) (w 0x226c12c825d0cd6 0x3740438b1711de 0xf94643408f8602 0x23c06982491112)) (q (w 0x204403481190602 0x209c3df88770082 0x216c3c6884b0002 0x261c56640698962) (w 0xbe4287409f91de 0x12e424981cd013e 0xf441ea866b0d4e 0x21c58b800f1136))))) (q (q (q (q (w 0xe743b5857701a6 0x209c3df8877000e 0x1e3406e884b0002 0x1e14984b110b6) (w 0x8440a08219013d 0x19ac35384b909fa 0x2c5c007889b07aa 0x4642bb80d3010e)) (q (w 0x1e3406e8069000e 0x21dc3df88271096 0x16c02084b110b6 0x16843d440078002) (w 0x16bc02d84b1003a 0x404b81d1000e 0x16e36a80d2800f 0x1e25880071199))) (q (q (w 0x1c25884730e75 0xbc0a387a8800f 0x1a62d980070962 0x8242bb861501a5) (w 0xb0c0e480fd04c2 0xa4c003822703e2 0x12c441e802f003a 0x27c06a85e4813f)) (q (w 0x1a4258802f003a 0x1c2588146813f 0x1edc437808e814b 0x23e06e86d5101a) (w 0x2e52052c0a504a5 0x16dc0528007032a 0x321a058c069013e 0x75402d40c38292)))) (q (q (q (w 0xb8459682750fea 0x17542018c8908da 0x10425885f30b9e 0x37400385090fda) (w 0x1fa40588b950b6e 0x27c03485b7014a 0x12c40528920800f 0x10604b8007800e)) (q (w 0x60a008c01110c5 0x5e402081a50786 0x29433f4007800e 0x1e00384b10e76) (w 0x6425881df03b9 0x106258818f000e 0x91202dc28108e1 0x307a034c1af035a))) (q (q (w 0x307a04fc00b054e 0x17cc04f40a58016 0x87c083409f8962 0x27a058c4b104e2) (w 0x2e43fa409f9982 0x1fa43f187530fe6 0x74c01a8c908173 0x12c42f981d504de)) (q (w 0x33e00380190082 0x9e0038027013e 0x622068c4a90bd1 0x1e3439288890602) (w 0x46429f85af1022 0x298c1a5854f01a2 0xb5c01a830d0086 0xc8c68180d506da)))))) (q (q (q (q (q (w 0x17cc0268ae30986 0x754258801d0082 0x232c06780070032 0x27c01384b1003a) (w 0x4542db8084804f 0x51c28480b10b92 0x33c5fd802701ae 0x64020809f03aa)) (q (w 0x9e258801d000e 0x226c45c86a70579 0xd61ed87e100f6 0x6dc23c847f0c15) (w 0x1792021c0410376 0x105460e804301da 0x1c00c80410526 0x12c401388cd0083))) (q (q (w 0x16dc01a870c8087 0x12c4020802f006b 0x29945ca404d804e 0x2e5413d807280f7) (w 0x22e40ba807380ee 0x4c43fa8c870d62 0x16dc03d844703b6 0xbc00380190be6)) (q (w 0x9c02684b10082 0x10ac540404d8086 0x79c1ed80858852 0x21204fc0e90e1a) (w 0x4c43fa83d900e6 0x3a404f807b03b6 0x1c00c85f3009a 0x9c2588041005e)))) (q (q (q (w 0x104017812d0086 0x10449080270962 0xbc48d80270962 0x10e25880270082) (w 0xbc026c5b70139 0x9c02184b10082 0x9c0008d7c804f 0x79c04280348083)) (q (w 0xc5c021c5b70fd2 0x3840028115016e 0xbc00380190082 0x13425880270002) (w 0x12c40138001005e 0x1dc2dc824c800b 0x23bc30786e2800f 0x1c06a80f901ee))) (q (q (w 0x1e2ab81df1792 0x354074821d0039 0xf64064856a8033 0xf4424a84ba804f) (w 0x1ce065829a8083 0x27e02082d50c06 0x9a058c5ad1021 0xffc37140278da2)) (q (w 0x32600285f4816f 0x15401340cf8ab6 0x26dc09c40278cd6 0x41415f8bc107c2) (w 0xbbc2ad821d0066 0xfec1ee824e80ab 0x34600282ef0916 0x35e0c6800d1259))))) (q (q (q (q (w 0x37600685af092d 0x3fc070cad3051d 0xe420040f9838e 0x13bc097857f000e) (w 0x16b414788910ed6 0x2c407c8065000f 0x11d207cc48f019e 0x4bc0318385053a)) (q (w 0x1efc434876b06c2 0x16b4147812310ee 0x3fc03e889081fb 0x21a4441876b07b2) (w 0x16b409187c301fa 0x33c0e380f90162 0x38207cc5f1091e 0x34a070c0cf038e))) (q (q (w 0x22441b0822b053a 0x1f0c43b88691106 0x2c40e385ad051e 0x12a40d880e10be2) (w 0x38608e80cf01f2 0x1ba07cc3f7051d 0x279c07c852f15a6 0x1406781c7080a)) (q (w 0x1c27e886881f3 0x2c407c80650b5a 0x307a003c0e1019e 0x1bc153800b07ee) (w 0x2b4c297400b8aae 0x10144f3800b069a 0x43a005c005038e 0x1409f84870026)))) (q (q (q (w 0x3e621d82c68163 0x145768523090d 0xa3c15180b1016e 0x2de0e385570b5a) (w 0x19e5618067173d 0x33c07080b7000d 0x140c22a8b0c800f 0x5f4005800715a6)) (q (w 0x155c07080cf038e 0x22ac12040078be2 0xe40438263004e 0x212c40888691112) (w 0x16b4005c0d30f7e 0x1c06781c700b6 0x13342678a38800f 0x1e00385f08073))) (q (q (w 0x2f2403180d51455 0xa3a02dc12f0932 0x34a003c007001a 0x1c20540b78abe) (w 0x38600287c0800f 0x12cc13981cd0469 0x2a07ec4290892 0x33c0b380e118fa)) (q (w 0x17445cf400b800a 0x34c2af81df1586 0xadc2d480770ada 0xf6449980051002) (w 0x200440280e1101a 0x1ed2083c007019e 0x6ec24f410f800a 0x140af85870c5e))))))) (q (q (q (q (q (q (w 0x34c69a841e8233 0x46e3af812f021e 0x18a08ec00518f9 0x30040598385091e) (w 0x1edc437801b0ece 0x1404385a907b2 0x84c13188e08167 0x21145ff8335108e)) (q (w 0x6ec08240b38166 0x12a42c3862f0372 0x2bb40598005056e 0x34c14a8005056e) (w 0x2132090c0cf023a 0x1bd4585830f0602 0x56435886a91172 0x6c450280d501ea))) (q (q (w 0x2bb40598119091e 0x34c2d7801d056e 0x1c0678121023a 0x1407081070016) (w 0x35409482388233 0x98c110823d125a 0x34a090cd350426 0x21940908125823a)) (q (w 0x41c070811910c6 0x35e06b8007019e 0x2332083c5b10119 0x2c003810701ae) (w 0x41c466400b81ae 0x16a415b801c81af 0x1c07082b508ae 0xb460488171036)))) (q (q (q (w 0x209c06e80050016 0x1e005894f0016 0x2ada005c1fd0659 0x2ea45a740dd800a) (w 0x31c31781b8820f 0x1415c4119800a 0x4b644488690243 0x5ca055c0ab0c49)) (q (w 0x1a4010406380c6 0xbb4400412f9246 0x1ac445c82688263 0x4de00286a712b6) (w 0x15aa09cc3a91915 0x1ac436d88ad1392 0x34c2b682630042 0x143cc880718fa))) (q (q (w 0x384098880d000e 0x3242708d548043 0x18e03187668277 0x118c2ea413d9802) (w 0x5261ec82de828f 0x13ca07cc4eb01f1 0x16a406480f9054e 0x71c0bf813b0292)) (q (w 0x31f40698087019e 0x3e600280e1000e 0x6c41f9806507c9 0x4bc36d4065891e) (w 0x98c514856b10f6 0x18b421f413b810e 0x7ac1e584470d32 0x4f20a4c00507b2))))) (q (q (q (q (w 0x21bc3db848f0362 0x30042088062827b 0xa32031c86f0f6e 0x5fc68940f981f2) (w 0x141c0a3414f838e 0x3e4067814e828f 0x16c06940f9800e 0x2cc3db886f1116)) (q (w 0xadc01b80650ece 0x16e003834100aa 0xd2c1a6846304cd 0x157c0ef80668167) (w 0x48403b808701a6 0x16c1e2862f052e 0x15415b8aed01c2 0x15600280070166))) (q (q (w 0x16e1d48b550589 0x19409e414f800e 0x1409f801280cb 0x2a401d80930027) (w 0x23c3a1819d015a 0xaf41e783d501fa 0x96403880990d62 0x26b4390825704ba)) (q (w 0x108c0318301181e 0x21c3db886f1116 0xaf201dc3a301a6 0x4ec266812f0d62) (w 0xec031c3d904c6 0x21c032815f00de 0x74156811d01a6 0x154070814f019e)))) (q (q (q (w 0xee002802101f2 0x95c486842911dd 0x222c14b830117e6 0xf644af83f280cb) (w 0x32c4655406580ca 0x1dc0338b9f027e 0x7424784af00ca 0x19600281df0abe)) (q (w 0x1944f383371955 0x82c4b8835906ca 0x14283834d0696 0x10407e84b880cb) (w 0x96404c86b1057a 0x108c18089ad04ba 0x21c3db886f1116 0xf640428d2c80cf))) (q (q (w 0x19e2033c08700ce 0x8cc1968143120a 0x26455c86c90cd6 0x1ad412e82590366) (w 0x8941808211135a 0x21bc43f888b0846 0x19c24780870f6e 0x34c0438063000a)) (q (w 0x53c01d836b00ca 0xab400380cf01c2 0x8407c8055003a 0xea45aa8d128077) (w 0x6cc0288b5080ab 0x7fc35a868d0542 0x125424882110336 0x23d418785db07c6)))))) (q (q (q (q (q (w 0x197436086f5131e 0x19ac33686710ce6 0x213418082b300b2 0x2104070884700aa) (w 0x3e4067803b108a 0x8600385bb0042 0x164c09486ed05c9 0x31c16884870512)) (q (w 0x9cc0b6403b800a 0x4cc0b7820f02d6 0xa7a028c07f0106 0x9cc3128ab11206) (w 0x15651b81710a0a 0x18e1d4819f14d1 0x4d409980d903dd 0x88416a82d905fa))) (q (q (w 0x84c0a889ad047a 0x98c39e80cf10c6 0x31f406980bb1a6a 0x14432885f0f56) (w 0x840708805000e 0x6c40af4065851a 0x1c6404d822f04ee 0x84c4d68c0f04ae)) (q (w 0x34c180811b1a6a 0x20fc09c810f10d6 0x19e00280cf10c6 0x172417c85070521) (w 0x34d41318213135a 0x218c1d4811d01a6 0xa842d24071819e 0xf5c1e981ff0402)))) (q (q (q (w 0x2fcc3d64085881a 0x22e2af81df0116 0x95c04580e701a5 0x14c41fe808513ba) (w 0xdcc24785930e32 0x1bd44c789d90bb6 0x19ac33686710cba 0x21ac3b1830100b2)) (q (w 0x218c033886500e2 0x217c40285bb019e 0x840328005107e 0x16d43f14021800e) (w 0x16d40508b3080b3 0x162032c021000e 0x22401340598042 0x1ba033c00504d6))) (q (q (w 0x29dc0e340718fae 0x2b540384085800a 0x2862038c55b145a 0x22600380850ea2) (w 0x98c043814b004d 0x1c43f9808901a6 0x1e5405087f5010a 0x1c2dd85b50fd2)) (q (w 0xa34032802100b2 0xddc248800280b3 0x8c487854107e6 0x4ec1318605026e) (w 0xe1808425010e 0x11c0d883ed00e9 0x2f407784871416 0xffc090843f00ee))))) (q (q (q (q (w 0x11e00283bd04a2 0x1b4c37a8abd0bb5 0xc042ea84f90dba 0x1d0402387f30a76) (w 0x157c0428ad50ea2 0x19c386800301a6 0x2843fd87f51752 0x16ec3f487e30f2a)) (q (w 0x1c010805900ca 0x158a001c28d0b6a 0x240405e8aff091e 0x100c1338a0b0252) (w 0x149c06a84dd0ba6 0x2fc15b80290122 0x36c30e4047800a 0x58439980599416))) (q (q (w 0x4c4023844708ce 0x11e002808d056e 0x164c3c982af015d 0x18bc2e9848f006e) (w 0x149c06a81bb09ba 0xbbc15b80290122 0xd0444583010036 0x4a41ef401b800a)) (q (w 0x5843a180659416 0x222c180801b08ce 0x6e0028341056e 0x2f457f80610375) (w 0x100c1338a0b0252 0x149c06a84dd0ba6 0x1417782b70052 0x58402c874880c3)))) (q (q (q (w 0xac030844708ce 0xae0028341056e 0x28da02cc09100c1 0x1ac4094867502ee) (w 0x111c0b08c871416 0x2144069802b00b2 0x1415b801b07b2 0x282c30486648037)) (q (w 0x2c13386fd055e 0x174c2c984030bb6 0xc0415b852709ba 0x19439c400b800a) (w 0xacc005846702c2 0x11c00d884d0602 0x2fc1a082ef01c2 0xc01082b7011a))) (q (q (w 0x12a00dc005000e 0xa0c251402b894a 0x1aac4c7802b042e 0xae2f08447190e) (w 0xec402a811f01bd 0x120c4f38129014e 0x95c3ca87ef090e 0x13e42e9404b800a)) (q (w 0x14402a8429169a 0x125402583f50692 0x33343b8848f0922 0xbbc27680b90a76) (w 0xc043d787950fde 0x1f8c3fa802b0ff6 0x1fa45d4801d113a 0x164c05186a88097))))))))) (q (q (q (q (q (q (q (q (w 0x186247821b07e6 0x142e683dd090d 0x1bc1cc814c80cb 0x1941fe8251064a) (w 0x1fd41de80d100c2 0x157c3f187fb0602 0xdac53640618ea2 0x4345a6822509f2)) (q (w 0x14402a80e30852 0x124424a803b07ea 0x14ec6668771091e 0x1e543f7806109da) (w 0x1fd401587fb0602 0x157c03f80830fc6 0x7444e88d901a6 0x30a01dc7e91752))) (q (q (w 0xbbc02584ed088e 0xac3fd83010076 0x16dc3f187e90fea 0x8400d801d01c2) (w 0x1c3200dc0070006 0xf6c2ab8501114e 0x43f483cf1752 0x110c1fb803e8057)) (q (w 0x4b201dc005087e 0x35c2ae88cd056e 0x408e80d3010e 0xfe00089170b6a) (w 0x55439e81490e85 0xa4222846706b2 0x36c00e82b70682 0x406a801901d2)))) (q (q (q (w 0xfc63e80d3010e 0xcaa00cc0050b6a 0x12e402886b07d2 0x11c21182851351) (w 0x4a40aa804b0242 0x13041778a0b0022 0x2fc1a080b300f2 0x240c361864b056e)) (q (w 0x16dc3128629003a 0x4043801902ea 0x16d401f8c7d01a6 0x119c0144019800a) (w 0x3a406d801d0e72 0x1e9c28d402981aa 0x4a40aa821302e2 0x13041778a0b0022))) (q (q (w 0x2fc1a080b300f2 0x31f40698001056e 0x72023c0051002 0xa4023804b8b6e) (w 0x6601f85b50032 0x5ca014c0010be1 0x12ec45c848f156e 0x236407581370d32)) (q (w 0x1e5c1cd811d01a6 0x110c21f835907fe 0x43f48afd0076 0xa3401dc0050056) (w 0x1fb401480a101aa 0x3ea01fc0190002 0x1a14080835f002a 0x92c0f4826507fe))))) (q (q (q (q (w 0xf241ac836f074e 0x12f434a840901d6 0x2c2c09b86290976 0xec08e80d311b2) (w 0x2843f787e9084a 0x1fb4014802b0b76 0xa3401f80190002 0xa404688cc8053)) (q (w 0x227201dc0010032 0xac63e80d311b2 0xa4046801d0076 0x400c87ed0fd2) (w 0x100c5414019800a 0x125c000804c8053 0x6600c802b801a 0xee00685b7092d))) (q (q (w 0xd642aa403f813a 0x40aa86ea808f 0x40f2404d8f1e 0xd0402540518032) (w 0x1b1a025c019126e 0x326c2238055847e 0x56c05884c10642 0x2cc05f82b7006e)) (q (w 0x1f43a589371242 0x84c000804b0f1e 0x1400c87890eee 0x443be878106b6) (w 0x14463e80d30032 0x166a025c0050b6a 0x13942934051868e 0x196002848880c3)))) (q (q (q (w 0x282a033c00513c1 0x145934071800a 0x1de0028a8480eb 0x18ba03ec0051871) (w 0x14669407f800a 0x21600283a48107 0x184a044c0050181 0x14190408b800a)) (q (w 0x246002856e811f 0x16a2049c0050a59 0x1405d4099800a 0xc600280308137) (w 0x12a002c00502b5 0x6ec29a404b8aba 0x29e0ef80d28147 0x1d3a054c26f01a5))) (q (q (w 0x8ec5e740ad8476 0x2e611d8440815f 0x22a05dc23b0841 0x8ec193408b8476) (w 0x30611d8228817b 0x125a026c23b0099 0xec02540c3801a 0x29666080a48097)) (q (w 0x64000804b0ee9 0x201400187768033 0x602025c0190ffa 0x72402340c78032) (w 0x1ff400d8804808f 0x214441f40d18032 0xd340b140d390ca 0x3be1a0802e81c7)))))) (q (q (q (q (q (w 0x128a068c0d10eed 0x19cc29c88f50396 0x293207ccd370c0a 0x85c2de848f0a72) (w 0x34207cc0f905f2 0x1c49b40c7818e 0x6400d40d18032 0xab42db80ee81fb)) (q (w 0x1df2077c0d10b6a 0x1de43c0878901f2 0x1cd406d8a368203 0x1422384670252) (w 0xab405f803700b2 0x1de415a81650032 0x3442da82ad123a 0x6440d80ef019e))) (q (q (w 0x164006891c80b3 0x1e3a02cc019055a 0x162086c0190036 0x15450d40fd81fa) (w 0x1304005838f088e 0x333424780bf078a 0x3f468786eb0efa 0x16d4067810d0602)) (q (w 0x31c02c80d101de 0x15615685b7005e 0x6402a801b0f11 0x4a40d0405580b2) (w 0x119c0b0873d00e2 0x1e0405f82b70016 0x1d8c435891b005e 0x16d4156801900aa)))) (q (q (q (w 0x34406780ef018e 0x2e2ae803b00b2 0xee0dd81b50561 0x91a02ac35101c5) (w 0x111c36f40598032 0x31e2b087ac817f 0x1f943ba80030fd9 0x1fb2001c00b0032)) (q (w 0x643f287750036 0x11c1e5401b8016 0xadc09040478486 0x302444e801d01a3) (w 0x7640b881b056a 0x8f408b805d0079 0xe6c0d380dd00ca 0xffc02c879f0162))) (q (q (w 0x206c60488230242 0x15403780ff102e 0x643bc8007019e 0x1560f18a72807b) (w 0x51c04d817f007a 0x1c001802d080e 0x33c0e380190ef2 0x165c18280aa807b)) (q (w 0x166040860302ea 0x111c06581370081 0x8e0118b4c80bb 0x1cd4024805900b9) (w 0xc0c0358075018e 0x97c12d8023088e 0xf4414853b117e 0xb4604889d080e))))) (q (q (q (q (w 0x206c41082b5000e 0x20744118779102e 0x12c00180190f3a 0x7246aa4023819e) (w 0x98c01388ab0226 0xf640928213009e 0x1df43c487810f0e 0x12c01180210ede)) (q (w 0xe06780190006 0x64010801d1045 0x6e09280030036 0x13c3c781010f19) (w 0x1e043c383d90456 0x1e0c3bc877d0f12 0xc092801b0eee 0x24d2001c019019e))) (q (q (w 0x640038003001a 0xc00c8bfa800f 0x15c05480a48037 0x6c00680b7014e) (w 0x6e0058003013a 0xc00ec5b30185 0xa4009806e8043 0xb0407681b9037e)) (q (w 0x6ac010872f058e 0x1c005809d012e 0x2b3a009c0030032 0x11ac24785d30b26) (w 0x4fc01880650a0e 0x13041c785e702f6 0x1b0c37a89d70a3a 0x4c0e481130c92)))) (q (q (q (w 0x33c0cb82130a76 0x70c00d81810e5e 0x14c0d5802100b6 0x1c005809d012e) (w 0xe07080030032 0xa003c04100e5 0xbcc001400b8446 0x660a280028027)) (q (w 0xa00dc1410005 0xa4c001402185e2 0x9e18d80028047 0xa014c4b50005) (w 0x1dc001402d815a 0xf656d80028063 0xa020ca450005 0x31fc00140498b3e))) (q (q (w 0x14e2f280028097 0xa02bc7b30005 0x170c00140598106 0x196305800280bb) (w 0xa035c0890005 0x22c00140738176 0x20e17a800280ef 0xa044c5a10005)) (q (w 0x7c001408b83e2 0x26e05e8002803f 0xa04ec0e50005 0x89c0014045808a) (w 0x29e0c98002814b 0xa004c0090005 0x123c02c40038352 0x24c0884059871e))))))) (q (q (q (q (q (q (w 0x1fa049c2b7030e 0xadc04985ab09b6 0xe4420407f88fa 0x16dc02187ec8073) (w 0x10e0178921022a 0x24e35e81bd0381 0x16d4050807b0be1 0x22ac4ad804680f7)) (q (w 0x230420c866b09f2 0x40c122404784c6 0x2a60ec808a8143 0x26c0e280750f3d) (w 0x43588c87088e 0x71402a879e80eb 0x22e40b9812900e6 0x102a02ac00100ea))) (q (q (w 0x206c20380550152 0x15600088171812 0x321c22386210115 0x71c0bf86b11a42) (w 0x35458540738192 0x21c03988b90ca6 0x1e92039c12504c6 0x49404d81c5014a)) (q (w 0x1742758cec80eb 0x1d2016c0f7005a 0x71c0bf805500e6 0x176067812500f6) (w 0x782039c12f0d61 0x102429e81f706ee 0x12f425d83810ad6 0xf6435886db008e)))) (q (q (q (w 0x220c43b8869025e 0x48c13180870b5a 0x49403d805500ba 0x5fc16f4047819e) (w 0x11c067807b038e 0x6d2023c0470f86 0xb404581e3038a 0x1ec05481250192)) (q (w 0xd6c027878d03e6 0x43bc80cf0f02 0x494023878900f6 0x824010402d81c2) (w 0x7c477822105f2 0x284c196401f81aa 0x1c12c825d013e 0x912023c66b0d4e))) (q (q (w 0x190404081cf042a 0x73c050405581b2 0x17612e8b8d0c76 0x19d402e82d51711) (w 0x97402a80070d62 0x5cc58580b501b2 0x22ac04380471136 0x740164007808e)) (q (w 0x1264189871e803b 0xbbc1b080ae805b 0x15600e81250ab6 0x1763c082a90a6d) (w 0x49458580d500a5 0x3a03ac01d0106 0x206c40b8735056a 0x1ce416787e880f7))))) (q (q (q (q (w 0xd6422385268103 0xad404dc0eb097a 0x1a5400e894f00c6 0x1d9444d86a70c52) (w 0x1cd440b87e50ef2 0x38403d40a1824a 0x206c050802f00f7 0x28604b81250ef2)) (q (w 0x26e00e809b0249 0x14040938b470789 0x26c1e782b50aae 0x74050894f123a) (w 0x18a434a80cf1036 0x1de43b2889b0d4e 0x49439a88170fca 0x6143f640a1812e))) (q (q (w 0x2413180f90e7a 0x494043801d00c6 0x1fe45d4804e814b 0x494052885112a2) (w 0xd02027c01d0012 0x13c48b80a5803a 0x8bc07f8084809f 0xf6c12b85750e4a)) (q (w 0x1d1c04c8185079e 0x155c04680d7056e 0x740318917010e 0x13c0318951024a) (w 0x2545d4404f803a 0x1fb401a889d079e 0x23342db88d90fd2 0x494027802f01be)))) (q (q (q (w 0x23201ac0a1012e 0x49400e800910a2 0x95c012808c809f 0x216092801d09e2) (w 0x1efc023889b11bd 0x16c401288770e8e 0x2544263808d010e 0x49400e804f010a)) (q (w 0x31403587d2804b 0x5c4094804f8472 0x24549866b1136 0x28404b801d024a) (w 0x1fa439c80db019e 0x2e413e8cc080d7 0xe1c38a806b09e2 0x1fa448b808101b6))) (q (q (w 0x33c09280250e72 0xd400e80a1012e 0xb64106809e804b 0x226c45282210d4e) (w 0x1cc43f68175000e 0x1e543f788d90fd2 0x37c16684ed0b6e 0x33c01a8025005e)) (q (w 0x1e0508097024a 0x7409280630201 0x242d38a60804b 0xd600e81250dd6) (w 0x6c04780bf0e95 0x95c15b804f0032 0x943c7803509e2 0x25c067801d1272)))))) (q (q (q (q (q (w 0x1dd416787810efa 0x2484003872b0142 0x38415a4007800e 0x7404180358136) (w 0x226c35386290d2a 0x1ec40c406380ea 0x1c092881b00c6 0x7240244063812e)) (q (w 0x7409282630486 0x1ae07080088093 0x8b4064407b803a 0x38416d40818046) (w 0x12403d8081010b 0x21c314864b00c6 0x1c041812500ea 0x1e2203dc097003a))) (q (q (w 0x9416e805d01c2 0x1c0418023024a 0x1ec3bc8097003a 0x24d40708100804b) (w 0x74092807b004a 0xd440d4025812e 0x18a434a801d0106 0x25c03a889b0d4e)) (q (w 0x640324035800e 0x1aa032c20900bb 0x1d4314864b0092 0x740418125010e) (w 0xd60038035012e 0x21bc023801f00a5 0x94053874310ca 0x226c031804900d2)))) (q (q (q (w 0x21c03a86290c96 0x1c04b801d0106 0x12404280e1024a 0x18a4325803500c6) (w 0x20c0928075010e 0x7e00e8007012e 0x2430282f90005 0x7404181250dd6)) (q (w 0x74053878101c2 0x29843568c86806b 0x113c07086eb0f12 0x1de43c080350efe) (w 0x94053801f0e56 0x20c0678125012e 0x122003c01d000e 0x1d404386290c96))) (q (q (w 0x7e00e8083024a 0x9607386ad1159 0x12a01ac0870241 0x19c06084f3061a) (w 0x11bc21c838901f6 0xadc00c807d06d2 0x494000804f00ee 0x11405280570756)) (q (w 0x7400380c90aae 0x123c1c84047819e 0x743de838f078a 0x24a024c125010e) (w 0x424085859903ea 0x126c0668acf13b2 0xd7c342867d03d2 0x111c00a8049040e))))) (q (q (q (q (w 0xe8c42f886b0ec6 0x48403e875f0f5a 0x4a400d801900f2 0x13c03b80b3056e) (w 0x189437a85bb0002 0x1a44c786270c32 0x4458586290c96 0x3242ab8009084a)) (q (w 0x11c0678125010e 0x13fa00ac01d000e 0x8442b486bd04be 0xe41ec86dd07c6) (w 0x1a9c314898f0dce 0x14ec06d8b0b1136 0xc7406d80148073 0x55a00ac0070002))) (q (q (w 0x1f40b8875b088e 0x1dc15b81290036 0x400e8125009e 0x11c42680cf000e) (w 0x1c000883f063a 0x34200ac01501b6 0x1260928087003a 0x1cf40038001063a)) (q (w 0x155c00a87390e86 0x14456740158192 0x97c37a83790c06 0x12fc3548231062a) (w 0x12646438a5b199a 0x6c03e874b088e 0x403b804f056e 0x742dd8125000e)))) (q (q (q (w 0x1e3c3c387830ede 0x1df41ec80cf008e 0x1e0400380011242 0x11c092804d0f12) (w 0x1c0648557019e 0x3c046802e8097 0x1fb400e812507b2 0x3e3f487310fea)) (q (w 0x42ab804b002a 0xe200ac0070192 0x414384c70b62 0xe4024873c8073) (w 0x4400e80e10012 0x44668125000e 0x1c00a80cf008e 0x540038001122e))) (q (q (w 0x1c0708001001e 0x5400380011272 0xadc0388078801f 0x3a008c01d0166) (w 0x34b2003c0070056 0x2eaa007c8170bf2 0x154051806f0016 0xbbc019809d098a)) (q (w 0x16a005c55b003a 0xc7c04c4015803a 0xad4604881701d2 0x208c092801d001e) (w 0x6401d400f802a 0x1c22d81910022 0x3e007891d003a 0x6c00e80370009)))))))) (q (q (q (q (q (w 0x206c007891d000b 0x4601a8124801f 0x1c2c2b9871f1099 0xadc0048011108a) (w 0xc7400a8125003a 0x26070812501a6 0x21c696805903f1 0x24002831c8037)) (q (w 0xc41d984ae8013 0x64408280130232 0xccc003845b056e 0x240074031803a) (w 0x6c3f44009819e 0x3e092802d0ea6 0x3c2148ba90049 0x1fcc3fa80150ff6))) (q (q (w 0x74046802f024a 0x243f687e501c2 0x4040924009819e 0x1d2a007c009003a) (w 0x1e3c0168921000a 0x1de40928789001e 0x33c00487870f02 0x4440b400581c2)) (q (w 0xe52004c01d056e 0x2401780e9089a 0x206c4118827024a 0x66442889168013) (w 0x2600281250012 0x1fbc46c8073020d 0x23401787f504c6 0x1fb43f28125003a)))) (q (q (q (w 0x38400480050ff2 0x4aa002c0051272 0x3c40e4859500ca 0x1c161808b01aa) (w 0x20c09280870046 0xc640144009803a 0x74011800701ea 0x5a400f8084801f)) (q (w 0x49403b8009001e 0x18aa004c005019e 0x14cc382825700da 0x1c104805f181e) (w 0x17417c81c9024a 0xb0c04582990006 0x740418023000e 0x3c49a40038ef2))) (q (q (w 0xe00280090006 0x740444005807e 0x114c0b34009800a 0x1400180c30b5e) (w 0x4c01040038012 0xf2002c01d036e 0x11400e80190ba2 0x3cc16940098006)) (q (w 0xadc0048005001f 0x9c003812500ee 0x7407080150016 0x1600180450002) (w 0x32423380610061 0xc003801d0082 0xa2c6604009800a 0x2403f80070006))))) (q (q (q (w 0xc00e80050002 0xce42db80168017 0xbc00380030346 0xc06780010016) (w 0xc00080428017 0x2c067802b0012 0x245a004c00301c2 0x6ec00c82870122)) (q (w 0x3415b807f001e 0x1dc0028001000e 0x4540928bf5019e 0x7400180e10016) (w 0x400488cd0012 0x6 0x0 0x0))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1716 := (m.upC 33 0 [32, 41] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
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
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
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
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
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
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h59 h79 h86 h90 h92 h95 h97 h103 h109 h112 h115 h125 h128
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u51 := (R u115 Z2594 115)
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568945 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4053 u103 103),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u82 Z1008 82),Z2106,Z3327⟩,⟨⟨Z316,Z4159,Z316,Z316⟩,(R Z1229 u86 86),(R u109 Z2317 109),Z3639⟩,⟨Z565,Z1504,(R u115 Z2678 115),Z3895⟩,⟨Z781,(R u98 Z1829 98),(R u59 Z2927 59),(R (R Z3972 u79 79) u112 112)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4074,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1065,(R u98 Z2160 98),Z3456⟩,⟨Z395,(R u18 Z1297 18),(R u109 Z2361 109),Z3729⟩,⟨(R Z614 u92 92),(R (R Z1547 u86 86) u90 90),Z2729,Z3914⟩,⟨Z817,(R (R Z1901 u97 97) u103 103),Z2997,Z3991⟩⟩,⟨⟨⟨Z184,(R Z4106 u103 103),Z184,Z184⟩,(R (R Z1153 u31 31) u55 55),(R Z2220 u123 123),Z3506⟩,⟨(R u65 Z447 65),(R (R (R Z1389 u92 92) u95 95) u123 123),Z2488,Z3801⟩,⟨(R u109 Z654 109),(R u34 Z1714 34),Z2767,Z3935⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1949 98),(R u59 Z3075 59),Z4014⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4134 u112 112),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1190,Z2253,Z3594⟩,⟨Z524,Z1447,(R u115 Z2627 115),Z3849⟩,⟨Z714,(R u115 Z1780 115),Z2859,Z3953⟩,⟨(R u115 Z962 115),Z2026,Z3220,Z4033⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4058,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1023,(R u34 Z2128 34),Z3339⟩,⟨⟨Z329,Z4163,Z329,Z329⟩,Z1235,(R (R u109 Z2326 109) u125 125),Z3651⟩,⟨Z587,Z1510,(R u115 Z2682 115),Z3899⟩,⟨Z785,(R u98 Z1839 98),Z2958,(R Z3977 u79 79)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4078,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1072 u86 86),(R u59 Z2180 59),Z3464⟩,⟨Z403,(R u18 Z1305 18),(R u109 Z2365 109),Z3759⟩,⟨Z618,Z1606,Z2739,Z3918⟩,⟨(R (R Z827 u79 79) u112 112),(R u34 Z1911 34),(R Z3016 u90 90),Z3996⟩⟩,⟨⟨⟨Z194,(R Z4111 u103 103),Z194,Z194⟩,Z1162,Z2224,Z3538⟩,⟨Z459,(R (R Z1393 u95 95) u123 123),Z2541,Z3809⟩,⟨Z671,(R u34 (R Z1729 u2 2) 34),Z2782,Z3939⟩,⟨Z917,(R (R Z1982 u47 47) u55 55),Z3091,Z4018⟩⟩,⟨⟨⟨Z244,(R Z4139 u112 112),Z244,Z244⟩,Z1200,Z2265,Z3613⟩,⟨Z531,(R (R Z1473 u31 31) u61 61),(R u115 Z2636 115),Z3856⟩,⟨Z721,(R (R Z1794 u97 97) u103 103),(R (R Z2883 u55 55) u64 64),Z3958⟩,⟨(R u18 Z971 18),Z2053,(R (R Z3224 u125 125) u128 128),(R Z4038 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4063,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1037,(R u34 Z2137 34),Z3359⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z4167,(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,Z1273,Z2341,Z3680⟩,⟨Z595,Z1515,Z2692,Z3903⟩,⟨Z791,Z1855,(R (R Z2964 u123 123) u125 125),Z3981⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4088,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z1087 18),Z2198,Z3489⟩,⟨(R u1 Z408 1),Z1349,(R u127 (R u109 Z2420 109) 127),Z3764⟩,⟨Z626,(R (R Z1631 u31 31) u64 64),(R Z2748 u125 125),Z3923⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1932 98),(R u63 (R u59 Z3025 59) 63),Z4003⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4116,(R u1 Z211 1),(R u1 Z211 1)⟩,(R Z1179 u95 95),Z2233,Z3553⟩,⟨Z498,Z1401,(R u34 (R u18 Z2561 18) 34),Z3826⟩,⟨Z681,(R u98 Z1739 98),(R Z2804 u86 86),Z3943⟩,⟨Z948,Z2013,(R (R (R Z3120 u92 92) u123 123) u128 128),Z4023⟩⟩,⟨⟨⟨Z288,Z4146,Z288,Z288⟩,Z1215,(R u109 Z2303 109),Z3617⟩,⟨Z546,(R (R Z1495 u95 95) u125 125),(R u115 Z2643 115),Z3868⟩,⟨(R (R Z747 u31 31) u47 47),(R u34 Z1802 34),(R Z2906 u128 128),(R Z3962 u79 79)⟩,⟨(R u18 Z982 18),(R (R Z2061 u103 103) u112 112),(R Z3228 u125 125),Z4043⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4068,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1044,(R u98 Z2152 98),Z3434⟩,⟨Z377,(R Z1282 u90 90),Z2345,Z3688⟩,⟨Z606,Z1529,(R (R Z2721 u55 55) u61 61),(R Z3909 u112 112)⟩,⟨Z796,(R u109 Z1886 109),Z2984,Z3985⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4099,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u18 Z1094 18),Z2205,Z3496⟩,⟨(R u65 Z434 65),(R u59 Z1357 59),(R (R Z2458 u47 47) u64 64),Z3793⟩,⟨Z650,(R (R (R Z1657 u92 92) u95 95) u128 128),Z2753,(R Z3928 u103 103)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1942 98),(R u59 (R Z3042 u51 51) 59),Z4010⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4121,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1184,Z2241,Z3582⟩,⟨Z517,Z1411,(R u98 (R u82 Z2587 82) 98),Z3831⟩,⟨Z700,Z1746,(R u127 Z2841 127),Z3947⟩,⟨(R u115 Z952 115),Z2019,(R (R Z3198 u61 61) u64 64),Z4029⟩⟩,⟨⟨⟨Z308,Z4150,Z308,Z308⟩,Z1225,(R u109 Z2309 109),Z3632⟩,⟨Z558,Z1500,Z2647,Z3877⟩,⟨Z777,(R u34 Z1814 34),(R Z2911 u128 128),(R Z3966 u79 79)⟩,⟨(R u18 Z986 18),Z2093,Z3318,Z4048⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4054,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u82 Z1009 82),(R u109 Z2109 109),Z3328⟩,⟨⟨Z318,Z4160,Z318,Z318⟩,(R Z1230 u86 86),(R (R u109 Z2323 109) u125 125),Z3641⟩,⟨Z575,Z1506,(R u115 Z2679 115),Z3896⟩,⟨Z782,(R u98 Z1836 98),Z2946,(R Z3973 u79 79)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4075,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1069,(R u98 Z2163 98),Z3460⟩,⟨Z400,(R u18 Z1299 18),(R u109 Z2362 109),Z3745⟩,⟨(R Z615 u92 92),(R (R Z1548 u86 86) u90 90),Z2730,Z3915⟩,⟨Z820,Z1905,Z3003,(R Z3993 u103 103)⟩⟩,⟨⟨⟨Z185,(R Z4107 u103 103),Z185,Z185⟩,(R (R Z1154 u31 31) u55 55),(R Z2221 u123 123),Z3517⟩,⟨(R u65 Z449 65),(R (R (R Z1390 u92 92) u95 95) u123 123),(R Z2512 u51 51),Z3803⟩,⟨(R u109 Z663 109),(R u34 Z1715 34),Z2778,Z3936⟩,⟨(R u82 Z901 82),(R u98 Z1950 98),(R u59 Z3079 59),Z4015⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4136 u112 112),(R u65 Z237 65),(R u65 Z237 65)⟩,Z1191,Z2257,Z3595⟩,⟨Z525,(R (R Z1469 u31 31) u61 61),(R u115 Z2630 115),Z3850⟩,⟨Z716,Z1781,(R (R Z2880 u55 55) u64 64),Z3954⟩,⟨(R u115 Z963 115),Z2028,Z3221,Z4034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4060,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1025,(R u34 Z2132 34),Z3341⟩,⟨⟨Z332,Z4164,Z332,Z332⟩,Z1236,(R (R u109 Z2327 109) u125 125),Z3661⟩,⟨Z588,Z1512,(R u115 Z2683 115),Z3900⟩,⟨Z786,(R u98 Z1840 98),(R (R Z2959 u123 123) u125 125),(R Z3978 u79 79)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4079 u103 103),(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z1074 u86 86),(R u59 Z2190 59),Z3465⟩,⟨Z404,(R u18 Z1306 18),Z2374,Z3761⟩,⟨Z619,(R (R Z1628 u31 31) u64 64),Z2742,(R Z3919 u79 79)⟩,⟨Z830,(R u34 Z1918 34),(R Z3017 u90 90),(R Z3999 u112 112)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4112 u103 103),(R u1 Z195 1),(R u1 Z195 1)⟩,(R Z1176 u95 95),Z2228,Z3540⟩,⟨Z462,Z1395,(R u34 (R u18 Z2551 18) 34),Z3816⟩,⟨Z677,(R u98 Z1735 98),Z2787,(R Z3940 u79 79)⟩,⟨Z922,(R (R Z1983 u47 47) u55 55),Z3111,Z4019⟩⟩,⟨⟨⟨Z275,(R Z4140 u112 112),Z275,Z275⟩,Z1202,Z2269,Z3614⟩,⟨Z536,Z1478,(R u115 Z2639 115),Z3857⟩,⟨Z722,Z1799,(R (R Z2884 u55 55) u64 64),Z3959⟩,⟨(R u18 Z972 18),Z2056,(R (R Z3225 u125 125) u128 128),Z4039⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4064,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1038,(R u98 Z2145 98),Z3395⟩,⟨(R (R Z352 u79 79) u103 103),Z1274,Z2342,Z3682⟩,⟨Z596,Z1516,Z2693,Z3904⟩,⟨Z792,Z1868,Z2965,Z3982⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4093,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z1088 18),Z2200,Z3491⟩,⟨(R u1 Z411 1),(R u59 Z1350 59),Z2446,Z3765⟩,⟨Z630,Z1646,(R Z2750 u125 125),Z3924⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1936 98),(R u63 (R u59 Z3030 59) 63),Z4004⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4117,(R u1 Z212 1),(R u1 Z212 1)⟩,(R Z1180 u95 95),Z2235,Z3560⟩,⟨(R (R Z510 u66 66) u90 90),Z1404,(R u98 (R u82 Z2577 82) 98),Z3827⟩,⟨Z690,(R u98 Z1740 98),(R Z2805 u86 86),Z3944⟩,⟨Z949,Z2014,(R (R Z3121 u92 92) u123 123),(R Z4025 u112 112)⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u86 86),Z4147,(R (R Z296 u66 66) u86 86),(R (R Z296 u66 66) u86 86)⟩,Z1216,(R u109 Z2304 109),Z3618⟩,⟨Z547,(R (R Z1496 u95 95) u125 125),(R (R u115 Z2644 115) u123 123),Z3873⟩,⟨(R (R Z748 u31 31) u47 47),(R u34 Z1810 34),(R Z2907 u128 128),(R Z3963 u79 79)⟩,⟨(R u18 Z983 18),(R (R Z2062 u103 103) u112 112),(R u127 Z3260 127),Z4045⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z4070 u112 112),(R u1 Z99 1),(R u1 Z99 1)⟩,Z1046,(R u98 Z2154 98),Z3439⟩,⟨Z378,(R Z1285 u90 90),Z2348,Z3716⟩,⟨Z609,Z1530,(R (R Z2722 u55 55) u61 61),Z3910⟩,⟨Z797,(R u109 Z1887 109),Z2989,Z3986⟩⟩,⟨⟨⟨Z172,Z4101,Z172,Z172⟩,Z1129,Z2211,Z3498⟩,⟨(R u65 Z440 65),(R u59 Z1361 59),(R (R Z2459 u47 47) u64 64),Z3794⟩,⟨(R u109 Z651 109),(R u34 (R u1 Z1663 1) 34),Z2755,Z3929⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1943 98),Z3071,Z4011⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4122,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1186,Z2242,Z3585⟩,⟨Z518,Z1412,(R u115 Z2621 115),Z3832⟩,⟨Z701,Z1751,(R u127 (R u115 Z2843 115) 127),(R Z3949 u103 103)⟩,⟨(R u115 Z953 115),Z2020,(R (R Z3199 u61 61) u64 64),Z4030⟩⟩,⟨⟨⟨Z309,Z4151,Z309,Z309⟩,Z1226,(R u109 Z2311 109),Z3633⟩,⟨(R Z559 u79 79),Z1501,Z2664,Z3878⟩,⟨Z778,(R u98 Z1826 98),Z2912,(R Z3967 u79 79)⟩,⟨(R u82 Z997 82),(R u109 Z2096 109),Z3319,Z4049⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4056 u112 112),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1012 82),(R Z2114 u97 97),Z3335⟩,⟨⟨Z319,Z4161,Z319,Z319⟩,(R Z1231 u86 86),(R u109 Z2324 109),Z3644⟩,⟨Z585,Z1507,(R u115 Z2680 115),(R Z3897 u79 79)⟩,⟨Z783,(R u98 Z1837 98),Z2947,(R Z3974 u79 79)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4076,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1070 u86 86),Z2170,Z3462⟩,⟨Z401,(R u18 Z1302 18),(R u109 Z2363 109),Z3756⟩,⟨(R Z616 u92 92),(R (R Z1551 u86 86) u90 90),Z2732,Z3916⟩,⟨(R (R Z825 u79 79) u112 112),(R u34 Z1906 34),(R Z3013 u90 90),(R Z3994 u103 103)⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z4109 u103 103),(R Z190 u66 66),(R Z190 u66 66)⟩,(R (R Z1155 u31 31) u55 55),(R Z2222 u123 123),Z3521⟩,⟨(R u65 Z450 65),(R (R Z1391 u92 92) u123 123),(R u115 Z2525 115),Z3806⟩,⟨(R u109 Z664 109),(R u34 Z1716 34),Z2779,Z3937⟩,⟨(R u82 Z909 82),Z1955,(R u59 Z3080 59),Z4016⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4137 u112 112),(R u65 Z238 65),(R u65 Z238 65)⟩,Z1192,Z2258,Z3596⟩,⟨Z529,(R (R Z1470 u31 31) u61 61),(R u115 Z2632 115),Z3854⟩,⟨Z719,(R u115 Z1782 115),(R (R Z2881 u55 55) u64 64),Z3956⟩,⟨Z964,Z2029,Z3222,Z4035⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4061,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1027,(R u34 Z2134 34),Z3352⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z4165,(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,Z1247,(R (R u109 Z2328 109) u125 125),Z3665⟩,⟨Z590,Z1513,Z2690,Z3901⟩,⟨Z787,Z1850,(R (R Z2960 u123 123) u125 125),(R Z3979 u79 79)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4081,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z1081 18),(R Z2192 u47 47),Z3467⟩,⟨Z405,Z1341,Z2375,Z3762⟩,⟨Z620,(R (R Z1629 u31 31) u64 64),Z2745,Z3921⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1922 34),(R u63 (R u59 Z3019 59) 63),(R Z4000 u112 112)⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4113 u103 103),(R u1 Z205 1),(R u1 Z205 1)⟩,(R Z1177 u95 95),Z2229,Z3542⟩,⟨Z472,Z1399,(R u34 (R u18 Z2557 18) 34),Z3817⟩,⟨Z679,(R u98 Z1736 98),Z2793,Z3941⟩,⟨Z934,(R (R Z1984 u47 47) u55 55),(R (R Z3118 u123 123) u128 128),Z4020⟩⟩,⟨⟨⟨Z277,Z4144,Z277,Z277⟩,Z1213,(R Z2271 u112 112),Z3615⟩,⟨Z541,Z1479,(R (R u115 Z2641 115) u123 123),Z3861⟩,⟨Z723,(R u34 Z1800 34),Z2897,Z3960⟩,⟨(R u18 Z974 18),(R (R Z2058 u103 103) u112 112),(R (R Z3226 u125 125) u128 128),(R Z4041 u112 112)⟩⟩⟩,⟨⟨⟨⟨Z88,Z4065,Z88,Z88⟩,Z1039,(R u98 Z2148 98),Z3397⟩,⟨Z353,Z1277,Z2343,Z3684⟩,⟨Z598,Z1519,Z2699,(R Z3906 u103 103)⟩,⟨Z793,(R Z1874 u45 45),Z2966,Z3983⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4095,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z1089 18),Z2201,Z3493⟩,⟨(R u1 Z417 1),(R u59 Z1351 59),Z2450,Z3773⟩,⟨Z632,(R (R (R Z1654 u92 92) u95 95) u128 128),(R Z2751 u125 125),Z3925⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1937 98),(R u63 (R u59 Z3031 59) 63),Z4008⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4119,(R u65 Z221 65),(R u65 Z221 65)⟩,(R Z1181 u95 95),Z2236,Z3572⟩,⟨Z512,Z1406,(R u98 (R u82 Z2583 82) 98),Z3829⟩,⟨Z694,(R u98 Z1742 98),(R u127 Z2834 127),Z3945⟩,⟨(R u115 Z950 115),Z2016,(R (R (R Z3122 u92 92) u123 123) u128 128),Z4026⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u86 86),Z4148,(R (R Z298 u66 66) u86 86),(R (R Z298 u66 66) u86 86)⟩,Z1217,(R u109 Z2306 109),Z3619⟩,⟨Z548,(R (R Z1497 u95 95) u125 125),(R (R u115 Z2645 115) u123 123),Z3874⟩,⟨(R (R Z749 u31 31) u47 47),(R u34 Z1811 34),(R Z2909 u128 128),(R Z3964 u79 79)⟩,⟨(R u18 Z984 18),Z2064,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z4046⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4071,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1063,(R u98 Z2157 98),Z3445⟩,⟨Z382,(R Z1286 u90 90),(R Z2351 u45 45),Z3725⟩,⟨(R Z612 u92 92),Z1536,(R (R Z2724 u55 55) u61 61),Z3911⟩,⟨Z814,Z1888,Z2992,Z3987⟩⟩,⟨⟨⟨Z173,(R Z4103 u103 103),Z173,Z173⟩,(R Z1150 u31 31),(R Z2217 u123 123),Z3500⟩,⟨(R u65 Z443 65),(R Z1362 u31 31),(R (R Z2460 u47 47) u64 64),Z3799⟩,⟨Z652,(R u34 (R u1 Z1666 1) 34),Z2756,(R Z3931 u112 112)⟩,⟨(R u18 Z890 18),(R u98 Z1944 98),(R u59 Z3073 59),Z4012⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4123,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1187,Z2247,Z3589⟩,⟨Z519,Z1413,(R u115 Z2623 115),Z3847⟩,⟨Z702,Z1764,(R u127 Z2847 127),Z3950⟩,⟨Z960,Z2021,(R (R Z3200 u61 61) u64 64),Z4031⟩⟩,⟨⟨⟨Z310,Z4152,Z310,Z310⟩,Z1227,(R u109 Z2313 109),Z3635⟩,⟨(R Z560 u79 79),Z1502,Z2665,Z3879⟩,⟨Z779,(R u98 Z1827 98),(R u59 Z2914 59),(R (R Z3969 u79 79) u103 103)⟩,⟨(R u82 Z999 82),(R u109 Z2102 109),Z3321,Z4050⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4057,(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z1021 u92 92),Z2117,Z3337⟩,⟨⟨Z320,Z4162,Z320,Z320⟩,(R Z1234 u86 86),(R (R u109 Z2325 109) u125 125),Z3649⟩,⟨Z586,Z1509,(R u115 Z2681 115),Z3898⟩,⟨Z784,(R u98 Z1838 98),Z2948,(R Z3976 u79 79)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4077,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1071 u86 86),(R u59 Z2178 59),Z3463⟩,⟨Z402,(R u18 Z1303 18),(R u109 Z2364 109),Z3758⟩,⟨(R Z617 u92 92),(R (R Z1552 u86 86) u90 90),Z2736,Z3917⟩,⟨(R (R Z826 u79 79) u112 112),(R u34 Z1910 34),(R Z3015 u90 90),Z3995⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z4110 u103 103),(R Z191 u66 66),(R Z191 u66 66)⟩,Z1156,Z2223,Z3536⟩,⟨(R u65 Z452 65),(R (R (R Z1392 u92 92) u95 95) u123 123),(R Z2539 u97 97),Z3808⟩,⟨(R Z665 u79 79),(R u34 Z1720 34),Z2781,Z3938⟩,⟨(R (R (R u82 (R Z916 u66 66) 82) u86 86) u90 90),(R (R Z1979 u47 47) u55 55),(R u59 Z3081 59),Z4017⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4138 u112 112),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1197,Z2259,Z3602⟩,⟨Z530,(R (R Z1471 u31 31) u61 61),(R u115 Z2633 115),Z3855⟩,⟨Z720,(R u115 Z1792 115),(R Z2882 u55 55),Z3957⟩,⟨Z970,Z2031,Z3223,Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4062,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1032,(R u34 Z2135 34),Z3355⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z4166,(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,Z1259,Z2329,Z3670⟩,⟨Z593,Z1514,Z2691,Z3902⟩,⟨Z790,Z1852,(R (R Z2961 u123 123) u125 125),(R Z3980 u79 79)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4085 u112 112),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z1083 18),Z2197,Z3488⟩,⟨Z406,(R u59 Z1345 59),(R Z2381 u112 112),Z3763⟩,⟨Z621,(R (R Z1630 u31 31) u64 64),(R Z2747 u125 125),Z3922⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1923 34),(R u63 (R u59 Z3024 59) 63),Z4002⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4115 u112 112),(R u1 Z206 1),(R u1 Z206 1)⟩,Z1178,Z2230,Z3543⟩,⟨Z486,Z1400,(R u34 (R u18 Z2560 18) 34),Z3823⟩,⟨Z680,(R u98 Z1737 98),(R Z2802 u86 86),Z3942⟩,⟨(R Z941 u51 51),Z2011,(R (R (R Z3119 u92 92) u123 123) u128 128),(R Z4022 u103 103)⟩⟩,⟨⟨⟨Z282,Z4145,Z282,Z282⟩,Z1214,(R Z2275 u112 112),Z3616⟩,⟨Z542,Z1490,(R (R u115 Z2642 115) u123 123),Z3866⟩,⟨Z735,(R u34 Z1801 34),Z2898,(R Z3961 u79 79)⟩,⟨(R u18 Z981 18),(R (R Z2059 u103 103) u112 112),(R (R Z3227 u125 125) u128 128),Z4042⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z4067 u103 103),(R u1 Z89 1),(R u1 Z89 1)⟩,Z1043,(R u98 Z2151 98),Z3422⟩,⟨Z374,Z1280,Z2344,Z3686⟩,⟨Z600,Z1525,Z2700,Z3907⟩,⟨Z795,(R Z1877 u45 45),Z2972,Z3984⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4097,(R Z164 u2 2),(R Z164 u2 2)⟩,(R u18 Z1093 18),Z2203,Z3495⟩,⟨(R u1 Z423 1),(R u59 Z1356 59),(R (R Z2456 u47 47) u64 64),Z3774⟩,⟨(R Z643 u45 45),(R (R (R Z1655 u92 92) u95 95) u128 128),(R Z2752 u125 125),Z3926⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1938 98),(R u63 (R u59 Z3037 59) 63),Z4009⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4120,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1182,Z2240,Z3581⟩,⟨Z513,Z1407,(R u98 (R u82 Z2586 82) 98),Z3830⟩,⟨Z695,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u127 (R u115 Z2837 115) 127),Z3946⟩,⟨Z951,Z2017,Z3177,Z4027⟩⟩,⟨⟨⟨Z300,Z4149,Z300,Z300⟩,Z1218,(R u109 Z2307 109),Z3620⟩,⟨Z554,(R (R Z1499 u95 95) u125 125),(R (R u115 Z2646 115) u123 123),Z3875⟩,⟨(R (R Z750 u31 31) u47 47),(R u34 Z1813 34),(R Z2910 u128 128),(R Z3965 u79 79)⟩,⟨(R u18 Z985 18),(R u109 Z2091 109),Z3317,Z4047⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4072,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1064,(R u98 Z2158 98),Z3452⟩,⟨Z389,(R u18 Z1290 18),(R Z2354 u45 45),Z3726⟩,⟨Z613,Z1542,(R (R Z2726 u55 55) u61 61),Z3913⟩,⟨Z815,(R u109 Z1898 109),Z2994,Z3988⟩⟩,⟨⟨⟨Z175,(R (R Z4105 u103 103) u112 112),Z175,Z175⟩,(R (R Z1151 u31 31) u55 55),(R Z2219 u123 123),Z3505⟩,⟨(R u65 Z446 65),Z1381,(R Z2461 u64 64),Z3800⟩,⟨(R u109 Z653 109),(R u34 (R u1 Z1669 1) 34),Z2757,Z3933⟩,⟨(R u18 Z891 18),(R u98 Z1948 98),(R u59 Z3074 59),Z4013⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4133 u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1189,Z2252,Z3591⟩,⟨Z522,Z1418,(R u115 Z2626 115),Z3848⟩,⟨Z713,(R Z1770 u51 51),(R u127 (R u115 Z2850 115) 127),(R Z3952 u112 112)⟩,⟨(R u115 Z961 115),Z2025,(R (R Z3201 u61 61) u64 64),Z4032⟩⟩,⟨⟨⟨Z315,Z4158,Z315,Z315⟩,Z1228,(R u109 Z2315 109),Z3637⟩,⟨(R Z564 u79 79),Z1503,(R Z2671 u51 51),Z3881⟩,⟨Z780,(R u98 Z1828 98),(R u59 Z2916 59),(R Z3970 u79 79)⟩,⟨(R u82 Z1000 82),(R u109 Z2103 109),Z3325,Z4051⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
