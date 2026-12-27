import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2563740 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 3424633) (lf 141838208024582) (lf 141838208024582)) (lf 129204361732267) (lf 114363102478534) (lf 70926084186217)) (node (node (lf 1187857) (lf 131953878499386) (lf 1187857) (lf 1187857)) (lf 63225878454323) (lf 14295916693) (lf 70926620893241)) (node (lf 6789122479188201341064) (lf 1116994424628740264) (lf 68725718605853) (lf 3178785)) (node (lf 2214797329) (lf 1646665) (lf 15504007367) (lf 3490135))) (node (node (node (lf 13356032135) (lf 100065222246416) (lf 13356032135) (lf 13356032135)) (lf 7315267629) (lf 101553901350691461298487368) (lf 132506722107568)) (node (node (lf 1812127763) (lf 128656685744206) (lf 1812127763) (lf 1812127763)) (lf 133603213598867) (lf 8120901717) (lf 68727329235005)) (node (lf 6107389979) (lf 103366643826842) (lf 139103053766813) (lf 3506479)) (node (lf 1482925) (lf 8560262142083443769480) (lf 132506789404873) (lf 3490145))) (node (node (node (lf 1812062219) (lf 128653061865496) (lf 1812062219) (lf 1812062219)) (lf 34637770711055) (lf 132506252353681) (lf 2007157)) (node (node (lf 7748434236364146507923) (lf 138553498501216) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12416622741) (lf 136903762026649) (lf 1056831)) (node (lf 1286173) (lf 139100905906333) (lf 12986944727638820388896) (lf 3391803)) (node (lf 127005875314855) (lf 129206509461643) (lf 1630361895557480490) (lf 3342697))) (node (node (node (lf 112710479126669) (lf 1425454) (lf 112710479126669) (lf 112710479126669)) (lf 11216124826914660876304) (lf 133605361344659) (lf 136905641074869)) (node (lf 3691175943) (lf 12282290327) (lf 121510733439179) (lf 3350935)) (node (lf 2214813711) (lf 14228750536) (lf 194621209362531) (lf 3162443)) (node (lf 12416589993) (lf 14832771277) (lf 13429734148749316948012) (lf 3506545)))) (node (node (node (node (lf 9799024774) (lf 3375485) (lf 9799024774) (lf 9799024774)) (lf 129205167055019) (lf 1712209) (lf 13577380161132188991568)) (node (node (lf 97317584773261) (lf 1687630) (lf 97317584773261) (lf 97317584773261)) (lf 63225610002451) (lf 16443482325) (lf 13872528070709319761976)) (node (lf 7969822190145161576584) (lf 33539064422427) (lf 68725987057693) (lf 3227941)) (node (lf 53328528777233) (lf 5973352521) (lf 1044962122311188646) (lf 3391835))) (node (node (node (lf 84122371432583) (lf 119856431841296) (lf 84122371432583) (lf 84122371432583)) (lf 15906218155) (lf 123709085573321) (lf 64329148555315)) (node (node (lf 5570256915) (lf 138552290541646) (lf 5570256915) (lf 5570256915)) (lf 1482805) (lf 6510288921) (lf 14020102025498287898684)) (node (lf 102814874558611) (lf 1548349) (lf 123709890863261) (lf 3309875)) (node (lf 56628003282983) (lf 58829979623499) (lf 136905372803241) (lf 3260771))) (node (node (node (lf 5033385995) (lf 138548666662936) (lf 5033385995) (lf 5033385995)) (lf 11142112669538808283150) (lf 1728595) (lf 68727329415253)) (node (node (lf 99516339658901) (lf 136354877866086) (lf 99516339658901) (lf 99516339658901)) (lf 16443154581) (lf 136903761928345) (lf 8658067553)) (node (lf 85837127663781805736280076) (lf 4228341815) (lf 123709890961617) (lf 3522875)) (node (lf 127005875298439) (lf 1053962173263995018) (lf 129758144512170) (lf 3457387))) (node (node (node (lf 918828892453732493) (lf 119858981978166) (lf 918828892453732493) (lf 918828892453732493)) (lf 132503030849705) (lf 133055538421906) (lf 1135041812513849524)) (node (lf 100615582834835) (lf 66524279136297) (lf 990912328639266970) (lf 3547567)) (node (lf 4228079639) (lf 6912860231) (lf 16242229475) (lf 3408207)) (node (lf 15637749897) (lf 8707854109071898132620) (lf 132507057873101) (lf 3424627)))) (node (node (node (node (lf 4764852231) (lf 3383707) (lf 4764852231) (lf 4764852231)) (lf 1053944579064430763) (lf 62127843434569) (lf 13577380161131920359472)) (node (node (lf 792721505079361672) (lf 1917034) (lf 792721505079361672) (lf 792721505079361672)) (lf 102816619602099) (lf 5973368855) (lf 16712016089)) (node (lf 1946378251) (lf 11584834534455803985946) (lf 123709890978005) (lf 3162407)) (node (lf 123705863938201) (lf 15638012103) (lf 62129454243881) (lf 3539291))) (node (node (node (lf 110511187370119) (lf 136349106503696) (lf 110511187370119) (lf 110511187370119)) (lf 12684992653) (lf 123709085573265) (lf 1666395641519816754)) (node (node (lf 12013707411) (lf 131956025983066) (lf 12013707411) (lf 12013707411)) (lf 4094107701) (lf 66526963769429) (lf 139104664395965)) (node (lf 120409073885339) (lf 68723570810909) (lf 9298167940976811344076) (lf 3424567)) (node (lf 56628003266567) (lf 58829979607051) (lf 1117020816129196200) (lf 3408231))) (node (node (node (lf 13624254603) (lf 113260167282716) (lf 13624254603) (lf 13624254603)) (lf 11812593834) (lf 63227623530515) (lf 13724936101522781667380)) (node (node (lf 1237015) (lf 138554169589866) (lf 1237015) (lf 1237015)) (lf 11437260579666835947542) (lf 51133398278219) (lf 3162371)) (node (lf 121508719730829) (lf 516151) (lf 123709823844560) (lf 3178821)) (node (lf 3825541159) (lf 6241755211) (lf 68727060930667) (lf 3244397))) (node (node (node (lf 5301739535) (lf 131953610063926) (lf 5301739535) (lf 5301739535)) (lf 797232803100295312) (lf 7852433491) (lf 2039991)) (node (lf 100065759912070) (lf 11511025036863824265240) (lf 120410617757850) (lf 3244315)) (node (lf 1288063580436119574) (lf 12027736546106405347334) (lf 1612345848116297798) (lf 3539279)) (node (lf 58827831877675) (lf 44535523106831) (lf 139104396091597) (lf 3178869)))) (node (node (node (node (lf 11208302727) (lf 3506559) (lf 11208302727) (lf 11208302727)) (lf 3288703019) (lf 62128917192781) (lf 132506789224625)) (node (node (lf 936845490254913672) (lf 2064508) (lf 936845490254913672) (lf 936845490254913672)) (lf 133602810945683) (lf 188022394503190) (lf 1121530463204868280)) (node (lf 3959644179) (lf 103916399583387) (lf 139103053766869) (lf 3244331)) (node (lf 123156108116112) (lf 14027399305) (lf 66528037642281) (lf 3318163))) (node (node (node (lf 900812294115631238) (lf 102264782405656) (lf 900812294115631238) (lf 900812294115631238)) (lf 1433647) (lf 132505178579089) (lf 16443662515)) (node (node (lf 14161207443) (lf 128657893703776) (lf 14161207443) (lf 14161207443)) (lf 12685058227) (lf 66526426767385) (lf 139104597278908)) (node (lf 981870491076804746) (lf 103916399599773) (lf 53332555800609) (lf 3211577)) (node (lf 100617059377319) (lf 129206509478091) (lf 59930564976683) (lf 3539303))) (node (node (node (lf 909820593553113227) (lf 128653330300956) (lf 909820593553113227) (lf 909820593553113227)) (lf 62125695688749) (lf 63228026183699) (lf 139104664576181)) (node (node (lf 204823) (lf 138554706460786) (lf 204823) (lf 204823)) (lf 12416639143) (lf 1558296054712647754) (lf 3260675)) (node (lf 8117414157133615939724) (lf 178126521466952) (lf 123709555343520) (lf 3293509)) (node (lf 7046897705) (lf 7315628109) (lf 68726792478765) (lf 3375473))) (node (node (node (lf 3154239495) (lf 119859250413626) (lf 3154239495) (lf 3154239495)) (lf 1080961228892078224) (lf 102762974726248130400632852) (lf 136355684073654)) (node (lf 84628054252200188107210772) (lf 101717107875993) (lf 68725987057755) (lf 3440927)) (node (lf 1318945) (lf 127007486173319) (lf 15638257891) (lf 3359063)) (node (lf 58827831861259) (lf 1504246261309030414) (lf 1080994218401956012) (lf 3342709))))) (node (node (node (node (node (lf 1138823) (lf 3449251) (lf 1138823) (lf 1138823)) (lf 102815948431499) (lf 13960339658) (lf 62129722695761)) (node (node (lf 44532435656719) (lf 133053390143546) (lf 44532435656719) (lf 44532435656719)) (lf 63225475784723) (lf 14832836821) (lf 13872528070710125199448)) (node (lf 7969714099905612644488) (lf 1531963) (lf 68725987057749) (lf 3277089)) (node (lf 6509830169) (lf 5436416071) (lf 15504007335) (lf 3539287))) (node (node (node (lf 891803995751907463) (lf 102264245534736) (lf 891803995751907463) (lf 891803995751907463)) (lf 7315365933) (lf 123709085573325) (lf 1085497268139327664)) (node (node (lf 3422740499) (lf 131955220676686) (lf 3422740499) (lf 3422740499)) (lf 837769598330101906) (lf 5973385241) (lf 14020102025498824900700)) (node (lf 50031738707987) (lf 103366643761306) (lf 139103322218709) (lf 3522863)) (node (lf 12081004712) (lf 1663051) (lf 132506789404841) (lf 3514795))) (node (node (node (lf 2885804043) (lf 131951596797976) (lf 2885804043) (lf 2885804043)) (lf 11142112670088899674150) (lf 8265082710607389065360) (lf 68727597867123)) (node (node (lf 15944596496403) (lf 128658296356966) (lf 15944596496403) (lf 15944596496403)) (lf 16443187381) (lf 136904298930377) (lf 25636634686)) (node (lf 33537319477275) (lf 851282596235411612) (lf 12987084341976316444704) (lf 3440955)) (node (lf 100617059360903) (lf 129207314768011) (lf 130307900334283) (lf 3359083))) (node (node (node (lf 774704907479523466) (lf 102266795671606) (lf 774704907479523466) (lf 774704907479523466)) (lf 97318524526737) (lf 133055538430163) (lf 139104664330421)) (node (lf 188423) (lf 828762948696850582) (lf 121510733373595) (lf 3449251)) (node (lf 2214780943) (lf 1630279) (lf 194621209395299) (lf 3244363)) (node (lf 11879653513) (lf 15906513101) (lf 13429788191944845393964) (lf 3539313)))) (node (node (node (node (lf 1105927) (lf 3391869) (lf 1105927) (lf 1105927)) (lf 129204361715851) (lf 53331750412365) (lf 13577380161132188991536)) (node (node (lf 114910844559501) (lf 1785946) (lf 114910844559501) (lf 114910844559501)) (lf 63225878437907) (lf 14832803989) (lf 16712114409)) (node (lf 7969822190145161560200) (lf 32439015923739) (lf 105180088500219139439820828) (lf 3260709)) (node (lf 53328528744465) (lf 7047094345) (lf 1908841) (lf 3440987))) (node (node (node (lf 92918464454791) (lf 123154966773776) (lf 92918464454791) (lf 92918464454791)) (lf 12685025453) (lf 132505178595529) (lf 64329148424243)) (node (node (lf 5570453523) (lf 123159932829786) (lf 5570453523) (lf 5570453523)) (lf 3825639475) (lf 8120901705) (lf 14020088509751603462204)) (node (lf 120407060603027) (lf 68723570860085) (lf 139103322218653) (lf 3326259)) (node (lf 56628540153895) (lf 58829979639883) (lf 132506789159081) (lf 3309923))) (node (node (node (lf 5033517067) (lf 100066027552796) (lf 5033517067) (lf 5033517067)) (lf 97318524510375) (lf 6107603027) (lf 68727329415221)) (node (node (lf 117108525703317) (lf 138553901154406) (lf 117108525703317) (lf 117108525703317)) (lf 1499191) (lf 1117015867454554312) (lf 8658034801)) (node (lf 88521223397517) (lf 4228341807) (lf 123709890961569) (lf 3244349)) (node (lf 1035923583082487942) (lf 1053962173398212746) (lf 129758144315562) (lf 3506539))) (node (node (node (lf 1140973579) (lf 123157516910646) (lf 1140973579) (lf 1140973579)) (lf 132503030849681) (lf 1744981) (lf 1135043461982617780)) (node (lf 100615582834823) (lf 66524279136281) (lf 120960977617050) (lf 3383707)) (node (lf 4228079631) (lf 5302181895) (lf 16242262243) (lf 3440975)) (node (lf 8560118009301034123400) (lf 1695823) (lf 132507057873069) (lf 3473779)))) (node (node (node (node (lf 2617434119) (lf 3408255) (lf 2617434119) (lf 2617434119)) (lf 1053937981860438154) (lf 62128917192783) (lf 132507057856721)) (node (node (lf 936836693155217544) (lf 1966192) (lf 936836693155217544) (lf 936836693155217544)) (lf 100617462112403) (lf 5570617367) (lf 16712016057)) (node (lf 3959660571) (lf 11584834533905444192282) (lf 123709890977997) (lf 3211559)) (node (lf 123705863938193) (lf 13490512009) (lf 66527500755017) (lf 3244381))) (node (node (node (lf 92919001391241) (lf 138548129792016) (lf 92919001391241) (lf 92919001391241)) (lf 15906349229) (lf 132505178595473) (lf 1666395641519685682)) (node (node (lf 14161191059) (lf 136354072559706) (lf 14161191059) (lf 14161191059)) (lf 3825639445) (lf 66526426865689) (lf 139104127525053)) (node (lf 120409073868947) (lf 11658900734477227950124) (lf 8265136760400524181660) (lf 3473719)) (node (lf 56628540137479) (lf 12175328513094859710474) (lf 1117024664621220008) (lf 3424615))) (node (node (node (lf 11476885643) (lf 119857237147676) (lf 11476885643) (lf 11476885643)) (lf 11812593830) (lf 7718264915) (lf 13724936103172250435636)) (node (node (lf 1677910035) (lf 133057014022256) (lf 1677910035) (lf 1677910035)) (lf 11437260579666835849238) (lf 51133398278171) (lf 3187075)) (node (lf 6936696433977169445004) (lf 516143) (lf 1013430876934635680) (lf 3195205)) (node (lf 7046766631) (lf 7315497035) (lf 62129722712141) (lf 3309933))) (node (node (node (lf 43433863553039) (lf 136351656640566) (lf 43433863553039) (lf 43433863553039)) (lf 1080961229026328744) (lf 6241853525) (lf 1990887)) (node (lf 100065692762246) (lf 11511308765289616048152) (lf 1810525) (lf 3522845)) (node (lf 1288063580436119566) (lf 127007486189767) (lf 1612345848116297766) (lf 3211601)) (node (lf 32438747488267) (lf 43435743043599) (lf 139104396091565) (lf 3195253)))) (node (node (node (node (lf 13355786375) (lf 3539327) (lf 13355786375) (lf 13355786375)) (lf 4094009387) (lf 62128917192777) (lf 132506990739664)) (node (node (lf 7674638256168252833928) (lf 119860592590926) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 102816619585683) (lf 188021991850006) (lf 2072701)) (node (lf 6107127827) (lf 102816351084699) (lf 121510733455517) (lf 3309867)) (node (lf 160532187676712) (lf 15638143177) (lf 13282160193960348811304) (lf 3375457))) (node (node (node (lf 900812294652502150) (lf 1245208) (lf 900812294652502150) (lf 900812294652502150)) (lf 26941189349391) (lf 132506252353737) (lf 134706483585203)) (node (node (lf 12013756563) (lf 131956428636256) (lf 12013756563) (lf 12013756563)) (lf 12148170901) (lf 103972048137830297449857048) (lf 139104060407996)) (node (lf 981886983818403986) (lf 139100906021037) (lf 53332555735073) (lf 3277113)) (node (lf 96218610196615) (lf 129207314784459) (lf 1630362445917470794) (lf 3178857))) (node (node (node (lf 42333143965709) (lf 133051376877596) (lf 42333143965709) (lf 42333143965709)) (lf 62125695688745) (lf 12470512453668838203410) (lf 134706483601589)) (node (node (lf 3691192343) (lf 138555109113976) (lf 3691192343) (lf 3691192343)) (lf 12416639127) (lf 1558296054712647706) (lf 3285391)) (node (lf 8117414155484147122316) (lf 1679561) (lf 1859683) (lf 3342661)) (node (lf 11879653543) (lf 14027432139) (lf 68727060930637) (lf 3441009))) (node (node (node (lf 5301723143) (lf 123157785346106) (lf 5301723143) (lf 5301723143)) (lf 1466419) (lf 14564368595) (lf 2039929)) (node (lf 84628054252200188107210760) (lf 136901614297241) (lf 53332555816989) (lf 3473695)) (node (lf 2214830105) (lf 126457663258823) (lf 15638257863) (lf 3408215)) (node (lf 10994520702001000833034) (lf 1504245711217672206) (lf 1135037413930401964) (lf 3252619))))) (node (node (node (node (node (lf 1204359) (lf 3187075) (lf 1204359) (lf 1204359)) (lf 129205167038635) (lf 13960339654) (lf 62129722695729)) (node (node (lf 97316510998665) (lf 136351925076026) (lf 97316510998665) (lf 97316510998665)) (lf 32439284424723) (lf 16443449557) (lf 13872528070710125199416)) (node (lf 7969822190145161576596) (lf 33539064487979) (lf 53332555767837) (lf 3178789)) (node (lf 6509830161) (lf 5973286983) (lf 127008828350631) (lf 3211609))) (node (node (node (lf 13745036271623) (lf 1179664) (lf 13745036271623) (lf 13745036271623)) (lf 11879686315) (lf 132505178595533) (lf 1990771)) (node (node (lf 5570224147) (lf 133054732320846) (lf 5570224147) (lf 5570224147)) (lf 1089971177462849682) (lf 6510288969) (lf 14020102025498824900668)) (node (lf 50031738707979) (lf 846779546229620890) (lf 123709890928797) (lf 3244337)) (node (lf 1368103) (lf 50033081294923) (lf 128108608430249) (lf 3162467))) (node (node (node (lf 5033287691) (lf 133051108442136) (lf 5033287691) (lf 5033287691)) (lf 11142112670088899674126) (lf 8855378520966094717072) (lf 66528306159701)) (node (node (lf 86321931657363) (lf 131956831289446) (lf 86321931657363) (lf 86321931657363)) (lf 12685058197) (lf 123709622395033) (lf 8658067577)) (node (lf 51129505521691) (lf 1135011022429913260) (lf 12987084341976316379168) (lf 3473723)) (node (lf 127005875364007) (lf 981897982156300426) (lf 130307900137643) (lf 3391851))) (node (node (node (lf 918828891648401546) (lf 1490998) (lf 918828891648401546) (lf 918828891648401546)) (lf 132503030849709) (lf 119860996235410) (lf 1135043461982863540)) (node (lf 450583) (lf 1515577) (lf 120410684874907) (lf 3482023)) (node (lf 4228128791) (lf 5302198343) (lf 133606435250403) (lf 3342667)) (node (lf 15637815465) (lf 15906611405) (lf 13429788193594314162220) (lf 3359091)))) (node (node (node (node (lf 1543626759) (lf 3416479) (lf 1543626759) (lf 1543626759)) (lf 129205167022219) (lf 62127843434573) (lf 13577312604388730732592)) (node (node (lf 97317584773257) (lf 1835104) (lf 97317584773257) (lf 97317584773257)) (lf 11289668611578937106450) (lf 9003002018649834406036) (lf 16712114393)) (node (lf 1269787) (lf 11584834534455804051498) (lf 105181121517887267174711324) (lf 3309861)) (node (lf 10625756950164750401552) (lf 14027399367) (lf 66528037642343) (lf 3473755))) (node (node (node (lf 110510650499207) (lf 126453501706256) (lf 110510650499207) (lf 110510650499207)) (lf 11879686285) (lf 114912858284177) (lf 63228563054643)) (node (node (lf 10134659219) (lf 126458467762266) (lf 10134659219) (lf 10134659219)) (lf 4094074931) (lf 5973286937) (lf 139104664527069)) (node (lf 102814874558603) (lf 68723570860077) (lf 139103053717661) (lf 3359031)) (node (lf 30239724199943) (lf 50033081278475) (lf 136904835670185) (lf 3342691))) (node (node (node (lf 10403029131) (lf 102265050841116) (lf 10403029131) (lf 10403029131)) (lf 96768768688294) (lf 7718215763) (lf 68727597867093)) (node (node (lf 810733705035423890) (lf 131957099724906) (lf 810733705035423890) (lf 810733705035423890)) (lf 31339772796951) (lf 1117012018828214424) (lf 8658034785)) (node (lf 103914654638235) (lf 516155) (lf 123709890896033) (lf 3350935)) (node (lf 1035927981128999046) (lf 1679437) (lf 129207784521898) (lf 3539307))) (node (node (node (lf 25839664226311) (lf 126456051843126) (lf 25839664226311) (lf 25839664226311)) (lf 132503030833297) (lf 5973385299) (lf 2040051)) (node (lf 83573018345606) (lf 66524279119897) (lf 120960977551514) (lf 3244303)) (node (lf 4228046863) (lf 56630151012359) (lf 1892455) (lf 3457359)) (node (lf 1400875) (lf 44535523139655) (lf 139104127639757) (lf 3506547)))) (node (node (node (node (lf 4764917767) (lf 3441023) (lf 4764917767) (lf 4764917767)) (lf 1053944578930204810) (lf 53331750412305) (lf 132507057856689)) (node (node (lf 936845489248239752) (lf 1982578) (lf 936845489248239752) (lf 936845489248239752)) (lf 102816485367955) (lf 188022394601542) (lf 136905641238745)) (node (lf 6107144219) (lf 103916399648939) (lf 139103322218715) (lf 3326247)) (node (lf 123705863905425) (lf 14564335817) (lf 66527500754985) (lf 3293533))) (node (node (node (lf 110511187435657) (lf 85772107743256) (lf 110511187435657) (lf 110511187435657)) (lf 15906218125) (lf 132506252353741) (lf 1666395090623021106)) (node (node (lf 10403111059) (lf 138553095848026) (lf 10403111059) (lf 10403111059)) (lf 7852204085) (lf 66526963769417) (lf 139104597410012)) (node (lf 120409073868939) (lf 103916399665309) (lf 9298154428528259072156) (lf 3506487)) (node (lf 10847144907794660253702) (lf 12175328519691929477130) (lf 1925227) (lf 3457383))) (node (node (node (lf 13624369291) (lf 123155772080156) (lf 13624369291) (lf 13624369291)) (lf 11745444006) (lf 6107586579) (lf 139104933028083)) (node (node (lf 1677910023) (lf 136355548954736) (lf 1677910023) (lf 1677910023)) (lf 11437260579116744491030) (lf 51133398212635) (lf 3195139)) (node (lf 8117288054694580748428) (lf 630857) (lf 123709823844512) (lf 3227973)) (node (lf 3825606697) (lf 6241787981) (lf 62129722712109) (lf 3342701))) (node (node (node (lf 3154239499) (lf 138550679928886) (lf 3154239499) (lf 3154239499)) (lf 1080961229026328720) (lf 7852466261) (lf 1990839)) (node (lf 1253401) (lf 101717107974297) (lf 53332555817045) (lf 3359007)) (node (lf 1288063580436086798) (lf 113812943986823) (lf 1612345848116068390) (lf 3342675)) (node (lf 58827831894059) (lf 1504246261309063238) (lf 132507057627309) (lf 3277173)))) (node (node (node (node (lf 11208417415) (lf 83572547584016) (lf 11208417415) (lf 11208417415)) (lf 7315234859) (lf 53331750363153) (lf 132506990739632)) (node (node (lf 1204243) (lf 123159127523406) (lf 1204243) (lf 1204243)) (lf 133603213631667) (lf 1777753) (lf 68727329366109)) (node (lf 3959644171) (lf 846779546229620890) (lf 139103053766861) (lf 3440943)) (node (lf 1417385) (lf 14564270217) (lf 13282196226605859799080) (lf 3408225))) (node (node (node (lf 900812294652559497) (lf 119856968712216) (lf 900812294652559497) (lf 900812294652559497)) (lf 26941189316623) (lf 123709085524113) (lf 16309182643)) (node (node (lf 14161240211) (lf 133055940280416) (lf 14161240211) (lf 14161240211)) (lf 16443154611) (lf 136904298930389) (lf 1139544861982818492)) (node (lf 981886983818403978) (lf 139100906021021) (lf 53332287299617) (lf 3309881)) (node (lf 127005338443943) (lf 129207314800843) (lf 1630362445917470762) (lf 3211625))) (node (node (node (lf 86321394720907) (lf 136349911810076) (lf 86321394720907) (lf 86321394720907)) (lf 62125695688721) (lf 133605361361107) (lf 139104933028053)) (node (lf 3691175955) (lf 12282388647) (lf 1558296054712582170) (lf 3293443)) (node (lf 8117414157133615890572) (lf 1745097) (lf 63229100089443) (lf 3162439)) (node (lf 12416524455) (lf 14832738507) (lf 68727060930605) (lf 3457393))) (node (node (node (lf 5301985295) (lf 126456320278586) (lf 5301985295) (lf 5301985295)) (lf 32439284441139) (lf 14832804051) (lf 66528305946681)) (node (lf 101715631349911) (lf 136901614280857) (lf 68725718605909) (lf 3490079)) (node (lf 2214830097) (lf 113263121064070) (lf 15638257831) (lf 3424599)) (node (lf 10994736881380184383498) (lf 114912858300615) (lf 1135039063399170220) (lf 3375481))))) (node (node (node (node (node (lf 1204363) (lf 3219847) (lf 1204363) (lf 1204363)) (lf 102816082649227) (lf 13893189830) (lf 70926084186193)) (node (node (lf 114908697043081) (lf 138550948364346) (lf 114908697043081) (lf 114908697043081)) (lf 63225878470707) (lf 14564368533) (lf 13872528070710125068344)) (node (lf 7969822186296669536392) (lf 33539064487963) (lf 68725987057741) (lf 3195173)) (node (lf 53328528777241) (lf 7047028807) (lf 15503777959) (lf 3359067))) (node (node (node (lf 40133852274697) (lf 113259361976336) (lf 40133852274697) (lf 40133852274697)) (lf 12684992683) (lf 114912858316945) (lf 64329148555347)) (node (node (lf 3422773267) (lf 136353267253326) (lf 3422773267) (lf 3422773267)) (lf 1089973376486105234) (lf 8120967257) (lf 14020102025498824769596)) (node (lf 85232590957988797898440714) (lf 102816283967642) (lf 139103322218701) (lf 3277107)) (node (lf 30239724216359) (lf 58829174317131) (lf 136905372803273) (lf 3228003))) (node (node (node (lf 2885902347) (lf 136349643374616) (lf 2885902347) (lf 2885902347)) (lf 11142112670088899641358) (lf 8855446076609772716176) (lf 66528306159669)) (node (node (lf 117110136283283) (lf 133056342933606) (lf 117110136283283) (lf 117110136283283)) (lf 16443220149) (lf 136904298930329) (lf 8658067569)) (node (lf 51131384569883) (lf 1135011022027194524) (lf 12987084341976047943712) (lf 3506491)) (node (lf 127005338427527) (lf 1053955576194228362) (lf 129758144512202) (lf 3441003))) (node (node (node (lf 918828892453707914) (lf 113261912113206) (lf 918828892453707914) (lf 918828892453707914)) (lf 97318524493969) (lf 133055135768722) (lf 1117027414004367540)) (node (lf 3691175943) (lf 66524279136309) (lf 120960977617098) (lf 3514795)) (node (lf 1812127759) (lf 6912811079) (lf 15705358563) (lf 3359055)) (node (lf 15637881001) (lf 15906480269) (lf 139104396091627) (lf 3391859)))) (node (node (node (node (lf 2617368583) (lf 3359103) (lf 2617368583) (lf 2617368583)) (lf 837765199746654346) (lf 53331750412361) (lf 13577380161132188794928)) (node (node (lf 114910844690577) (lf 1884262) (lf 114910844690577) (lf 114910844690577)) (lf 11289920815357093109778) (lf 5973368903) (lf 16712114361)) (node (lf 1946378259) (lf 11584834534455804051482) (lf 105181121531399715324264476) (lf 3326245)) (node (lf 88521223381137) (lf 14564270279) (lf 62129454243913) (lf 3490139))) (node (node (node (lf 92919001325703) (lf 128652524994576) (lf 92919001325703) (lf 92919001325703)) (lf 15906250925) (lf 132506252353743) (lf 1666395641519816786)) (node (node (lf 10403094675) (lf 128657491050586) (lf 10403094675) (lf 10403094675)) (lf 7852171315) (lf 8120901657) (lf 139104664527037)) (node (lf 120407060603019) (lf 68723570860061) (lf 139103053652125) (lf 3408183)) (node (lf 56628540203047) (lf 58829174300683) (lf 1080992019110232232) (lf 3359079))) (node (node (node (lf 11476770955) (lf 1277980) (lf 11476770955) (lf 11476770955)) (lf 96768768688294) (lf 63228026200147) (lf 68727597867061)) (node (node (lf 954862087519248530) (lf 136355146301546) (lf 954862087519248530) (lf 954862087519248530)) (lf 11437260579666835947558) (lf 1794139) (lf 8657969249)) (node (lf 121506840682651) (lf 4228309039) (lf 123709622460577) (lf 3547567)) (node (lf 1384489) (lf 5436448843) (lf 1941613) (lf 3178861))) (node (node (node (lf 3154255887) (lf 128655075131446) (lf 3154255887) (lf 3154255887)) (lf 132503030800529) (lf 6241820755) (lf 2040039)) (node (lf 100065759912082) (lf 66524279021593) (lf 990912328639266970) (lf 3522841)) (node (lf 1288047087359016974) (lf 6912794631) (lf 57731273482311) (lf 3490127)) (node (lf 58827026571307) (lf 44535523139599) (lf 139104127639725) (lf 3539315)))) (node (node (node (node (lf 10134560903) (lf 3473791) (lf 10134560903) (lf 10134560903)) (lf 1417261) (lf 62127843434513) (lf 132507057660081)) (node (node (lf 936845490254913676) (lf 2031736) (lf 936845490254913676) (lf 936845490254913676)) (lf 133603213615283) (lf 188022394601494) (lf 136905641238713)) (node (lf 50031738724379) (lf 103916399648923) (lf 123709890977949) (lf 3162411)) (node (lf 88521156264080) (lf 15638077641) (lf 66528037642313) (lf 3342685))) (node (node (node (lf 110512261243017) (lf 100065759117336) (lf 110512261243017) (lf 110512261243017)) (lf 8707709976289488486540) (lf 123709085556881) (lf 16443662547)) (node (node (lf 12013723795) (lf 126458870415456) (lf 12013723795) (lf 12013723795)) (lf 12416622771) (lf 66526963769369) (lf 139104597409980)) (node (lf 837755303000948874) (lf 139100906021045) (lf 1843297) (lf 3522871)) (node (lf 10847144912192706764806) (lf 120410416455883) (lf 59930565173323) (lf 3506535))) (node (node (node (lf 13624500363) (lf 126454307012636) (lf 13624500363) (lf 13624500363)) (lf 1450033) (lf 7718199315) (lf 139104664576213)) (node (node (lf 3691192343) (lf 138554572243056) (lf 3691192343) (lf 3691192343)) (lf 12416639155) (lf 50033349713947) (lf 3227907)) (node (lf 8117414157133615939732) (lf 696397) (lf 123709823778976) (lf 3260741)) (node (lf 7046832169) (lf 7315529805) (lf 68726792478797) (lf 3285391))) (node (node (node (lf 5301723147) (lf 1523770) (lf 5301723147) (lf 5301723147)) (lf 1080961229026295952) (lf 7852499029) (lf 1892535)) (node (lf 48932092846103) (lf 136901614297269) (lf 53332555817037) (lf 3408159)) (node (lf 1288063580033433614) (lf 127007083520135) (lf 1612345298024710182) (lf 3375445)) (node (lf 58827026554891) (lf 1504246261309063182) (lf 1135039063399416012) (lf 3309941)))) (node (node (node (node (lf 13355901063) (lf 85771570872336) (lf 13355901063) (lf 13355901063)) (lf 4094042157) (lf 62128917192721) (lf 132506990543024)) (node (node (lf 3422724115) (lf 126457662455886) (lf 3422724115) (lf 3422724115)) (lf 133602945163411) (lf 6510288981) (lf 68727329366077)) (node (lf 6107127819) (lf 103366643826858) (lf 121510733389981) (lf 3457327)) (node (lf 1482921) (lf 15638012041) (lf 136905372803303) (lf 3440993))) (node (node (node (lf 1138699) (lf 123155503644696) (lf 1138699) (lf 1138699)) (lf 25841409253391) (lf 132505178546321) (lf 1099011914909499570)) (node (node (lf 14161436819) (lf 136354475212896) (lf 14161436819) (lf 14161436819)) (lf 12685090997) (lf 123709622493337) (lf 1139544861982818492)) (node (lf 981886983751221386) (lf 139100905971869) (lf 12987084341976316444752) (lf 3359035)) (node (lf 100616656707719) (lf 120410416439435) (lf 1630362445917274154) (lf 3309929))) (node (node (node (lf 95118293082253) (lf 138548935098396) (lf 95118293082253) (lf 95118293082253)) (lf 11215841098488869093392) (lf 120410819158163) (lf 139104933028021)) (node (lf 188435) (lf 12282388631) (lf 1558295504352788506) (lf 3326211)) (node (lf 2214813719) (lf 1745101) (lf 194620672491619) (lf 3342663)) (node (lf 15637749927) (lf 15906480331) (lf 68726792233005) (lf 3482023))) (node (node (node (lf 81605370723237347941498886) (lf 128655343566906) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 63225610018867) (lf 16443416787) (lf 70926621024345)) (node (lf 119307280490633) (lf 136901614182553) (lf 68725718605901) (lf 3522847)) (node (lf 6509830173) (lf 126457260597382) (lf 128108608413863) (lf 3473751)) (node (lf 102816082665643) (lf 114363102478534) (lf 1974385) (lf 3408249))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x2376412825d10c1 0xd8246fc41307e9 0xe3420148e1872a 0xd8c2b848e3880e) (w 0x1ebe40887ae91cb 0x100a37ac8110de9 0x200c40048e7884e 0x200440187da91d3)) (q (w 0x23ae090887a8fb7 0x20043cfc8030f3d 0x23b62c686829003 0x1b0a37ac6f50f35) (w 0x23c637388ef9032 0x23d60ba88f38dfa 0x23de375880f0d85 0x20443fe48f98ffa))) (q (q (w 0x23f6408879a91f7 0x1b0c3cd8811101d 0x1ff2480c54711ff 0x163447685710f5e) (w 0x1cfe408873e9207 0x66c3ac87990e19 0x23e4343490586b2 0x242637287b4920f)) (q (w 0x23e4476490b8aee 0x1cb647d872c921b 0x238247dc3bd09cd 0x2446202890f87b6) (w 0x203c489c8110fb1 0x16343618611122b 0x109c2168360922f 0x1bfe37486fe9233)))) (q (q (q (w 0x1b0c40d812102e6 0x1d543fd87d09237 0x9522f1c3590bc6 0x6bc121491d8412) (w 0x1b0c374881a923f 0x1c7c3ef86fa9243 0x24961b184069247 0x2182493c3630809)) (q (w 0xd44432434b8696 0x24ae09081729253 0x912488c911080d 0x129c480492d83ea) (w 0x24c643d8885125f 0x22499c4a70a8d 0x10c420249358542 0x193c19586a4926f))) (q (q (w 0x166430549398d8a 0x1f6c305493b84b6 0x1b142e8858d0d12 0x89c11486b68fb7) (w 0x24fe0c8888c927b 0x222c44685151131 0x250e2f3861a9283 0x15542ab847b121d)) (q (w 0x1d524a2c4ed09d6 0x251e1ac87930ff6 0x179c2e349498a16 0x226419e88769297) (w 0x202c406879c929b 0x25462178558929f 0x4024a9c33d0641 0x1e8c3d0495585f2))))) (q (q (q (q (w 0x25663ef876c92af 0x1dba4adc43b0ab1 0x2576390876f8f46 0x22371c6e30e61) (w 0x1e1a398c12b025e 0x25863cd895f9022 0x1d023a3c6e70e8d 0x259637b8963901a)) (q (w 0x22623a3c7470f1d 0x25a649f89678d92 0x25ae094812d0011 0xd824b6c95f1011) (w 0x149c291896f8852 0x25ba4b8c5550ab2 0x2054361496f8a26 0x149c2118556902b))) (q (q (w 0x25c426284bf06c2 0x2486490873692e7 0x25d6293852306c1 0x25de28e83b709d9) (w 0x4ea4bcc6e50e3d 0xd8209dc13d000e 0x25ee444813d8846 0x1be44bec8030ef9)) (q (w 0x1de24c0c49912ff 0x260e3fe87799022 0x1f8a4c2c6e30df1 0x205a3f1c6110dd2) (w 0x1c7e361871f0fbe 0x1ba43914987848e 0x262e3c182471313 0x12644c6c97d0ed5)))) (q (q (q (w 0x14741b0498f87f2 0x21ac25388729323 0x26563bc879a9327 0x1bf24cbc80d1015) (w 0x201c38346e78dce 0x5ba37ec19b0e72 0x1b6c39349999302 0xd6236dc70b051e)) (q (w 0xb8412a499b8ea2 0x66c370870e85c3 0x1c3e1df84ec8dc3 0x172a4cec34f10c1) (w 0x258c397499f8412 0x1d9e40887669343 0x1e224d1c43b12e9 0x269e3bd89a5901a))) (q (q (w 0x235a4d4c6c5112d 0x225a4d5c8cb0b3e 0x256437d49ad8d96 0x22fa4d8c3f9135f) (w 0x225a4d9c6cb0d9e 0x1dfa4dac88d0d9a 0x26e62ba89b79212 0x1daa4ddc98102e9)) (q (w 0x114c45649bd9006 0x27062298894937f 0xd4c43049c39116 0x271e2c68574938b) (w 0x22e24c7c98f1111 0x45445549c98aba 0x81c12849cb90aa 0x91c4918174939b)))))) (q (q (q (q (q (w 0xe5c2d8492386a6 0x215a4e7c61f0c3a 0x20624e8c87d0226 0x1b3446a48198f46) (w 0x18824d9c9b31176 0x1f724e9c3950736 0x140445547dd8dca 0xe824eac8551182)) (q (w 0x1f0a4ebc42b0b42 0x276e3fe89d99022 0x186a4eec3790809 0x2ec15249df87fa) (w 0x1fa24f0c31f0646 0x27963a189e39006 0x101420383db0791 0x27a6027809093cf))) (q (q (w 0x1f923e1c9130f85 0xf8c2fd47e59022 0x79c408c6210c3a 0x27ae2d886209227) (w 0x273c2fd835b07c6 0xf1a489c91313db 0x27be27584f107ba 0x1a224f8c1e104e1)) (q (w 0xafc19049f38ffa 0x89c10949f5856e 0x1b424fbc321064e 0x438289f9900a) (w 0x7bc0fb89fb8336 0x27fe322868693fb 0x1ec2500c80d0fcd 0xe23f3c7e7101a)))) (q (q (q (w 0x190c44c4a03873a 0x1b4c3688000940b 0x1b4e1c6837e8da3 0x18ca503c01f0809) (w 0x1b4c2014a098c86 0x89410a46d3880e 0x277e4ef85889417 0x283612a8a0b04a5)) (q (w 0xd82507c2b90549 0x1ba43a44a118856 0x1d2632186a68dd3 0x1cca509c1af0aed) (w 0x1542e646e58dca 0xef42034a1580a6 0x27ce2c689f2942f 0x286620f825d0c21))) (q (q (w 0x1ad250dc5e70b91 0x841294a1d8c82 0x28861048250943f 0xb3a511c3290d71) (w 0x179c35a49a19342 0x289e35985c6944b 0x28a6337866d0ad1 0x28ae33a86770ad1)) (q (w 0x139c4c8c5191321 0x28be2428666945b 0xcdc518c33b0345 0x18bc2e78a1c9467) (w 0x28de09984ea946b 0x1f2251cc3bf09e1 0x1d163a287c98fbe 0x28ee35d82c70d69))))) (q (q (q (q (w 0x28f6114822f04a1 0x28fe113822b04a1 0x94251eca3d0d76 0x14c12a4a4183b6) (w 0x1b9637287b49487 0x1aec35a82c70ccd 0x2916143830e8f6b 0x7d42df87450621)) (q (w 0x1f1640687c48e8b 0x11fc2334a478e5e 0x292e21584049493 0x17e2526c2bd0549) (w 0x15742e04a4f8c2e 0x1fa440187c694a3 0xc323f4c62f0b76 0x168430d4a538dd2))) (q (q (w 0x295e2e7861a94ab 0x1d8252cc4890d75 0x14444b74761900a 0x296e217855092df) (w 0xef42784a5d8a2a 0xe4c1c881ea94bf 0x298e2e886a894c3 0x68a532c5d11131)) (q (w 0x299e35a86bb058e 0x183a534c2eb112d 0x200c3d94a6b8ba2 0x2224214897a9007) (w 0x29b6289836092f7 0xd82537c32f109d 0x144c2734a718906 0x29d60d0827894e7)))) (q (q (q (w 0x16c253bc25510c1 0x29e630d861f03ca 0xd8253dc4c306c1 0x19bc44b4a7d871e) (w 0x2a062888a6c94ff 0x2222541c4af0d0d 0x67413a4a858806 0x1574448427584ee)) (q (w 0x16ea543c88f04ef 0x1f242df4a35946a 0x2a2e1c784049513 0x1ae4546c2330bf1) (w 0x4f2548c6b5151f 0x10bc1ff413d8852 0x1c8e3f187229527 0x1bae37588090d51))) (q (q (w 0xd6400089f90ea1 0x1ac4163866a8ea3 0x1f8e21d83608cd7 0x13342ac83e10aa9) (w 0xc9a4fcc35b06be 0xe542aa4a95853a 0x121435a4a978aae 0x2986530837e9533)) (q (w 0x2a6e35882c7068d 0x1f8254ec41f0a8d 0xef41ff47e18f46 0x2a8628a86b8953f) (w 0x5c236dc6db0335 0x16142b44aa381b2 0x2a9640686f68b0b 0x150a553c643120d))))))) (q (q (q (q (q (q (w 0x26944094aa991fe 0x2ab636184d91557 0x1d42557c6c909f2 0x1ad2558c3a5075a) (w 0x1541e34ab38466 0x5d255ac4eb09ce 0x17ea55bc2d1130a 0xc2c31a4ab987ca)) (q (w 0x1bac3c3430b8b82 0x190434146eb89b2 0x17442dd47878b16 0x2af62cf86209577) (w 0x2afe24c89950a8d 0x2b06090834d02e1 0x1d423c4caa50f11 0xd82552c4550896))) (q (q (w 0x29ea561c4c5097e 0x10d43f14a7b897a 0xeac08a84dc8fc7 0x186c1178ab8958b) (w 0xb1c18f4ac78c42 0x1bd42a34ac9857a 0xd3408981709597 0x2b3e27c84dc959b)) (q (w 0x100a520ca4104a9 0x204c3614ad180aa 0x136c4b085429027 0x23c6478878e95a7) (w 0xecc36f874d0ec9 0x17b42e34ad58002 0x1e8256cc3b915af 0x106c30447a18fc2)))) (q (q (q (w 0x248416847e18b1e 0x205e40b86c29243 0xfec3b6c76d0fbe 0x2b6e47981708fbf) (w 0x150a4c2c98505a1 0x2aa23bec77d0f3e 0x26040b8479f89f6 0x2b761a880e51303)) (q (w 0x150a56fc40f0a8d 0x13cc5544ae1896e 0x1b0c40c878095c7 0x2b02572c4991033) (w 0x14245544ae791e6 0x2bae114820e95d3 0x202c406c80d1025 0x2aa2576c6a31017))) (q (q (w 0x1d6c1ac4aef89f2 0x2bc62ad85cc8eb7 0x2bce2fe82290b99 0x203e40788fd0a7d) (w 0x2b923c0c7a30f01 0x206a47ec0e506a2 0x2bd636183130dd2 0xffa39bc74f0e6d)) (q (w 0xcbc1874af78812 0x2bee217840295f3 0x5c257ec73705a9 0x24543614aff81ca) (w 0x2c062c68570922b 0x1d023aac75506b1 0x20361888741901a 0x100a581c6550d69))))) (q (q (q (q (w 0xd8409e8b058772 0x29ce1dd8a72960f 0xd62584c12109b9 0x8842f147598eb2) (w 0x200640086828bc7 0x15c42bb81d30b39 0x203e40786c29617 0x2c3622a844b1561)) (q (w 0x13c23c7c7a30f1d 0x39416847a3826a 0x1d063a0830e961f 0xf12588c5190d69) (w 0x2c4e2e485c700ae 0x1ad23d9c9bd0f65 0x2c5632b89bd8a46 0x136a58bc8ff0a89))) (q (q (w 0x1562555c6c31556 0xfd258cc5570906 0xda446f4b1b86d2 0x2c7e2cf861a963b) (w 0x5ca590c07102e5 0x19aa591c0711362 0x1b2c476466b8912 0x275e1b989d691db)) (q (w 0x240a49dc6cb1275 0x1b3c54e49038d96 0x2bfe1a88afe953b 0x255bc351156d) (w 0x1b7c00046dd8dba 0x1b5636a80008dbf 0x236bc6d70001 0x1c140cd40018db2)))) (q (q (q (w 0x1c16383819a8db3 0x66a383c7090335 0x1c340cd47098e16 0x1c2e3a983588337) (w 0x11e21acc75706b1 0x206c36144798eee 0x1bbe3a786ee8d87 0x1e92379c74f0de5)) (q (w 0x20143ae470d900a 0x1c4640287108e9f 0x1fca38bc8050e2d 0x201c36a4753900e) (w 0x1c1640387048dab 0x1e9a385c8070e15 0x1fec36b47578ff6 0x1c1e3fd87068daf))) (q (q (w 0x1ea23aac7fb0ea9 0x1f5c000475d8fae 0x1c263eb87088003 0x1e521acc7d706b1) (w 0x1e6436e47778f32 0x1d663cc87588dbb 0x1caa38ac74d0e29 0x1d3436f472b8e9a)) (q (w 0x1d361f18a4e8dbf 0x15c23cac6c915dd 0x12843ac4799936e 0x59c1fd47a58956) (w 0x25f44ac84df0936 0x204c40a8817134a 0x1ea61d58b1a8f4f 0x27aa3ebc9a50ed1)))))) (q (q (q (q (q (w 0x1fce2fd822f033a 0x187a3fdc11715f1 0xe24482480587ca 0x164c2ca8904900f) (w 0x27ae02982129037 0x27da527c227068d 0x183a577c007017a 0x1b743944af9922a)) (q (w 0x2c961db84029637 0x2bfa593c98d07f5 0x17c453c4b29822a 0x2cb64d781729657) (w 0x269c26f4b2f87f6 0x188411785fa9663 0x2a3c4de4b338c36 0x38c06f86de937b))) (q (q (w 0x1d4259ac175151f 0x182259bc36b06ca 0x64c2ab4b39922a 0x2cf629484371677) (w 0x2a9259fc6df0ee9 0x4545514b4186ca 0x2be62e88af89687 0x1aec2d1822b04e1)) (q (w 0x2d162f8861b0c3e 0x4345a3c44909d5 0x5f45914b49892e 0x2d3622c8ab09697) (w 0x136a5a7c9970f61 0x269c24b4b5192da 0x114c25780d909b6 0x2d5640586a696a7)))) (q (q (q (w 0x13645abc78f0f6d 0x2d661d583690ae2 0x136431785b70d45 0xdfc20245b7932e) (w 0x2d761e48b5b8006 0x18ac26d4b5f8806 0x1ae23fdc6a70ff6 0xcf435c4b6188fe)) (q (w 0x2d9611485fc96c7 0x125a579caf30b8d 0xd945584b6781b6 0x1d643df4b6986d6) (w 0x2db6500862e96d7 0x1f4a5b7c5e71625 0x88c2f08b718eb2 0x16ec3e4877e96e7))) (q (q (w 0xeac1b4855d092a 0x276c55d4b7588a6 0x276e321855d11da 0x26661b480711331) (w 0x2a8a01cc039020d 0x176c4824b778302 0x1d7c1b84b798bba 0x1974548475f8dbe)) (q (w 0x2df608684ea96f7 0x1ad25bfc10d09d9 0xe8c2734b818cba 0xef45794b838892) (w 0x140408b87fa970b 0x2e1e1b485708ff7 0x2e2608a850109b5 0x1e2a5c5c2c70d75))))) (q (q (q (q (w 0x162c30d4b8d93c6 0x2e461d58aac971f 0x1d425c9c3dd0b8d 0x104c4074b9580f6) (w 0x2e660ec859a972f 0xd825cdc55d0b75 0x1f525cec52d0a5e 0x120c54c47d58dc2)) (q (w 0x2e7e13681a29533 0x1a125d0ca990f69 0x2e8e2cc861103aa 0x17825d2c5d10d45) (w 0x162c52b4ba78fa2 0xe441c6861a94af 0x187c1cb861c9753 0x126400683fa9757))) (q (q (w 0x15942e34bad86d6 0x1a2415a8650975f 0x17c455a46518d06 0xf441fa4bb18bce) (w 0xf7c1e34bb387aa 0x1a0c5cc8686976b 0xb36166828c9733 0x2ede3aa87930a19)) (q (w 0x2ee62f483bb0b8d 0xfe41fa80450769 0x18441ec85e29777 0x16ea2f1c58d0c12) (w 0x150a5dec3d907a2 0x2e925dfc6a7129e 0x19f43194ba58c86 0x2f0e01981ea9783)))) (q (q (q (w 0x84a4c1c9830d05 0xc825e2c3270676 0x15c25e3c6b90c76 0x4c41904bc9971e) (w 0x2ebc1ee8b129797 0x283c19145658aca 0xe6c4a14baf864e 0x9ec1684bcd872a)) (q (w 0x4b41914bcf8e6e 0x119a5e9c20d17a3 0x29cc5eac4ed017a 0x29ce1af85130776) (w 0x188a5ebc7e30aad 0x38c5584bd98b9e 0x2f761b4849497b7 0x1822577c0bf15dd))) (q (q (w 0x2f862068bdf8bb6 0x2cca5ecc58b17b1 0x13b25f1c35b0b42 0xf1c2764be58746) (w 0x119c00380bd17cf 0x16842b44be9956a 0x2fae2f389431626 0x42408580ad019d)) (q (w 0x147c28d8360815b 0x17341f28b64819f 0x17c435a4b658b8e 0x11241d18a3497db) (w 0x126a51ac4eb09da 0x171a5f7c45701be 0x169c1b04bf18bd2 0x1324260836097e7)))))))) (q (q (q (q (q (q (q (w 0x120c1f088e08983 0x2fd62f4861a91c3 0x139a5fbc1e10345 0xeec56b4bd597aa) (w 0x17bc19d86ba95af 0x2fee19b86b897f3 0x36455f4bfd8cbe 0x1b7c3b24bff8306)) (q (w 0xfe45dd807700f6 0x18ba3b2c36917de 0x15d25ddc81513c6 0xb1c3344c018b16) (w 0x30161a086ba9807 0x250a603c0330211 0x113c5a64c098fc6 0x302e2298bdc969b))) (q (q (w 0x302a5fac7e317e9 0x9b43114c0d9032 0x304606b8170981f 0x304e1f283df09cd) (w 0xd8260ac9570f95 0x17c0484c1787c2 0x30662f986b68123 0x306e1b085f11605)) (q (w 0x1fea60ec45d1322 0xd7c5ea47fb865e 0x23ea60fcb8516ca 0xedc5ea4c2188f6) (w 0x30962ae85709847 0x1d841d94c2786c6 0xabc32943b39336 0xd823b0c62f0c6a)))) (q (q (q (w 0x12a45b34c298cba 0x2dee5bd836096cf 0xd82615c35f1845 0x307a5c0c9911702) (w 0x6c0834c1f877a 0x13b2616c37f003e 0x541b84c2f819e 0x100a1b8c497092a)) (q (w 0x2a642654c318782 0x3082619c5e7179a 0xdcc1ff4c218906 0x2fc61dc8bf0986b) (w 0x15ca61bc35d0a65 0x5d261cc5950356 0xe8c2014c3b81ca 0x29c61ee8a70987b))) (q (q (w 0x186a473c3b911cd 0x10945084c3f87be 0x310654c83609423 0x132a621c5e7179a) (w 0x2b02622c35b06be 0xe6c2654c4781ca 0x1fce1ef87f29893 0x29e2625cc3f1665)) (q (w 0xa8419347f38fe6 0x23e647c86888543 0x18d2393c7270519 0x1d643fb4c4d84f6) (w 0x18243d08546989f 0x15c42c58b3298a3 0x10142018363076e 0x31560fc85c098a7))))) (q (q (q (q (w 0x1fb2400c8010a8d 0x19043194c578f02 0xd7c2f887b498b3 0x1ad41f18a8c98b7) (w 0xd7c2fc4a8d8d72 0x2a743d0861098bb 0xdd420247a1883e 0x3186229849698bf)) (q (w 0x1842631c4530929 0x24d41904c658b1a 0x27ce47b89f298cf 0x31a626c89a70935) (w 0x308a3a3c7470621 0x144c5ea4c238a26 0x1cac3ad4c6b94f6 0xabc636c28d0e57))) (q (q (w 0x155c261897498df 0x196435b4c718ab2 0x31d630986b498e7 0x31de1b083e50c35) (w 0x17c430d86950d69 0xd8423d8ab498f3 0x31f605f846698f7 0x1fda63fc42314f5)) (q (w 0x14245df4c818dba 0x32160f685bc9907 0x193e327864d16f1 0xc8a643c11709b5) (w 0x8241934c89840e 0x323619786a89917 0x165e2cb859916f1 0x2de608c811d0dbd)))) (q (q (q (w 0x323e08d811f0db9 0x3246294852506c1 0xf5c2f24c938aa2 0xc8c15c8326992b) (w 0x3266321862e992f 0x2b4a64dc1310645 0x15f41264ad389f6 0x267c30b8250993b)) (q (w 0x18641294c9f8412 0x1192651c57d1943 0x73412a4ca588f6 0xae435c4ca79482) (w 0x32ae01082549953 0x29b22c2c6250b09 0x2f42734a6d8906 0x3644dd4cad89da))) (q (q (w 0x12f45fa8a7a9377 0x120c23d84ea97eb 0x159c31f8678995f 0x150c4b084d89963) (w 0x2c9c605496189f6 0x2cc46054b2786d2 0x269c24a4b3188a6 0xf7c1e249a789be)) (q (w 0x1942659c5cd0b92 0x2f1c2754c4f989e 0x2f1e2908131067a 0x155a65ac26b13a5) (w 0xf7453e4cb78862 0x73253ec403080a 0x77c0e64cb98b0e 0x32f60de824c9977)))))) (q (q (q (q (q (w 0x32fe19180bb063d 0x192660c22b0c3d 0x330e0aa81570462 0xd82662c11502e5) (w 0x1722663c97706e6 0x24245e44cc99452 0x332e4c884ea9793 0x1842666c1ef0dc1)) (q (w 0x1f0e2c685c10f86 0x333e0ce8265139d 0x91a668c1a504a9 0x2aec46047238e46) (w 0x33561ed844299a7 0x335e11582b9068d 0x305a05bc0b70011 0x305e27884ed08fa))) (q (q (w 0x2eba66cc5d90d49 0x26841874cdb840e 0x173457585c69343 0x33761c9810295d7) (w 0x101c201838d182d 0x337e3e485c0871b 0x6a60d881a913f5 0x172a670c2870c65)) (q (w 0x18ca671c3a30b9e 0x26241214ce59402 0x33a614382ce99cf 0x1704675c7c50f61) (w 0x1ac46014ced8aee 0x33be0f181069807 0xc82678c46709e1 0x11f42764bc5978a)))) (q (q (q (w 0xefc3d1c7a308ce 0x33d62048c3c99e7 0x292a67bc47d08cd 0xe442024a4b86ea) (w 0x33ee2158b3319f3 0xd7428c8b611995 0x33f6215837e96c3 0xd2413e832b0619)) (q (w 0x1564292813c99ff 0x1dcc2104d018aaa 0x15742de44218e16 0x2c6453e477383ea) (w 0xdcc4ba4a7d8ab2 0x34161c8837e9a07 0x6de36a8713036d 0x186a683c38f06fd))) (q (q (w 0xf7c2e64d098b4e 0x1bc4134d0b8b92 0xda41fc482780fa 0x1c7e38f82489a1b) (w 0x31424cec99d10c9 0x23d2628c6cf0826 0x1e544454d0f80fa 0x344e07284969a23)) (q (w 0x345644681851049 0x172268bc5090a85 0x39455b4d198bd6 0x15640a78534956f) (w 0x104c1fb414f8aa2 0x23141b483fa9a37 0x104c4444d1d9146 0x294e52986c29a3f))))) (q (q (q (q (w 0x23da690c07d1111 0x1ebc1fc85750482 0x1c6a120c3690ece 0x348e0fd87678dba) (w 0x199a692c1ff04a1 0x1aec693c6b70912 0xb5e16b831e9a53 0x932695c70d0ac5)) (q (w 0x7fc0d14d2d85b2 0xbd417c82d71a5f 0xd3443b89c51252 0xb5c1158d2c85af) (w 0xbe443b8d2f0346 0xd344e2892905ea 0x7840ee825285af 0x34c669782549a5b))) (q (q (w 0x2252699c0bf09e1 0xd2c43b4d358ce6 0x34de1bc80228697 0x223a69cc67710c9) (w 0x34f63398d3b86d2 0x93269fc2bf063d 0x2fe26a0c1e103ba 0x349e19d85ef1a4e)) (q (w 0x34ba3d7c7af0ae5 0x350e12a825303c2 0x11926a2c33b13c1 0xf242014d4788fa) (w 0x296652c86669a93 0x352e12a82011419 0xc8a6a6c5f3199d 0x34fa6a7c1ff147e)))) (q (q (q (w 0x29643324d3f856e 0x105420f88a28ccb 0x13e427d885e94b3 0x354e0e182549aa3) (w 0x1882569c6c115a5 0xd244324d558fc6 0x179c30e434990ee 0x35661d583f49aaf)) (q (w 0x22d260acc150b81 0x35466a888530a12 0x219a6adc6550d6d 0x1df46304d5d86d2) (w 0x357e2ae886c8efb 0x17e26b0c0731041 0xcdc18f4d6387ca 0x32ce1048cb29acb))) (q (q (w 0x32c26b3c2090b99 0xd7429a4cb18ce6 0x18fc44a4d6986b6 0x27566a889d49ad7) (w 0x358e35b8d630d71 0x71c1294d6d8586 0x35c60dd82529adf 0x10de21b843d06c1)) (q (w 0x68a6b9c01d04a5 0x35de1348d7584ca 0xf844ba89910a65 0x34626bcc489173a) (w 0xf544034d7b8402 0x182410f81d50562 0x1b1c30586a50d46 0xf0c09784ec900f))))))) (q (q (q (q (q (q (w 0x35fe1af84429afb 0x182a6c0c4130a89 0xd40814d838b1a 0x12544c683f49b0b) (w 0x326e19e8c9a9b0f 0xb3615580a30599 0x36261ae87e317c5 0x2e2e2f38b8b1449)) (q (w 0x35e635b8d790d75 0x4da6c5c59f0c39 0xcdc35b4d8d80aa 0x1f8c2a84d8f8cbe) (w 0x364e2f386b69b23 0x13726cac65f0d69 0x10fc1b04d978756 0x366e09884ea9b33))) (q (q (w 0x2ce23d9c7b30ae1 0x1ae259cc6c70ba2 0x7d42de4d9d867e 0x36864ae82469b3f) (w 0x4fa6d1c4f30d75 0xef42014da580aa 0x36a621884029b4f 0x15024b3c9671119)) (q (w 0x1b0427d8b430dea 0xd0435f46f58952 0x242c40b4dab973a 0x114c634490b8aba) (w 0x36be16b81049b5b 0x36c644284af1071 0x21926d9c453190d 0xe5c2d94db58ce2)))) (q (q (q (w 0x129c257883e9b6f 0x211c25488be9b73 0xd7c22248479b72 0xeac468444586ba) (w 0x2d3e5a785729b73 0x210645c84a91081 0x211642284a91179 0x36ee33884a7112d)) (q (w 0x256a6dec20b04a1 0x209a6dfc35b1586 0x18d26e0c42f0882 0x370e2298c6118ae) (w 0x37160f281df04a5 0x238a67dc35b19f5 0x20426e3c35b0792 0x5ec6084dc98b52))) (q (q (w 0x372e1b48abe9823 0xc841918207016d 0x21c420988669b9b 0x374628b89449b9f) (w 0x219a6e9c0c90215 0x1d436f4dd580fa 0x198c1b04dd78eb6 0x130417e8dd28cc7)) (q (w 0xe6c1cf810a9bb3 0x8bc3a64ddb8b62 0x300e2448c028e9b 0x2c4265cc0211971) (w 0x1b1c5354b118cae 0x37762158d0894d7 0x298a3a4c6c50e91 0x5ec5a14a638d8e))))) (q (q (q (q (w 0x377e1ca8a8a9687 0x349a6c0c6cf1b01 0x12a45ff4d278342 0x1bd60bd86f497ff) (w 0x24326e4c19d1b91 0x1b14553490d8d96 0x2e5e3678b96954f 0x20025d1c6cb1745)) (q (w 0x12f463548018d9a 0x24c64d9893098d7 0x3be077800501e1 0x2f82078c6cf0fc1) (w 0xd3449547e18d8e 0x26ce1a88c3a9257 0x336a5d2c6cb1749 0xd6c5f54be1800e))) (q (q (w 0x178e36585e297d7 0x1fa61dc2290bf1 0xf2266dc6d70dda 0x4da6f0c05509c6) (w 0x355209bc003000a 0xef46d44de384d6 0x2b4e2298ad29bcb 0x15ca6f3c4f309d5)) (q (w 0xef41c64de98aba 0x842bf8cba9bd7 0x22a420a88328aff 0x207c20a88509bdb) (w 0x37c65ba88949bdf 0x94a6f9c21504a1 0x1eb42b14df5834a 0x37e611489ce9bef)))) (q (q (q (w 0x33f62018cfd080d 0x37ee45483691195 0xdfa641c6c11905 0x37fe4f38dfd9b8e) (w 0x372a700c0570da5 0xbc26e5c4130d82 0x83a701c7050e72 0x38162e485c700ae)) (q (w 0x225a703c3671549 0x342c2fe4e098ce2 0x36cc4a04e0b8b92 0xf043694db389e6) (w 0x31844554e0d8006 0xeac26f48bd917a 0x38461d585c09c1f 0x4e2709c6751129))) (q (q (w 0x8041264e15816a 0x19e1f380669c2f 0xb8a1f3c2ef1209 0x72e00280b50396) (w 0x3062482c4530c5d 0x1a92332c5f30cca 0x1b042e8855d169e 0x4542808b52969f)) (q (w 0x386614881a296a7 0x234e46b864311a5 0x21ca50fca1f080d 0x15409c4e1b8c86) (w 0x100a70eccbf0646 0x16343424e1f8a9e 0x4cc69983209c43 0x17444cf886e9a67)))))) (q (q (q (q (q (w 0x43c36f499f8b9e 0x4c4276410f8222 0x388e13582508223 0xc9c19183391c31) (w 0xcd4148831c9c4b 0x35b60d08d6c9c4f 0x29aa570c6c115c1 0x12bc6304a6b882e)) (q (w 0x34a462e86669c53 0x138c70e46679ac6 0x315e62b863298bb 0x1d22713c12d1c4d) (w 0x2d46229850116a2 0x2d3e321858d169d 0x38ae705822f0b91 0x13c2716c45316b1))) (q (q (w 0x11246f34e2f8746 0x1b1440587489bcf 0x38ce2c685729c63 0x253e2a1894f0e91) (w 0x152e601854b0d31 0xc82601c28705a1 0x2acc35c4e35866e 0x38de038891a9567)) (q (w 0x214a71cc1ff197d 0x15747164e3b8226 0x1d161a687449c5b 0x38f644e83ab1155) (w 0x38ea71fc43906c1 0x291c1674e3b8242 0xd3c2ae81af1b3e 0x11c45b54a47850e)))) (q (q (q (w 0xe1c0eb859d07a6 0x15dc2e086350c62 0x7d452382430ae6 0x1f2448489790aba) (w 0xb3c3978a010e66 0x1cbe1a781af050e 0x12a463089950a81 0x7d4437454181b6)) (q (w 0x1b3458b4a4790c6 0x6240c3881c96d7 0x6263668900830f 0x37ca674c34d19d1) (w 0x4544264df38006 0x390e06c88389c83 0x20de07280d9106d 0x39160c081831055))) (q (q (w 0x35c03781af1245 0x20e641c882310fa 0x1882673cce70d85 0x1b1c40b4e478866) (w 0x1f41fd4e49869a 0xb4a726c3691c97 0x44c6084e4f81ca 0x1d061a687409823)) (q (w 0x66a372c6e50ae5 0x26d2728c1d1056a 0x248a729c9670cbe 0x184298492380fa) (w 0x22f2030c15702a6 0x114c67045318f02 0x395646e889299c3 0x2b0a72bc5d11b3d))))) (q (q (q (q (w 0x78c1394e598a52 0x1372139c0970126 0x10645ef47478e8e 0x396e10b8e0a97bf) (w 0x397628385030eb5 0x2b7a72fc3c30b99 0x1eac2b04adf896a 0x398e14a83209cc3)) (q (w 0x1b82732c0130369 0x1a8a370c2e905ce 0x4a40044e678c06 0x39ae02e81529cd3) (w 0x16f2736c1290641 0xef46564e6f8f92 0x39ce0e182529ce3 0x1b4273ac3bf0805))) (q (q (w 0xef457d4e77823a 0x39ee13c8a1e9cf3 0x2e9a73ec34d11ed 0xeec2e54ba78e0e) (w 0x10c42ac4e7f8bd2 0x155429284369d03 0x2cf45618e838ab2 0x1aa42dc84dc9d0b)) (q (w 0x3a262118b249d0f 0x1b42611c35f1845 0x108c5614e8b81c2 0x355e2d18d569d1b) (w 0x3ca747cac30aa9 0x1e245624e91818a 0x3a4e3f1861e958b 0x2b0a74acbab1321)))) (q (q (q (w 0x4f42a84e9787c6 0x3a6e23886529d33 0x3a7617f85a90d31 0x148c74fc5a71aa9) (w 0x12f42aa4ea192ea 0x19045124ea397ae 0x29161a68a449d4b 0x15542ab84bf086d)) (q (w 0x3aa614387409d4f 0x1562755c6cb1c41 0xd8c6004ead832a 0x15dc1c3859c9803) (w 0xf941b0459d8ae6 0xb52757c61f13a6 0x39da758c24902ce 0x69c73bc6d90232))) (q (q (w 0x33fc758832d035a 0x1cdc4c48af5061a 0x6b61a686c30dd2 0x3a2a67fc2e913f5) (w 0x158c2b94e8b81ba 0xd340fa8a529d67 0x26861a689a094a7 0x156275aca7b12b5)) (q (w 0x14a409e8eb794f6 0x14a453d4eb98a4a 0x284275dc5570ab2 0x3a6c31a4ebd8cba) (w 0x1d436e4e9b8c62 0x195c35c4ebf80f2 0x3b0e2f3861e9d83 0x2cea762c4410aad))))))))) (q (q (q (q (q (q (q (q (w 0x14ac35d4ec78882 0x3abe2418eae9d93 0x2e82765ce8b0db1 0x14542ab85551d2e) (w 0x3b3621786209d2f 0xe32767c9750aa9 0x187a768c5cd00a6 0x8bc2e54ed384d6)) (q (w 0x17d45f945cb844a 0x36622fac61f0c42 0x36662fa8bf38872 0x1ada76ac05f012d) (w 0x18d276bc2c3057e 0x10fc52a4ed98aba 0x1f563ea85e49db7 0x170276ec3a30801))) (q (q (w 0x157476fc8130f8a 0x3b8e3e0859c9dc3 0x154259dc5171675 0x1f44954ee59586) (w 0x3ba62d583609dcf 0x16fa775cddf16b9 0x29ec2aa4eed987a 0x3a9e0ca8ea69ddf)) (q (w 0x3bc629287e31d75 0x40a779c2f51ba5 0x344444c43998732 0x2c6e58d828e9a23) (w 0x3bd646d84f91165 0x68a77bc0711365 0x2f4277cc3350672 0x10544534bd1840e)))) (q (q (q (w 0x3bee2a18545094e 0xc9a77ec5a31c8d 0x49a527c321149e 0x2182093c6d70de2) (w 0x3bfe11e86f184a6 0x2c6a780c257034a 0x261457f4b1b814e 0x13e4353498581ca)) (q (w 0x3c161b48a129e07 0x49a783c033020d 0x2afa784c07700f6 0x2afe1b284a5081e) (w 0x3c2e4308d2111e9 0x20c2786c06f103d 0x3bee77d8543094e 0x3c3e42e8def1265))) (q (q (w 0x142446d8ded1265 0x2d5277dcefb1e1e 0x9bc3104b5589f2 0x942787c4330b52) (w 0x29a441d4f1184c6 0x36403e817494d3 0x3c560dc82529e27 0x124426d4f1784ce)) (q (w 0x6bc4c34f198f1e 0xf3c03c8dd6930f 0x1374662845908da 0x26941c486ff09b6) (w 0x204c58b86c31552 0x1e6a6ebc11509f6 0x129c3cf47af8f5e 0x23bc78c8ada8f3f))))) (q (q (q (q (w 0x134c24b4f199552 0x23bc5548adb0f02 0x3c7620989009e37 0x2ed278fc5ab0c41) (w 0x355a5dac0570b8a 0x13e44144f2184de 0x1b443e74f239066 0x2b165628cc49e4b)) (q (w 0x343278cc1211e31 0x21a26d0c1af1b42 0x46c3a84f2781ca 0x3cae3738cc49e53) (w 0x1a8c35383d716e5 0x3b561368ed496e7 0x2c5c4d283cf09b9 0x34da796c4f71026))) (q (q (w 0x72601480eb0392 0x4e269bc05f02b1 0x38d2797c003000a 0x562798c1a31c32) (w 0x1e5443a4ae395c6 0x3cd609088629e67 0x55269bc3411a6d 0x146e28d8f378196)) (q (w 0x3aca79cc0c90201 0xbe46034eb38e1a 0x3bf61378efc980f 0x391a736c29b1cd9) (w 0x2e7279dc26f0b56 0x3cf60828101073a 0x17c10285eb046d 0x22842e888a2846f)))) (q (q (q (w 0x3cfe19f81a29147 0x3d06252840f1201 0x3d0e14384530c69 0x13dc7a2c4f50eb5) (w 0x187411988109e8f 0x234427c88ae9e93 0xd1411881549e97 0xd164a6884e8463)) (q (w 0xbca7a6c6431775 0x112427746fd8dfa 0x3d3e226875089df 0x381e24b8e070931) (w 0xc4a7a8c17f109d 0x2796360863513ca 0x136a7a9c4fb109d 0x57e2298c6102be))) (q (q (w 0x47c7aac3b109bd 0x25b64b686a29eaf 0x7947acc2250345 0x3d760d78de89eb7) (w 0x3d7e4508c0b1185 0x3d860bf8185103d 0x20ea42ac17d10a9 0x36478d4f638306)) (q (w 0x104c5654f1b8952 0xda44624acb9e26 0x2b2e03e8acb1376 0x18441238599036d) (w 0x62c40f41b784ba 0x208a0c3c187106a 0x60c40e418b80de 0x228c454481d830a)))))) (q (q (q (q (q (w 0x2b6c4be8b48906b 0xef457548a3902a 0x12a40c18aca9693 0x3c4e23b8c4e9597) (w 0x31f2702c5e71c09 0x14846cd832116c2 0x12243344b618262 0x31f615e82a68cd3)) (q (w 0x66a7b2c5a31021 0x106c7894f6784b2 0x2aa448687fd0832 0x3c4e2c688f70312) (w 0x104c2a382410f35 0x6de00981b68483 0x6da50cc58d1431 0x5cc123811d0232))) (q (q (w 0x1bc12e841f11ea 0x286447786e7030a 0x23dc36187d91312 0x1e8612e87a0836f) (w 0x214e5668ac110a5 0x21647b4c55d1469 0x4344e8811310b6 0x27460fa8a5090b7)) (q (w 0x17445764a518746 0x3db62848ba49ed7 0xd7c1dd8b6517a9 0x37b42848dee8777) (w 0x24326f6caa91202 0xf746f04def8c86 0x19e11a80669bc3 0xc3a11ac2391ca9)))) (q (q (q (w 0xd34188430f869a 0xc4e1a683128623 0x24b2186c34d0619 0xafc6b6492d869a) (w 0x30461a88c109adb 0x360a5efc6c717bd 0x9b411b4d838d96 0x28663658a18846f)) (q (w 0x19924dec5231379 0x2ec0e546658342 0x1d1e1a687468397 0x3a1272ac35d1d3d) (w 0xd444c24e85831e 0x261e1a78986930b 0x2d5257ac34d15e9 0xd344064b558d92))) (q (q (w 0x2d8619e8b60901b 0x1fea62ecc5d0645 0xd4c75847fb869a 0x314e6d38c529d3f) (w 0x300a727c3511c9d 0x1b3456f4c03869a 0x2c3e1a88b0e95bf 0x8da758c6c91e05)) (q (w 0x195c4de42378672 0x2be63638af8937b 0x343a6ccc26d1b31 0xd3c6d04d0f86a6) (w 0xeee5dc83ba9b43 0x35fa6ebc17f1bad 0xd7c5f34d7f86ba 0x11f64f7846708fa))))) (q (q (q (q (w 0x210c46a88d31505 0x234e6c188b09087 0x198a541c2290345 0x2f9e4c886b918b6) (w 0x16da781c5d11171 0x13322dbc9a51402 0x3a9a7b7c5591632 0x11246cd4f7189e6)) (q (w 0x155c4878bd49ee7 0x10dc56185589eeb 0x3dde75385110a26 0x15547bcc4bf17ad) (w 0x15645458f6e9ef7 0x3df62e88d829517 0x382a7bfc4171a19 0x14542ab4e0b8466))) (q (q (w 0x3e0e14d80089f03 0x1c9a7c2c4a710f5 0x1c44dd47278002 0x20cc42488a91bf6) (w 0x3d8442a882a9067 0x215625388c09093 0xc3a7b0c4f31c61 0x22ca7c3c32f0226)) (q (w 0x38ea469c8ad11a6 0x22127c4c10d1996 0x6945064f8b9f0a 0x3e3e56688569f1b) (w 0x37320c2c1851539 0x343254ec0ed016a 0x27545544dcd8826 0x22646f788949f23)))) (q (q (q (w 0xc726f7c88f1126 0x14dc7c8431d8672 0x3e4e09a80089f23 0x37ba7cac34d10ed) (w 0x10127cbc877069a 0x2bdc4444dfd9bfa 0x2d52400cc511002 0xd8c4004af78c86)) (q (w 0x15742e889030746 0x22442c6864313b6 0x20064478899112a 0x240e1048e2b04a1) (w 0x224c4e285691002 0x13cc5d288909003 0x11244448d9b183e 0x318424b8d3b1116))) (q (q (w 0x225444c85690932 0x1ff43ff8779132e 0x213c2c686430d06 0x5944478899112a) (w 0x36ec449880102fe 0x3e5c33a8dbb1bde 0x3cc20b2c675094e 0x1df2400c3230676)) (q (w 0x3054570477d89f6 0x13ac27884f30746 0x22442ae877d1116 0xc9c42781ed0412) (w 0x2a7405a80b9067a 0x20ec06882df01da 0x15440040ed9ec6 0x2a764448a410da6))))))) (q (q (q (q (q (q (w 0x223c10380d91b96 0xb8c0f0825295c3 0x38d46974b558372 0x2b4c4274c15864e) (w 0x43409981291116 0xa6c5aa8c51982a 0x3d8c0768ae10012 0x2a72076c88f1076)) (q (w 0x3a40048dcb040e 0x1eba54ec88f01a2 0x13ec44885430aba 0x154427888b0b9a) (w 0x6e4400812d026a 0x81c12a8207034a 0xb8c0dc8c508f5f 0x2a743d780090536))) (q (q (w 0x223d7c2d7111e 0x200619e8bd11cda 0x223c2c687af01d9 0x20044278dbb02fe) (w 0x271433a8569112a 0x224c1a6887702ca 0x1ebe78e888881db 0x1df444587a3077e)) (q (w 0x33cc445477d912a 0x21845658f1b1112 0x2a7641d80090cea 0x2b2e4278dd71115) (w 0x2a74570c12d026a 0x19d444a88610012 0xef45138cac953b 0x4cc5e28321144f)))) (q (q (q (w 0x9044448f1b1116 0x15a454e80070536 0x223c2c688610cea 0x2a767b1883b096e) (w 0xcf40c7805d15c5 0x1d6a3bec77d109e 0x1f143228bbd0836 0x204c4868aa90312)) (q (w 0x1b7c70688910aba 0x90406f80e31112 0x16343d088250efa 0x2401f8895111e) (w 0x375c513888a8efb 0xcf4120884f1112 0x1c14d8bc50642 0x19d444a85690efa))) (q (q (w 0x90644788610b1a 0x2409981291595 0x19d444a824115c2 0xbe4783424190c2) (w 0x9066dd82408efb 0x245e982030ccd 0xc8414d8291053a 0x5fc427833d0646)) (q (w 0x5fc4b5884e8407 0x2a7412082030f43 0xc82101c0ed02ca 0x80c44942419f06) (w 0x2224279870e8407 0x289e20d8f448e1f 0x34c2a385430dbe 0x34dc1394a9d896e))))) (q (q (q (q (w 0x13ec427818f00ba 0x151c2a1840909e6 0x1e454e883b094e 0x1e6c37388251256) (w 0x23dc47781b71e5a 0x21dc445812115ce 0x34da0dbc03f10c2 0x24c1398035173a)) (q (w 0x3b416581b6953b 0x1c3a0dbc1650406 0x6dc6dd8aa91e3a 0x3cdc1b041b781da) (w 0x2a742168427173a 0x34ec1fc442780ba 0x109c69088890826 0x20947b1817f109e))) (q (q (w 0x23bc3ec876f1432 0x5e4430888f11ee 0x6de0768165036e 0x129c78c8a270a8d) (w 0x24ac03c80750dbe 0x23bc796879b0dce 0x2242213c12111ee 0x13b41d183bd13a2)) (q (w 0x1e6c2a18f1309e6 0x1ebc40987c511ee 0x1a6c213888b1b76 0x2404e887710c2) (w 0x34dc79f81568e1f 0x1ebe0198035173a 0x68c02f834102a5 0x1ebc08082f505f2)))) (q (q (q (w 0x3a40bf884f018a 0x1c3c0bc8f631a2a 0x59429b888f0012 0x54e0db820301da) (w 0x6de062818f0201 0x30c42008c271121 0x3c4c78e84091112 0x2054401858d0312)) (q (w 0x154447869b1b76 0x109e04e84268e1f 0x23ec6568a511121 0x13cc44484271116) (w 0x1a6c5548f131e3a 0x36ec40987c5017a 0x21dc430870f0012 0x2e7435e40bd911e))) (q (q (w 0x24c139822b006a 0x360c20485cf012e 0x9ce47b87d9122e 0x9cc12d82591c05) (w 0x23e448682b50c82 0x209407a858d0596 0x218447b87d91432 0x213c0bc8dbb111e)) (q (w 0x2f40268f6302fe 0x6dc01981ca84e7 0x72e05a8f630276 0x2092213c12b1ea1) (w 0x1f641728a190396 0x36ec21388f711f2 0x163405e82730012 0x80c0a98861111e)))))) (q (q (q (q (q (w 0x2f6449816501da 0x12520a9c20b1cbd 0x10141b18b010c4e 0x62478e84091112) (w 0x23bc3c0890d1e26 0x223c6dd88151006 0x72e07681650d36 0x80e104829b064d)) (q (w 0x2aa4139cf531115 0x189e4008f50884f 0xaec0bc8e6b1ea1 0x125a35ec2a70572) (w 0x2252387c4a71386 0x222248bc8910aba 0x15cc1b489171c1a 0x274617181a50aea))) (q (q (w 0x1124513c52109d5 0x274406884970e1e 0x3d4429b8d150d7a 0x23bc3c08675094e) (w 0xb942c688151006 0x223c31384a713e6 0xcf412046278012 0xb943d781b68d7b)) (q (w 0x345406284a713e6 0x3d8c0748f510a6e 0x594313888f02f2 0x2f60e580bd01da) (w 0x1c3a313c12d1ea1 0x23bc3c080d10cea 0xaec79e815c8e1f 0x5e44e882a70572)))) (q (q (q (w 0x19d47a88f63000e 0x129c4f982e50e1e 0x1c3e40a88030b1a 0x22444458e0f1111) (w 0x4bc387888e93a3 0x189e02686271ea2 0x4060828a030201 0x1ae448b85ef1e7d)) (q (w 0x132c5ce85731532 0xcc01a8675034a 0x19040db82e3020a 0x200c4f9890d05ca) (w 0x3d8c0bc858d102a 0x223c7a885371a2a 0x2ec05a80af094e 0x59405e86270012))) (q (q (w 0x1fa05ec1cb01da 0x1d6c3768f41083a 0x3406f86df0dae 0x2f605e889280ff) (w 0x225a076c3bf0719 0x45456940bd817a 0x59644a884f094e 0x5940e5c79f109d)) (q (w 0xd9c7a3441d8cea 0x37c63185430dbe 0x22542538c6101c6 0x189e4ab8781111e) (w 0x38c06f83670ea1 0x23ba376cc6118c6 0x1c3e01f89c50c4e 0x157444c87ed1931))))) (q (q (q (q (w 0x2244400862708a6 0xfc387888f112a 0x9a412846278cea 0x346471381a30e1e) (w 0x2f420e8627041a 0x83644586750ad2 0x1e7220ec0570805 0x114c32185430b6e)) (q (w 0x22544488899094e 0x213c22989608c4f 0x36ec3ca470f912a 0x191c636479d9132) (w 0x2745dd86350706 0x242ae8453092a 0x13dc7a588d91196 0x2aa40c4879509ea))) (q (q (w 0x20544f188ef0f02 0x23662298ed88f3f 0x27140e586bd0f39 0x13e431341cb841a) (w 0x33f444446279132 0x200438783a30756 0x2f40e586271122 0x80c00446279b76)) (q (w 0x1e76253879e8e1f 0x8340e5870f0c4d 0x225448588908397 0x19d40e5420d911e) (w 0xe8c20341cb9116 0x1e7e773889e8c4f 0x2a92400c7951131 0x126424b836f0706)))) (q (q (q (w 0x24aa48bcc61118e 0x1b9c376888300fe 0x13dc27a88ef0f02 0x2cac1b049619552) (w 0x28943c3894293e7 0x62447484f30812 0x3c520c4c8151552 0xe0c637478784d2)) (q (w 0x114c63186351776 0x20544f188ef0f02 0x151c27a84f71407 0x23dc3cd82cb0a86) (w 0x21fc2ae809d0696 0x2429b8f8b10fa 0x3d5c3764a519106 0x229254ec4531ebe))) (q (q (w 0x1e7e3cf8a9d1dce 0x89c3324acb8da6 0x2002569ce051436 0x2b8625388019f2a) (w 0x21fc04e855d1405 0x280e43e80091106 0xd8c2028a9d111d 0x13dc44a840918c6)) (q (w 0x24043c0878f09ea 0x129c7ca88ef1552 0x72c5704a9d8396 0x2b8e3c381a295c3) (w 0x2a747ca818915c1 0x72e05e81cb094e 0x2a761af842513e5 0x9320e5c6750395)))))))) (q (q (q (q (q (q (q (w 0x333a570c2690372 0x72c4454b2b8bd6 0x15c00387a28397 0x309e644824096ab) (w 0x2b843f581ed19bd 0x11240d183a30c5e 0x366c19c833509da 0x320c5df884f09e6)) (q (w 0x15744e28c270652 0x3dca19cc8951122 0x2aa45dd884f09e6 0x157419c87eb95d2) (w 0x225444780bd1122 0x1c3c1e187a28673 0x15bc24a43c38406 0x366c3418449177f))) (q (q (w 0x213c27987fd0f02 0x2aa447b88ef0fd6 0x190c1e189c515d2 0x223c0e58339112a) (w 0x22646dd88950c86 0x1a0c5ec86a48673 0x9045aa83228787 0x2d567b488908fd7)) (q (w 0x62427989e30f8a 0x225455488151026 0x72c19c89c5111e 0x3a525eccdbb017a) (w 0xcdc5714c318d66 0xce45ec8d4d184e 0x2efc5dd4339817a 0x1a0c27984eb0892)))) (q (q (q (w 0x39f43fe86431552 0x223c477878110ee 0x36ec44c8877069a 0x2b8e0e58339112a) (w 0x3e5215ec2bd1951 0x2d5444a43398672 0x11ac4cd4b55911e 0x1c01f84670da2)) (q (w 0x2efc20283c6977f 0x125400a836301be 0x12541c18449092e 0x13ac2768c5b0892) (w 0x1e04279840907aa 0x23bc0c48aa91202 0x2f457184a70672 0x34ec44441898396))) (q (q (w 0x62633a81888397 0x2aa219cca1107fd 0x4b44e28d51094e 0x4a44e28f9095c7) (w 0x2b8c0c484a70012 0x129c6884ae38312 0x222a1a5cae30696 0x1b4c6f6816582ca)) (q (w 0x154029812d1c46 0x14e05e834b0312 0xd2e004812902c9 0xc0c1a5879d1115) (w 0x129c0c482cb00a6 0x14e253888b1002 0x213a3cec1331f25 0x2aa4400c8990a12))))) (q (q (q (q (w 0x2efe0978f9515c7 0x3e54004812b15c5 0x129c3ce8bbf15c7 0x3e42029c18900a6) (w 0x15a450a80090252 0x14c50a834b094e 0x221a5c1890ad2 0x28541a58bbf8266)) (q (w 0xd2e02985690312 0x129c1a58f951a21 0x15a450a8ae297b3 0x14c1a58bd9094e) (w 0x59421340538312 0x624004812d02cb 0xd2c09481648697 0x6243ce84a70312))) (q (q (w 0x137c1d5889e82cb 0xd2e2298f5f0dda 0x231c441879f12c1 0x245c27a86d30696) (w 0xfc6d2810d1116 0x1e043738189027e 0x24041ea88ef0f1e 0x129c0b28f951552)) (q (w 0x2edc5658a02884f 0xd6c1c0846f0792 0x1b9c1b1837f092a 0x3e54477878f0f02) (w 0x13d43cf46ed87aa 0x1e3c3c086e714a2 0x1bb420283d511de 0x4ec0a08aa910c2)))) (q (q (q (w 0x14c165869b000e 0x109c25389010812 0x222c0b28f950312 0x225460688888277) (w 0x3d541a546ed911e 0x1fa1a5c4531ebe 0xd2c452892b00ee 0x13d45018ae71bfa)) (q (w 0x23bc3c787810dce 0x2aa448083d50812 0xb2c09d82391116 0x3e542538007021a) (w 0x4ee0b28189084e 0x92c0d18ed705c5 0x2ec05a8787139e 0x2b4c50a8ccf0012))) (q (q (w 0x62409d85e71436 0x59405e80530ad2 0x11240e584948277 0x2402a8ad109ce) (w 0x1024477878109e6 0x6247ca8aa91202 0x3b821a5c1650276 0x21dc44a889103ea)) (q (w 0x1fa213c861111e 0x228c0b9850503f2 0x2254448884f1dc2 0x1b9c279888f10ee) (w 0x2aa448083d511de 0x32b41d184270472 0x4ac7ca8aa909e6 0x4ec0c4810d0696)))))) (q (q (q (q (q (w 0x154369407f82ca 0x21dc3b988948697 0x1fa213c891111e 0x4ac1a1407f894e) (w 0x138c0048b8b0d76 0x2b4c50a85c7199e 0x59409d807f0bce 0x62405e856900a6)) (q (w 0x1bb444540538cea 0x24c01a8b5a80ff 0x3d4402e807f0866 0x5e429b8f631a2a) (w 0x129c05e8009138a 0x2bbc060413b80a6 0xe3c66e41658536 0x1fc219840506fe))) (q (q (w 0x271407480c5094e 0x4ec7b18d151ea2 0x14c0bc80bd0a6e 0x222c57b88988277) (w 0x5e40308329112a 0x1867a885371a2a 0x253209dc6750275 0x1fac6cd83291ec2)) (q (w 0x146c44a830308ce 0x345400489c500ba 0x3d440bc8f630a6e 0x10cc1df83fe8313) (w 0x38c2282c3630396 0x164c1788e5d0656 0x190c553868303b2 0x2262178ce7d0ffa)))) (q (q (q (w 0x1ce417886ed944e 0x2fbc07186d50dbe 0x119c25385050932 0x225440a897d007e) (w 0x3d405e82cb10ee 0x17428d89c5111e 0x6247a881791ec6 0x14dc09d8d150012)) (q (w 0x274c603403f80a6 0x3a40d1836104de 0x8dc1dd833508be 0x59435e82410182) (w 0x14dc68a81790536 0x31407480070ad2 0x2d520b2cf511ec6 0x6262b4852115a6))) (q (q (w 0xca404380850785 0xd4067815702aa 0x190c55382e5036e 0x278c3e281891132) (w 0x205440987fd1012 0x21dc44a8dbb1cfa 0x271429b8d1502f2 0x3d447b180c501d2)) (q (w 0x14c09d803f02ca 0x3d443988675017a 0x384201fc0530276 0x2244042c8890aba) (w 0x1f1433a88951116 0x25c7ca84331026 0x1746de81ed040e 0x223c7a881791c46))))) (q (q (q (q (w 0x21e29b8d1504d6 0x32d4622847b06c1 0x3d3209dc0e91b5e 0x225444888990aba) (w 0x1af406084490276 0x34540bc870f0536 0x314074888f0a6e 0x4ee7a88f630012)) (q (w 0xf4c253881b0d05 0x2b3c576832b065a 0x11ac27c86431c62 0x48444a80611132) (w 0x23dc3fe888b10ee 0x1867ca8813134a 0x1fc61984331bf9 0x5e43d784a70206))) (q (q (w 0x31407485371a2a 0x3e547a88f630012 0x3d8c00480c500c2 0x223c043813b1ea2) (w 0x18605e8053007e 0x182043c433124d 0xd41bf40618cea 0x1fc21984050132)) (q (w 0x34541358f6302f2 0x129c33a8f950a6e 0xfc02980610f42 0xd471f4061817a) (w 0x1744f4851b012e 0x4ea03fc26b1c46 0x34547a8807f0cea 0xfc0308f630a6e)))) (q (q (q (w 0x25e05e805302f2 0x22440198d7b0345 0x18c4172855d036e 0x1bb413d8643154e) (w 0x31407480c10526 0x59621984048277 0x112424a83630396 0x20544be89e30276)) (q (w 0x242b48dbb112a 0x3d44447817900fe 0xfc7b185371a2a 0x18404b8f95017a) (w 0xa7c060409780a6 0x3a4062809708c2 0x5e405e807f0012 0x14dc68a8f63007e))) (q (q (w 0x1cc402980611ea2 0xfe02980611ea2 0x2d6a029c4571e9d 0x10cc20280930726) (w 0x25e01f889680c3 0x29ea09dc4331ce9 0xc645504189876e 0xa4e1de85cd170a)) (q (w 0x1e8a14fc1c31419 0x2f52178c007026a 0x13b21c9c35f07be 0x21821e1c3bf15a2) (w 0x146e2e485058412 0x4f235ec3bf05e1 0x18a376c423137a 0x17442df404d809a))))))) (q (q (q (q (q (q (w 0x1ce654085568e63 0x27823b9c207194d 0x283c19347878cda 0x1e7e1ed83c68f3b) (w 0x28223d1c2e50d31 0xde450b47af968e 0x228e1f185c68fd7 0x235a452ca6910c9)) (q (w 0x2352365c6cb0d8a 0x136a463c6c50d8e 0x2b043c489178242 0x2074722883e924f) (w 0x24ae4788d96903b 0x5ee427817b1075 0x201238fc1af0e3d 0xf9453c480587c2))) (q (q (w 0x172c402496187c2 0x6ac16945cb87ba 0x1b1c44941ab85d2 0x1b2e36588da900b) (w 0x22c24decf031175 0x2aea4f4c89b0826 0x10f47564a038756 0x26b64d6889294a3)) (q (w 0x2b2e452892110c9 0x94a567cf511119 0x179c5d54ae384d6 0x2d1e1ad8c3695ef) (w 0x22625dbc6cf1125 0x231c36549a99352 0x231e5c488508d97 0x231c1d58b8910b1)))) (q (q (q (w 0x1c7c43248c789b2 0xd4e1a98d21111e 0x3d925ecc2971a5d 0x2f446334c33833a) (w 0xc8c5ec8320986f 0x17402f821297b3 0x2f447348c3698a3 0x26f64de88c097a3)) (q (w 0x22402c8051131 0x6bc4384c37840e 0xea43a84c67918a 0x213c562889098db) (w 0x1d5e3ab87d0958b 0x31be2f38d7914f1 0x23ba641c5a90c35 0xf7c5ae4c899e56))) (q (q (w 0x3266217861f0806 0x10bc53d8691187d 0x1b0406c8980987f 0x32a612888609303) (w 0x125265ac7810931 0x1e666fd88cb0f32 0x333e21781890805 0x224116814b0099)) (q (w 0x1252026c61f07d2 0x20e4431414b9372 0x6bc4c584989073 0xfea4c5c6c101b6) (w 0x20ea3d9c3690f66 0x39406c886505f6 0x26e6336889485f7 0x126a3a3c1170e8d))))) (q (q (q (q (w 0xda424d4cdd92fe 0x2ade55b886c99bf 0x34343b886ff02e9 0x2a042a84cf38d82) (w 0x35460e6825299fb 0x21b443e8287156d 0x10d43098b12956f 0x1bdc4d284da9b4b)) (q (w 0x36f65fa86989b5f 0x372e0b88ac11c81 0x17326ebc07102e9 0x5526f6c2091c3a) (w 0x3abc2ac405d80ba 0x15141ec860e9bdf 0x37f620c879b0fb2 0x1512702c07d07f1))) (q (q (w 0x298a715c40b09ee 0x2cc0ad4e3f89e6 0x391608981729c83 0x1d42712c1311c49) (w 0x330272fc46f0152 0xbe45e14e698be6 0x203a0e0c1c10b46 0x572407c6cd094e)) (q (w 0x23cc0bb408b8116 0xee1ce803a82bb 0x2a7a5e1c1f515e9 0x40a735c395071e) (w 0x1f5c1fd4e6d831e 0xfac0b4816d13a2 0xfec0b589d082d3 0x1dfc3bd8959134a)))) (q (q (q (w 0xeac1f581690936 0x133c1b485b502d3 0x5b60e1891c82d7 0x35b444787db1131) (w 0x224c17288910cee 0x225c25782f7112e 0x350c12b826b05ee 0x271448e892904a6)) (q (w 0xd3443b82d71076 0x39d6630888a8fb7 0x271412987db04f1 0x9404f8c6c8fb7) (w 0x17047ab89ff004e 0x26943fe80fb01f2 0x1dec3bc86ef0f92 0x31846e187830efe))) (q (q (w 0x60406c86c108a6 0x30c1e98750804b 0x16f44ff806b004e 0x5bc07d80f90b82) (w 0x1bfc37787c90ffa 0x1b043c1877f0ef2 0xb6c01140278302 0xf4013849906c6)) (q (w 0x24444800b1496 0x4c40998999109e 0x9444589f5021a 0x81c13588250302) (w 0x1f6c12a825303da 0x225c33a88950aba 0x24a40cf81a105ee 0x247444782e51122)))))) (q (q (q (q (q (w 0x3641a68877138a 0x21dc6a182d71076 0x350a012c9c5069a 0x94257889705ee) (w 0x24a44e2834d10ee 0xc9a012c2d71076 0x34ea013c29b016a 0x60441d409f8cee)) (q (w 0x3e64d284de8187 0x209207dc115109d 0x5a4448416f882e 0x114c267809f123a) (w 0x6e433a889502d3 0xd3443b8929138a 0xb6e1b189e685af 0x3b32377ca411389))) (q (q (w 0x279a2d5cc990b56 0x22243778207099e 0x27141a6887705ae 0x1f9c58047db86c6) (w 0x19c413d88970c6a 0x224c00f855d05c6 0x19dc134837f111e 0x1f6c1298dc713ce)) (q (w 0x1bbc10382091122 0x133c22982d71112 0x27140dc8675112a 0xb5e1a688771252) (w 0x224c2e08ceb1601 0x35c41c682690746 0xa6c18d8009112e 0x19dc1718671111e)))) (q (q (q (w 0x81c0f689290372 0x1bbe4e2834d10ee 0x12bc4a089db1125 0x298444b803f04d2) (w 0x19dc33883a3111e 0x2e441d84f109d6 0x7c004813301d2 0x6e433a88950d82)) (q (w 0xb5c4458929138a 0x223a3edc34d10ee 0x19dc37787e78aba 0x19d444a83630fb6) (w 0x81c16b888b1252 0x1bbe4e2834d10ee 0x10241d187c31125 0x281c203825704d2))) (q (q (w 0x1f0e4e286c11ae6 0x13ac28a8517149d 0xfc09980b9111a 0x1b0416f87c30012) (w 0x21dc10381ed033e 0x225c44789c5069a 0x8a16fc9290ce2 0xa6c0048d7103c6)) (q (w 0x223c2ae82df05c6 0x222c44a86ef0cee 0x6e433a889105ae 0xd3443b82071252) (w 0xc6c23e42df938a 0x105c4c746ef8536 0x209444984af00e2 0x3ac78b82691076))))) (q (q (q (q (w 0x222449489c51ae6 0x2e44f747c381a2 0x1f0c00447db8266 0xb8c33888970fb6) (w 0xb7c444809f0dde 0x27140dc8675040e 0x222c1a688771252 0x27140dc825505ae)) (q (w 0xd3443b891d1252 0x27e49489c50372 0x68a16bc0711049 0x21dc713812d063a) (w 0x28cc18f42df869a 0x223a18ec34d10ee 0x2d4444546ef8cee 0x225c194810d026a))) (q (q (w 0x213c44c831f064e 0x21dc16f831d0ce2 0x2e3426f42df869a 0x15741d584530c6a) (w 0x15444585cd1122 0x15a4447810d026a 0x225416f827b0cee 0x27141a68877040e)) (q (w 0x309a3e1c929013e 0x386400187c3147e 0x2714103889505be 0xd3443b809f1252) (w 0x5aa3e1c9290cea 0x15a4659889108a6 0xd3443b81c5111e 0x1f0c1f58929138a)))) (q (q (q (w 0x21da0b5c895099e 0x24a44e2834d02d2 0x24a433a816b112a 0xb8c1488d3082d3) (w 0x27141a68877013e 0x2d3c449416b9252 0xca4448889713da 0x19c444c81ff0496)) (q (w 0x30541938c270406 0x70c004829b0266 0x27c44a816b034a 0x21dc0b4888b0f86) (w 0x271433b888f069a 0x5ae49486751252 0x80e09982030fb5 0x209420480711a19))) (q (q (w 0x162c2e7826b0c36 0x2c042b885bd1126 0x1dfc4ac89090f92 0x7b42ae84af0932) (w 0x35cc44781cb112e 0x224433b86711aa6 0x70c075891d1076 0x19d444a82030012)) (q (w 0x5a4445816b01a2 0xd3443b83eb0f86 0x22320b4c929138a 0x9e40c0842f0a8e) (w 0x224a0b5c409104a 0x1f640b5843318ca 0x1f2c4ec84af12ae 0x157433885c1112e)))))))))) (q (q (q (q (q (q (w 0x20ec12b83a3111e 0x7fc20386770812 0x281c0758d7303da 0x1b040e18255003e) (w 0x22540b48889013e 0x271449486751122 0x314a0b5c34d10ee 0x222c4018203885e)) (q (w 0x276c5a987c71126 0x12bc446884f0b82 0xfc19a855d0746 0x309c44786d3112e) (w 0x24a436086770ce2 0x7b444c81691112 0xd3443b89c51a5e 0xca471f47c3813e))) (q (q (w 0x22443e18894931f 0x27c1a68877182a 0x3a441d8027138a 0x5ac00480b7016a) (w 0x24a41a688770cea 0x9c6a98008816f 0xd3443b80b70412 0xb82013c929138a)) (q (w 0xd3443b8027040e 0xb7a013c929138a 0x27c33a889505ba 0x21dc10382551252) (w 0x95205bc9c5069a 0x2d44427416b85ba 0x4cc09483291116 0x70c0048899021a)))) (q (q (q (w 0xb8c18e8327063e 0x19c444b809f02d6 0x9c05b8675112a 0x24a41a68877138a) (w 0x25ec22f8a3682d7 0xd8c4f3840512de 0x1b4c44683a319da 0x6940e18009007e)) (q (w 0x224470c855d05c6 0x5ac0f6820903fe 0x19c433a8897112a 0x9c33b888f016e) (w 0x1b0404f81691112 0x24a44e2834d10ee 0x19dc16c8024804f 0x329a012c0271252))) (q (q (w 0x34f444440278412 0x2de6a781a2813f 0x302a0b4c26b1125 0x223a0b5cd0d131a) (w 0xeac44842d98ce6 0xb862298aaa85bf 0xc7621f84391701 0xd123e1c2871309)) (q (w 0xfd21a2c121022a 0x1c41fb49858812 0x271622984de9333 0x2d2a4ecc2bf0d71) (w 0x21824edc6c1082e 0x1e2426f49ff84d2 0x28fe2ae8b588f13 0x1274360866f1065))))) (q (q (q (q (w 0x24244724833898e 0x31842ae877f1222 0x312c445858b1356 0x100c1dc818911a2) (w 0x2cf40bc80d91066 0x12744dc85ff1d76 0x10d4263883b097a 0x259c40289a914f6)) (q (w 0x26a461f88048313 0x29ec21a840312ce 0x20ce40289671352 0x1e642ae85c711a1) (w 0x114c46585690b16 0xf944458b1f0c36 0x12744dc862514da 0x26a453d84350986))) (q (q (w 0x26ae4198967100a 0x69444584530295 0x13c233825509d2 0x2240318271000e) (w 0xfa42c585a9045a 0x189430d804d0c3e 0x155c25e849d1372 0x20144d48a7b086a)) (q (w 0x31ac445404d92ce 0x173c2f488d116ea 0x18944658dfb009a 0x22240c4849d1372) (w 0x26a453d89ab1066 0x26a43378967100a 0x18e79285e4809b 0x16ec2e0821d0086)))) (q (q (q (w 0x1dbc3c087c5175a 0x1ecc22b87b70f62 0x186c2c587990ae2 0x17fc4dc88d10aba) (w 0xe8c44483cd093a 0xf7c58f8dfb1196 0x201453d8435009a 0x22641989671352)) (q (w 0x29cc44581151661 0xf7c58f88cb0112 0x20cc444804d0746 0x26e4312818910be) (w 0x26a453d8435093a 0xb5a026c967100a 0x14042ab884f0326 0x10d459384d909e6))) (q (q (w 0x302c3bd89a508a6 0x130c25e8b071112 0x2fd42cf888f093a 0x1894539888b009a) (w 0x26a453d88051372 0xe8c2e3404d92ce 0x17a42cf8569009a 0x29ec4dc862517ea)) (q (w 0x1364b388051352 0x162c2cf8c25111d 0x100c2028c4b06c6 0x5e44128dd71112) (w 0x2d0c4278ebb167a 0x1e0c3bf86ff1212 0x26e436080d918c2 0x10d4263883b093a)))))) (q (q (w 0x259c40289a914f6 0x2c92026c04d1122 0x3b4c4124089886a 0x26ec03e807110c2) (w 0x2244448b1f0396 0x130c540855702f2 0x20ec026888b086a 0x12744d48a7b098e)) (w 0xe4c3608967100a 0x222c54089b90c4a 0x26a453d84c3009a 0x4d92ce))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(18,63),(19,8671005645374336917638),(28,4381495706021261461097490666356870),(29,977373488317800582),(31,74961887142613322904313953),(38,16913211521),(41,4243124977508542398470),(46,66496823744058005491163275),(48,72846267066388407697637515),(49,307042983687456023622700843014),(51,130302598029450),(63,4888602985113667842125120987603083),(66,109415387251655096578826282),(67,132505043869767),(69,544756790596415182150296567953),(72,6494033124652764766344),(75,9150620989088540393569),(79,16309141575),(86,534854176828936409132123234440),(91,842272098110210202),(94,74962256289190918019350625),(97,10200817681),(103,121510733349021),(118,120410416038027),(119,12215058583),(120,13577312604388663763017),(124,1878051077896093722),(125,10469728283),(128,455612715245090992391564951686),(135,224852074258438),(136,990912328102273181),(147,27202970889757340920266758),(155,102265051635847),(157,1085487920612253835),(158,123709286916303),(167,623989789920938291659305222299),(169,1058470171944280203),(174,576494838908895246),(175,104584701487576381735501857),(178,132505044304017),(180,97318524297328),(181,34760417753075722912129038),(182,1058448729051619463),(183,79172421165135),(189,10470228001),(194,1585329197751664657),(195,702645114417979425),(197,837748699420811279),(205,222104838832168),(212,31131758528153741401669642),(213,93696215596104448922165270),(214,38690238179429178918953002),(219,55616380669045303061651592),(224,72846303851798961763590289),(228,8523328107792261324935),(229,15436726343),(257,886441239347312072320357294178),(262,73148646198809848877400102),(280,5111711970866114490478215791067284),(282,131951059410991),(283,8892389092256384262289),(288,6936818045460759527558),(313,119857237205085),(314,131953275027600),(315,128650578813027),(329,40546322231644941599426053730656018587),(335,8633913996643820191879),(336,1094477525197996179),(350,139102986346675),(358,1378133375638200343),(364,1990758),(365,1053962173464789063),(367,128648968003659),(368,4722884447410435112986),(376,1089991519904424075),(381,16711622679),(389,7505387856700126030729720984199195),(390,1414163272303001642),(391,1414163272303001626),(392,1414163272302936090),(393,1414162721943142426),(398,76473745654671269923790993),(412,1085484072322023622),(418,103912171069467),(420,12483739711),(421,1035941724151701638),(425,8486430115493780512810),(428,220457719136328),(440,103375185313602399072010312),(454,120410416431258),(460,65289705903524282327285908),(473,32039633624114613744893962),(477,9298249013467222335693),(481,990912328505090187),(499,299606879753503323454850826265),(526,114363102224523),(528,33853465102418673280843848),(531,109416715953224384858914863),(539,123709286916241),(546,1080981022584717456),(572,124523639479311455545344020),(574,73148646149313139567640714),(608,136903761952921),(631,990912328102002771),(642,129205167022126),(653,1062978719843835950),(664,129666223386726824151810070),(672,284755528881373899097089769497),(677,616567288136508743590943850657),(690,73450951463264434129682638),(703,128106460790951),(706,124807925784691),(715,37783396483989687744757812),(718,891425031574052344718489354278),(725,596757829582516451991310696617),(731,8458081755156015649691427482067026),(741,1085496717645291693),(753,61147003124512628533347499552801423432),(762,9187564032779745624237),(787,13893156939),(807,37783396502006285545832488),(808,7627107077052457967525339046019156),(817,1139545409590984885),(818,9335169527061702738093),(819,626472622208523650349258932396),(820,1135041812513923252),(821,136355885326525),(862,1089991520239968395),(865,28992077886),(869,138555110064257),(872,213856219643910),(873,126457730384006),(874,216055242899462),(875,218254266155014),(876,213308745809960),(877,34456525915544702910005266),(878,222652312666118),(879,224851335921670),(880,1842038771873669164),(881,3449143),(882,1400676665629884454),(883,3514655),(884,3547451),(885,316950432973831408656149200956),(886,76473524289237686672826575),(887,1499238),(888,11812519982),(889,3547421),(890,4759696870214067265561),(894,4427475311459307946008),(895,3547423),(898,216057524879400),(899,218256548134952),(900,220455571390504),(901,216059672625224),(902,3187043),(903,71031291808897980798419078),(904,3186983),(906,3350823),(907,3186987),(911,38689426536200734379425806),(913,2596428235151315378489095767769102),(915,17531416866987303042629638),(917,168780672630856),(918,3088695),(919,2434173912501107104681488659439663),(920,13356005721448724906026),(923,3547447),(924,1013430326641885344),(927,3383611),(928,576493741612089370),(930,32644945066126123295170586),(931,27808651491857247890653213),(932,14020088512500852293692),(934,130307833077937),(935,3187015),(936,3099395317538511470598),(937,3219829),(938,218258695880776),(939,2990435),(940,222656742391880),(941,224306009833544),(942,3285347),(943,30830486416546749686562822),(944,921139219441970303187357958226),(946,6937411063155642406598052764311628),(947,164378196393990),(950,22482518078),(951,3514703),(953,8486344547104015343750),(955,3318109),(956,3383639),(958,65288746528713412862705809),(960,3514711),(963,9187325328253854843050),(964,1292583126337929242),(967,3514715),(970,4612122917624927993888),(974,73146985798218124566413458),(975,1053957225595887754),(976,842258351462817825),(977,1121530463204868153),(978,222659225526348),(979,38688983904428153849299006),(980,12322906983029065515087),(983,916142128071627735384957280306),(986,9335169527061367455956),(993,4243016880121228558362),(994,3416427),(996,3481963),(1002,37480832969660159670714408),(1003,2842959),(1005,70730241049204429214081162),(1006,3481969),(1007,4722722307926835838990),(1008,13577366650333038239821),(1009,132506252378321),(1010,3383667),(1011,126451555590243),(1012,35063092006408789468790858),(1013,1058472920723611783),(1017,623996742093032377856596467912),(1021,7708172398800220013494626989596701),(1024,138548934877277),(1025,3449191),(1026,16913399937),(1027,63145794036037720617211347521329856569),(1029,25569525822),(1030,576493741612023834),(1031,544988887400448062),(1032,9298244509318241452204),(1033,27918336062),(1034,28186771518),(1035,28455206974),(1036,23019388990),(1037,36573880323514957748928556),(1038,123155504037921),(1043,113259361722383),(1050,9298240005716868702286),(1051,12215058455),(1052,4665414777546231610184400822984736),(1056,1053965468308422745),(1057,7626810007715158032248881940398136),(1058,1089994265327452249),(1059,136354475475033),(1060,123155772473377),(1065,10552519480646496944150),(1066,1135030259722166361),(1069,4126130632637211089326710769436594441137119259),(1105,1058470171273437386),(1106,136351656902713),(1118,103372086810108639601950742),(1123,856725236946691794672770834514),(1129,911198831170329092483483123760),(1132,13651108587333000847410),(1134,95667176218673),(1135,12322934001327489499206),(1136,14832836817),(1137,13893189833),(1138,1612398074985767010),(1139,129206509478033),(1140,3449209),(1141,1008908577555570715),(1142,13872496542763753201752),(1143,28723642430),(1144,23287824446),(1145,19261292606),(1146,576494839311548430),(1147,27717009470),(1148,4722911475605067776056),(1149,1058466873409683663),(1150,70374650331191),(1151,23690477630),(1152,4722803380417380991008),(1153,9298240006267967332527),(1154,1666395641519816795),(1155,4722911482202137542712),(1156,3481959),(1157,38689869460746876463071270),(1158,4464634545523806371902),(1159,119311240405195),(1160,119311240388806),(1161,623996742093032377855052742828),(1162,24764219454),(1163,1558296054712647739),(1164,116562259992721),(1165,4722776344524556075022),(1166,129205167055014),(1167,91277699689437103546294314),(1168,4722645736836559159318),(1169,2914801762269296590870),(1170,13893189703),(1171,3394610782212584636438),(1172,1491007),(1173,38689574245281106233901082),(1174,11142315338119512449038),(1175,4722911471756240207904),(1176,614090803299704552637644357664),(1177,12987084355170791456800),(1178,1094477525801844870),(1179,123708951281809),(1180,14020088512500382261301),(1181,13577348635934796931113),(1182,139104596893867),(1183,88521223381088),(1184,121504357154906),(1185,1139543212648366288),(1186,1013430877135569050),(1187,191870416814152),(1188,29017651170518961222123548),(1189,1139543212648317130),(1190,103914385932346),(1191,2596457950851484390713205973286944),(1192,1085491219751624864),(1193,1139513522008596634),(1194,55314591967526261657600136),(1195,3514721),(1196,3481935),(1197,1085491219751575712),(1198,2744623),(1199,3383643),(1200,9150670554528803823816),(1201,3416379),(1202,2580767),(1203,16913268865),(1204,1134995627320746113),(1205,102814874558598),(1206,12802616916633994494044),(1207,1013431426891784399),(1208,1139534415280070816),(1209,1139534414675706009),(1210,139103322218696),(1211,1139531116141191322),(1212,3481903),(1213,123709286916174),(1214,3449175),(1215,2810143),(1216,4759656326269327589401),(1217,12655042961845294792792),(1218,1504317179809054790),(1219,4722830383871055749134),(1220,3547439),(1221,2616685881118109096442356755013646),(1222,2810191),(1223,14020520895449146466411),(1224,139103053766856),(1225,1117015865104736310),(1226,2892119),(1227,3416445),(1228,1504246261309063185),(1229,213310893555784),(1230,12215238719),(1231,500184299868763656465291255862),(1232,18136064262251954405949466),(1233,1139543211977187537),(1234,3416411),(1235,3357703783267290365978),(1236,16913465473),(1238,16644964481),(1239,2744607),(1240,1292577078822617102),(1241,157233854021646),(1242,16644833409),(1243,2941271),(1244,2039922),(1246,9298240005718076661856),(1247,1035947768780996691),(1248,16241090643),(1249,16242131027),(1250,1558308699096301594),(1251,13208413754460270542886),(1252,8634085096041432768608),(1253,1008926173768187931),(1254,102816149790859),(1255,9150670557827942449320),(1256,12766200861180406939674),(1257,132505715417264),(1258,1135030266030686301),(1259,8892371093803075444872),(1260,1139544860908789941),(1261,38992027002555304658550801),(1262,127007553347719),(1263,596758434119240261596547211430),(1264,8929070911221921120426),(1265,3449203),(1266,319423290368873197568212156442),(1267,1053962173465280650),(1268,8855419053355559501905),(1269,1053937981860438171),(1270,623996742093032377854448730280),(1271,8634062630277010899082),(1272,833263249520951440),(1273,76473708761179823500034248),(1274,102816753819802),(1275,8633918497494601515146),(1276,1117016416404635800),(1277,1918659564040838266886),(1278,32340684347767820887670790),(1279,132503030800430),(1280,3416435),(1281,109412398870107956041179215),(1282,138546586230899),(1283,114363102060679),(1284,13651153631026661179442),(1285,1053944579265749130),(1286,1053944579131490442),(1287,1089975025887764626),(1288,132505379938511),(1289,13208332681418425950255),(1290,129207784136843),(1291,129207314800838),(1292,111225640025575111036100625),(1293,1139543212648317098),(1294,139104060407925),(1295,932356185352691847),(1296,129205167063215),(1297,139104597278781),(1298,1139544862318485724),(1299,1139531116342124698),(1300,2040035),(1301,1859767),(1302,1139531116342493384),(1303,1117027414004408500),(1304,1139514622124392616),(1305,139100906021032),(1306,7505387898412236316570225952514146),(1307,990912328639144083),(1308,986403781007851659),(1309,139104060407989),(1310,139102986297517),(1311,284758551638698843234070315087),(1312,11745444009),(1313,96218408771723),(1314,11585073225236054728730),(1315,8633913996085943459883),(1316,134706416476306),(1317,132505044328583),(1318,1103514961828012178),(1319,9298001285247925452954),(1320,1013428676904296593),(1321,4722848401019082522671),(1322,1085497268072218825),(1323,132505110683753),(1324,1080977166776803345),(1325,1085491220020134095),(1326,9335137992516986142927),(1327,1058466323049865370),(1329,14020088508102268911676),(1330,138546049294443),(1331,1139540462862172328),(1332,136349642858551),(1333,111225787599529898527817745),(1335,85770296074299),(1336,121510599155912),(1337,1090000317541212365),(1338,1080963428250878096),(1339,11409866798),(1340,9150670557827942711496),(1341,136904298930380),(1342,1013431426153570464),(1343,1892472),(1344,123709890977992),(1345,130304208887976),(1346,13960298574),(1347,128658296430691),(1348,1914089222441615402),(1349,9150598484839198097560),(1350,9335151511563212128465),(1351,27447713802),(1352,9335151511563212128460),(1353,1085491219147604166),(1354,1094477526070542490),(1355,123709823721632),(1356,139104060383445),(1357,1103503417425625244),(1358,76473708761179823164465352),(1359,1058466322915647686),(1360,1139544861244612796),(1361,1288063580436119577),(1362,3357681261970483920902),(1363,4612231017210124419128),(1364,4722803382616941117472),(1365,4722780864068645797914),(1366,4722780864068645896254),(1367,4612122917624525439038),(1368,27506161805062804009533446),(1369,139104597278893),(1370,8634067138824709456076),(1371,569508639837019819576496750606),(1372,1135037413930541228),(1373,13356005721448725102666),(1374,1121528813870252208),(1375,4722803375469108658198),(1376,1288079525166710806),(1377,123709622419609),(1378,579403089887133719754122199054),(1379,9298244509318241820880),(1380,134702725243050),(1381,74960116115567355374223382),(1382,1288061931168702486),(1383,15033663521),(1384,114363102093451),(1385,626472622208528154501192302766),(1386,32039412254177976394006534),(1387,1139539913509396685),(1388,1139539913509298381),(1389,576494839311581206),(1390,396355253806825498),(1391,12987052816778052313120),(1392,1085468127255675049),(1393,132502896558225),(1394,576509135513174038),(1395,4722776344524556075030),(1396,38690238350584107506073629),(1397,8670987639222433071242),(1398,4722929496601989447742),(1399,1053958323832209555),(1400,129206173646947),(1401,9298240006267967471818),(1402,576493191252230170),(1403,1139543212648112304),(1404,4612194984014522073136),(1405,132506252337354),(1406,15975159621249294188566),(1407,157233854021658),(1408,13208413754460270772294),(1409,1139547611231781084),(1410,129206576603341),(1411,1058469621718966472),(1412,1558296054712582203),(1413,891425031574052344718489616454),(1414,3357681263619953197062),(1415,170428060852274),(1416,1139544312226996437),(1417,8707921672962785788108),(1418,1139544312227045589),(1419,4722803382616404246560),(1420,123709354016928),(1421,34456525915544701768908806),(1422,12322934004627232383050),(1423,1121528814205984976),(1424,10551893428619433951249),(1425,24181431293142290527371281),(1426,120410483581133),(1427,34760417753075722844979214),(1428,1288079524898275357),(1429,9150670557278186627245),(1430,1508739962177273870),(1431,23879015370797896138178574),(1433,9298244509318241714380),(1434,15090724715874849243146),(1435,3099408830539973672970),(1436,4612194984016132833342),(1437,1013430326641533073),(1438,123708816728209),(1439,186368428949510),(1440,27506124911575206279069702),(1441,1288079525368012825),(1442,626470506182420868841535291536),(1443,1008927827197239452),(1444,71032730817082911062605962),(1446,34759974995184208725999622),(1450,7505387898413048040905252072546458),(1451,2941275),(1453,1035942277397676171),(1454,579425459663903088503338655944),(1455,70730646931628794983317704),(1456,1139543761330069661),(1457,1139544860908806301),(1458,9298240006267967611082),(1459,1540284404378034201),(1460,3357685767219580559378),(1461,4464548965584470523936),(1462,1878064824006230098),(1463,76473450479738995181469900),(1464,200666509836360),(1465,63140926257732844179407098236942032968),(1466,34760602292582301121052751),(1467,1288063580033458193),(1468,224854087524358),(1469,76473745650166570851860680),(1470,120960977616923),(1471,120960977551387),(1472,9335174027361318961352),(1473,120960976576587),(1474,76171182131347190535807180),(1475,1612345848116297807),(1476,1558314196654506013),(1477,1139543212648267957),(1479,132506990542953),(1480,38689574245281106435366974),(1481,1062978719844114637),(1482,25390357139784014084825098),(1483,4169401060405654708286),(1484,7627077366491404415415201427030088),(1485,13355960682703672369226),(1486,139103053611165),(1487,1085466478122434705),(1488,9335169527061367455961),(1489,113652604392412726822567977),(1490,114852565094406983399596124),(1491,33853944816841031007174696),(1492,132506990485703),(1493,132506990485680),(1494,12619077197076688879623),(1495,8929066404872709161106),(1496,76473450488742895968469198),(1497,1504253408134668358),(1498,130305953980587),(1499,16107184225),(1500,1085496717980950733),(1501,4722888963654916128830),(1502,1630361895557636173),(1503,986391133134340230),(1504,111830102944381927290249266),(1505,4722848400468722704410),(1506,76473192009122789901680778),(1507,1139544311085883549),(1508,128457260727661745998151750),(1509,986391685037965469),(1510,1139543212648243401),(1511,15975686546254390026262),(1512,8965964399368870273158),(1513,1058449279075721355),(1514,1089992070801293514),(1515,1085491220020101280),(1516,8965964399368870363290),(1517,27506161805062804009574418),(1518,1540287703315791951),(1519,13577366650333038387277),(1520,8929066404873044705419),(1521,9298244509318174605513),(1522,120960977158219),(1523,626472622208528145703354466485),(1524,73148646153823889913397452),(1525,626470808782878213465190285513),(1526,1139544862318362829),(1527,188024206442515),(1528,1085496717980852429),(1529,132505379938449),(1531,101716906614956),(1532,1139539913106481325),(1533,1139544860908806325),(1534,1139547609687875765),(1535,576514083986653209),(1536,1612416773058781222),(1537,11437499272096421175318),(1538,1139540462862180509),(1539,65288746528717261354746001),(1540,9335137998015416770772),(1541,12618090917005437370447),(1542,38689869442725882091921470),(1543,8892393620597372199057),(1544,1288061932712206361),(1545,130306826453197),(1547,986403230916870298),(1548,1139544862318100653),(1549,76473745663681218024734920),(1550,76473745663681217957617864),(1551,76171255940846431783051471),(1552,1058466323519676623),(1553,1089994819580321997),(1555,6936818045462168944774),(1556,1139547611365736648),(1557,1089992070801252557),(1558,69521204522110359302250644),(1559,986399382491603098),(1560,9335137990317962666160),(1561,9298244509318174343337),(1562,1040445877025063113),(1563,842269349062525062),(1564,13208413748962376736809),(1565,1080994218401956011),(1566,13960339531),(1568,1139540462661107912),(1569,1139543212648243404),(1570,136354476007629),(1571,1288079525166899232),(1572,1117020815726682324),(1573,9298244509318241714379),(1574,1666430276136091730),(1575,62476312257366017395436919340032163912),(1576,8633859946850014077069),(1578,13355924648406880313355),(1579,1544798451580682290),(1580,1666466560019677234),(1581,9335169527061703000269),(1582,8154375214670621786268),(1583,114363102470279),(1584,1540294300586934294),(1585,1540294300586934342),(1586,111225898316026437949849648),(1587,8855473083357954695207),(1588,3394610782213591580694),(1589,9187568543526937108682),(1591,76473708761182573486997692),(1592,1139547610023592096),(1593,1139544312226742453),(1594,9335151512112900833489),(1595,8892375600151817486536),(1596,76473745654662473696542925),(1597,70730278001255868154872008),(1598,1103514962096447634),(1599,1121520016837714127),(1600,205060126621702),(1601,1121528814205796521),(1602,1630397080600928354),(1603,12765561280206010277917),(1604,4722776344522744111118),(1605,1058448728716075162),(1606,114852675792881974466011165),(1607,222657211752454),(1608,123709890822301),(1609,1013428677374443677),(1610,13429788193594314203180),(1611,102816485294234),(1613,1139531114798727325),(1614,1049465718582927530),(1615,8892389104352958570671),(1616,1085495617328111782),(1617,1085495618804785327),(1618,119861331779730),(1619,1035927981598785670),(1620,11812552750),(1621,109413152407687),(1622,120960977551507),(1623,120411087610010),(1624,74962403921718345498804402),(1625,71032730812578761746538634),(1626,235851150311446),(1627,1013430876330262673),(1628,109413622153383),(1629,1049465169229701254),(1630,1040428282691272873),(1631,103366643761299),(1632,1085497266528559277),(1633,544755278406032920444406988938),(1634,10551947471814962421774),(1635,76473081472792229632860314),(1636,136905037275306),(1637,1139531116342476954),(1638,15089918566044998656040),(1639,9187564039927309738191),(1640,11745443879),(1641,896344759033901351275193958474),(1642,8265082710607321956496),(1643,1135011021960126620),(1644,114852675792886373519163437),(1645,23575750664013640577925126),(1646,157785422086166),(1647,1540287702913114134),(1648,13651113095329869160503),(1649,129204025663563),(1650,1878064824006098994),(1651,4722645732437975711782),(1652,11437499272096421175334),(1655,65288783458239153595138196),(1656,8929210536555606917266),(1657,38991658072182378098507790),(1658,13892198475),(1659,133055739748498),(1660,128107064975561),(1661,1135039612953682121),(1662,1013430327178821832),(1663,299598718729367594470465421318),(1664,1013428677307007133),(1665,9335092956520846581959),(1666,128108541304966),(1667,126458401448070),(1668,1121528814205796553),(1669,129207784546474),(1670,1504258905759932430),(1671,576504186167099414),(1672,9298140851200600817696),(1673,188022394601527),(1674,15033565217),(1675,106390195055573522660458525),(1676,1085496717980573866),(1677,12322934001327489499150),(1678,100954161410918088182415374),(1679,113257281757265),(1680,13824811023),(1681,17531121683048928624328710),(1682,102816149790893),(1683,9335169527061300076717),(1684,9335169527061367193780),(1685,213862662881379),(1686,12416573609),(1689,986399381686542483),(1690,1892466),(1691,76472675437228434505547921),(1692,1892406),(1693,15435685959),(1695,102816753819818),(1696,101716571013289),(1697,842274847224881318),(1698,76473487157030168680571050),(1699,121510666330258),(1700,8634058125577939419274),(1701,837765749569536138),(1702,9335169526511208620205),(1703,102816082665626),(1704,8486322025807343845510),(1706,1085495068646342832),(1707,9335137998015349260457),(1708,12322906976431257542726),(1709,1139547611231781052),(1710,927841585709244470),(1711,8486321992267675230262),(1712,6715263404610951700495),(1713,9335151511563211866284),(1714,1139513522210095274),(1715,1058470170803527855),(1716,1135028616763613340),(1717,1099002567986659442),(1718,1139542662825058485),(1719,127005405601927),(1720,96768768680071),(1721,96768768532615),(1722,1085466478122492072),(1723,132503232192687),(1724,1139540462124204220),(1725,1085496717980590253),(1726,1058466873409249419),(1727,1008923428546789520),(1728,12987016787981905813536),(1729,13577348635934797389872),(1730,65289410570967669760229521),(1731,3246996296128092782662),(1732,9298244509318174744777),(1733,1121528814205984944),(1734,914332989407846546),(1735,1139547610761617589),(1736,1085491220020134100),(1737,1139544862318485692),(1738,1139547610761887925),(1739,12765628834750780792858),(1740,1121528812594897041),(1741,990912328639144093),(1742,1139544860908757149),(1743,13355929156955920621615),(1744,31132791689943105130586126),(1745,139104060145757),(1746,596758131924656327539518218446),(1747,129207314809039),(1748,123708951314577),(1749,9335151509361906786461),(1750,4243165518151660650518),(1751,1292583676697788442),(1752,1116994972370542650),(1753,104580237416055585389371421),(1754,2039862),(1755,1117024664621293736),(1756,9298212923638247186507),(1757,12281716825),(1758,75264635367615354770301112),(1759,1085491218744606873),(1760,1085491219280551951),(1761,4243192539750364233750),(1762,15637799081),(1763,1053962173465305226),(1764,9298280541963685331113),(1765,86445058993852979754565654),(1766,12322934004627232382990),(1767,8855364996965891448886),(1768,1013430323420307610),(1769,65288783476248604570755208),(1770,927841582420713487),(1771,10551893428619433918481),(1772,75263159357832243644145800),(1773,614088687900872197106937569428),(1774,1121528814205788361),(1775,14564319433),(1776,128657693171867),(1777,8892375602350840471697),(1778,1058469622188728465),(1779,120406858768467),(1780,13208386729564038815782),(1781,129207314800794),(1782,71032730812568866141888668),(1783,8892344074954157195424),(1784,73143997065346777417973839),(1785,8633913992795529773191),(1786,11812593703),(1787,224308023345251),(1788,74962293182675219765354664),(1790,124524082295749764014538784),(1791,8634112174271025463430),(1792,1035941725225443462),(1793,2103172047373022330904),(1794,1504246261309030447),(1795,846782120068758964697514983430),(1796,1499256),(1797,76171182140359338062487722),(1798,129208052998283),(1799,12765628834200420999194),(1800,13355924648408021327914),(1801,1499250),(1802,981870491076845706),(1803,1058442681200779430),(1804,842273747646120104),(1805,9150404784419448447030),(1806,8043694750228364476572),(1807,1013429227063165089),(1808,113643749955257346237980728),(1809,132502896590993),(1810,8080516178031825715357),(1812,12618117945200270843926),(1813,106390194929469433955590176),(1814,34760565385583354886971471),(1815,120410617364555),(1816,4612231017210392854588),(1817,13208413754460270772262),(1818,1139513522210095258),(1819,38688983890908008111407121),(1820,846779546028318867),(1821,119857236893723),(1822,8265123242997524987979),(1824,66498705451566761984024716),(1825,102264782405655),(1826,10551816865776501235726),(1827,1085495067438088337),(1828,233104854622267),(1829,1504245711217672239),(1830,1504258905692782639),(1831,170428060852262),(1832,1819518574713471015),(1833,134705208270977),(1834,1121528813467541680),(1835,109412398870107956040917039),(1836,1013431426757140633),(1837,9298240006267967193133),(1838,1837537373954220104),(1839,28110587807869520008265734),(1840,222109000056931),(1841,846779546430816403),(1842,10847144907794660253719),(1843,940873120095325175170542043217),(1844,1139543210836074669),(1845,1058466323519627465),(1846,65287787225962336526409864),(1847,1914089222441812010),(1848,1058466873409659027),(1849,100617126535303),(1850,1540350927046377494),(1851,2176950012070290743302),(1852,1085496717913841871),(1853,594273788221420419294094819463),(1854,27717009467),(1855,1085496717511073962),(1856,1013428677307007121),(1857,1013428674152865937),(1858,123705595469969),(1859,63145347830456800377835441619514777626),(1860,123709756661965),(1861,213858702778378),(1862,1013429227197423769),(1863,1013430876128936089),(1864,6715321992094548140166),(1865,1085497267669598384),(1867,76473708765680674817704089),(1868,1013430876934668495),(1869,921139219441970303187357696050),(1870,9187577559522083152025),(1871,767614100285683728870908674075),(1872,9335174030110500823216),(1873,1121528813467697312),(1874,1139543212648267893),(1875,123709823328401),(1876,4722884429816101527578),(1877,13872496542763753201720),(1879,1085489020795486384),(1880,14020088509750865256508),(1881,117581244339748101895807014),(1882,9187564039926302974112),(1883,1121520016233693344),(1884,9187491980133442781341),(1885,1121520016233332893),(1886,9335174032310597722319),(1887,222654258888719),(1888,1139544311153205436),(1889,1139543212648169648),(1890,1085491220019675281),(1891,1085491220019650705),(1892,1139540463197847709),(1893,2029376059480614297610),(1894,1085495068646301872),(1895,1139534415280013472),(1896,8670987648569691422859),(1898,8892267487368991449233),(1899,139104060121269),(1901,1085497268072161425),(1902,114363102445643),(1903,4722848421910810181674),(1904,38689869460746876731506730),(1905,1010267275345448851108805279782),(1906,1013430876397731993),(1908,1085495617529675945),(1909,579425459663943621449942139083),(1910,13356379571894910541866),(1911,1121520017038999712),(1912,9187564039927443488925),(1913,65288746582760457151651976),(1914,9298276025712023183453),(1915,1288072927828508689),(1916,103916399558813),(1917,7140032177226189398194074076061728),(1918,1085494517682217105),(1919,792724797170966543),(1920,3288653839),(1922,13208332681419029930031),(1924,27203745788116975902408719),(1925,7600842255076402921494),(1926,702640709861343247),(1927,1121528812259319953),(1928,96218878656657),(1929,21270163250965454835942610632910028832),(1931,100617059377297),(1933,4722803382065440227353),(1934,38689795628726339617931296),(1935,1085481872895901865),(1936,9335137998015349203089),(1937,9298140877039728304144),(1939,119858981978135),(1940,27506161791550352840015878),(1942,38689205305888334693007386),(1943,119857237680263),(1945,623976789503702350425024282656),(1946,837769592356388891),(1948,55617266144289887205113992),(1949,1085481323140030609),(1951,1139514621117661341),(1953,13651108582384392953911),(1956,9298244509318241558704),(1958,38690238458685344386269246),(1963,1558304301049856011),(1964,98967926169768),(1965,128105185681579),(1966,108203104088588605979025455),(1969,10201341985),(1971,14905478146905801613352),(1973,38690238436166247341850686),(1974,940872213253382008009491488797),(1975,9150598484838728335512),(1976,123705326968925),(1978,73148314112430563477061792),(1979,1013430323420274833),(1980,8892344074405005230233),(1981,1085491220019675289),(1982,111225787635561995961163824),(1983,12322934004626023915534),(1984,1139534415481405600),(1985,842273747645841542),(1986,1008908579233275962),(1987,1414199006430904349),(1988,9334998367180413165595),(1989,1117015865373171770),(1990,1053944579131260967),(1991,86446682307337513307734038)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2563740,get4 s2563740 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2563740 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x36f2044c6911895 0x52e0cf81e10cd2 0x10141b180e51b59 0x369c44584030746) (w 0x10bc563867110ca 0x26e40268a5b09e6 0x6264b389a9100a 0x20ec1b180d91b59)) (q (w 0x25444dc8195080a 0x2a0444584f3085e 0x296c4d481890b4e 0x8b6026880512ce) (w 0x25440cb82fb1859 0xf741b0848b1926 0x2a0444583631b5a 0x169c20183a309e6))) (q (q (w 0x296c337842f0312 0x26a402689671372 0xe8c1168405100a 0x20144b3842f0806) (w 0x8b61ee83c48313 0x1e443748a451b69 0x213c08b8c87065e 0x26a44dc84531132)) (q (w 0x5e459442d79116 0x213c4b3804d0ab2 0x39424d87830dfe 0x223c1b4867110ca) (w 0x114c0c488890cde 0xbee4d489b91116 0x33c216bc2d710ed 0x36f21c9c007142a)))) (q (q (q (w 0x1dec17e8a0118b2 0xda4224849b032e 0x624444866f111e 0x19c443280e50b4e) (w 0x20144dc85511502 0x259c02685591352 0x213c19786aa878b 0xb946de86411132)) (q (w 0x1cfc37188091806 0x13c408683130e86 0xe4c5758de3078a 0x13cc2e681ed1506) (w 0x173c288866f0ad2 0x169c72a814b1a12 0x219443b828701ca 0x154417d8a810ce2))) (q (q (w 0x1344b389b90c4a 0xe821c9c9a9100a 0x7360e680191972 0x5e443081af1245) (w 0x259c337888f0ab2 0xf1612b89a9009a 0x95448e85c50725 0x219407281cd078a)) (q (w 0x342472a86710296 0x222417d8a810b4e 0x18942a8866f0312 0x201402689671372) (w 0x247443b42fb9352 0x114c13881cd124e 0x19c42f5814b106e 0x169c6848e551116))))) (q (q (q (q (w 0x324428b819312d2 0x13cc2ac817905f6 0x26e431285510cde 0x26a4402804d12ce) (w 0x114c51f88908297 0x162c2d38a811116 0x13cc0c48889158e 0x26e42a8866f111e)) (q (w 0x26a4402804d12ce 0x39424d414b8296 0x114c432876b12fa 0x222c33883691a1a) (w 0x26e43378a81111e 0x10240c488891352 0xbee40289670876 0xb5a1c9c0e51b69))) (q (q (w 0x209c43082510412 0x15a4589861705f6 0x13cc3378c911502 0x6244d489b90c4a) (w 0x52c21d84350882 0x36f216bc967100a 0x300c67082e50c82 0x1e0c3bd87371402)) (q (w 0x222c6d284530936 0x19bc2b4814b0312 0x39440289b90c4a 0x259c4d4867110ca) (w 0xfd45c1849a85f7 0x1ccc39a89590f02 0x68c3308dbc878b 0x94c6bd82690c32)))) (q (q (q (w 0xb940d281af10c2 0xbec1e28c0305aa 0x62444486c1050e 0x223c0a587e30812) (w 0x26e4312866f0ad2 0x19c443280e5100a 0xbee4b382d71352 0x4341fa89af15fd)) (q (w 0xfa627384eb0746 0x21844ac88271a19 0x185c24d8a210efe 0x22244458b1308a6) (w 0x10d422084090312 0x19bc2b4888f0296 0x39440289b90c4a 0x259c4d4867110ca))) (q (q (w 0x21822cfc2fb10ee 0xfd441383a3193e 0x10240c488891a1a 0x17ae4b388050882) (w 0x25f424d844907d1 0x21dc2cf85eb0ed6 0x19c443280e505f6 0x22244d4866f111e)) (q (w 0x5e40a584090312 0x259c02682d70aaa 0x223c33789a885af 0x62444482d706d2) (w 0x1e0c37f8dd685af 0x19c443280e50936 0x2ad42aa844902f2 0x1344d486c11502)))))) (q (q (q (q (q (w 0x10ec21a81891112 0x20140a58441104a 0x126a026c2d712ce 0x35643b5897d0726) (w 0x26e4026888b08a6 0x10240c488891352 0x13616b88910296 0xda40a5c66f111d)) (q (w 0x62444489a9009a 0x1c44d88dd6809b 0x14403341898d82 0x25216bc403012a) (w 0x8ac0d142fb84d6 0x17ae5db888c8b3f 0x224444a872f10c9 0x19a64308661911e))) (q (q (w 0x1ada355ce6904e1 0x1cbe0268d8f1462 0x25d4399cba90809 0x26b44da842f14b6) (w 0x2e6c4474735809a 0x1e343e48891112a 0x329c1d186751612 0x26b44da842f0806)) (q (w 0x114c6b5473f9116 0x19d443247438892 0x15c42ae8895188e 0x24244be84950cfe) (w 0x1e443c6878b0dfe 0x225c447884f190e 0x5e429584f31122 0xdcc1b1888b12a2)))) (q (q (q (w 0x296c4ba8515080a 0x26b44da842f009a 0x7d439f88608f1b 0x45c44886e90626) (w 0x19fc2ba473f9116 0x2a9407381b30932 0x1ee426e83b10752 0x219439f87830f22)) (q (w 0x213c44a81170cea 0xe044488897111e 0x159c3a1827b08a6 0x14ac279878d1116) (w 0x10141b9837506c6 0x13452d89750a2a 0x39e4d689b5085e 0xc8c65f8ad10271))) (q (q (w 0x21dc4d689b5085e 0x1ab42e7852b01ce 0x145439a85e70d66 0x26b44da804d14b6) (w 0x15d420e8dc68aeb 0x14544ba87350bce 0x26d44d6842f14b6 0x10746a44575809a)) (q (w 0x148c293897b0cff 0x68a39ac3eb009a 0x1a640f0873f9dae 0x186430b8a110cba) (w 0xf74201478d844a 0x1cd42f5878d0cfe 0x1a2c5f64799809a 0x19fc2f585f10c36))))) (q (q (q (q (w 0x1323d8c04d0aa2 0x19744bd478d8f1a 0x9e46e281e10d32 0x1ec43c685eb04ea) (w 0xfac02682250f32 0x25ec2f542758aea 0x1e342918b7a8f1b 0x1342f584290846)) (q (w 0x197449e47b187d6 0xc70047b3809a 0x1cba10ac2150f6f 0x20ce30e88058b52) (w 0x68a3dbc7b70425 0x1b4a42fc2fd05fe 0x27341e48923943e 0x10943d982150f6e))) (q (q (w 0x1ec413a8a110cde 0x17c46a447b18aea 0x25023d9c61f083a 0x13434d896788a6) (w 0x149c33f4969976e 0x1ec43d985eb0aa2 0x101213ac04d04ea 0x39449347b19a06)) (q (w 0x1a6c4a0887710ca 0x2edc10484f3009a 0x1b9c59447b382f2 0x21940d782430e42) (w 0x1b04447884f1282 0x17ac2958bb70d36 0x218411a8179009a 0x19b444a89690f66)))) (q (q (q (w 0x15442ac866f0ce2 0x17ac13a81ed0aea 0x2bfc4b2830c8e43 0x1a6c4a682870242) (w 0x1ece1948179009a 0x18341a1820911b9 0x162c2d787dd033e 0x217c59486990df6)) (q (w 0x224c3378179032e 0x19c443287b3109e 0x13449e866d112a 0x67c73d460d83da) (w 0x173c306888a8f67 0x148c4b886b90d6a 0x1024214878d0cba 0x15d41f585eb0e42))) (q (q (w 0x21da306c04d04ea 0x1a642d4872f0e8e 0x25f45b3883b10be 0xe8c22984d90f16) (w 0x19b443285c7112a 0x213c44686711452 0x13cc5ce89750652 0x7b449e8a250d6e)) (q (w 0xd82390c04d0bce 0x1c8432e8a11160a 0x1342f38ddd1116 0x9d613a860d0aea) (w 0x78476b859f1af1 0x1343a686190d32 0xa1c08b89e48b3f 0x21840fa8865109e))))))) (q (q (q (q (q (q (w 0x2254229855d04a2 0x223c44586710cda 0x18360268b9d1122 0x1c8644a87c310c9) (w 0x20cc43b860d0d69 0x19bc13a804d0cba 0x10941b0865d0b3e 0x18362ba842b009a)) (q (w 0x20ec0c384fb0a81 0xcf4446884f10ca 0x21843308877030f 0xafc0d18d4105fe) (w 0x1a64338889505ca 0x18342f986130cda 0x10242ff82750cf6 0xd84337865d1116))) (q (q (w 0x1342ba842b084a 0x34fc4f04541885e 0x19b433088770c1b 0x1986172867b0ce2) (w 0x1d1e34c86131af1 0x1d1c2ff86611951 0x197413a859f0a82 0x10ac21283610cde)) (q (w 0x26822a0c04d0aea 0x28a450d459f822e 0x9d42ba804d0a82 0x16a40f086208a83) (w 0x17c42d38b5e8e8f 0x3b0c30f8abd0c42 0x1f0e15f81a28e9b 0x1ada3eec04d1cd2)))) (q (q (q (w 0x1a5e3a686150d2e 0x10143388cb904a9 0x1a5c30d85f304e2 0x1343a682750fba) (w 0x1a5e2ba85410e8e 0x2192419c671194d 0x1f344c48243035e 0x9a443081f5084e)) (q (w 0x21dc0d18891111e 0x19bc32f86af13c2 0x179c30a86990ce2 0x95c36085cf0be6) (w 0x68a46ec04d0cda 0x1aec51d893d9cd2 0xf241ee89a1809a 0x15a42d48b5b1436))) (q (q (w 0x377458f861b0806 0x1d3434b866d11ba 0x9d42ba804d0a82 0x1a5e33885748a83) (w 0x269426d89671371 0x219459481150dee 0x1a6c445884f0d2e 0x14ac2798bb70aea)) (q (w 0x15640bc804d0aa2 0x2bfa34bc5410bd6 0xd144a68a4512ca 0x1ae443288950652) (w 0x197434d86710cda 0x25c40bc85230aea 0xfac34b878d009a 0x253644585410bd6))))) (q (q (q (q (w 0x1e2608a87891651 0x173444a83a308a6 0x28a43368a9110ca 0x15d432e82750ce2) (w 0x1344b881790a46 0xfac34b84230f1a 0x213c44585410bd6 0x1ecc1a14275929a)) (q (w 0xa4c0a68009041e 0x1ae42768cad0b9a 0x197470683bd0bde 0x10a43c68b7b1702) (w 0x14542a885551d12 0x19bc02683eb0bd6 0xa4e2ba82751452 0x16f41578ccd0ff1))) (q (q (w 0x157431787610c6a 0x28044be8497108a 0x5c437b86f90f8a 0x94468a883710c2) (w 0x13434d86c10632 0x34b43344541821a 0x1502334c2e510ee 0x1345168c170892)) (q (w 0x1394066848c8a83 0x117c50740cd8266 0x94c0668ccb13ee 0x19a45b086bd0a82) (w 0x68c0e782ff03ba 0x184c30b8699057e 0x17fc33686710cf6 0x1ae4235866f111e)))) (q (q (q (w 0xd745c085cf1566 0x1974512889106be 0x9d41498a5d0aea 0x1d1c34c40cd809a) (w 0x20dc24d41dd8b52 0x5d22a0c40506c6 0x1502334cd15106e 0x101234bc5750ce2)) (q (w 0x1f1c4be8697185a 0x9442248861084e 0xb1430a8215091a 0x1f740d1869917fa) (w 0x28942e780cd03ba 0x19745c086b91566 0x19b4337835d06be 0x13413a82930aea))) (q (q (w 0x1a5e17e8698819b 0x1d1c67746bd9ca6 0x1ece31086bd0346 0x1dec3e48a0116a9) (w 0x2e43d985410efe 0x13ac22484670166 0xef4508866f0ce2 0xd846ee85f30b4e)) (q (w 0x3343368bd5076e 0x1342ba827514ba 0xb9439045418526 0x21dc5058d1511ba) (w 0x22390c10d146e 0x150427287211496 0xd846ee85a70c42 0x28441db83bf077a)))))) (q (q (q (q (q (w 0x19b433880cd17aa 0x9d41498a5d0aea 0x107402c40cd809a 0x264202cc3bf15a2) (w 0x13413a80cd11c6 0x138c4fa8a0c883b 0x7341388059083a 0x1a40ee86990346)) (q (w 0x17cc35685e70c42 0x14846ee842b0b4e 0xa4c06689910a3a 0x15d413a86710cde) (w 0x130c2f54059809a 0x39042754069935a 0x1b0433440cd8256 0x26d43a387dc84eb))) (q (q (w 0x10766ef80588527 0x19c468a883702e1 0x12f4665810d0d82 0xd84026847b0982) (w 0x10ae02c841d076e 0x26e22a0cd1502e5 0x1bdc3e285bb0aba 0x19bc448888f0856)) (q (w 0x2a642e783bd0746 0x16420e83b706c2 0x10bc202442b809a 0x65a215c42b136a) (w 0x26d42ab8ac3029a 0x15d602684850d72 0x3454334c9811075 0xff42ba84bd0982)))) (q (q (q (w 0x332c086842b06c6 0x12744c8836108f6 0xedc026841d00b2 0x26b453d85ea8857) (w 0x10ae02c83b70856 0x12f42bac66d17a9 0x1644d685eb0a2a 0x119a390c42b009a)) (q (w 0x28b4656847b183a 0x13420e80591322 0x26d23a3c7210856 0x1c843a387b395f6) (w 0x54640442b8856 0x318c3b08123024a 0x25f44f1831118c2 0x7d43e687c70dd2))) (q (q (w 0x13434d8877084e 0x224444a855d08a6 0x1340c38123911e 0x22542048059093a) (w 0x496194842b1116 0x21820c3c97f092d 0x173c30b81251246 0x19ec33886b91532)) (q (w 0x10942608c4311c2 0x19bc508848508d6 0x1643d98afb0806 0x4963d9866d009a) (w 0x12f420183eb0f19 0x4944d680590bd6 0x1e0406c8c60824b 0x287431747218fda))))) (q (q (q (q (w 0x2254229855d0e42 0x29ec41d83df1606 0x127402685eb098e 0x494538842b1116) (w 0x1afa390c41d00b2 0x186c34a85a90d56 0x13421285f10e9a 0x1ad2355c42b00b2)) (q (w 0xf245ad804d0c2e 0x1aac1b084850856 0x164092841d14e2 0x173c33681228e8f) (w 0x68c2d487470c3a 0xca419e833f0682 0x222c24e804d02b6 0xc1a580510cf6))) (q (q (w 0x121c235842b0792 0x29c411c86ab06c2 0x48e02c8125083a 0x102409186f5109d) (w 0x29ec41d8b5b111a 0x1c8435584c10792 0x29c4447842b1116 0x8e420e8059024a)) (q (w 0x10bc5ae41238b6a 0x56e4da89ad153a 0x107402685b50246 0x17aa091c1250856) (w 0x310c1b089ad097a 0x107402c804d0772 0x18042dd46ab824a 0x24243e483630ae2)))) (q (q (q (w 0x36424b877f13ce 0x2c0c44a84530aba 0x29ec41d8b5b07be 0x17ac44984c718fe) (w 0x222c1d1849d009a 0x494538888f0856 0x1aac448841d00b2 0x2d6c63c83c88c03)) (q (w 0x494538842b009a 0x1804355841d00b2 0xc02b88328deb 0x180437a84250792) (w 0x48c43081250856 0x1aac0ad86ab1122 0x494215841d009a 0x48c33789b48247))) (q (q (w 0x1ae433b879c82b7 0x4844d34601809a 0x1894300887708a6 0x10bc20283631a6a) (w 0x222c003805700aa 0x12f435583c9135a 0x12741af84850906 0x4941d1842b00b2)) (q (w 0x13202ac15b0246 0x299a215c9ad168a 0x186c2d1842b04ca 0x2b0c53883df0c3e) (w 0x1344d684cd085e 0x48c092841d00b2 0x48c337805502b6 0x4544bb888a80ab)))))))) (q (q (q (q (q (q (q (w 0x244202cc04d021a 0x1644c0812386c6 0x12f453d884f1076 0x64c0bc8551093a) (w 0x49602a8557032a 0x56e1ad835f0999 0x244220eca551881 0x1aae1b0842b871e)) (q (w 0xe8c3a282fb10c1 0x173c09d84e700ce 0x10141b186688277 0x1ae419b88771f12) (w 0x1aac1ae848508f6 0x56c20e85f30346 0x13409289ad1dfa 0x64c0bc8551093a))) (q (q (w 0x49602a8557032a 0x4dc09d819f0075 0x6540c988770686 0x224454c85f300aa) (w 0x43424286b90652 0x387c5ad83c91996 0xd7c62181250aae 0x1342a8847b06ba)) (q (w 0x9bc16b415b935a 0xcdc00481a30056 0x17cc1e4815b146e 0x2a645ad8c430d72) (w 0xd741af848508f6 0x13470f80550326 0x4942ab8551135a 0xac21584cc8057)))) (q (q (q (w 0x1542ab81950aa2 0x222c58189c08057 0x13470f8e8907be 0x2a8c37c897d092e) (w 0x213c02c86c102f2 0x130c25e83610326 0x1540ca883b01b2 0x15442ab802b093a)) (q (w 0x64135824e8057 0x1d1409d88610076 0x662e784eb021a 0x112423d81230929) (w 0x64775403b893a 0x16ec3e3897d0076 0x130420182150746 0x2ff443b85f10b9e))) (q (q (w 0x22542ae833f0652 0x223c2f388910cda 0x68c72986b90cde 0x3c3c02689a10be6) (w 0xac4da80550bd6 0xb5c00d84048033 0x12345ad845f0012 0x169c30a83610e9a)) (q (w 0xb1433780190d32 0x394c35c8293067e 0x26842f985f10346 0xac4da85eb1e1e) (w 0x17aa00cc04d00aa 0xae02a84330862 0x1a6443087b70cc1 0x250c35986ad04d6))))) (q (q (q (q (w 0x37746cc866f0c42 0x1344c885190b4e 0x17fc4da802b00aa 0x198434c403b8bd6) (w 0x179c35986150f32 0x19bc13588610bfe 0x1d3413681a31ca6 0x3c3c026802b0076)) (q (w 0x1664da85eb00aa 0x15a41e4820f1435 0x100c3368b5b07ba 0x19bc02c8ddd1b1e) (w 0x1d34136826b0346 0xac00c804d0076 0x26d402a85eb1e1e 0x1342f886aa8077))) (q (q (w 0xac00c803b0906 0x1a4430d40598bd6 0x26d42f5803b00b2 0x39c43b403b8056) (w 0x179c39a86ad0b9e 0x14544ba8ddf0e66 0x13401580190076 0x20dc6d6888a80b3)) (q (w 0x13cc02c89b90ce2 0x100c1d1836314a2 0x25d428a8ddf080a 0x15401580190076) (w 0x1cd42018c5d009a 0x25d439985e70d66 0x6401d852b0a2a 0x26e202cc04d0056)))) (q (q (q (w 0x1bdc4d284db12d2 0x26b427986c11546 0x454073c83b1116 0x1a46388a5102f2) (w 0x26b41b0884f1116 0x148c293852b00b2 0x13400c803b0a2a 0x222400cc02b00aa)) (q (w 0x173c5e4877e8057 0x15741b48b751816 0x7e40f880628077 0x1d8423b87e880ab) (w 0x16ec3e389e309a6 0x17ac24e803a80b3 0x26d444589b90056 0x264463c8c7a8077))) (q (q (w 0x24b47828d6080c7 0x1f343e389891006 0x9bc1348861084e 0x1574181802b0bd6) (w 0x95c448888f112a 0x1ef40f887048247 0x15dc58585bd03a6 0x1dfc48487c90ae2)) (q (w 0x68c15488370932 0x17fc33d86710246 0x224444a855d0bd6 0xac44783690992) (w 0x17cc24e8381136a 0x18c4e98d090b9e 0x134448803b0cda 0x223c2f589b50032)))))) (q (q (q (q (q (w 0xec34889428077 0xee2f589b5009a 0x250c64186950e5d 0x17ac4da804d0bce) (w 0x186c34a88048247 0x26e2092c5eb136a 0x26d424e888b16ea 0x20dc24c413b8056)) (q (w 0xc7c13d8e9a82b7 0x16f43de81ed0ea6 0x24243e48a011616 0x20dc24c877f0ef6) (w 0x19ec24e869b0552 0xac1b485eb0bfe 0x157402686710702 0x22444da866d112a))) (q (q (w 0x84c02b82f083f3 0x68c4f08269041f 0x19b45f486b303f2 0x17cc2e780190ce2) (w 0x1342f585f10982 0x2fa20fcc35d136a 0x274a10ac6550d5a 0x173c09d806303f2)) (q (w 0x21dc0918891024a 0x64026888f0076 0x26d433785eb136a 0x18e33689b48077) (w 0x1ad2091c019104d 0x238430b81258d1a 0xec4da85eb009a 0x5ae0b5888a83f3)))) (q (q (q (w 0x2c0c18e888f112a 0x17ac4da804d1b16 0x52a127c4090056 0x10e462188910276) (w 0x26d412785cf009a 0x17ac24e88e103f2 0x11ec6218ab50076 0x640268bf30872)) (q (w 0x4ee01d88e10bd6 0x1fbc37f86c10a81 0x434320855d0c5e 0x305c35a88910892) (w 0xf8c66a8bb909ce 0x35fc60d88950886 0x26d402685eb0032 0x362c447856902d6))) (q (q (w 0x110c60d83e3112a 0x1340fc813b1afe 0x17ac4da849d0032 0xe5447084090056) (w 0x2dd40a5413b8076 0x2244015849d0b9e 0x10e46218ab51116 0x19b444a801911c2)) (q (w 0x17ac01d8bf308f6 0x2fcc54c804d136a 0x52e2f5804d0076 0x68a091c13b0246) (w 0x13413282691b2a 0x2fb209dc5eb136a 0xf8c09d861d0d2a 0x48c430814b0886))))) (q (q (q (q (w 0x17ac01d88e1072a 0xee00c804d136a 0x15240268a9917ad 0x29ea091c03b0a9e) (w 0x167a09dc03b086a 0x2194452884f050e 0x68c19b833f10ee 0xd8c2c481a5037a)) (q (w 0x19dc02684531b0e 0x18942b586b90652 0x1524204849d009a 0x1c661414b8076) (w 0x2ee15180bb0686 0x184c2f9814b1a69 0x222c1d584851586 0x153c5eb847b156a))) (q (q (w 0xac09d80190a92 0x48c02685e71122 0x94209dc03b086a 0xaf433a80bb062a) (w 0x17cc220863f0d72 0x11ec24384850c2e 0x10d42a4854f17ae 0x179c09d85670076)) (q (w 0x223c6f8804d0246 0x11ec55a888b0276 0x179c015889117ae 0x6402681230b9e) (w 0x153c21a8549093a 0x263471440bb8076 0x209c41d80db07ee 0x223c33b889710ca)))) (q (q (q (w 0x110400c85cf16ea 0xeac20480bb10c2 0x13462188910056 0x2e8424e803b086a) (w 0x12fc6218ab51116 0x152400c804d097a 0x2ee01d8895086a 0x2ea091c7e30075)) (q (w 0x32c205dc12308f6 0x56a091c63f1456 0xda43d4876b12fa 0x12743398675111e) (w 0x224455a888b0056 0x2f5c5618c4308f6 0x152421a854f0176 0xec00c804d0812))) (q (q (w 0x219445282d08177 0x20dc24c87830e6e 0x19cc33a888f06d2 0x1274360812304f6) (w 0xac25f847b090a 0x12f4026835f1886 0x141be413b8076 0x18840ed86010b12)) (q (w 0x68c44781ed0b46 0x17cc19b8b750b7e 0x21dc5d086b90b9e 0x269426f810d0242) (w 0x12743bf877b0f92 0xeac05d848506ba 0x114c2b588910056 0x2ad4445813b112a))))))) (q (q (q (q (q (q (w 0x120c1af847b1886 0xec25e804d0032 0x318433b88368297 0x52c605888f097e) (w 0x4ec44a849d0056 0x11ec6218ab51116 0xec02680190906 0x874188413b86be)) (q (w 0x14545f4414b8446 0x2e8427984d882b7 0x114c3bd85cf134a 0x222c1d58c0b16ea) (w 0x1274026888f02b6 0x224400c88890076 0x7e62938c5a82d7 0x1e0c39b82d310c9))) (q (q (w 0x694452883718c2 0x56c2c4888b0cee 0x2b0c2b5839b071e 0x7e4621816b06c2) (w 0x127400c804d0d82 0x56e01d88950276 0x31e20b5c03b14f6 0x2ec026816b0a4e)) (q (w 0x27ca0adc03b02b6 0x26e409d804d0ada 0xe6c05d815b0c4a 0x223c2d1893c82d7) (w 0x1aec51d80bb02d6 0x5ae05d861b009a 0xb64127c3691315 0x219400c8889093a)))) (q (q (q (w 0x95c4e9429382b6 0x218433a82928547 0x5ac2f88ac31076 0xa8c01d815b009a) (w 0xd8400c88611a42 0x1340b585f10276 0x1ae419f81968527 0x274c13481a30cb2)) (q (w 0xd841cd82931bc6 0x5ac2f985f11586 0x155c0ad804d0276 0x56a09dc03b0176) (w 0x2f3c3a1416b8ce6 0x20dc24c8c690f06 0x1b0433a8865114a 0x1ab430d42939116))) (q (q (w 0x223c1b482930547 0x22441d5816b0ace 0x13145e6839b1116 0x4ec27989750a2a) (w 0x56c31289b91112 0x127400c804d0176 0x19b44d640bb8076 0x19bc4d6413b8176)) (q (w 0x361a0b5c0bb02b7 0x127400c82938396 0x29c69142d78756 0x1704185821d001e) (w 0x2dd42bb80411b86 0x231468e855d06d2 0x1dfc3e4890912b2 0x1dec4d284df1402))))) (q (q (q (q (w 0xb661d58453092e 0xb643038b75111d 0x127400c816b05ae 0x4ec44a84530472) (w 0x131c41d80d90176 0x4ee05d803b135a 0x2c9c16bce1310c9 0x6411a8827049e)) (q (w 0x26b4263883b093a 0x4ec43083ab0076 0x93e05d816b111e 0x5ec6908115165d) (w 0x641278b3d109e 0x1a425e8361098e 0x1b0409d88610756 0x26b40b5888f06d2))) (q (q (w 0x49209dc0bb0076 0x1a41b0852707be 0x1344d6803b097a 0xd8429385750176) (w 0xec03489ad097a 0x13405d813b1116 0x149c2f681248277 0x26b425e8361009a)) (q (w 0xac09d889100d2 0x155201dc03b0176 0x136a034c52b0326 0x26945a1883b1ee2) (w 0x31843c1877b0dfe 0x26e408a86c108a6 0xec0268069109e 0xfda05dc5eb135a)))) (q (q (q (w 0x25f44ac8497161a 0x1be437d836b06ca 0x1c436081750312 0x1554295884e824b) (w 0x105c092817902fa 0xec02680bb104a 0x26b41c988930bd6 0x29440bd80e68177)) (q (w 0x213c08a84cf12ea 0x13401d85eb00d2 0x19b44e0849a81cf 0x1be44be815b0396) (w 0x3a9c41d80d91686 0x1b04034884f01ce 0x26b401d8019009a 0x19bc0e540e78bd6))) (q (q (w 0x26b400c811513b6 0x49607388251126 0x46c3c9850f09b5 0xfdc1d28ab10eaa) (w 0x123c1b589a512b2 0x5d40c486f70df6 0x20ec06c84ad0946 0x5e4092884f0322)) (q (w 0x13434d86c10aaa 0x2ec2f58bb70076 0x20940388893082e 0x123c6d7412581ce) (w 0x5f408a89db198a 0x494279852b109e 0x2ec073882500e2 0x224c2f5804d0d82)))))) (q (q (q (q (q (w 0xfd44c6849a8177 0x19bc43281cb01ca 0x13b422483a30ce2 0x222c4d6801909d6) (w 0x2ec4a085510812 0x17ac026869b176e 0x112466e40e78076 0x72c07283e915fe)) (q (w 0x64338866f10ca 0x1544204888b135a 0x2ec4a0855502f2 0xec026869b176e) (w 0x2ee073810d0bd6 0x114c1fa87d709b1 0xafc55040e786d2 0x3940c441258cbe))) (q (q (w 0x56e4ad8ece8277 0x1a2c3f182a31b21 0x3b5c34c416b8cba 0x62601d804d1ca6) (w 0x2182127c2690345 0x10436842a39aee 0x10246ac83f706da 0x16427987f10aa2)) (q (w 0x18d426f84d9014e 0x1f2c4f1876f0f1e 0x19ec2ae85bb0f8e 0x2d5c26f40598756) (w 0x15345f542d98ae2 0xfda178c51512ea 0x332c1d1810d165a 0x1b543c242fb89ce)))) (q (q (q (w 0xb5434084bb0512 0x219472780e51a26 0x16241d78677034a 0x25f44ac888f07ee) (w 0xdac1b280f50dc6 0x1be437d836306d2 0x5340b98b23032e 0x11044128537021a)) (q (w 0x225435c844908d6 0x2894448845d0ad6 0xbec23f86b50c26 0x1b040bc84090876) (w 0x26d40ad854d0fc6 0x53605d804d0076 0x28d4432855d0ddd 0x1bfc3e28a011366))) (q (q (w 0xe8c1fb87710ed2 0x2254448814d09da 0xbec23f845d144a 0x10ec20481790d82) (w 0x13401d815b0a9a 0x5364da80bb0fc6 0x20ec17dc191109d 0x1b040ba8cc501b2)) (q (w 0x22521a1c179136a 0x2c54320855b120a 0x22442f38a2516de 0x28044ac83f70756) (w 0x222c1a186f70df6 0x10d42a687e3029a 0x26d40ad80190812 0x536026803b0176))))) (q (q (q (q (w 0x162c2ad8b87111d 0xbc46048b6f0aca 0x149c29180190bce 0x222c1a186f91006) (w 0x56c0a685510a2a 0x13401d80bb136a 0x1454295888b158a 0x1b040a6855109e6)) (q (w 0x2ec4da815b02f2 0x9420a6c04d0076 0xe7c04a8067009e 0x1544310861f12ea) (w 0x2094220806904d6 0x53403e807110c2 0x2ec01d804d136a 0x19bc594886c809f))) (q (q (w 0x173c338881f00b2 0x25d42d38d091bc6 0x14ac291803b0d36 0x13643c886ff009a) (w 0x2ec02789b908a6 0x15340bc84f30756 0x25d42d38de280b3 0x1c443080591052)) (q (w 0x148c02780bb00fa 0x17cc6844059809a 0x137c0b3849a80cf 0x1da43b589a512fa) (w 0x1a61d583690f52 0x114c034866f1059 0x102422080711052 0x26e401d80590aa2)))) (q (q (q (w 0x289202cc0bb009e 0x1104038882f1852 0x2562a884350876 0x3a820a6c2f1105d) (w 0x1c4430814d04d6 0x13402c809500fa 0x26e4312803b0032 0x1340ad80bb009e)) (q (w 0x2dba02cc0bb0076 0x39c44a40959452 0x25444883ab0cda 0x10241f0866f111e) (w 0x222c0278019009a 0x225204ac4f30176 0x162c448866d1c5a 0x2af43108ec3111e))) (q (q (w 0x13c02684f3012a 0x25605d826b1116 0x2254229855d05b1 0x2ff443b80630242) (w 0x22441b481a30756 0x223c2c585a90be6 0x2af4310861f1d86 0x18e02780bb009a)) (q (w 0x224403484531371 0x19743378a25111e 0x254031840917e6 0x1c4430882504d6) (w 0x13402c888b00fa 0x393a02cc04f0176 0xf14309865d0f46 0x394204831d17e6))))))))) (q (q (q (q (q (q (q (q (w 0x68c5fe8df280c7 0x188476185a91976 0x223c0d2836900c6 0x19bc51e825310ca) (w 0x1c4412826b0ce2 0x13c02c807d10c2 0x18e05d804d0076 0x2fcc034c5a70c41)) (q (w 0x9ac03185191322 0x1f40388861104a 0x13c05d804d00b2 0x1984107821080b3) (w 0x394c0c486990d66 0x9bc430866f0346 0x250c2ff826b04da 0xd842d386210cda))) (q (q (w 0x13c28a851d0a32 0x18e026803b0176 0x1a641d082151751 0x6413889f103c6) (w 0xd842d386211286 0x2ec027851d0a32 0x19c031804d0076 0x13c28e851906c2)) (q (w 0x321200cc04d0176 0x9d437b82550f8a 0x19bc0e6888f0aba 0x68c2e786bd0ce2) (w 0x6413482651a12 0x250c448862100c6 0x169c336889500b2 0x2ec28e851906c2)))) (q (q (q (w 0x13428a804f0076 0x223c1b4813a8033 0x13c338866f10ca 0x64204843f104a) (w 0x148428c8acf06c2 0x13405d85150a3a 0x18e338804e8033 0x256424d8b8307f5)) (q (w 0x39437c86fb12fa 0x18c43240959366 0x19bc4478369012a 0x18e00c8059009e) (w 0x223204ac5f31809 0x7474840e79ec6 0xcc0f5810b0212 0x16a4338826f05fe))) (q (q (w 0x68c7298d9c8277 0x254073813b029b 0x18c0bc8d15159e 0x13402780bb0076) (w 0x2acc0d140638032 0x2e043098699024a 0x19742a884350876 0x6405d803b1b22)) (q (w 0x496026804f00c6 0x65c19e8cf3156d 0xb9409282ff106e 0x1ae430986990ce2) (w 0x5e432e866f1702 0x102421a843b0882 0x26e42a885551b22 0xec026801900c6))))) (q (q (q (q (w 0x6602c804f0176 0x19c402c89b310c9 0xb7c4454063809e 0x34341fd84091286) (w 0xda403186fb12b2 0x16a400c8059009a 0x19bc447804f0176 0x4ec0734063809e)) (q (w 0x2ec01d8d15159e 0x56c0318179009e 0xec026806302f2 0x56c02640638176) (w 0x4960bc80bb0076 0x10fc35e8b9f0c41 0xec0268b9d0b4e 0x3454031804f0176))) (q (q (w 0xee09280e7159e 0x2b3c01d80950299 0x18c05d804d024a 0x114c1b48cdc8077) (w 0x19c443289b301ca 0xec02c866d112a 0x19bc44780191116 0x31d434c4019809e)) (q (w 0x6600c802a8077 0x136a015c06f02e5 0x36b443c404d88a6 0x2594188404f9106) (w 0x5ec0278e3b10a6 0x10141b18c2d106e 0x122c0f681a31b1e 0x39a41e483611436)))) (q (q (q (w 0xf742798b9d0652 0x1ad435b83a316b6 0x1a2c34986150806 0x19c433685a70b52) (w 0x222a02cc74d1452 0x9c4030817915ce 0x641e4805104aa 0x18600c88f480a3)) (q (w 0x100c1d18051009d 0xd8c2f9866d106e 0xbf4202819f1972 0x19fc69f86710692) (w 0x1d344a1861b0be2 0x1a6415f86b909e6 0x126a027c65f00b2 0x1f14213405188a6))) (q (q (w 0xc9c4ce88611026 0x1c5688ca7054a 0x13c20183c90006 0x186c2e785f10cfe) (w 0x19b400c80591286 0x2e02027c66f0ce2 0x1f145aa40599bba 0x4dc40a881313c6)) (q (w 0x640d18bfd067e 0x77435c89290bce 0x1232031c5f30cba 0x68c162800908be) (w 0x197435c81dd00c6 0x100c1b08991077e 0x1642f986710cda 0x7740d14063964a)))))) (q (q (q (q (q (w 0x4962f986af0177 0x278c3e2885b15b5 0x205440988371072 0x3344f08199015a) (w 0x19468a87b710c2 0x68c787826903c6 0x49435c868f0012 0x297433680190786)) (q (w 0x19c449485e7164a 0x33631082570be6 0x17cc06686ad0175 0x13846f080c08177) (w 0x2b4451c40cd8806 0x3bc066800908ce 0xb0415f82fd0d72 0x2ec32f8699056e))) (q (q (w 0x18c1ae85a71496 0x13c59280590bce 0x13e337866d0ce2 0x223202cc0191cf9) (w 0x34542048019162e 0x13c0128433085e 0x214c6e5887880c7 0x12a417f883a8177)) (q (w 0x223400c89010346 0x10bc68a84091566 0xec15f80250866 0x18c2798ebd0d72) (w 0x6458b403b809e 0x18e2f38d78809f 0x2c4a066c4a91201 0x3492092c5c707b6)))) (q (q (q (w 0x89c35d413784ca 0x4ee2f98a1b0b96 0x53631889e31029 0x15c20c4c03b1111) (w 0x36424b41cd86ce 0x6457a41dd895e 0x83e00c881283c7 0x2482108c01911dd)) (q (w 0x80478842158032 0x9c63c0849a8403 0x2eea13ac80b0d49 0x1e0410842b78032) (w 0x5dc24983fa85b3 0x9410742df8ede 0xbf6672881285e3 0x13f426f8f571e51))) (q (q (w 0xdac1b289a509fe 0xeac3d388131722 0x1f40bb434388a6 0x5dc1f9849a8693) (w 0x10cc30f436589be 0xe4e544881686fb 0xe566df8c911ef5 0xbe01780eb12a9)) (q (w 0x8421e1c4f90a85 0xf8e0b883c58dce 0xfa619484f302ad 0x9d21f9c0191551) (w 0x261a13ac5d10d8e 0x2fc152441d8032 0x10ae20f8544884f 0x25d421cc4c514a1))))) (q (q (q (q (w 0x23da245cea70887 0x14ac2aa448d8032 0x12a631684de8947 0x358a256c1c704a9) (w 0x286a25dc1a10cbe 0x16846aa44cd8412 0x94a269c9750a46 0x6441ca4541837a)) (q (w 0xe4e1d58392872b 0x153e19089eb063d 0x1b0a2bac8f302e5 0xe8c1fb45778032) (w 0x168e4e189d08b3f 0x219c43784531c1d 0x19f467045c190d2 0x1cdc0728d131806))) (q (q (w 0x1e2c4f1897d0f22 0x2a042aa45cb88a6 0x100c1ee8b5c8bd7 0x17b6580888e87bb) (w 0x159c53c85c30805 0x7c44fd45c39452 0x5cc1888043001a 0x258c47786e715b6)) (q (w 0x1d6a188c34d1026 0x1ea2300c49f094a 0x10343ad46078eda 0x15ac2c444118822) (w 0x142458b46138ce6 0x6448046558d92 0x19861b48ae48cbb 0x2bb2334c0191029)))) (q (q (q (w 0x10ec540467d8c86 0x139c6c684ea8cff 0x1a2e2ae8bba8d03 0x199a347c2dd064d) (w 0x114c55646939ada 0x1abe40c84948d57 0x1af66318f270931 0x32da360c01911f9)) (q (w 0x1bbe74084c514e2 0x36a237ac0e510c9 0x2f1c5b046ef8dde 0xc8433584ea8def) (w 0x18e633686390c6e 0x19ae11986b31571 0x3b7a37ccafd0d85 0x190c31846fb8032))) (q (q (w 0x1c8600c8a528e0b 0x6760ce85f3139d 0x1622397c28715e9 0x1b1c477437786ee) (w 0x1d0e1348cbc8e6b 0x339a3a2cc430311 0x11b422d47478032 0x17323a6c4990936)) (q (w 0x3b421e0c3c10416 0x2bbc4f74753877a 0x41a3b4c0070266 0x63c6c240318062) (w 0x3b0c0f289428ed7 0x2e4059810683cb 0xdc26082ff08ce 0x238a3b8c35d06b6))))))) (q (q (q (q (q (q (w 0x6442ab4785877a 0x76c48e478b8a56 0x22a0edc20904a2 0x33744d9408b811e) (w 0x2384757408f81ca 0x2b846ba824c8f1b 0x15740a647918522 0x1e4e2098af8829b)) (q (w 0x19823cccc57092d 0x64687479d8032 0x1e9e4e488b68f47 0x25f45548de7092d) (w 0x1b7c30047b3902a 0x2cf40c98eee8f8f 0x6448a47cb9922 0x1461b480508f9b))) (q (q (w 0x1f5e00c802511dd 0x1b9c3eb47dd996a 0x3454096805c8fd3 0x224202ec179159e) (w 0x6430488990ba2 0x1fb620b83f8825b 0x1fbe1c183870c11 0x170a0aec35102b9)) (q (w 0xee421283390b02 0xce61ad835f17e2 0xd4609e8c5f160d 0xd2a010c02113cd) (w 0xf6c202434b8006 0x377c4ba43b9880e 0x109621789710aae 0x222a2e1c4490929)))) (q (q (q (w 0x2244447889511b2 0x223c0a688948ff3 0x30aa0a6c0191122 0x6846a248058a3a) (w 0x207e7748d549017 0x17e2413c4a711d9 0x150a2fccc3b1016 0xda42e14833894e)) (q (w 0x20e62d486208b87 0x3ac0df82f905c5 0x15542428f74908b 0x214e5138ace890b) (w 0x209242dc33d1795 0x39a441c84f02fa 0x81468c48dd81ea 0x23b63648d16840b))) (q (q (w 0x70228ec51d18b5 0xd3c48f41c184de 0x10ae367842a91e7 0x33e21e1c6c90785) (w 0xd347224905872e 0xfe366803e9223 0x1f6a48ac6cf1bf9 0x65437747db800e)) (q (w 0x1e1e33887868ddf 0x8321ddcad70775 0xd34573420d804a 0x247e1ad8960869b) (w 0x17da04bc019012d 0x60c78d45f78bf2 0x17e636588428307 0x2ba2363c6c71ed5))))) (q (q (q (q (w 0x1b144a746c98d92 0x150613485408d97 0x3c2a0a6c0250299 0x63c03f4843804a) (w 0x248600c8aca80ff 0x83201fc67b007d 0xd3c38f420d8032 0x19f6362867c8e3f)) (q (w 0x210a362c6cf1e39 0x4bc03f46cf8032 0xd4e00c835280ff 0x17ea421c0251241) (w 0x18e431f49218466 0xda4038808e8c73 0x18fe0728cde811f 0x1542491cbe507ed))) (q (q (w 0x3362376ca5b0dda 0xe8c4c24929865a 0x1c1c3928260927b 0x11ec6218ab484c3) (w 0x10d67c08bd7086a 0x68a493c453124d 0x17f4589494d857a 0x187c7ad861a929f)) (q (w 0x17a668585e9024a 0x241a118c23102ad 0xcf45e8495585d6 0x25860908e0e92b7) (w 0xfda4b2cdb91169 0x25a66cb83ab02c2 0x20324b8c2ab1635 0x17a45b7497f8242)))) (q (q (q (w 0x209471b88768bd3 0x9400c888b1112 0x261627c88a89303 0x367247fc01911fd) (w 0x261444d49878cb2 0x13b467b84f0930b 0x1d141c88a7889e3 0x250c2f38bf1080a)) (q (w 0x260c24a494387d6 0x213a4c1c4ab0716 0x13cc2808553127e 0x271c5b9898b911a) (w 0x1eac558855f0026 0x12bc3d280a31076 0x318c24d849d0942 0x2eec3c088091006))) (q (q (w 0x23bc47b881505fa 0x102401283cf0756 0x6422986431306 0x12bc4c5883a8027) (w 0x157c5b6498d893a 0x263424a8c0d0ef6 0xf5427e87590f56 0x260c20480250d56)) (q (w 0x4c00c84530c86 0x26343c084948027 0x640098b9111de 0x4e2298409004a) (w 0xf3c1eb896d09b1 0x12844c686c70842 0x1024012881918c6 0x6422986431306)))))) (q (q (q (q (q (w 0x124555477b8026 0x263435583cf0766 0x260c20480250942 0x4c00c84530c86) (w 0x114c01286af0ef6 0x129c35740138032 0x114c01280190026 0xac41eb8ba68027)) (q (w 0x3ac435181d90446 0x1ff440486830d0e 0x2b52355c4f90c86 0x541e7804907da) (w 0x136426d8a090146 0x1de44af87e5092e 0xfb625384f908a6 0x20243558e670d05))) (q (q (w 0x13e432183ed0ffa 0x16dc40943ed894e 0x114c32184f907da 0x1a0c2c58c4a87db) (w 0x16dc44487ff1526 0x1a6c01280191722 0x2e6226dc5b50c86 0xda43df88f70ffa)) (q (w 0xf5427e84210eb2 0x190c204889309b6 0x22341c1836308a6 0x64012801307da) (w 0x1664494819a89b7 0x125c3418729059a 0x1e043fe88090eb2 0x2a9c1ea84fd0562)))) (q (q (q (w 0x9d447788f705fa 0x9400c84db0d8e 0x4c1c184530c86 0x2e442028888859b) (w 0x114c20482cd131a 0x9400983ed06c6 0x29c14642cd8032 0xb8439482b1060e)) (q (w 0x1d6c34286e105fa 0x176c30185dd0f4a 0x202435186a716e6 0x12844c688f70ffa) (w 0xe0c22986430812 0x64012801307da 0x180c5b943ed859a 0x1ff440486830d46))) (q (q (w 0x136e1c1864311ee 0x7643018223174d 0x1a1c35186a70566 0x1ff440484790d06) (w 0x136c47b83570c86 0x15bc2af42b388a6 0x23dc3fe86831776 0xf5427e87590f56)) (q (w 0xe0c16683ed0566 0x9400c84530026 0xbb41f340138c86 0x1372159c4b30972) (w 0xe8c0c8898b01f6 0x224415985c71076 0x173c2e885db0bba 0x13f440340fb8a6e))))) (q (q (q (q (w 0x243471080fb0cfa 0x222c2b685690c86 0x23dc40487fd0fb2 0x643128813134a) (w 0x225c2c68559004a 0x45461e84dc81f7 0x6440989a51116 0x13cc295884f004a)) (q (w 0x3ee07d88990aa2 0x1cba166ca171419 0x39443642ed8032 0x120c4708c7687cf) (w 0x11e668f889287db 0x20e2259c2671a29 0x35741f344b984d2 0x125624b84951a26))) (q (q (w 0x150c2a3840f1cb9 0xd842f886ba89b7 0x99c0d1456f973a 0x4c46e8426384c6) (w 0x16de1ec89488b33 0x10f675d843d0f95 0x3182301c4390e71 0x333c67e46a385b2)) (q (w 0x20244d28e868d57 0x48447b881312fe 0x1cc12e8da08d5f 0x223c63288968e73) (w 0x2e423bcc0191126 0x64170477b8032 0x1f2e00c881685c3 0x356c44a47e59212)))) (q (q (q (w 0x201e6d9884e8fff 0x2c0241cc3ab07ed 0x40a4a4c3690aba 0x2132160c1090582) (w 0x38ec43c81150242 0x25b62f98a5492bf 0x168e00c88f10b45 0x208216fc6e705bd)) (q (w 0x39437388671642 0x2032410cadb11de 0x3cd443448f183ea 0x260e1348d5692ff) (w 0xeac40b87c90b75 0x262e00c888b1122 0xbc43eb82df01f1 0x3e603e80250756))) (q (q (w 0x2fe432086770299 0x1aec114831f04f6 0x1fe216fcab30676 0x644cec81513c6) (w 0xcec18f827b004a 0xb7c28a86770452 0x8a43388d288453 0x349a114c33b0342)) (q (w 0x8a633a82290ce2 0x224c412823514d5 0x268616189d885bf 0x12f625e84c3160d) (w 0x130e1e783d70b75 0x269e0ec81d10ae5 0x21f24d4c52d1d81 0x21ba4d5c87f0aba)))))))) (q (q (q (q (q (w 0x7d447949ad9abe 0x93612688609363 0x26d66108e6b06c1 0xfea4ddc0250aed) (w 0x643b649c18ede 0x34ec3ef476d804a 0x7f24e1c0250032 0x1fa40b949c98e36)) (q (w 0x1b0c37f8910939b 0xb6601282d89223 0x2a024e7c2f50345 0x6448849d18872) (w 0x2e4c5b74911804a 0x10bc11a49d98bce 0xe5406149db8862 0x25ec2ac40c3904a))) (q (q (w 0x1c40e587ec92f7 0x205c4ac897b07d6 0x60441d8ac30ce6 0x9400c8179104a) (w 0x149429480c31126 0x154a294c8831a2a 0x222a3f6c4c50852 0x2b04086897b9bd6)) (q (w 0x21dc072802502e2 0x27ae47e886493cb 0x332497c019125d 0x94075883b01ce) (w 0x3324f8c88d0032 0x1de2066c01911ba 0x22642e786051702 0x69455d85bb0ae6)))) (q (q (q (w 0xa444780230aba 0x1f24066883b0392 0xf2440b87d91212 0x6401285b511ee) (w 0x224c4f8888d0746 0x34dc70c8320819b 0x9cc0df8877031e 0x434090834509e6)) (q (w 0xa426f84d90046 0x23bc44c883b0f1e 0x222c2298aaf0306 0x940668891077a) (w 0x27c444683a30032 0x10cc2168431112a 0xee420384050812 0x295c2dd40cd8012))) (q (q (w 0x205c48487c90ae2 0x39b20c1c0190aba 0x45441d884f0196 0x126c26f849d01b2) (w 0x23bc3c0878f18c6 0xd840e4c88b08a6 0x60c44888e71b4e 0x6421984030746)) (q (w 0x60e012888f112a 0x100c6d383a30391 0x72644a8019004a 0x17bc083877d139d) (w 0x26d451685c70902 0x318a083c361183e 0x41c4458dbb1032 0xff44468bff1076))))) (q (q (w 0xd840e484090862 0x15a444a801911ce 0x6c00f8183004a 0x41e1b1837906ea) (w 0x205c4848b011c11 0x224c08388910aba 0x6c00f888f0306 0x3341b1837906ea)) (q (w 0x22540048019004a 0x162c472401b8cea 0x34546dd8900819b 0x64012842f111a) (w 0x19c43bc41078812 0x102408382350307 0x9447b87d90806 0x1c98032))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,220453289410566),(9,563016481593057361),(12,129),(13,932345737978716298),(16,8634058125025498710151),(18,63),(19,8671005645374336917638),(21,10551816859179431444497),(23,6752269527285920596103),(24,65289410679054060817121415),(28,4381495706021261461097490666356870),(29,1139547611097399503),(31,1035928528602734689),(38,1558308699163549722),(39,436899746759032864),(40,12618090917005437296662),(41,4243124977508542398470),(42,2515296122368783587787465577086982),(44,3383355),(46,8265132239754171080737),(48,34087008124942),(49,9335137998013873062076),(51,9335174030109359808685),(52,1121528812326690992),(63,72845861093901949281116299),(66,109415387251655096578826282),(67,132505043869767),(68,76171514199766512984260811),(69,66498631664601462463430801),(71,3800398617788012560401),(72,6494033124652764766344),(74,1139543211641249949),(75,1117019163707097185),(79,16309141575),(86,534854176828936409132123234440),(91,842272098110210202),(93,86446239720617420114886678),(94,74962256289190918019350625),(97,1085491215791685665),(102,1612416773058781282),(103,121510733349021),(115,15033630753),(118,120410416038027),(119,12215058583),(120,13577312604388663763017),(124,481935193209692186),(125,5030594720617719785562285137600615),(128,455612715245090992391564951686),(131,1085482423054426256),(135,224852074258438),(136,990912328102273181),(145,9150684072475383972018),(146,8707921672962785812686),(147,27202970889757340920266758),(150,13577938674006771957840),(155,132503701938349),(157,9335137998015013953709),(158,123709286916303),(165,1414190210337841178),(166,1089999768120098866),(167,623989789920938291659305222299),(169,1058470171944280203),(173,1139543211977146528),(174,576490990618198030),(175,104584701487576381735501857),(178,132505044304017),(180,97318524297328),(181,9335174032310597853400),(182,1058448729051619463),(183,79172421165135),(189,10470228001),(193,13577884628616917680176),(194,1585329197751664657),(195,157785824837654),(196,1139547611097399374),(197,837748699420811279),(205,222104838832168),(206,9335169526511208628397),(212,31131758528153741401669642),(213,93696215596104448922165270),(214,38690238179429178918953002),(219,55616380669045303061651592),(224,8892371075658583056529),(228,8486434630092215943215),(229,15436726343),(230,1612345848116297801),(237,129205167055017),(238,188024609194009),(241,32438948806682),(242,1139543212648169641),(252,9335169527061703041229),(256,129204361732241),(257,886441239347312072320357294178),(258,1085496717980688557),(262,1089999768119722022),(263,3407934),(264,3506238),(266,279253966913945622),(276,1139534413333717165),(278,995415378242396298),(280,623988277582909994478114914452),(282,131951059410991),(283,8892389092256384262289),(288,6936818045460759527558),(294,96768433111086),(295,1085466478122492076),(304,4132304886632550826000),(305,98967926202513),(312,235850747658262),(313,119857237205085),(314,4612208498113751007292),(315,128650578813027),(329,69520835082761398435569738),(335,8633913996643820191879),(336,1094477525197996179),(337,132503232192558),(345,4464512927989814886425),(347,522480785270915134),(350,139102986346675),(352,7969808679346279465096),(358,66196326467762455615684746),(363,933942),(364,343),(365,1053962173464789063),(367,111230030490288337657126959),(368,517964540789899290),(374,517946396431958042),(376,416),(381,123705863905308),(382,4722888963653842223154),(389,7505387856700126030729720984199195),(390,1414163272303001642),(391,1414163272303001626),(392,2596413366571885129873384928395282),(393,1414162721943142426),(398,76473745654671269923790993),(412,132506923425997),(417,38690238431659348105748542),(418,103912171069467),(420,10551893428620440584214),(421,126457729998987),(422,576510784042172438),(424,1058469621718966407),(425,1035941176207073322),(428,220457719136328),(434,7018560560291902945999785390456854),(440,103375185313602399072010312),(443,8560329705973458714759),(446,1085497266461343889),(454,120410416431258),(457,38689611206323248063561770),(458,132506251927705),(460,65289705903524282327285908),(473,32039633624114613744893962),(476,13893214406),(477,1090000317608321229),(480,1058470171138973835),(481,12987070831177367224352),(482,2351166),(494,70730646945145091490701512),(497,34087008157718),(499,126456051843095),(500,5903665253400881897533),(502,1085495068377948360),(505,436899747295903776),(520,1837530776011939919),(526,463901001410535438),(528,33853465102418673280843848),(530,1139543211977072800),(531,1089987120515678387),(533,12987016787981905428497),(538,626470505961059946005140193440),(539,123709286916241),(540,123708548259985),(542,1121520013012082833),(545,1139534415615172753),(546,1080981022584717456),(572,131955220553809),(574,73148646149313139567640714),(578,9039994590937327820960),(581,139103321661585),(582,3383358),(586,12618608887593540714578),(593,1139534415279685789),(596,104576326593708772664172570),(598,127005338452103),(601,1008903635055484961),(604,1121528812326477993),(605,9335174029561348718773),(606,1121525514932789455),(608,136903761952921),(609,1630361895557537869),(614,9335137998015013806255),(617,9335137995815923720368),(621,1010265462251925877840346210336),(631,990912328102002771),(632,1089991519904153746),(642,129205167022126),(653,1062978719843835950),(654,9335169527061702992077),(660,133605495013409),(664,129666223386726824151810070),(672,132506654728361),(677,616567288136508743590943850657),(679,8633923006042299809964),(690,73450951463264434129682638),(695,9335137985368885264541),(698,576494839311581198),(699,3539006),(703,128106460790951),(706,124807925784691),(715,37783396483989687744757812),(716,1013430325232271517),(718,891425031574052344718489354278),(719,1504313881341321230),(721,8929278093848820039706),(725,596757829582516451991310696617),(731,32946770778245046251094044),(736,856725237389638863760793190426),(737,1540347077950373967),(741,12802585385937366638647),(753,61147003124512628533347499552801423432),(756,76473450479738995181469876),(757,1013430327178756256),(758,13208904651218371756102),(762,9187564032779745624237),(763,73148867591322213893497014),(764,931007081019916751983505965112),(768,224306882355276),(769,8302021235847640326289),(771,38689574294820702202224702),(774,8929070911222122463402),(777,1053969871657287846),(787,13893156939),(796,73450582456313818746601626),(799,1540287702913114167),(807,37783396502006285545832488),(808,7627107077052457967525339046019156),(810,4612122911575868964893),(814,436897547735777312),(816,4722830402015078105110),(817,1139545409590984885),(818,9335169527061702738093),(819,626472622208523650349258932396),(820,3440702),(821,130307833176253),(830,4612231017211466842174),(831,1085491220087267537),(832,8117553796211801292946),(837,38689906390266022139150398),(839,842273747042099354),(841,626472622208523650349258973356),(843,9187577554574280925337),(849,517963990832758806),(853,75264524615084520771281096),(855,316950432936937920507387805755),(862,12618554831199376441414),(864,5906153527),(865,28992077886),(866,4169401058206027333664),(867,4612208498113751253054),(868,4612122915973915475997),(869,309521584070576447957808676896),(871,113261374865430),(872,213856219643910),(873,126457730384006),(874,216055242899462),(875,218254266155014),(876,213308745809960),(877,34456525915544702910005266),(878,222652312666118),(879,224851335921670),(880,1842038771873669164),(881,3449143),(882,1400676665629884454),(883,3514655),(884,3547451),(885,316950432973831408656149200956),(886,76473524262211140770791631),(887,123708950913169),(888,11812519982),(889,3547421),(890,1490967),(891,139102919286941),(892,4722645736286467702806),(893,481939041164967978),(894,4427475311459307946008),(895,3547423),(898,13651153631026661310514),(899,218256548134952),(900,220455571390504),(901,216059672625224),(902,3187043),(903,71031291808897980798419078),(904,3186983),(906,3350823),(907,3186987),(911,4722830383870988599310),(912,481918149437308975),(913,2596428235151315378489095767769102),(915,17531416866987303042629638),(917,168780672630856),(918,3088695),(919,4722884429266077171738),(920,13356005721448724906026),(921,1085497266528706761),(922,235303877877822),(923,3547447),(924,34155954793723862943391761),(927,1139540460513362088),(928,576493741612089370),(929,1085494515534741673),(930,9335174030111171772494),(931,279249568330498086),(932,14020088512500852293692),(934,103375628089504462335557650),(935,3187015),(936,3099395317538511470598),(937,1058470171944542347),(938,218258695880776),(939,2990435),(940,222656742391880),(941,224306009833544),(942,3285347),(943,30830486416546749686562822),(944,921139219441970303187357958226),(946,6937411063155642406598052764311628),(947,164378196393990),(948,8634062628076712738963),(949,65289410557456870878118033),(950,335),(951,3514703),(952,9187568535829147361433),(953,8486344547104015343750),(955,3318109),(956,13577920662914648899632),(957,3948017612972844769342),(958,65288746528713412862705809),(960,3514711),(962,129207314800841),(963,1121499673859096746),(964,3357676757270204252189),(965,1139534414742790297),(966,132505983983792),(967,3514715),(968,72844680538322124993282214),(969,37783101309056311812931632),(970,4612122917624927993888),(972,4280162587441778540566),(974,463919145432891414),(975,1053957225595887754),(976,842258351462817825),(977,43433863675926),(978,222659225526348),(979,8634112177563386011744),(980,12322906983029065515087),(983,916142128071627735384957280306),(984,9335092956520846590159),(985,542264285573855104045215383574),(986,9335169527061367455956),(987,8634112168221497196715),(993,103916265373864),(994,3416427),(995,3579069212449138884614),(996,3481963),(997,3473470),(998,3022910),(1002,37480832969660159670714408),(1003,428),(1005,8634062628076712550547),(1006,5906153494),(1007,4722722307926835838990),(1008,13577366650333038239821),(1009,132506252378321),(1010,2940990),(1011,126451555590243),(1012,287),(1013,1058472920723611783),(1014,8302025738900263403673),(1015,13577380161132188737607),(1017,623996742093032377856596467912),(1020,13651680614313189130290),(1021,7708172398800220013494626989596701),(1023,1139547610761625714),(1024,138548934877277),(1025,3449191),(1026,1139543761330233549),(1027,104580237560175722542923835),(1029,9335142475223409205418),(1030,576493741612023834),(1031,544988887400448062),(1032,9298244509318241452204),(1033,27918336062),(1034,28186771518),(1035,28455206974),(1037,36573880323514957748928556),(1038,123155504037921),(1039,8892344070006086434985),(1040,62266394973584952020697114),(1043,13872496542763753201761),(1049,12987084355170791555104),(1050,9298240005716868702286),(1051,12215058455),(1052,12322906976431257542670),(1056,1053965468308422745),(1057,1116992773346967574),(1058,824256599686324359),(1059,136354475475033),(1060,123155772473377),(1065,9335061428024181473313),(1066,1135030259722166361),(1069,1139531114798792861),(1071,136901614207129),(1089,10470162465),(1105,1058470171273437386),(1106,136351656902713),(1118,103372086810108639601950742),(1123,856725236946691794672770834514),(1129,911198831170329092483483123760),(1132,13651108587333000847410),(1134,15032655897),(1135,12322934001327489499206),(1136,14832836817),(1137,13893189833),(1139,129206509478033),(1140,3449209),(1141,1008908577555570715),(1142,12987070831177165439005),(1143,28723642430),(1144,4722848401019082498074),(1145,11142297321521979711530),(1146,576494839311548430),(1147,27717009470),(1148,4722911475605067776056),(1149,1058466873409683663),(1150,70374650331191),(1151,2891838),(1152,4722803380417380991008),(1153,9298240006267967332527),(1154,15638061257),(1155,4722911482202137542712),(1156,3481959),(1157,38689869460746876463071270),(1158,4464634545523806371902),(1159,119311240405195),(1160,32437740740622),(1161,623996742093032377855052742828),(1162,15200626076826045120544),(1163,1558296054712647739),(1164,116562259992721),(1165,4722776344524556075022),(1166,129205167055014),(1167,1117025214175879373),(1168,1135037413930401981),(1169,100953423491586954449510414),(1170,13893189703),(1171,4243165518150653706262),(1172,114852675792886373519155245),(1173,38689574245281106233901082),(1174,11142315338119512449038),(1175,544988886594994208),(1176,614090803299704552637644357664),(1177,12987084355170791456800),(1178,1094477525801844870),(1179,123708951281809),(1180,14020088512500382261301),(1181,13577348635934796931113),(1182,1504317188130594886),(1183,88521223381088),(1184,121504357154906),(1185,76473450479741194741612751),(1186,1013430877135569050),(1187,191870416814152),(1188,108203325485551235583762511),(1189,1139543212648317130),(1190,1139531664017686696),(1191,623994324019996184319509495980),(1192,1085491219751624864),(1193,1139513522008596634),(1194,38690090862199910749888537),(1195,3514721),(1196,3481935),(1197,9335146978822566682758),(1198,2744623),(1199,119859250954267),(1200,12765628834200420999227),(1201,3416379),(1202,9298212975317508284491),(1203,995363695088107603),(1204,856755456439438584738992480289),(1205,102814874558598),(1206,9335137995814782705837),(1207,1013431426891784399),(1208,34456525938062699905761286),(1209,1139534414675706009),(1210,139103322218696),(1211,1139531116141191322),(1212,3481903),(1213,129206509060186),(1214,3449175),(1215,981886985562406939),(1216,981897980947857440),(1217,9335137998015349252265),(1218,9298140911124588765262),(1219,1139544311152943261),(1220,3547439),(1221,8634058070595042140222),(1222,62868754850967482184458329),(1223,14020520895449146466411),(1224,139103053766856),(1225,1117015865104736310),(1226,2892119),(1227,3416445),(1228,1504246261309063185),(1229,213310893555784),(1230,73148646198859330792964146),(1231,500184299868763656465291255862),(1232,139102986379445),(1233,1139543211977187537),(1234,3416411),(1235,1612345298024603689),(1236,1139544310683238557),(1237,8634112156672665083962),(1238,8634112154473641828406),(1239,2744607),(1240,91277847448039477437923375),(1241,157233854021646),(1242,1058466323519627468),(1243,2941271),(1244,2039922),(1245,432),(1246,9298240005718076661856),(1247,1035947768780996691),(1248,1932087675817869326),(1249,126449139400718),(1250,1558308699096301594),(1251,13208413754460270542886),(1252,14905446625006609326090),(1253,1008926173768187931),(1254,34087008157710),(1256,1013431426891325585),(1257,132505715417264),(1258,1135030266030686301),(1259,8892371093803075444872),(1260,76473450479738995382894798),(1261,1013424829015400495),(1262,127007553347719),(1263,596758434119240261596547211430),(1264,8929070911221921120426),(1265,3449203),(1266,10552596069886231765024),(1267,1053962173465280650),(1268,8855419053355559501905),(1269,100064148783174),(1270,623996742093032377854448730280),(1271,8634062630277010899082),(1274,102816753819802),(1275,8633918497494601515146),(1276,1117016416404635800),(1277,1918659564040838266886),(1278,32340684347767820887670790),(1279,132503030800430),(1280,3416435),(1281,109412398870107956041179215),(1282,138546586230899),(1283,114363102060679),(1284,13651153631026661179442),(1286,1053944579131490442),(1288,132505379938511),(1289,13208332681418425950255),(1290,129207784136843),(1291,129207314800838),(1292,111225640025575111036100625),(1293,1139543212648317098),(1296,129205167063215),(1297,139104597278781),(1298,1139544862318485724),(1299,1139531116342124698),(1300,2040035),(1301,1859767),(1302,1139531116342493384),(1303,1117027414004408500),(1305,139100906021032),(1307,990912328639144083),(1312,11745444009),(1313,96218408771723),(1314,11585073225236054728730),(1315,8633913996085943459883),(1316,134706416476306),(1317,132505044328583),(1318,1103514961828012178),(1319,9298001285247925452954),(1322,1085497268072218825),(1324,1080977166776803345),(1325,1085491220020134095),(1327,1058466323049865370),(1329,14020088508102268911676),(1330,138546049294443),(1331,1139540462862172328),(1332,136349642858551),(1335,85770296074299),(1337,1090000317541212365),(1338,1080963428250878096),(1339,11409866798),(1340,9150670557827942711496),(1341,136904298930380),(1342,1013431426153570464),(1343,1892472),(1344,123709890977992),(1345,130304208887976),(1346,13960298574),(1347,128658296430691),(1349,9150598484839198097560),(1350,9335151511563212128465),(1351,27447713802),(1352,9335151511563212128460),(1353,1085491219147604166),(1354,1094477526070542490),(1355,123709823721632),(1356,139104060383445),(1357,1103503417425625244),(1359,1058466322915647686),(1360,1139544861244612796),(1361,1288063580436119577),(1362,3357681261970483920902),(1363,4612231017210124419128),(1365,4722780864068645797914),(1367,4612122917624525439038),(1368,27506161805062804009533446),(1369,139104597278893),(1370,8634067138824709456076),(1373,13356005721448725102666),(1375,4722803375469108658198),(1377,123709622419609),(1379,9298244509318241820880),(1380,134702725243050),(1382,1288061931168702486),(1383,15033663521),(1385,626472622208528154501192302766),(1386,32039412254177976394006534),(1388,1139539913509298381),(1389,576494839311581206),(1390,396355253806825498),(1391,12987052816778052313120),(1392,1085468127255675049),(1393,132502896558225),(1394,576509135513174038),(1398,4722929496601989447742),(1400,129206173646947),(1401,9298240006267967471818),(1403,1139543212648112304),(1405,132506252337354),(1407,157233854021658),(1411,1058469621718966472),(1412,1558296054712582203),(1413,891425031574052344718489616454),(1414,3357681263619953197062),(1415,170428060852274),(1416,1139544312226996437),(1418,1139544312227045589),(1420,123709354016928),(1422,12322934004627232383050),(1424,10551893428619433951249),(1426,120410483581133),(1428,1288079524898275357),(1429,9150670557278186627245),(1433,9298244509318241714380),(1434,15090724715874849243146),(1435,3099408830539973672970),(1436,4612194984016132833342),(1437,1013430326641533073),(1438,123708816728209),(1439,186368428949510),(1440,27506124911575206279069702),(1443,1008927827197239452),(1444,71032730817082911062605962),(1446,34759974995184208725999622),(1457,1139544860908806301),(1458,9298240006267967611082),(1460,3357685767219580559378),(1461,4464548965584470523936),(1463,76473450479738995181469900),(1464,200666509836360),(1465,63140926257732844179407098236942032968),(1467,1288063580033458193),(1468,224854087524358),(1469,76473745650166570851860680),(1470,120960977616923),(1471,120960977551387),(1472,9335174027361318961352),(1474,76171182131347190535807180),(1476,1558314196654506013),(1477,1139543212648267957),(1479,132506990542953),(1480,38689574245281106435366974),(1482,25390357139784014084825098),(1483,4169401060405654708286),(1486,139103053611165),(1488,9335169527061367455961),(1489,113652604392412726822567977),(1490,114852565094406983399596124),(1492,132506990485703),(1493,132506990485680),(1494,12619077197076688879623),(1495,8929066404872709161106),(1496,76473450488742895968469198),(1497,1504253408134668358),(1498,130305953980587),(1500,1085496717980950733),(1501,4722888963654916128830),(1502,1630361895557636173),(1503,986391133134340230),(1504,111830102944381927290249266),(1505,4722848400468722704410),(1506,76473192009122789901680778),(1510,1139543212648243401),(1513,1058449279075721355),(1514,1089992070801293514),(1516,8965964399368870363290),(1517,27506161805062804009574418),(1518,1540287703315791951),(1519,13577366650333038387277),(1520,8929066404873044705419),(1521,9298244509318174605513),(1522,120960977158219),(1523,626472622208528145703354466485),(1524,73148646153823889913397452),(1526,1139544862318362829),(1527,188024206442515),(1528,1085496717980852429),(1529,132505379938449),(1531,101716906614956),(1533,1139544860908806325),(1534,1139547609687875765),(1536,1612416773058781222),(1537,11437499272096421175318),(1539,65288746528717261354746001),(1542,38689869442725882091921470),(1543,8892393620597372199057),(1544,1288061932712206361),(1545,130306826453197),(1548,1139544862318100653),(1551,76171255940846431783051471),(1553,1089994819580321997),(1555,6936818045462168944774),(1559,986399382491603098),(1560,9335137990317962666160),(1561,9298244509318174343337),(1562,1040445877025063113),(1563,842269349062525062),(1564,13208413748962376736809),(1565,1080994218401956011),(1566,13960339531),(1570,136354476007629),(1571,1288079525166899232),(1572,1117020815726682324),(1573,9298244509318241714379),(1574,1666430276136091730),(1575,62476312257366017395436919340032163912),(1576,8633859946850014077069),(1578,13355924648406880313355),(1582,8154375214670621786268),(1583,114363102470279),(1584,1540294300586934294),(1585,1540294300586934342),(1587,8855473083357954695207),(1589,9187568543526937108682),(1591,76473708761182573486997692),(1592,1139547610023592096),(1593,1139544312226742453),(1598,1103514962096447634),(1604,4722776344522744111118),(1605,1058448728716075162),(1606,114852675792881974466011165),(1607,222657211752454),(1608,123709890822301),(1610,13429788193594314203180),(1611,102816485294234),(1613,1139531114798727325),(1614,1049465718582927530),(1616,1085495617328111782),(1617,1085495618804785327),(1618,119861331779730),(1619,1035927981598785670),(1620,11812552750),(1621,109413152407687),(1622,120960977551507),(1623,120411087610010),(1625,71032730812578761746538634),(1627,1013430876330262673),(1631,103366643761299),(1632,1085497266528559277),(1633,544755278406032920444406988938),(1634,10551947471814962421774),(1635,76473081472792229632860314),(1636,136905037275306),(1637,1139531116342476954),(1639,9187564039927309738191),(1640,11745443879),(1641,896344759033901351275193958474),(1643,1135011021960126620),(1645,23575750664013640577925126),(1646,157785422086166),(1649,129204025663563),(1651,4722645732437975711782),(1652,11437499272096421175334),(1658,13892198475),(1661,1135039612953682121),(1663,299598718729367594470465421318),(1664,1013428677307007133),(1666,128108541304966),(1667,126458401448070),(1668,1121528814205796553),(1669,129207784546474),(1670,1504258905759932430),(1672,9298140851200600817696),(1673,188022394601527),(1674,15033565217),(1677,12322934001327489499150),(1680,13824811023),(1681,17531121683048928624328710),(1684,9335169527061367193780),(1685,213862662881379),(1689,986399381686542483),(1690,1892466),(1692,1892406),(1695,102816753819818),(1696,101716571013289),(1697,842274847224881318),(1699,121510666330258),(1701,837765749569536138),(1702,9335169526511208620205),(1703,102816082665626),(1704,8486322025807343845510),(1713,9335151511563211866284),(1714,1139513522210095274),(1715,1058470170803527855),(1716,1135028616763613340),(1717,1099002567986659442),(1719,127005405601927),(1720,96768768680071),(1721,96768768532615),(1724,1139540462124204220),(1725,1085496717980590253),(1726,1058466873409249419),(1728,12987016787981905813536),(1729,13577348635934797389872),(1732,9298244509318174744777),(1735,1139547610761617589),(1736,1085491220020134100),(1737,1139544862318485692),(1739,12765628834750780792858),(1741,990912328639144093),(1743,13355929156955920621615),(1745,139104060145757),(1747,129207314809039),(1748,123708951314577),(1749,9335151509361906786461),(1752,1116994972370542650),(1755,1117024664621293736),(1757,12281716825),(1759,1085491218744606873),(1760,1085491219280551951),(1762,15637799081),(1763,1053962173465305226),(1764,9298280541963685331113),(1766,12322934004627232382990),(1767,8855364996965891448886),(1768,1013430323420307610),(1769,65288783476248604570755208),(1770,927841582420713487),(1771,10551893428619433918481),(1772,75263159357832243644145800),(1773,614088687900872197106937569428),(1774,1121528814205788361),(1775,14564319433),(1778,1058469622188728465),(1780,13208386729564038815782),(1781,129207314800794),(1782,71032730812568866141888668),(1783,8892344074954157195424),(1786,11812593703),(1787,224308023345251),(1788,74962293182675219765354664),(1791,8634112174271025463430),(1793,2103172047373022330904),(1794,1504246261309030447),(1795,846782120068758964697514983430),(1796,1499256),(1797,76171182140359338062487722),(1798,129208052998283),(1800,13355924648408021327914),(1801,1499250),(1802,981870491076845706),(1803,1058442681200779430),(1804,842273747646120104),(1805,9150404784419448447030),(1806,8043694750228364476572),(1807,1013429227063165089),(1809,132502896590993),(1810,8080516178031825715357),(1812,12618117945200270843926),(1813,106390194929469433955590176),(1815,120410617364555),(1816,4612231017210392854588),(1817,13208413754460270772262),(1818,1139513522210095258),(1820,846779546028318867),(1821,119857236893723),(1822,8265123242997524987979),(1825,102264782405655),(1827,1085495067438088337),(1828,233104854622267),(1829,1504245711217672239),(1830,1504258905692782639),(1831,170428060852262),(1832,1819518574713471015),(1835,109412398870107956040917039),(1836,1013431426757140633),(1837,9298240006267967193133),(1838,1837537373954220104),(1839,28110587807869520008265734),(1840,222109000056931),(1841,846779546430816403),(1842,10847144907794660253719),(1844,1139543210836074669),(1845,1058466323519627465),(1847,1914089222441812010),(1848,1058466873409659027),(1849,100617126535303),(1850,1540350927046377494),(1851,2176950012070290743302),(1852,1085496717913841871),(1855,1085496717511073962),(1856,1013428677307007121),(1857,1013428674152865937),(1858,123705595469969),(1860,123709756661965),(1861,213858702778378),(1862,1013429227197423769),(1863,1013430876128936089),(1865,1085497267669598384),(1867,76473708765680674817704089),(1868,1013430876934668495),(1869,921139219441970303187357696050),(1870,9187577559522083152025),(1871,767614100285683728870908674075),(1873,1121528813467697312),(1874,1139543212648267893),(1875,123709823328401),(1876,4722884429816101527578),(1877,13872496542763753201720),(1881,117581244339748101895807014),(1882,9187564039926302974112),(1883,1121520016233693344),(1884,9187491980133442781341),(1885,1121520016233332893),(1887,222654258888719),(1889,1139543212648169648),(1890,1085491220019675281),(1891,1085491220019650705),(1892,1139540463197847709),(1893,2029376059480614297610),(1894,1085495068646301872),(1898,8892267487368991449233),(1899,139104060121269),(1901,1085497268072161425),(1902,114363102445643),(1903,4722848421910810181674),(1904,38689869460746876731506730),(1905,1010267275345448851108805279782),(1906,1013430876397731993),(1910,13356379571894910541866),(1912,9187564039927443488925),(1913,65288746582760457151651976),(1914,9298276025712023183453),(1915,1288072927828508689),(1916,103916399558813),(1917,7140032177226189398194074076061728),(1918,1085494517682217105),(1919,792724797170966543),(1920,3288653839),(1922,13208332681419029930031),(1924,27203745788116975902408719),(1926,702640709861343247),(1927,1121528812259319953),(1929,21270163250965454835942610632910028832),(1931,100617059377297),(1935,1085481872895901865),(1936,9335137998015349203089),(1937,9298140877039728304144),(1939,119858981978135),(1942,38689205305888334693007386),(1943,119857237680263),(1945,623976789503702350425024282656),(1948,55617266144289887205113992),(1949,1085481323140030609),(1951,1139514621117661341),(1953,13651108582384392953911),(1956,9298244509318241558704),(1958,38690238458685344386269246),(1963,1558304301049856011),(1964,98967926169768),(1966,108203104088588605979025455),(1971,14905478146905801613352),(1974,940872213253382008009491488797),(1975,9150598484838728335512),(1979,1013430323420274833),(1980,8892344074405005230233),(1981,1085491220019675289),(1982,111225787635561995961163824),(1983,12322934004626023915534),(1984,1139534415481405600),(1985,842273747645841542),(1986,1008908579233275962),(1987,1414199006430904349),(1989,1117015865373171770),(1990,1053944579131260967),(1991,86446682307337513307734038)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2563740 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7241fec29f10c1 0x1f9c44a41c98cee 0x7d476f86750cee 0x941d1801910ee) (w 0x240e483fd1122 0xb8c17a8f588393 0x20ec13d80eb108a 0x1bfc3748b770626)) (q (w 0x6401286c303da 0x9541298877104a 0x25ea189c0090386 0x21dc189810d0242) (w 0x28ac5a443138392 0x10241bc818287fb 0x137c1d18403080e 0x1e3c33a889508a6))) (q (q (w 0x8d447b88ef0fb2 0x222c0908019004a 0x41c201418390ee 0x23bc3c784df0746) (w 0x21dc09080250032 0x60c33a889508a6 0xc4c1fe888b10c2 0x3ea083c0090392)) (q (w 0x173c44c83511532 0x360c0098409111a 0x19c444b87791432 0x222c4128893046a) (w 0x223c47b87d9112a 0x4e33a80250032 0x2abc27f83890841 0xd8c44c84d918c6)))) (q (q (q (w 0x100c20289430746 0x1e3c3c084530812 0xfac012801911de 0x263463140fb8bfe) (w 0x13641b18899112e 0xe8c20289430ce2 0x114c4468afb085e 0x60e33a8569112a)) (q (w 0x14dc68a8dbb0a8d 0xd8423580fb0306 0x1e3c0098a4b17e2 0x23dc477879b0f02) (w 0x19d444a86770ad2 0x2400c802510c2 0x2732009c88b0036 0x434098888300de))) (q (q (w 0x4c1de867509e2 0x24012816d10c2 0x4e00d8107104a 0x43409888830055) (w 0x192c4a040fb904a 0x124448585430352 0x23dc3cd88f50926 0x5b627984570032)) (q (w 0x5b468a85171105 0x13ac03784cf004a 0x3b8422481ef03ee 0x9ec1d18635029a) (w 0x209407d89f709e2 0x204c50087d70dce 0x19dc447855d0032 0x944308675112a))))) (q (q (q (q (w 0x4c448801b020e 0x29c06f817681f7 0xabc0378f570e4e 0x1fe444584531776) (w 0x19dc447855d01f6 0x204c373878f1402 0x218433a88950fae 0x2c00c82cb004a)) (q (w 0x41c18188250012 0x3ee00988910036 0x1c9c05189250935 0x23bc1d183b10f02) (w 0x225433b888f1dc2 0x2c00c82cb004a 0xabc44588910606 0x70c12a81ed0cea))) (q (q (w 0x19d433b899c82db 0x5b600c802502da 0x225433b868b111d 0x5b44488019004a) (w 0x222c33a889508a6 0x20ec17a8d4282db 0xc6c00f8b7705c6 0x1b9c2788407021a)) (q (w 0x223c77088ef0746 0x5b433a88950cee 0x3ec0e1825503da 0x209408380131122) (w 0x6401280090036 0x6e23d81028027 0x22ec45c87a719a5 0xc002801281f7)))) (q (q (q (w 0x23bc4808530820f 0x232449988b682db 0x6a63c084968307 0x22a0e4c2f51e71) (w 0x246406581030906 0x24402f822b0126 0x24633a82a68117 0x8c06583750995)) (q (w 0x68c0df802f180e 0xa456781c90116 0x3ac33881791a2a 0x8d650884048117) (w 0xb8a00dc4810035 0xc14f40918122 0x22e04580e6853f 0x2d605c80b514bd))) (q (q (w 0x2b3a153c0030ee5 0xc4e441817b0dde 0x29d21a8c4390bd5 0x7a42d94375833e) (w 0x382c2e441e9873e 0x155c74685548763 0x23cc75f8e6087fb 0x1582210c1f5125a)) (q (w 0x66c3868ebf0e3e 0x108412c825b0db2 0x1362210c1f51cae 0x24ac44e44398f1e) (w 0x129c47644939172 0xae0be802a8997 0x5f66df8a811ef5 0x3a8c2898eb51501)))))) (q (q (q (q (q (w 0x15863a98b488a63 0x17ae40b87c91dd9 0x1aea345c5210221 0x155a386c33b0be6) (w 0x29426f47739bde 0x23bc3c7811b15b6 0xda425384988fcf 0x211600e891c9033)) (q (w 0xb4a45dc02507c5 0x160c6bd48e585d6 0x1956209865491db 0x18a480cc311449) (w 0x35e430f406395ee 0x6440649259756 0x115406f83649257 0x101c02b89e686cb))) (q (q (w 0x24415e82e2925b 0x24ce00280eb0386 0x7160e181c5007d 0x250e129857f0809) (w 0x1882031c0631d85 0x185412849439286 0x23e600c88f884a3 0x1f724bdc12102ed)) (q (w 0xe8c185498d895e 0x13b44c783228617 0x2aec2de83a303da 0x114431a498f8ba2) (w 0x1f4436887550506 0x18142f287d50f9e 0x114008822103ae 0x37a41248ce7070e)))) (q (q (q (w 0x205c48486c31312 0x3b7c1e988131402 0x50c3a442218aba 0x944864143828a) (w 0x9d63218274828b 0xfd2141c55d1405 0x126c252853d161a 0x1e043b783690cc2)) (q (w 0x13dc4cd445191de 0x102c29f466189ea 0x7d40d6475589ee 0x9f41428420835b) (w 0x6b44c487c9050e 0x229a13ec6c3102e 0x151a210c83100e2 0x12bc45946c38d9a))) (q (q (w 0x126424d8453107a 0x20fc06d88bc8d9b 0x23d4089818a8f9f 0x62e47a8f0d15b6) (w 0x1454212843502b5 0x56c4ba8f78884b 0x25f470344359b7e 0x35c41d47d18e3a)) (q (w 0x20c628a84ea81af 0x16c41ae83910469 0x1c1c3a58332846b 0xe4603e897a8667) (w 0x1ce2038c0711efd 0x1a745dd45b1882e 0x205c3e485bb1722 0x1ce600c83ab004a))))) (q (q (q (q (w 0x82464b81db016d 0x8261508894816f 0x226444882751125 0x1d2e26383508543) (w 0x5ec44181791eed 0x224241fcacf107b 0x1abc64684dd19c6 0x202441f888b0a02)) (q (w 0x9440989a511ee 0x2264197880d03da 0x2b3c0bd88830916 0x1abe00c884f0226) (w 0x20362a984091745 0x7a42d981e70215 0x22444b4888883cf 0x205c4098959134a))) (q (q (w 0x288443041e98032 0x21dc7028257117b 0x256435781cb0ef2 0x19cc47b88170fb2) (w 0x1564279840903d2 0x222c33680251d4e 0x3a04444817b06a2 0x640bc8acf1106)) (q (w 0x2c1c04f89ea83d3 0x224c53188910cea 0x114552409f8032 0x23f40ae87ef0022) (w 0x1a7c33a886501ca 0x165c34143518032 0x27c198835115da 0x1f6440489a509ba)))) (q (q (q (w 0x23dc409844b11d2 0x4542808aab102a 0x180c445884f1126 0x2b0c21b8899079a) (w 0x12fc26288970916 0x5e401281e9093a 0x19b4567817b1106 0x2d041fd409f8032)) (q (w 0xeac0b0811f175a 0x222444888c71b2e 0x205c4ac881512fa 0x640128813134a) (w 0x7a42b2891e83d3 0x2b0c1e683e50dde 0x3a9c2ac849d098e 0x5f444585010882))) (q (q (w 0x2264427809f02f2 0x2b3c0bd88830916 0x6403e8574813f 0xcc6357887683d3) (w 0xd4600c84531e99 0xf3608f83ad09bd 0x224a1b2c11b06c9 0x2da41fb43e58bda)) (q (w 0x13161328e16897f 0x1cbc143823f0df1 0x22521a7c019069e 0xa6444a4297852e) (w 0x159632d88948533 0x22522bac6591129 0x18942b54597926a 0xa9631282a48ad7))))))) (q (q (q (q (q (q (w 0x150a2a3c0190a8d 0x195c44a45438032 0x180e00c86868bdb 0x1a0a32bc0190d11) (w 0x6434246598032 0x117622e88948cb7 0x119a231c62508c5 0x189423444678c4a)) (q (w 0x1186230889488d3 0x225231ec63d1129 0x64307463b8c76 0x182600c86088c1f) (w 0x182a336c0190d51 0x64352460b8032 0x151600c85448ce7 0x1a9a29fc0190a7d))) (q (q (w 0x189433c46758032 0x18de31b88948cf3 0x184214ec29d1129 0x189452446118032) (w 0x15a631285688d07 0x1baa342c625145d 0x2c5444a46878032 0x1a9631287b48d13)) (q (w 0x1942353c019120d 0x2c4444a46518032 0x1abe00c87fa8d53 0x2f52375c62517d1) (w 0x189453946f98c4a 0x1ed600c8c0c8e5f 0x31aa3f7c6251741 0x189460f47fb8c4a)))) (q (q (q (w 0x20563128be09027 0x242a40bc019189d 0x189433248c78032 0x23be3128d288ccb) (w 0x199a2a5c6250a95 0x643a046678c4a 0x1f7e00c87de8e83 0x308a47ac6251d2d)) (q (w 0x6477048f78c4a 0x241e00c8b7291fb 0x2afa485c0191e59 0x6477d490d8032) (w 0x25a600c8ea8926b 0x17e24bdc0191e25 0x18945f345f98c4a 0xeee31283ba933b))) (q (q (w 0x2f2106c6250419 0x189456940bd8032 0xd3600c834c939b 0x1c7a28ec6250a39) (w 0x2f6444a471f8032 0x27ae00c8aaa939f 0x7e2391c0190e45 0x6471541f98c4a)) (q (w 0x27ce54a889493e3 0x183223ec62508f9 0x18944f0460d8c4a 0x48e091889493c3) (w 0xc42501c6251499 0x641a143118032 0x282e00c8c888687 0x1dc21c9c0190725))))) (q (q (q (q (w 0x6430347718c4a 0x20ce00c88328c0f 0x17da3d9c0190f65 0x640ae45f78c4a) (w 0x283e00c8ae482bb 0x22523fcc6250ff1 0x18940a646ed8dda 0x20163128804829b)) (q (w 0x121250cc625175d 0x6417e44858c4a 0x18e631c889485fb 0x202a494c0191251) (w 0x1894278480b8c4a 0x208600c882089e3 0x22522d1c6250b45 0x261c44a495b92b6))) (q (q (w 0x287600c8bc2930f 0x246a4aac01912a9 0x6426d491b8032 0x26a64d4889489b7) (w 0x124a478c01911e1 0x640c144938032 0x287e3128c7c8307 0x2252213c625084d)) (q (w 0x18940b645298a52 0x642f5416d8032 0x1f9e00c87e68bd7 0x1142110c0190441) (w 0x643aa44518032 0x6b600c81ac8eab 0x1a4a13ec01904f9 0x18943e746938c4a)))) (q (q (q (w 0x6600c818a8c4b 0x22520c5cc731129 0x2744753409f813e 0x223c042888a8f9f) (w 0x1f2444ac891010b 0x222420a804e93a3 0x1ae42f886629443 0xe4c43345f18d76)) (q (w 0x1f2c2ae8e6e8cc7 0x9444f88a10d73 0x22ac25388b2944b 0x18a63148672945f) (w 0x218a331c66310dd 0x28c643f887d1eba 0x28d643282870299 0x223c4488f5d10c9))) (q (q (w 0x28761438a1c9473 0x311251dc07b02ed 0x173c33945278a4e 0x139c23d86f8947b) (w 0x1d242db8672947f 0x1144e245b78c86 0x293621b85529493 0x2932180c2bf0601)) (q (w 0xd464880cb01fe 0x1a613580688197 0x340207fc1931d05 0xff60c883fd1cb2) (w 0x1002526c4f9009d 0xdf42bf85fb07be 0x15fe12984331c8e 0x17ee44684a707e5)))))) (q (q (q (q (q (w 0x9b44248897004a 0x14542908a5189e6 0x294e4c885f31756 0x67252bc409101d) (w 0x29861158a5d9a6a 0x26e42f98a530d76 0x30641158c3094a7 0x13c2048d0894d7)) (q (w 0x2184039841c94db 0x2494039c25704ca 0x22dc0338bf31056 0x1ac428c818914da) (w 0x13cc28a8a6b1322 0x2232358c0250be6 0x1454358849d0a86 0x94246879b09e6))) (q (q (w 0x29ae21f8c0e8d63 0x169c53588490d61 0x148428a85f31322 0x43427746b18cde) (w 0x21dc14389690c66 0x278c3208e6907b6 0x169c5c080250cd2 0x1c342f986bb0652)) (q (w 0x18743588ab314a6 0x17cc35886bb0456 0xa1c390889089df 0x35344e6886110ee) (w 0x199419d83290ad2 0x2182319ca5309de 0x224439086b1993a 0x18741138329050e)))) (q (q (q (w 0x199411585f30c66 0xcec43b8a5309de 0x29b652984ef0cca 0x187453685790b91) (w 0x199411582270c66 0x89e2f98a5309de 0xa1c4428f850d4d 0xd045a344ef842a)) (q (w 0xd742f986650d4a 0x124414382fc8af3 0x225c35384ef1f0a 0x13be0bc815b004a) (w 0x2acc279880f1119 0x225c136861f0812 0x942f98dab1092 0x13bc320817902b6))) (q (q (w 0x5e4113815b0af2 0x188c115866489df 0x120c29383610736 0x1a1455985f311c2) (w 0x23ba241c1a109de 0x120c277c1a10676 0x34d445b44838be6 0x180c253882b00e6)) (q (w 0x149e012866911d2 0x22241b08a110e65 0x1adc2f686410a4e 0x14bc44b84830be6) (w 0x120c52e85f30d76 0x9b452e45279092 0x1a9a293c4830a4e 0x225c3f18559093a))))) (q (q (q (q (w 0x19042f680250a4e 0x120c0bc85f30d6e 0x1072241c48314c2 0x2184407888f0106) (w 0x9b41328825112e 0x249469a84f304ae 0x10d444686650d76 0x5e42f9802514d2)) (q (w 0x9cc52b40838906 0x10d444b888d1982 0xd040bc82270be6 0x20c2418a69004a) (w 0x3a8c4d18c708107 0x169c535443582f2 0x120c5ce80948907 0x20c5678d150be6))) (q (q (w 0x3b22041c083086a 0x2e7221ac3410be6 0x22da033c09500ce 0x256445588b90f52) (w 0x15a44ec87cb009e 0x13cc1a085f30ffe 0x1024337818907d6 0x94041822700ce)) (q (w 0x1892027c095086a 0x130433483f312fa 0x13cc297804f093a 0x1ffc0128435012a) (w 0xd0404182270be6 0x19e4d8888e809f 0x17ea21ac06f0839 0x17cc35d84f30a56)))) (q (q (q (w 0x225c01280830682 0x1f942b9404f809e 0x85601282148683 0x120e01280e507c5) (w 0x4ec5b783eb0e89 0x1a546ee83ec8277 0x38440f689e08a4f 0x238430d45799122)) (q (w 0x28e42c585790312 0x1aec2ae813710c2 0x222c43b88910676 0x17cc0d082cb0276) (w 0x1f2433488030ad2 0x15e611380250f96 0x17b62f984ef10ed 0x17ee45689bf0ef5))) (q (q (w 0x17ec0c48527113d 0xcec35d86b709e6 0x4ec2bc887d1186 0x89c01285f30bda) (w 0x190451a413b8ad2 0x7b41948a1b0d6e 0x222c08b82ed12d2 0x15a411385f30596)) (q (w 0x45e027884f0276 0x291209dc66f0cc9 0x13c09d83291c76 0x89c2bb86e9022e) (w 0x19bc2778877004a 0x297408bc5f3022e 0x29e209dc1171372 0x2d1c3ff83e11a6a)))))))) (q (q (q (q (q (q (q (w 0x1adc2448533022e 0x4ec11586bb044e 0x67209dc04f0be6 0x45c09d89b909a6) (w 0xa140368ad4833b 0x107403981f300b6 0x23cc0a4830f09ba 0x38ec447882500ce)) (q (w 0x1ba44d2888b109e 0x15dc10789890de6 0x940278083044e 0x2184136825709e6) (w 0x25d202dc19d04ca 0x1f8c09d805b12da 0x45c09d85f30d12 0x1aec1158e9280b7))) (q (q (w 0x4ec2f9868900b6 0x1c3443b405b822e 0x1b65c7865a80cf 0x1adc320866911d2) (w 0x9402d88770676 0x4ec2f986890fc6 0xf140154073822e 0x29a42458825022a)) (q (w 0x89c445884f00e6 0x29546a68861009e 0x1a243f1806712ea 0x4ec08b89b900b6) (w 0x26e444b85f3004a 0x1b444b402b822e 0x1904012866911d2 0x1aec35b84890fc6)))) (q (q (q (w 0x17cc01583290ffe 0xba4199405b822e 0x1bc44588971236 0xac4534848b104a) (w 0x29546a6886100b6 0x85c34d89750fc6 0x1ffc0128083044e 0x1aec35b8489022e)) (q (w 0x16e2f9802b0652 0x14cc1f08a510c3d 0x89c02d86b70912 0xca43ff804f0d76) (w 0xae08b85f30056 0x14fa027c5df0cd9 0x3994167405b8832 0x344351406785a2))) (q (q (w 0x62c6e981b7093a 0xcfc01a81791dae 0x22243bd889080db 0x114c14c812280e7) (w 0x179c35680730892 0x222c01284f300da 0x2e7401a8dd90a42 0x14bc07381791a2a)) (q (w 0x377c4eb86d280db 0x1c00285e70792 0x2e7429780350a42 0x9b439f8dda8107) (w 0x3b6c1be861b1bba 0x2e740bc8f3b0106 0x3142968d1517e6 0x26a036c06d01ce))))) (q (q (q (q (w 0x3c7a02fc26d00be 0x1b402f81a304de 0x39c5ce8bf3006a 0x2b3c29681791a2a) (w 0xd40bc809880db 0x1b7a041cd1501ce 0x47c225875b175a 0x102c3b787810236)) (q (w 0xeac3eb80f900e6 0x377c4488889101e 0xe04012849d179a 0xe8400f80f280e7) (w 0x40c04dced70c2a 0x225c0398ef30216 0x21840d180c91bb2 0x13cc041826b04de))) (q (q (w 0x1b4290888b0a5e 0x3454073803500be 0x374a039c179159e 0x68c77982c10136) (w 0xd402f806d04de 0x5e404c8179159e 0x34545f980e7006a 0x2b3c296852f06c2)) (q (w 0x21ec14b81228107 0x124c0af81210aea 0x1f5c6ef87810f1e 0x32944e9826f0346) (w 0x20c24e8bcd0992 0x2fcc01a805f00e6 0x3454073888b06c2 0x1b401284f302f2)))) (q (q (q (w 0x2b3c29785210a5a 0x5ec29580e680db 0x1ce56788830886 0x214a041c6b3146d) (w 0x61c0ba40999062 0x113423b82b68137 0x3e61c581cc8193 0x19843a7845306e1)) (q (w 0xaec05882a48207 0x118a058c32102ae 0x3ccc435411788f6 0x4ee4ca86c28247) (w 0x8420a4cef5117d 0x1404718418784e2 0x62e44c888b109e 0x17820cec2a1112d))) (q (q (w 0x22620dbc55f0eae 0x140402641cd94de 0xb8435082fc83e7 0x89e143845312d2) (w 0x8ae5318997041d 0xfa138c5d10d71 0x97421a4285853e 0xa66204860e84bb)) (q (w 0x5560bc81551105 0x384a14fc0971119 0x2e400942a188d2 0xc3e1df840685a3) (w 0xb4418780b90541 0x945bf83e28543 0xc3e012818685a3 0x3441b183338892)))))) (q (q (q (q (q (w 0x6542a942a18542 0x19e422e43718862 0x2e40798a07027a 0xedc772437d8542) (w 0x621c5c40109c2 0xa944308019949e 0x6440cf8dc51522 0x15542d9868302f2)) (q (w 0x3a34218842f09ca 0x184c69a842912de 0xdf44ee84070772 0x7407780d1004a) (w 0x2e4079801f142e 0x4b4449437d8542 0x162c5bd848d0fb2 0x155423f80fd0d32))) (q (q (w 0x25bc09e842f0846 0x131c1c584090852 0x285c077802506fa 0xa8405c80f3003e) (w 0xa94661801886fb 0x162c34c869701fa 0xc07780d11472 0x66334880301e6)) (q (w 0x1a6434b8d431419 0x644308ca10717 0x7400180ef1a2a 0xfac012818901e6) (w 0x130420384e109ca 0x120450b868301de 0x281c233835d088e 0x3cc00f83b906fa)))) (q (q (q (w 0x16ba00cc2a10172 0xe2e001838b1b8a 0x27dc10981a10549 0x20042a243a19432) (w 0x1a5c07e8231159e 0x319c6f440fd8d32 0x63c0968f8f119a 0x28c417f810b02f2)) (q (w 0xe8407e858b0b5e 0x1f1407d838b10c2 0x1b9c4ab87d91006 0x8442468669041e) (w 0x120400c843316f6 0x94233868306ba 0x5c00e800301a2 0x281c204837d142e))) (q (q (w 0x101c27084e50746 0x7c1dc80ef0982 0x26e415080b901e6 0x3f642a88da8033) (w 0x4b6446892f112d 0x281c20480251a2a 0x6415080b901e6 0x73443b423186fa)) (q (w 0x129c09d8496839b 0xbfe46788b90277 0x55c19e84a701f5 0x300c7c58acf112e) (w 0x264c0bc810b05ca 0xa1c50c893081f7 0x23f42ae81ed0c6a 0x264c07d82ff0306))))) (q (q (q (q (w 0x1cdc4f187c5092e 0x19a4107879b0f02 0x117424682110aee 0x10cc48c847b0902) (w 0x34401280190462 0x285c00b80ef0892 0xe8c503840906fa 0x7c20384e109ca)) (q (w 0x6615080b901e6 0x102407dc0250259 0x21220c1c66f025b 0x5e40f384331986) (w 0x119c23d84810306 0x184c3378d35072e 0xee427284e10032 0xc0778a07080e))) (q (q (w 0x3cc00f8a17003a 0x661be82a10172 0x55408581910175 0x9e409f806503c2) (w 0x35cc12a8845044a 0x7400180d1004a 0x276c3bc4017802e 0x1b9c4dc801710c2)) (q (w 0x120424682110fb2 0xf2469a8a070812 0x7c001840706be 0x351c234846501e6) (w 0x3bc00c80b9194a 0x281a00bc0250542 0xa840798017088e 0x64232835f06ba)))) (q (q (q (w 0x4ec44b40178172 0x281c20489b9111a 0x151200ec0d11a2a 0x72032c82b1e46) (w 0x5c6528a5b0892 0x3cc00c84691a8e 0x1f1a00bc2a10172 0x137c27b811f0236)) (q (w 0x1e043c7849709b2 0xe8c00580d10422 0xa84079801f080e 0x223405c80250892) (w 0x3bc00b83711116 0x2e400c8ca51a8e 0x263444b40178542 0x36c47240199076))) (q (q (w 0x2a459f845a803b 0xda43ce818708da 0x1841f1804100f6 0x3be25f83f88177) (w 0x3642079c0250f95 0x42e1ae8515179a 0x154209dc51916f5 0x2f4c120413f8f62)) (q (w 0x54c5df870e82ab 0x47c0b941838386 0xcd473141e180ee 0x9454386fa83cf) (w 0x2fcc30f420f8b6a 0x8c628b8552844b 0x2e141de88a31b4d 0xa8615e82a48483))))))) (q (q (q (q (q (q (w 0xfca17fc4e30d75 0x397c24b4371896e 0x393c020897086fb 0x1cdc57f89b305aa) (w 0x604412438b8dfe 0xd8c36041819076 0x13742048edc8743 0x46c008875e8773)) (q (w 0xf8c0c384a50082 0x61e22986a300c2 0x164c2b883850cb1 0xf264ec8b8a878b) (w 0x17d21f0cbb50d49 0x2ecc3a843e384ca 0x1f7c26c84df0082 0x114c25584a11562))) (q (q (w 0x943e643f9804a 0x10a601288fe8803 0x12321a0c0250681 0x9432e4435804a) (w 0xf261e485e88887 0x111e57f810d016d 0x116e0d18e191ac9 0x1972231c76d1c09)) (q (w 0xfc60128a0f07e2 0x2f72214c4290a89 0x1dbc077446589a2 0xfca108c0250422) (w 0x9417043f3804a 0x940d7801c85c3 0x91e0128246803b 0x90a122c0250489)))) (q (q (q (w 0x941244243804a 0x5c601281708493 0x5ca0bac02502e9 0x940bb4173804a) (w 0xb4e01282d282ef 0xb52167c025059d 0x9403042d5804a 0x11a60128aa280c3)) (q (w 0x1e52236c025154d 0x945cb4477804a 0x124e0128668891b 0x2cd225bc0250ef5) (w 0x9459044bf804a 0x134e01287b48993 0x2ce2270c0251989 0x9446344e5804a))) (q (q (w 0xade01282b689df 0x2daa28cc0251c61 0x9447e4527804a 0x14be01287468a5b) (w 0x25ea299c0251215 0x94363453f804a 0x15e601288f88aef 0x1b122c9c0250d91)) (q (w 0x9468845af804a 0x178601289ea8bbf 0x1c8a0d5c0250355 0x946eb45e9804a) (w 0x17ce012880e8bdb 0x1e722fac0250cf9 0x941a145fb804a 0x180e0128a0a8687))))) (q (q (q (q (w 0xe4a30ac0250df5 0x9439a4393804a 0x181e01286068c47 0xbf2312c0250f65) (w 0x9441042fd804a 0x168e01285a28c67 0x255232ec0251315 0x9448d4665804a)) (q (w 0x5b6012816c8cd3 0x1f9a2f5c0250bd5 0x9432a467d804a 0xe4601283908cab) (w 0x9f2228c02508a1 0x943c9427d804a 0x88601282208d0b 0xd420f4c02503d1))) (q (q (w 0x944974351804a 0xd9601283648d13 0x62a13ac02504e9 0x94510418b804a) (w 0x9c601282708d2b 0x2932350c0250d45 0x941a446a3804a 0x1a9e0128a3a8693)) (q (w 0x1ae2115c0250455 0x9433146b3804a 0x676012819c8cc7 0x89a033c02500cd) (w 0x9404d4227804a 0x32601280c88137 0x78205dc0250175 0x941b841e1804a)))) (q (q (q (w 0xe2e012838a86e3 0x61a091c0250245 0x43445d4025804a 0x1ae67788ea2830f) (w 0x213a262c8ed0989 0x13c2361c8771222 0x384c1df80070696 0x30e06188828d8b)) (q (w 0x19dc36246c79a2a 0x21dc4b488648d8b 0x161c521838c8d93 0xefc00186d3080e) (w 0x39466e8afe8b0f 0x1bee072830e8de7 0x182386c6f500c1 0xc369472381ca))) (q (q (w 0x4bc04f4733877e 0x1cfe14482d48e6b 0x208c0bf843110f5 0x5741a7806f109a) (w 0x4bc2018135021a 0x2194072858710c2 0x5fe36280ed077e 0x5fe0bf873501d9)) (q (w 0x24aa1a7cd350e65 0x1bcc52388631446 0x28b44c884490d06 0x4342c38861000e) (w 0x5fc203836311c6 0x4d41a786c5077e 0xcbc495434f81da 0x291c425886310ea)))))) (q (q (q (q (q (w 0x161c1a7848310c2 0x5fc09a812f021a 0x1d4a076c6c501da 0x1ccc20380ed0b02) (w 0x39c400440ed877e 0x1dc36f417f81da 0xd3e2d788d6865f 0x38442dd821d1a45)) (q (w 0x242407943bf8756 0x18ac0d445819bd2 0x36c33282150fae 0xf5472f40db85d6) (w 0xfc403041a98706 0xfc653e855685d7 0x223c44980711049 0x1f5c3b7888900e3))) (q (q (w 0x94c5fb80908b0f 0x22643218eaa8123 0x1ff42fc888f112e 0x19dc70985f9886a) (w 0xbdc15f82c31542 0x352c04882e505ea 0xafe0e180050006 0xcb403b82ef13f5)) (q (w 0x270c41d830d17de 0x21dc44481cb1132 0x1f5c3c089bb0dd2 0x171c1d185f9112e) (w 0x1f3c1dd8aa10bfa 0x384c13d8a1f0572 0x19dc17186711456 0x7b40058de5057e)))) (q (q (q (w 0x2441ba82a904aa 0x1448e80031a96 0x27e215fc1c304a6 0xdec011808d0052) (w 0xdd4009894f06b6 0x140018d4b0122 0x28ac338867704a6 0x23615f81c3123a)) (q (w 0x1b3422989171c85 0x1e043c7836311a6 0x10d43eb80230fb2 0x13cc4ba85cf005a) (w 0x234245894d0d6e 0x19c47098a1f0572 0xdd40cf825705c6 0x140018d4b0122))) (q (q (w 0x247415f867704a6 0x201c43b402d8386 0x268429587d70f1e 0x384c2fc85370d36) (w 0xb417282f505ee 0xc6a580910cee 0xb600281c3123a 0x23621786170249)) (q (w 0x3dbc1ce838f0045 0x2b8c4c041258ab2 0x15a4046812502f2 0x384c33882530cee) (w 0xae60e1802d123a 0x2bec52585c514f1 0xe544418980857f 0x23415f8ae30572))))) (q (q (q (q (w 0x19dc33882530ad2 0x954016891d1c26 0x14545c5408d8386 0x29e41cd861a84a7) (w 0xae62a88a3f0b8a 0x9ec17e8a05112d 0xbd434082e30892 0xdec011803d072a)) (q (w 0x67c12a82b90876 0x39e4338867715c6 0x352c048808d04a6 0x70c48e80050006) (w 0xc201ec02d1c26 0xbd456182e30576 0x65c09240318386 0x19fc54085170062))) (q (q (w 0x19c4046872f007a 0x2440168ae31c26 0xc48e8d4b000a 0x3fc412402d8386) (w 0x17ec2f6884f093a 0x222433b888f159a 0x1400188770026 0xda45f78f088063)) (q (w 0x1bfc018403d80a2 0x247401680d11376 0x72c00c40318386 0x5ec21e89370cee) (w 0x34401881790302 0x6601680eb003e 0x302016c3af18a9 0x13cc1704031822e)))) (q (q (q (w 0x2462e88392811b 0x3132060c2210d65 0x14e417040eb89ae 0x45e0b1816118c2) (w 0x1f5a092c1a509dd 0x17c212ac3691382 0x10a215cc33f173a 0x1dbc20583f707a2)) (q (w 0x34c36e42bb8fae 0x1ec1b683fa81a7 0x222c0908876857f 0xe1436886608587) (w 0x13541fa83f70022 0x17d2177c1e10236 0x26444c42f589f2 0xbde71188608133))) (q (q (w 0x196217ac2f51119 0x98c430433f8c86 0xdb6135886084c7 0x19b21bdc4f30a31) (w 0x182c0cd853b043e 0x2f7c32787590c12 0x1a74304421f8c9a 0x196410f841b0be6)) (q (w 0x1f643fe82e905ce 0xbc421a8579132e 0x1d8c1da421f894e 0x13c1ac43938dae) (w 0xbcc37e873b065a 0xac415a8674809f 0x127c3cc404f809e 0xb521acc44d0c92))))))))) (q (q (q (q (q (q (q (q (w 0x1ec5bc439b84f6 0x1cdc7c682d4873b 0x46c45d43b59376 0x3c00884ee8777) (w 0x11c024861487eb 0x14ee14382d489ab 0x15e60ea81d10485 0x2182132c26510c1)) (q (w 0x353c43041ff83fe 0x76e0ed88608b8b 0x17b616182e11115 0x218227dc4fb07e5) (w 0x2dc4304447888e 0x22242fd888e816f 0x1b7c6fb80f88bf3 0x13540b940f9961a))) (q (q (w 0x1041ea837c8bfb 0xfcc3c083830022 0x1f5c3ee88bb00c2 0x5b6350816d1156) (w 0x441f981a90885 0x125c45d80610082 0x1f740d4c7d70f02 0x22740d4849886fb)) (q (w 0x6a63eb85fb0f02 0x6a444f82eb116d 0x185e0088cda8353 0x1e0463183830205) (w 0x40e3eb83f30886 0x9521c1c4b910c1 0x14c03b81730092 0x25645d9840f17ba)))) (q (q (q (w 0x110c07186ff12fa 0x26ec24980f307e6 0x2182207c3690bf6 0x114c43c462b9ace) (w 0x1936318862f050e 0x572327c8eb1155 0x1c4c36a8077023a 0x300c16a82e9036a)) (q (w 0x19964dd8737050e 0x79a336c97d1ce9 0x39429d41e78252 0xda45d987648a77) (w 0x20b233acd810826 0x180233fc86d1dee 0x40c0128533151e 0x39420788668d03))) (q (q (w 0x22b41f38024881f 0x227c2d788c48d3b 0x1b163ac8e508d6f 0x2fbc1d78b951a19) (w 0x2c7420986751766 0x14a1d7cd8106d2 0x106c22146cd922a 0x6a420786b68887)) (q (w 0x21d46238886881f 0x39402846b7916a 0x1a0452486688dab 0x1e3c435886312fe) (w 0x9432746818fae 0x1b9c34080e515fe 0x2bfc2e0464f8fae 0x21b429f88728b83))))) (q (q (q (q (w 0x1b5e2c6821e8d03 0x104c30347139126 0x89613582248e67 0x229a080c1990201) (w 0x229a39acd811066 0x137239dc8c90176 0x9cc3a3c42907de 0x1b9c0b9888d1116)) (q (w 0x2b3c17887d7134a 0x2b8c210474f92be 0x23404a8a668843 0x6da046c5e71306) (w 0x226417a83510296 0x137c44883a5011a 0x225c229812112c2 0x17fc2b6888b10ee))) (q (q (w 0xbc44d289630e9e 0xadc7528898811b 0x1b7c3d6855f06a2 0xf3407184f31122) (w 0xd941c8891712c2 0x15b443b889708a6 0x1e0437382f1134a 0x222c04688610fae)) (q (w 0x122c06b408d9a6a 0xd3433b88651302 0x6de43b808d07d6 0x11040e6893f0ee5) (w 0x2604364816901ae 0x7a4430867710ca 0x21dc09081b7069a 0x23429b83eb0bfe)))) (q (q (q (w 0x13cc24e815e836f 0x155c2ac89a50f02 0x1b1c22082f10fae 0x34d404681b702f2) (w 0x15b4327408d9116 0xbd61d08404836f 0x10bc09f849d10ca 0x23433b8889036e)) (q (w 0x21341fe8db0827f 0x21945c48d13188e 0x222432784530d6e 0x1f5c4d286e70f02) (w 0x15b409f867705e2 0x3afc394413f811a 0x222c09f8d34836f 0x172c61e89c4827f))) (q (q (w 0x222c1618877112e 0x1b1c04688890866 0x23609f867710ca 0x4fe1358ed50afd) (w 0x4fa046c08d1a69 0x64c65b413f8866 0x19dc37a457f8a56 0x193e43b888b069a)) (q (w 0x104c08b84f501dd 0x105c06480ee822f 0x1c0c3d5818d0abe 0xe4407180010dba) (w 0x45c22983cd00fa 0x1e3c4dd86ff06ca 0x63eb876f0f02 0x219407286a70cc9)))))) (q (q (q (q (q (w 0xd940ee80010cee 0x17b437f87810f1e 0x168c2da89bb0fae 0x21dc161856d1112) (w 0xcc40a0888b08a6 0x129c35040018c9e 0x89c44c40c9911a 0x3246d4818112e6)) (q (w 0x3942e589c50746 0x5e4000867710ca 0x21dc44b88930c9e 0x34d4046888b0586) (w 0x102c28385448003 0x240423f8cca811b 0x14740318af706c2 0x2de404686008193))) (q (q (w 0x10d445d807b0f36 0xdf2077c06105d6 0x19dc43284a701ca 0x3ea08bc88d112e) (w 0x25bc61a42eb88f2 0x1e2c44c437d9502 0xadc06c86431076 0x545bc87ad0abe)) (q (w 0xe8c1fb8e4b0812 0x1dbc27584ed0892 0x1b0c3eb810d0a2e 0x15b469087a303d2) (w 0x21dc08b80010b6a 0x1d2206cc889112e 0x145c28a8941039a 0xe4629b84cf09e6)))) (q (q (q (w 0x19921e6c48b1049 0x22ec030811900f6 0x36433b886501ca 0x222444b88770ada) (w 0x39416840d99a6a 0xdf4656801310ca 0x45c06c83bd01da 0x128459b40d98002)) (q (w 0x13ac224830f092e 0xd24086811d0232 0x45e3eb87810dce 0x45c086840d1245) (w 0x1f5c3b786e70692 0xdcc21683fe85a3 0x6e014801a86fb 0x23ec0bf86f9002e))) (q (q (w 0x105e1de837d019e 0x10b60bc8ec50d8d 0x241c068844d092d 0x17cc0e488090f02) (w 0x7040d180590fae 0x70632184a7091a 0x1642f98809120d 0xa1c1ac80598c86)) (q (w 0x17c0e0886501ca 0xd444c8893087e 0x33c290848d0702 0x3454073817909e6) (w 0x706444888d094e 0xd541ab850700b1 0x25479081a280b3 0x45c33243579716))))) (q (q (q (q (w 0xbf402c836b08ae 0xa1c07284a70d82 0x21941ab88990c86 0x34542b685ff0cee) (w 0xcc40e08889111a 0x16d406c8877112e 0x6c00440598002 0x1be465684e70037)) (q (w 0xb441fb80d10746 0x345407381791a42 0x45e44487d70ede 0x344c1b584570cc9) (w 0x19dc43280e50d82 0x11e43eb8781022e 0x7046be80591126 0x42da856d1112))) (q (q (w 0x2234253833110ee 0x420b80d9112e 0x3454073833102f2 0xb64689405981b2) (w 0x16602c8d34822f 0x3941438e8f1085 0x21dc0bc867710ca 0x36439783310a2e)) (q (w 0x16669a80590002 0x235206cc0e501dd 0x20ca077c8330e6a 0x129c68941c189e6) (w 0xb4628e8ab50892 0x2b7c3ad84b109b5 0x74c03342d9811a 0x1c54370865b19d2)))) (q (q (q (w 0x190c49481ad05b2 0x7041684067850e 0x22643eb87810002 0x1b8c33b886500ce) (w 0x1e6c3fe88090926 0x225c4488889086a 0xbac2b6805910ee 0x43404c4067911a)) (q (w 0xdac3328a1d035a 0x344c360844908ae 0x1f5c3c0828701ca 0x222403384a71a72) (w 0x21dc44b8891111a 0x19e02c80010ada 0x117c5088cc70809 0xbd204cc12b144e))) (q (q (w 0x19c07d84a70812 0x706432888d112e 0x6b443042d18cee 0x2641438899027e) (w 0x2774004867710ca 0x5e45678d150866 0x403380ed05a2 0x26602c889110ee)) (q (w 0x190440285211521 0x162c10f86591132 0x14ec56781a50b12 0x19dc43281c10742) (w 0x10d425387370ffa 0x223404c88931376 0x15ac0338877112e 0x5d2033c0590002))))))) (q (q (q (q (q (q (w 0x434312409981c2 0x19c69a41ad9176 0x1841ce88ba80cf 0x38406e86de8383) (w 0x2a347c041c18382 0x87e28a8425090a 0xb462168d891501 0x374451f812f0f3d)) (q (w 0x4be28b85570aaa 0x11245878bc11a25 0x210a175c51d156a 0x213c1ca835781ae) (w 0xa1c17588991f0e 0x21dc03380010722 0x10d44048865112e 0x278c37187d70f02))) (q (q (w 0x1644dd86e90926 0x65441242eb8cee 0x44c60884c91076 0xbae1758d34873b) (w 0xbea1fbc35710c9 0x266412f42fb873a 0x1c94285860f07a2 0x1b8438387970822)) (q (w 0xcb42378b0f05d2 0x2e947c38a090656 0x22640ce827d0ba2 0xa1c1fb82fb043e) (w 0x19c29b8001099e 0x2224448889710ee 0x10d440487d910ca 0x1b8c3eb876f0dce)))) (q (q (q (w 0x26ec374849313c6 0xbac449867700b2 0x2b34427425f9a6a 0xfdc07286e707fa) (w 0xa1c12f80670fae 0x34d433b886510ee 0x3c184815c84bf 0x1c441e881b50b7e)) (q (w 0x1e5c29d86d90a16 0x1b8437182e908de 0x8542bb82fd0f92 0x1744195832d0926) (w 0x504321827d1c92 0x2264449819d050e 0x21dc44b88910662 0x133c2b6821f05a2))) (q (q (w 0x19c29b80590002 0x97c43280e502f2 0x32dc0c040018cee 0x34d2033c17907fa) (w 0x19f402a40018002 0x19a400686150b76 0x16ec58483d9069a 0x97e224830a836b)) (q (w 0x360456f84b10bc5 0x1a2213ec4130b5e 0x241a168cda70812 0x1a8c23b84b1096a) (w 0xbae21a880909f2 0xbee0f885d90b79 0x10ec5d484050459 0x179c63786bb0216))))) (q (q (q (q (w 0x1e14445410b8416 0x13cc4128b090d2a 0x18c63786bb02d2 0x252c1d185e70bfe) (w 0x213c1348f3e8417 0x43416181130192 0x7b410583291256 0x15a44e68a1b1656)) (q (w 0x43eb878f10ee 0x1acc18484688417 0x8b411187d4845b 0x21dc41d8371177a) (w 0x1f143eb86e7112e 0x124c40189a705e2 0x8b61588001111e 0x86c45d8ecb1c05))) (q (q (w 0x16ec359804b0612 0xac42498803134e 0x130c1ec852684d3 0x3d413482230faa) (w 0x225c43b82b1045a 0x200c4d382f10f8a 0x8b6000888f0926 0x83c0868be50585)) (q (w 0x21840fa88f10617 0x22941b884f3050a 0x225c43b80011076 0x1e6c419432b9122) (w 0x13b41614371886a 0x24cc01f439d821a 0xdc4279839d0d92 0x367c2dd88610746)))) (q (q (q (w 0xb9417887c510ee 0x52a1fbc891150e 0xc2e43b821d0616 0x1f5432382810299) (w 0xdc42798bbd0616 0x269c116832b07ee 0x21dc1058a871122 0x17fc44c888f112e)) (q (w 0x26ec37484931006 0x8b600082f10f8a 0xb0c129824f0191 0x42c194892b021a) (w 0x286c595894b03da 0x21dc0008569139a 0x66c06a80d28217 0x12c184821b1176))) (q (q (w 0x269c2dd86b304d2 0x34e15884931006 0x2c2406ac9410d75 0x88c3ea83d907a6) (w 0xca415880d30b9e 0x1f143eb878f1132 0x124c40189a705e2 0xb0c28a839c849f)) (q (w 0x28c140831084a7 0x20c2134c8bb0e82 0x434161825304be 0x269c12782690623) (w 0x22340858a871122 0x22644478877045a 0x124c4f188030bfe 0x8b600082f10f8a)))))) (q (q (q (q (q (w 0x42e105810b1119 0x66c2ca84a70cad 0x3432380a50dba 0x22ec0b9814d0c6a) (w 0x12c184821b060a 0x223c43b85bb0d66 0x1f5c37384350ffa 0xbc43e2849313c6)) (q (w 0x2dc2025c891150e 0x130c1c48c950962 0x368c105c42907e6 0xca402585cf0446) (w 0xbc43e288990bfe 0x1b22025c891150e 0xdc4279839d050a 0x367c2dd88610746))) (q (q (w 0x2a1c17887c510ee 0x1484427424f9122 0x52c18582c30226 0x11ac352414b90ee) (w 0x21dc09081130a1a 0x152142c4f31132 0x1d040b9800d0516 0x1ddc14288bb1256)) (q (w 0x82c5de85e50fa6 0x12c12785cf0296 0x1b9c2ff889710ee 0x1f144dd86e90fae) (w 0x4543822d05e2 0x12e44c810b1122 0x2bec550865d1111 0xe8c182814d0c82)))) (q (q (q (w 0x1f1444785bb0d66 0xca44488a8705e2 0x35606a889880ab 0xe8c2dc8afb0109) (w 0x173c06a84cf036a 0x17fc43b832900aa 0xbc43e287d70f1e 0x42c4488001150e)) (q (w 0x156025888d1132 0x124c4f1831110ed 0x16020a5c2f10f8a 0x21840f6859519a2) (w 0x52c478892b04d2 0x2244025888d00aa 0x225c43b810b150e 0x12e44c8001111e))) (q (q (w 0xf941b1812d0809 0x22242498803112e 0x4346f582c280ab 0xb0c25481e28217) (w 0xe8c1de81ed1116 0x1e3c43b85c70b92 0x3c040b9414b8fae 0x10141b1810b138e)) (q (w 0x173c6c186090812 0x9f444480550296 0x224c2c68569111a 0x1f643cd888f112e) (w 0x200c3eb86e7086a 0x16d4000804b0926 0xd8c20281ca80ab 0x5ca0dac4090002))))) (q (q (q (q (w 0x95c3eb86e71dfe 0x5bc444420b834a 0x94c42783bd1676 0x271c10582c30226) (w 0x360c3048409036a 0x225c449858d10ee 0x200c21a87d9111e 0x154000804b0926)) (q (w 0x11fc352416f9132 0xb0c41885150d6a 0x2d341d941b5821a 0xe04227804507a6) (w 0x13cc4ba85e11612 0x1e3c44c80d50d76 0x3562e785370fae 0xca449581ed0b91))) (q (q (w 0x22ec0b9800d01aa 0x1540b785cf036a 0x226443b85690b6a 0x15600087d70dce) (w 0x1484513825f0739 0x4341618113109e 0x1f1424989e310ee 0x189c10740d585e2)) (q (w 0x7b40fa8a7682df 0x6941b181cb02de 0x124c401858d0ae6 0x224443b888f150e) (w 0x200c02a8a8707ca 0x225c02588930926 0xdec275404b8002 0xadc3188449060e)))) (q (q (q (w 0x43424989e30c86 0x13cc18387ae80ab 0x43432185f50ce6 0x2c04b886482df) (w 0x222416c86df0382 0x1540b785cf0296 0x21dc2b4811d0232 0x20243cd804b112e)) (q (w 0x424989e3086a 0x222419784da80ab 0xadc05282d1094e 0x3421a879b0c86) (w 0x206c25386588233 0x24e42838503065a 0x190c43b85f50ce6 0x47621a88090ffa))) (q (q (w 0xb6403b828b0dbd 0x52c0f6888903c6 0x46408e85cf0b92 0x15445d8173001a) (w 0x21dc2b482eb1116 0x225c0258643111e 0x1f5c37384350f36 0x1562ff85b50002)) (q (w 0x64422481dd1075 0xe444a2884f09d6 0x21dc08682c30226 0x1e0421a8809112e) (w 0x11a441d41198fae 0x222c357884f072a 0x1e3c21a880910ee 0x1f5c37389bb0dd2)))))))) (q (q (q (q (q (q (w 0x187c0e68a3c8297 0x2094220826b1d8e 0x222469084c910c2 0xe4473c81730d36) (w 0x15444681190296 0x202444b804b0c86 0x1563eb86e7086a 0x224c21a87fd104d)) (q (w 0x12c3218001111e 0x20347014119912e 0x20ec1438281127e 0x177422482b31412) (w 0x213c0b784eb0bb6 0x43416181130722 0x1ff43ec864310ee 0x124c4f184351012))) (q (q (w 0x26020a5c88d093a 0x41408480cb1a02 0x222c357884f127e 0x1e3c21a880910ee) (w 0x1f5c44689bb0dd2 0x22065c8bb01a2 0xa421b81a3018e 0x4242a982010066)) (q (w 0x20940a98195020a 0x222469084c910c2 0x108c6d3403382e6 0x32c1c88033170a) (w 0x22ec06880f71076 0xb9408c888d0296 0x224c0a28eab093a 0x1a6c447856900aa)))) (q (q (q (w 0x1ff444b804b0c86 0x1f5c37384351012 0x140c40d40338002 0x175c25385430cb2) (w 0x1ff43cd888f023a 0x10d440486431252 0x16da02ac8770502 0x44c183851908de)) (q (w 0xd4444540c78242 0x388c6fc89ec8197 0x21844128f1704d6 0x5cc4448d210992) (w 0x223434d80cb0406 0x224451a8055018e 0x124c40187fd078a 0x53454382b7111e))) (q (q (w 0x10d440486430066 0x1b9c43b88970096 0x34a02ac0010fae 0x224c0ce8eab0ba2) (w 0xcc543889100aa 0x10d417887fd0f8a 0x1a6c000888f10ee 0xce44b804b0c86)) (q (w 0x12e20982ef1b01 0x21c202ac7ed06c1 0x2182063c4a70d02 0x39440c40cb844a) (w 0x3de739886081a7 0x10bc67d87f315f5 0xf3c0248392820b 0x4260718d0d07f6))))) (q (q (q (q (w 0xd3408cce130de9 0x47601988771116 0x19a43eb878f0e8d 0x2bfc16b414b9112) (w 0x129c08c81ac82a7 0x5be019811d112e 0x44c2758517109d 0x46405d4191821a)) (q (w 0x2ee267888f1112 0x20ec1db893f00a9 0x117428b81dd09da 0x44c0c8884f0892) (w 0x2ec0a9888d021a 0x1f5c373878102de 0xcc43b8897023a 0x38c1fc40338002))) (q (q (w 0x134c1b4836500a2 0x1e3c3c0876f0dce 0x1bbc36340558fae 0x17ec2558aa48177) (w 0x9540b1807b00ee 0x12ac5ed411389be 0x44c2688bdd061e 0x1e041b284ff09fa)) (q (w 0xda43eb878f0dce 0xe943d286508233 0x1ff42f084dd0896 0x1eac3eb878f086a) (w 0x119208ec75d0fea 0x4745d981130f4a 0x1e3c3c0876f0f56 0x44a08ec3690fae)))) (q (q (q (w 0xda46cb83ab1766 0xd541ea85e282a7 0x6564a3850e82df 0x6d62e983d50c11) (w 0x5dc552800f138d 0x73624884ab091e 0x58c07180f91a19 0x1dbc0a985fb075a)) (q (w 0x124c40187d70f1e 0xe8c54280f988aa 0x13cc24e85e109ba 0x1b1c2208ec70ab2) (w 0x1f5c3c7809f02f2 0x54c08e856283c7 0x4763eb878f0ede 0x1f841d681cd01f1))) (q (q (w 0x163437384350fb2 0x13742f084931006 0x139a0e6c7d70f1e 0x12742248231127a) (w 0x80e28b84990936 0x8c4273849d0b85 0x343412a84090746 0x5e41b4820302c6)) (q (w 0x145c3eb87810ede 0x7943548bf28407 0x3e408941e58bce 0x129c02a875517ba) (w 0x1e3c3c084350f36 0x22c04b40f98fae 0xee42f94113911a 0x10cc0b486208417)))))) (q (q (q (q (q (w 0x163403a889310c2 0x13dc40b8e070b16 0xdbc225820b09f2 0x1b04689836306ce) (w 0x2194072866d02ba 0x1e3c07c88890226 0x1f5c24987fd0f02 0x223c44582c3086a)) (q (w 0x22342538d150002 0x7aa07cc033112e 0x6fc60384871892 0x68c017826f05f2) (w 0x11e4014805f0392 0x219468680970812 0x1b043b780d102c6 0x223c0bc87d70bf6))) (q (q (w 0x22342538d1501ce 0xbe0e58889112e 0x2544c381e50345 0xbc198405f8a42) (w 0x218204ac0330002 0x14ec0d281af059a 0x2194076888f10ee 0xd8c00080330226)) (q (w 0x16c0da889082c7 0x11c4290881711f6 0x1c4c2c681451132 0x11240b181651126) (w 0x1b8c1b183671a26 0x1e6c3ec87fd0f02 0x10d43eb84930d82 0x129c68a888f0662)))) (q (q (q (w 0x219407c8897111a 0x401980950226 0x47408c81cc80b7 0x200c44983e50b1a) (w 0xb0c02a849303c6 0x16c44788971116 0x401981cb1112 0x254101888e812b)) (q (w 0xcc19880011112 0xff40c0400180b6 0x16c0008331012b 0x13cc65b40f98066) (w 0x100c1d184dd0233 0x40bc80f90862 0x16c16187d70f1e 0x19a07cc0331116))) (q (q (w 0x16c00080f90a2e 0x19bc000c0330662 0x16e072816c8067 0x3e643c86a3110d) (w 0x68a04cc07b0131 0x3b0a08ec4b907c6 0x1ad20a2c5e7063a 0x19042248a911826)) (q (w 0x27a20b1c6310c6a 0x6b20b4c5470786 0x148403941b5894e 0x20740598398837f) (w 0x39ac1be8a5f153e 0x5e4067812b06e6 0x14ea059c0b5077a 0x32ac65340b5835e))))) (q (q (q (w 0x444e3412b880e 0x200c07081b300c2 0x5bc21441c98926 0x264c340416f8832) (w 0x78e25a8442839b 0xb520f2c4331285 0x7ae24986e31bea 0x1e4144827f13f9)) (q (w 0x124c371806105aa 0xb544b882d28407 0x82e02081af00f2 0x11c10c86dd1391) (w 0x3840b3871f083a 0x1f640b7422581ba 0x12468d416f886a 0x5d203bc07702e6))) (q (w 0x1bfc39b81710416 0x82e1108a1282eb 0xd3a110c4a70b5d 0x26140a484a702d2) (w 0x82c6cf40ef81de 0x293 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2031802),(9,113811735593098),(11,14161666199),(12,1058469619772547207),(13,527426233476203905599208038538),(14,11437526317883374034969),(16,8634058125025498710151),(18,34760380886610822390087702),(19,8671005645374336917638),(21,139104395567159),(22,13355924648407215857675),(23,9150621011633360838689),(24,539807447921874420545266802803),(25,1892538),(28,4381495706021261461097490666356870),(29,1139547611097399503),(30,6936868841790661624317707458625551),(31,1035928528602734689),(37,58492806847479776270408966350062223387),(38,1558308699163549722),(39,63140865398117378243453527212329074712),(40,12618090917005437296662),(41,4243124977508542398470),(42,544998783743385679),(44,136355214319802),(45,8265123192968470519840),(46,8265132239754171080737),(47,76473450479735142796632178),(48,2147663886),(49,1139543212648005808),(50,871585958248666644077842006032),(51,1013430876330237985),(52,9187564030580252598417),(54,1139543211910078497),(56,1504334232373297231),(57,139103053250593),(59,100955857984391787460165643),(63,72845861093901949281116299),(65,76473302833720013427794067),(66,109416273159295822887477290),(67,132505043869767),(68,76171514199766512984260811),(69,1008920128266493985),(70,12987070831176561827872),(71,3800398617788012560401),(72,4612194984015260409898),(74,1013423726149107745),(75,1117019163707097185),(76,1288072927828508679),(77,396361849333006350),(79,10469916705),(86,534854176828936409132123234440),(88,544750443698991235197847158899),(89,4766938252864292741016549237874721),(90,11437499296285878313007),(91,129205166882862),(93,1085491219147202593),(94,9150666050926625734753),(96,307043890308155370335036063782),(97,132506251821089),(99,41210936217144697232324686803599015968),(100,626472622171607635956560248947),(101,1085497266796634158),(102,1612416773058781282),(103,121510733349021),(105,12618117938603604172855),(106,9334890234056824078363),(107,10200997911),(108,4612122911025912012832),(109,544998782736457753),(115,15033630753),(117,111832242766699426004688923),(118,14698537099),(119,7140032177227444083076548151484448),(120,13577312604388663763017),(121,424),(123,100617126207534),(124,76170370253860637745037344),(125,136354474885152),(126,1135043460572610649),(127,123709554925713),(128,4543715363933071692003986176606342),(129,34760380886610823061553184),(130,76171477306278366437712079),(131,13893034119),(132,55497419014481076609429379425966899214),(133,129206509322267),(135,224852074258438),(136,990912328102273181),(137,9150621011633428160545),(139,5906251831),(140,1013423726350442589),(142,9187564032779745657007),(145,76170591596771825752129568),(146,752164366870962246),(147,27202970889757340920266758),(149,8486434630092149088426),(150,136354475941920),(151,70730462468690554849042547),(155,132503701938349),(157,626472924366164547869290889416),(158,123709286916303),(159,5111763977948954719380881364197521),(161,114852565094406978030247963),(162,76473745654670720167706769),(164,4036922185888840249218562394648995687376961574),(165,62263258792884899607216154),(166,1053968764427460658),(167,623989789920938291659305222299),(169,7018540703383674711204482638946330),(170,71031328720404924974973062),(173,1139543211977146528),(174,30238314774542),(175,104584701487576381735501857),(177,7505118023555179703296150748282930),(178,132505044304017),(181,9335174032310597853400),(182,8265123192968470331414),(183,2515318406498379772376978928803872),(184,157232310468630),(185,157232310468622),(186,1072090532207288853196399968278),(187,157231907782670),(189,10470228001),(190,1085491219952566425),(191,1058466873409659014),(192,10201727009),(193,71032730817071915745009831),(194,1585329197751664657),(195,10402136086),(196,1139547611097399374),(197,9298140883638408863804),(200,1013430326774947867),(202,37480242601796606584487964),(205,222104838832168),(206,9298276037814301646908),(212,8486511193478528237590),(213,11437526317883373985814),(214,986341650613927958),(218,986354845357441046),(219,168778189127695),(223,139103053766689),(224,15089792469104259760138),(226,824254950284402785),(228,4464621029224144437255),(229,15436726343),(230,41210733378193380244164358285149257760),(237,129205167005742),(238,188024609194009),(240,1288079526508888075),(241,544997683828957216),(242,8892262988718240293009),(243,102816485187731),(244,43433863675930),(245,792729745376034838),(249,12765709912188456771610),(252,9335169526510873321587),(255,102815948431406),(256,129204361732241),(257,2332742040212813377453618920423446),(258,1085496717980688557),(260,842266599142613106),(262,1053968764359983142),(263,1035891143395065898),(264,3357685767769604374542),(266,30790016974870),(271,9335106467319594090611),(272,544997683829006368),(274,32040334510305875408936983),(275,4612203982416274448410),(276,1139534413333717165),(277,563012083009683516),(282,9150670556178675261608),(283,8892389092256384262289),(288,9298240006267967594703),(289,1360113478899417126),(290,1360113478899417102),(291,1360113478899384334),(292,1360112928808026126),(294,96768433111086),(296,1085497817961980074),(298,56630151036942),(302,508963386433069073),(304,4132304886632550826000),(305,98967925956654),(306,132503030833198),(312,4612203994514123972650),(313,119857237205085),(314,4612231017211802509372),(315,128650578813027),(321,896306371617738378730550288463),(329,69520835082761398435569738),(331,102816485367922),(332,1657439569421631536),(334,102816619585650),(335,1117019166458962054),(336,9335043393282626437235),(337,132503232192558),(338,819754100241612915),(339,1035930730847658123),(347,63779392733266),(348,1139543210299138205),(349,436892599731879950),(350,139102986346675),(351,1504258905692782599),(352,7969808679346279465096),(353,14631256091),(359,1396146674501828646),(361,1396146674501730326),(362,1396146124410372118),(365,1053962173464789063),(367,111230030490288337657126959),(368,63228093358106),(374,517946396431958042),(376,416),(378,114363101544503),(379,132502560841774),(381,13356005718149585920045),(382,63779392602162),(383,9335115471219240435867),(384,1116996623853338792),(390,1414163272303001642),(391,5503500310),(393,13892812833),(408,12483526689),(409,14160543766),(412,132506923425997),(415,13872514559911175979096),(416,57181517660198),(417,563013182521303119),(418,103912171069467),(420,1288072927291588630),(421,126457729998987),(424,563016481593114715),(425,1035941176207073322),(427,1116992773347008562),(428,4612203985716554121238),(434,12766687287315840753683),(438,132503030603822),(442,131953543487632),(443,8560329705973458714759),(446,1040445326933696657),(449,1121528812326428718),(453,1072090530547068366416802660358),(454,120410416431258),(458,132506251927705),(461,1396214294466838550),(464,13355384887),(471,3925396716716939097658544245706516263925776416),(472,9298240006267967348906),(474,70729023424457031457062934),(477,50029926727699),(479,60149737269758787654810196241998233606),(480,1058470171138973835),(482,113652235457531251960594505),(484,9335137998015014060238),(486,139103321661456),(494,70730646945145091490701512),(496,626472621396740794924316057715),(498,13208949747138566045766),(499,126456051843095),(500,5903665253400881897533),(502,1085495068377948360),(504,123709018464416),(505,53332488683552),(506,517972787932028935),(510,123708950945945),(512,369),(519,4868347825001918953369756634906656),(520,1837530776011939919),(526,463901001410535438),(528,74962293074588278482468879),(531,950359589014364275),(533,12987016787981905428497),(538,413),(539,123709286916241),(540,1932094823784398922),(542,1121520013012082833),(546,1080981022584717456),(547,10552596058882324152352),(552,31133418933297999916482566),(557,9334894775044209459368),(558,120410819158130),(560,120410684416114),(561,43985767284783),(563,116562393710707),(566,563016481593032760),(572,131955220553809),(574,70730241049186286936604787),(577,3691249690),(581,139103321661585),(585,420),(586,12618608887593540714578),(593,1139534415279685789),(598,127005338452103),(601,1008903635055484961),(603,481935743771099215),(605,9335174029561348718773),(606,1121525514932789455),(607,1842129479904903178),(608,136903761952921),(610,1085496718316134573),(612,1288072926284955665),(613,12987070844371908952093),(614,9335137998015013806255),(618,58830448975883),(624,1288079523354746894),(626,563012083009781840),(631,517972787932479526),(632,986399379404505203),(637,436899197539844125),(642,129205167022126),(652,563016481593065532),(653,1062978719843835950),(654,9335169526510470668403),(660,121505699479585),(662,517972787932512298),(663,26391433527334),(664,1121528813467689120),(665,436899196801646618),(669,1396179110363324454),(671,307045703955184262902547415072),(672,132506654728361),(677,616564265563687257995042103411),(679,8633923006042299809964),(688,8670987648569691291822),(690,134704470073458),(692,15436898419),(693,15705333875),(695,9335137985368885264541),(698,139104664068210),(700,1360118426701742121),(703,1139534414675681425),(706,124807925784691),(707,131956832059536),(713,563003285641101341),(715,842271545871089778),(716,1013430325232271517),(718,891425031574052344718489354278),(719,1504313881341321230),(721,1053962173397491738),(725,596757829582516451991310696617),(727,508960090113040416),(728,4169428074854378496017),(736,7018421895296153359916521843064858),(738,102815948292142),(751,1135026959375073312),(752,50583642456090),(756,34155991687194967395319822),(757,936862529195171882),(758,119859250618460),(760,9335137989766931775669),(761,66526963794000),(763,72544293987523164351414387),(764,126457662341142),(765,56630755057686),(766,10552019549200209526795),(768,224306882355276),(769,50029926785038),(771,481941791085035599),(773,1657386792527921200),(774,6936818046562150465651),(776,1657386792259289136),(777,1053969871657287846),(778,58830449360938),(779,23576673127319215200657418),(785,28723617905),(787,13893156939),(788,114852565067381536404766771),(789,1058470170803527726),(793,927841588460388378),(795,16443400306),(796,68312389427989571186147442),(797,134704335839346),(798,14161436786),(799,1540287702913114167),(806,111833681932502646108471351),(810,4612194978516896579613),(811,1693419987324829752),(816,1747449987975569480),(817,70729761325728686972256298),(819,626472622134709627167352127603),(821,130307833176253),(822,1896135297608646678),(825,1711436585663037500),(826,479174403896110729694757221858359938506784),(828,136354878374003),(830,50032745381907),(831,86446682424454196249616416),(832,41210733274188887150868609200074178592),(833,134704335569011),(834,4612194984015663063088),(835,37782916774058281973399612),(836,66526963695648),(837,1139531115805499549),(839,842273747042099354),(841,626472622134709627167687671923),(842,927794855726546961),(843,9187577554574280925337),(846,569518311243576736612646240288),(848,63228026224662),(849,563003285842821152),(850,9335169523761758765171),(853,75264524615084520771281096),(856,1049465718582886446),(857,517973337956999210),(860,1121528813467205789),(862,12618554831199376441414),(864,5906153527),(866,35364179619045444489150503),(867,16174415905),(868,837769593967050778),(869,309521584070576447957808676896),(870,68457574539831355788750216222407213062),(871,113261374865430),(872,213856219643910),(873,126457730384006),(874,12618090917005437296695),(875,37783396483986388672765985),(877,34456525915544702910005266),(878,222652312666118),(879,224851335921670),(880,1842038771873669164),(881,3449143),(882,1400676665629884454),(883,3514655),(884,3547451),(885,70730278001253119375802483),(886,76473192180282668304949362),(887,123708950913169),(888,11812519982),(889,369333656042602522),(891,139102919286941),(892,990912328773484659),(893,5503500343),(894,4427475311459307946008),(895,3547423),(898,13651153631026661310514),(899,218256548134952),(900,220455571390504),(901,216059672625224),(902,12214075406),(903,71031291808897980798419078),(907,3186987),(911,463901001343385614),(912,481918149437308975),(913,3691249678),(915,17531416866987303042629638),(917,168780672630856),(918,3088695),(919,1058469622188712051),(920,13356005721448724906026),(921,4169446102449846444111),(923,3547447),(924,37783175096033157212422223),(925,614087780320775510529333788694),(927,11437499269896189689875),(929,1085494515534741673),(930,9335174030111171772494),(933,9187491979030776979601),(934,103375628089504462335557650),(941,224306009833544),(943,30830486416546749686562822),(944,921139219441970303187357958226),(947,164378196393990),(948,8634062628076712738963),(949,65289410557456870878118033),(951,3514703),(952,9187428918740993122419),(953,1085491219214500000),(958,65288746528713412862705809),(960,3514711),(962,129207314800841),(963,1121499673859096746),(964,3357676757270204252189),(966,132505983983792),(967,3514715),(968,72844680538322124993282214),(975,1053957225595887754),(976,842258351462817825),(977,43433863675926),(979,8634112177563386011744),(987,8634112168221497196715),(993,103916265373864),(994,3416427),(996,3481963),(999,123709756219537),(1000,750222797004499303255383293958),(1003,428),(1005,8634062628076712550547),(1009,132506252378321),(1012,287),(1013,1058472920723611783),(1015,9335169523761758806131),(1020,13651644583316340760626),(1021,9187491979034602586227),(1024,138548934877277),(1025,3449191),(1026,1139531116141191283),(1029,9334894774494520754291),(1032,9298244509318241452204),(1033,76171182131347190535807091),(1034,6899902034917157068915),(1035,7626493056676983223126425174900808),(1039,8892344070006086434985),(1043,13872496542763753201761),(1048,1139534415481421978),(1049,1585333595798208544),(1050,9298240005716868702286),(1051,12215058455),(1052,12322906976431257542670),(1054,123709756244001),(1055,14698119201),(1056,1053965468308422745),(1058,1058448728514551943),(1059,136354475475033),(1069,1139531114798792861),(1071,136901614207129),(1089,10470162465),(1098,109416420787298211269074986),(1106,136351656902713),(1117,2147696662),(1118,129205167063086),(1132,13651108587333000847410),(1134,15032655897),(1135,12322934001327489499206),(1137,13893189833),(1139,129206509478033),(1140,3449209),(1145,11142297321521979711530),(1146,76473708689116178658041971),(1147,1013430326574817395),(1153,9298240006267967332527),(1154,15638061257),(1156,3481959),(1158,436892599463444502),(1159,119311240405195),(1161,623996742093032377855052742828),(1166,129205167055014),(1167,1117025214175879373),(1168,1135037413930401981),(1170,1139543212715114672),(1171,4243165518150653706262),(1174,1053962173465280683),(1178,871585959134056323021737304096),(1181,13577348635934796931113),(1184,121504357154906),(1188,108203325485551235583762511),(1189,1139543212648317130),(1192,1085491219751624864),(1193,1139513522008596634),(1195,3514721),(1196,3481935),(1197,9334894770645156020338),(1198,2744623),(1202,9298212975317508284491),(1203,995363695088107603),(1205,102814874558598),(1207,1013431426891784399),(1209,1139534414675706009),(1210,139103322218696),(1211,1139531116141191322),(1212,3481903),(1214,3449175),(1220,3547439),(1223,7708211984171665776226566818062434),(1224,139103053766856),(1225,1117015865104736310),(1229,213310893555784),(1230,626472622171535567917967384691),(1231,500184299868763656465291255862),(1235,1612345298024603689),(1236,1139527816330846322),(1237,8634112156672665083962),(1238,8634112154473641828406),(1239,2744607),(1240,91277847448039477437923375),(1241,157233854021646),(1242,1058466323519627468),(1243,2941271),(1244,2039922),(1245,432),(1246,9298240005718076661856),(1250,1558308699096301594),(1253,1008926173768187931),(1255,6936818041063652671602),(1256,128457002446228620770697258),(1258,1135030266030686301),(1262,127007553347719),(1263,596758434119240261596547211430),(1265,3449203),(1266,10552596069886231765024),(1267,1053962173465280650),(1270,623996742093032377854448730280),(1271,8634062630277010899082),(1272,12986944727088460570656),(1273,842273747041992818),(1274,102816753819802),(1275,8633918497494601515146),(1277,1918659564040838266886),(1278,32340684347767820887670790),(1279,132503030800430),(1280,3416435),(1281,1103481976277581939),(1282,138546586230899),(1288,132505379938511),(1289,13208332681418425950255),(1290,129207784136843),(1292,6899902032168378056819),(1293,1139543212648317098),(1298,70730646877534465519370282),(1299,1139531116342124698),(1300,2040035),(1301,1859767),(1303,1117015867520663641),(1305,139100906021032),(1306,8634112154473709068347),(1307,990912328639144083),(1308,108207494967663784778072111),(1311,990912329109028979),(1312,11745444009),(1317,132505044328583),(1319,9298001285247925452954),(1324,1080977166776803345),(1325,1085491220020134095),(1330,138546049294443),(1339,11409866798),(1341,136904298930380),(1343,1892472),(1344,123709890977992),(1345,130304208887976),(1347,128658296430691),(1349,9150598484839198097560),(1353,1085491219147604166),(1355,123709823721632),(1357,1103503417425625244),(1360,1139544861244612796),(1370,8634067138824709456076),(1373,13356005721448725102666),(1377,123709622419609),(1379,9298244509318241820880),(1380,134702725243050),(1383,15033663521),(1388,1139539913509298381),(1390,396355253806825498),(1391,12987052816778052313120),(1392,1085468127255675049),(1393,132502896558225),(1400,129206173646947),(1401,9298240006267967471818),(1403,1139543212648112304),(1405,132506252337354),(1407,157233854021658),(1413,891425031574052344718489616454),(1415,170428060852274),(1420,123709354016928),(1422,12322934004627232383050),(1426,120410483581133),(1428,1288079524898275357),(1433,9298244509318241714380),(1435,3099408830539973672970),(1438,123708816728209),(1457,1139544860908806301),(1458,9298240006267967611082),(1469,76473745650166570851860680),(1470,120960977616923),(1472,9335174027361318961352),(1476,1558314196654506013),(1477,1139543212648267957),(1490,114852565094406983399596124),(1492,132506990485703),(1496,76473450488742895968469198),(1498,130305953980587),(1500,1085496717980950733),(1502,1630361895557636173),(1506,76473192009122789901680778),(1521,9298244509318174605513),(1526,1139544862318362829),(1527,188024206442515),(1533,1139544860908806325),(1534,1139547609687875765),(1536,1612416773058781222),(1537,11437499272096421175318),(1555,6936818045462168944774),(1559,986399382491603098),(1560,9335137990317962666160),(1561,9298244509318174343337),(1563,842269349062525062),(1564,13208413748962376736809),(1565,1080994218401956011),(1571,1288079525166899232),(1573,9298244509318241714379),(1576,8633859946850014077069),(1582,8154375214670621786268),(1583,114363102470279),(1605,1058448728716075162),(1607,222657211752454),(1611,102816485294234),(1613,1139531114798727325),(1617,1085495618804785327),(1620,11812552750),(1622,120960977551507),(1623,120411087610010),(1625,71032730812578761746538634),(1631,103366643761299),(1636,136905037275306),(1639,9187564039927309738191),(1643,1135011021960126620),(1645,23575750664013640577925126),(1652,11437499272096421175334),(1658,13892198475),(1663,299598718729367594470465421318),(1664,1013428677307007133),(1666,128108541304966),(1667,126458401448070),(1669,129207784546474),(1670,1504258905759932430),(1673,188022394601527),(1674,15033565217),(1677,12322934001327489499150),(1680,13824811023),(1685,213862662881379),(1689,986399381686542483),(1690,1892466),(1695,102816753819818),(1696,101716571013289),(1702,9335169526511208620205),(1704,8486322025807343845510),(1713,9335151511563211866284),(1716,1135028616763613340),(1717,1099002567986659442),(1719,127005405601927),(1720,96768768680071),(1728,12987016787981905813536),(1729,13577348635934797389872),(1732,9298244509318174744777),(1735,1139547610761617589),(1736,1085491220020134100),(1737,1139544862318485692),(1741,990912328639144093),(1743,13355929156955920621615),(1755,1117024664621293736),(1760,1085491219280551951),(1762,15637799081),(1763,1053962173465305226),(1764,9298280541963685331113),(1766,12322934004627232382990),(1767,8855364996965891448886),(1770,927841582420713487),(1772,75263159357832243644145800),(1781,129207314800794),(1782,71032730812568866141888668),(1791,8634112174271025463430),(1796,1499256),(1798,129208052998283),(1801,1499250),(1802,981870491076845706),(1804,842273747646120104),(1805,9150404784419448447030),(1806,8043694750228364476572),(1807,1013429227063165089),(1810,8080516178031825715357),(1812,12618117945200270843926),(1815,120410617364555),(1817,13208413754460270772262),(1818,1139513522210095258),(1820,846779546028318867),(1821,119857236893723),(1822,8265123242997524987979),(1827,1085495067438088337),(1830,1504258905692782639),(1831,170428060852262),(1837,9298240006267967193133),(1838,1837537373954220104),(1839,28110587807869520008265734),(1848,1058466873409659027),(1850,1540350927046377494),(1851,2176950012070290743302),(1852,1085496717913841871),(1855,1085496717511073962),(1858,123705595469969),(1860,123709756661965),(1861,213858702778378),(1868,1013430876934668495),(1869,921139219441970303187357696050),(1870,9187577559522083152025),(1871,767614100285683728870908674075),(1873,1121528813467697312),(1875,123709823328401),(1881,117581244339748101895807014),(1883,1121520016233693344),(1884,9187491980133442781341),(1885,1121520016233332893),(1887,222654258888719),(1894,1085495068646301872),(1905,1010267275345448851108805279782),(1916,103916399558813),(1918,1085494517682217105),(1922,13208332681419029930031),(1927,1121528812259319953),(1939,119858981978135),(1943,119857237680263),(1953,13651108582384392953911),(1956,9298244509318241558704),(1964,98967926169768),(1971,14905478146905801613352),(1974,940872213253382008009491488797),(1975,9150598484838728335512),(1982,111225787635561995961163824),(1985,842273747645841542),(1987,1414199006430904349)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2563740 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14fc258816f1335 0x38bc30a416983c6 0x124c4f186350892 0x36e25780da82df) (w 0x2b1a0f1c49d0bf5 0x333c35585510b4e 0x6e4430420b885e 0x70e0e188608373)) (q (w 0x21820e3c1c710c1 0x8e410941bb8376 0x81e10388608427 0x21820dec1bd10c1) (w 0x92c430422d84ce 0x92e52088608463 0x2182127cca310c1 0x8e45e24253902a))) (q (q (w 0x99e6a6886084bf 0x2182134cd4110c1 0x2474430426b9966 0x9f64cf886084df) (w 0x2182140cdc510c1 0x38e443042859ae2 0xace11c86ce8517 0x2182166c2390ac1)) (q (w 0x309c43042d195c2 0xb66387886085af 0x218203fc07f10c1 0x8e44fb42e5939e) (w 0xbbe6b7886085d7 0x1eda17cc23918a1 0x354443043058472 0xc266f68860860f)))) (q (q (q (w 0x153a185cc8b10c1 0x133443043118472 0xcae2a08860863b 0x1da2196c3c110c1) (w 0x1d0c43042398472 0xd362568860865f 0x21821a7c79110c1 0x2b8c4304355898a)) (q (w 0xa9e153886086cf 0x21821b7c90310c1 0x9444304371908a 0xdee4ad886084a3) (w 0x21820e2c1c510c1 0x4dc4304381986e 0x1a60348860826f 0x21820c1c18310c1))) (q (q (w 0xed44304027804e 0xe4625988608713 0x218200cc01910c1 0x7ac43041e583ca) (w 0xe4e210886083d7 0x2182095c12b10c1 0x4fc43042018402 0x47608e8860827f)) (q (w 0xe663808d2b0681 0x124c0b488031d65 0x129c2ef41698b1a 0x224c36b8898873b) (w 0x128c0398554874b 0x10bc1f843ad82f2 0x247c4da85348767 0x10bc4a885571632))))) (q (q (q (q (w 0x26ec37f89e4876b 0x26e462386748773 0x21dc2da83b91112 0x1e6c449888d111e) (w 0x1dbc4dd86ff086a 0xf0600087d70f02 0xbb410d82b10df9 0x14ec08581d10d92)) (q (w 0x19ec16589b91806 0x44dd873710ee 0x6fc273410b81ca 0x14e422489b90bda) (w 0x2c742fd830f0746 0x39408588890396 0x1f5c3b783c111ba 0x4447888d1126))) (q (q (w 0x7f405187668217 0xb4c021800d0436 0x10744798ce9059e 0x26e400042b1835e) (w 0xf061438b0e85db 0xc3c16184490321 0x26ec37f80e515fe 0x42c0e5819190ee)) (q (w 0x3c73b43c38772 0x3e4d9853b15fe 0x29ec0c08b3d02f5 0xf0c1d6c3ad098e) (w 0x89a085c10b0002 0x48644c888b0242 0xc3c5b2844909cd 0x224c46f80e50746)))) (q (q (q (w 0xda43eb876f111a 0x21dc09088131112 0xf0e2b4810b111e 0x1c41e7c1930879) (w 0x3e1c42783b91112 0x1dbc43b82870786 0x42c44c88930c46 0xf4e00089bb0dd2)) (q (w 0x60403883fd1111 0xf4c0bc8331087a 0x224c44c86230ede 0x1c600083c30216) (w 0x42e0bc8eb900cd 0x223a198c4371105 0x26ec39b8877016a 0x1c603882ec816b))) (q (q (w 0x3734072807b08a1 0x1f5c3b7888d1126 0xfac56c87448787 0xe8c2e7868687a7) (w 0x7921eac5cd0b92 0xf8e68a81e586da 0xb34090c12110ed 0xee41f1856907a6)) (q (w 0xb3600082cb00e2 0x26e21dcc0291bb1 0x249a166c001059a 0x5e443b888b01ca) (w 0x296c279842f1d6e 0xb3473c833914f6 0x44dc800100e2 0xce621c87d6859b)))))) (q (q (q (q (q (w 0x3d64194865f1b25 0x7b457b830d13fe 0x2ee42f38a1b1702 0x222406c889887c7) (w 0x26ec37483e3111a 0x443b82870ad2 0x13a06cc071059a 0xd6429c84a503a2)) (q (w 0x394360853b161e 0x202407380f5111a 0xa1c4dd8737086a 0xda41b681451132) (w 0x223c43b8d151112 0x1c4000867b01b2 0x13e40a5404f859a 0x223444582c31132))) (q (q (w 0x13c1e4812081b3 0x13e2b482cd00e2 0x48640086951049 0x2d4000804f1371) (w 0x644027c0011372 0x89a05ac2cd0396 0x14c435c888b1c76 0x14c41e488771132)) (q (w 0x2d40bc82cd0ad2 0x26e40008071009e 0x129c081404f8002 0x1c644b888d1116) (w 0x222202cc059009d 0x225c44688930442 0x2ce0598e70816b 0x1932081c3bd09e1)))) (q (q (q (w 0xc4a0a2c49313c6 0x243c3fd410b8216 0x10f475d8555088a 0x19bc02c414b8a2e) (w 0x3941c4404f809e 0x4ee1ae813a80b3 0x2bfa02cc04f00b1 0x1bfc4488a8701aa)) (q (w 0x29da06ac04f1376 0x69400384f100ae 0x2bfc29d8059021a 0x1cdc37f8877050e) (w 0x1fdc32940079376 0x344c23a83f5191e 0x5144d98aff04fe 0x1bfc34d88d908a6))) (q (q (w 0x278c3eb87811376 0x26ac43e867b0926 0x15e43c804f10fe 0x221c07c8cf51575) (w 0x21fc440887b00ae 0x13c17887c51356 0x1fe202bc0070002 0x166027849313c6)) (q (w 0x15e02b8007050e 0x15c43b80d501b1 0x74437e4007800e 0x26ec39b853b161e) (w 0x190c17d864b050e 0x157431882f10f8a 0x15e143849313c6 0x15c44c81bf02c5))))) (q (q (q (q (w 0xa1c07a8f431116 0x223c43b80e70aba 0x124c4f180071122 0x2a1c0b14007809e) (w 0x13c24989e30a2a 0x15e43b8287000e 0x145c27480d7030d 0xe8c427844907fa)) (q (w 0x2a1c55d8f870c6a 0x1ba444c88931122 0x1f1424989e31376 0xa1c003804f05e2) (w 0x139206ac05710ee 0x7043ad84110b1e 0x2aec0168649074e 0x22244488a87146a))) (q (q (w 0xb2c44788991126 0x21dc02782f10f8a 0xa1c02c80d500ae 0xa1c3fc405790ee) (w 0x222c141889080b3 0x223c44c88931112 0x13c02c887681ab 0x13c24989e3043e)) (q (w 0x16602b8179000e 0x27ea06cc10b0001 0x15c422b81d30366 0xb431a864b09de) (w 0x2a1c51a81cb05f6 0x223c44c88891122 0xbc43e288030596 0xb624989e3050e)))) (q (q (q (w 0x15c02c887701b2 0x367a003c04f000e 0x2a1c51c89b10c0a 0xb2c44788931122) (w 0x200c4dd898910ee 0x13c17887c50926 0xabc15b4007800e 0x20144c88b7a80af)) (q (w 0x1e019800680b3 0x55c24080c508cd 0x26e207cc521144e 0x209c4464007800e) (w 0x1e0038000828b 0x26ec39b801d111d 0x7d40d78148803b 0x200c448888f150e))) (q (q (w 0x52624982f10f8a 0x7c435982230619 0x3a6c4d387f50e12 0x5344478a87056a) (w 0x200c4dd86e91122 0x21da0abc49313c6 0x55c4dd87370782 0x19ec34d8877050e)) (q (w 0x44dc804f0002 0x2fb20abc0010cde 0x5320b1c35b07da 0x17f20c3c897140a) (w 0x1ae4dd86ff00d6 0xbec1e089a7001d 0x223c54388990c96 0x1cdc37f8891029a))))))) (q (q (q (q (q (q (w 0xbc43e288031376 0x21dc007c493050e 0x367a0c8c04f02ae 0x2a1c0a487210d3e) (w 0xbc43e28891029a 0x4fc0164149850e 0x1c1658acf1a2a 0x13c0ab819102f2)) (q (w 0x13c43b814910ee 0xb406c800e800f 0x13c0ab800710ee 0xdb43b9400785da) (w 0xcc003400f8882 0xb622e84ea800f 0x2aea003c00710c9 0x224c4488899150e))) (q (q (w 0x13e1af813a8067 0x600386710001 0x25cc0c0857f02f5 0x1e144c8400782f2) (w 0x312c20140d982fe 0x21d435188688277 0x5260e28366827f 0x20bc0abc4150d11)) (q (w 0x20ea0c0c8cf1142 0x22a20c8c88b1c52 0x6ce44e88510b26 0x20e0c3030001) (w 0x360c44b4027804e 0x141465482571126 0x42b4851b0b9e 0x74621a87d9111e)))) (q (q (q (w 0x223a0e9c4e30541 0x2b3c53b81a502d2 0x326c4498897111a 0x428285b50d36) (w 0x694719888e82d3 0x156c449889714ee 0x3cc484816906de 0x5a600081d10a0a)) (q (w 0x428283bd0255 0xef431585691c26 0x26bc58e41d18002 0x224c446888f088e) (w 0x7c6000888910ca 0x74e00081d31431 0x74c65f80bf0105 0x2b3c0f840838002))) (q (q (w 0xdbc2e68c9b0746 0x40e885050ad2 0x5a433881691372 0xd8c09683fe82d3) (w 0x2a1c10783e50746 0x3cc4848891112e 0x14b441988ce825b 0x2fc51b83a309e6)) (q (w 0x236a0e9c0011a66 0x223a0f8c8c904e2 0x1aca0fac89904e2 0x215a110c8b7137a) (w 0x88e138889f0caa 0x22ec3b08e8b0fe1 0x13b4273810d0892 0x13cc23986150746))))) (q (q (q (q (w 0x16bc6c080770aba 0x1e6c43a88a91196 0x25644dd86ff086a 0x89e24989e301e6) (w 0x109c4f742238446 0x464b832704a6 0x8b413d81ea8507 0x2b454d81990642)) (q (w 0x1dc401b869909d6 0x6b424e884110be 0x21bc57f80e5021a 0x16b456789bb0dfe) (w 0xde00081ff0346 0x83c056c3a311c5 0x2b6056852c8333 0xda0d6c3a30719))) (q (q (w 0x16402781ed0332 0x20142fb8d8f0dee 0xde000867902d2 0xdc45b80ad1171) (w 0x7b433c816900b2 0x16611088b8806f 0xdc44981f51121 0x201bc1ed02d2)) (q (w 0xa5400040ad8522 0x7d614b80008333 0x2110c3370001 0x14140004287866a) (w 0xa562cb80008523 0x209ac1350001 0x4c400041338266 0xa5e18d80008263)))) (q (q (q (w 0x2150c3170001 0xc7c00041298252 0xb0e1918000856b 0x2166c3250001) (w 0xcf400042ed8642 0xc0e193800085f7 0xa3a0fec1c103f9 0x704146428f8382)) (q (w 0x7ee0e081fa851b 0x214ec29d0001 0x81c00041ff83fe 0xa6e14d8000840f) (w 0x2186c3150001 0xc6400043158676 0xc664fa8000862f 0x218dcac90001))) (q (q (w 0x28dc000431f97fa 0x82610480008643 0x2191ccbf0001 0x97c000425384a6) (w 0x9ae135800084bf 0x2137c26f0001 0x363c00043258b8a 0xcd66cd8000864f)) (q (w 0x219bcc9b0001 0x3864000433b9a7e 0x9f613e8000867b 0x21acce1d0001) (w 0x38d400043899a66 0xa2e1458000874f 0x2093c1c1024d 0x8dc00043c19466)))))) (q (q (q (q (q (w 0xf8e4b58000846f 0x21f2cef90001 0xb5c00043ed98ba 0xb6616c800085af) (w 0x21f8c7a10001 0x293c00042e585ca 0xbae175800087ef 0x2088c1110001)) (q (w 0x183400043f993e6 0xc26184800087f7 0x2185c30b0001 0x389400043ff8fb6) (w 0xc4618880008823 0x220ac51b0001 0x76c000431d863a 0x8e611c800083b7))) (q (q (w 0x220bc68f0001 0x17dc00044218f0e 0x17602e80008847 0x2212c85b0001) (w 0xd3c0004427917a 0x10a60e086da869f 0x2102c2050001 0x202c000442d8c72)) (q (w 0x8a611480008863 0x221bc5990001 0xa9c000443996c6 0x10ee0e08726854f) (w 0x21b7c36f0001 0x263c000437186e2 0x110e64b8000887f 0x21bdc37b0001)))) (q (q (q (w 0x2c400043818702 0x4de09b80008163 0x20c1c1830001 0x79c00044459f06) (w 0x112e345800083cf 0xe2a05bc0b70001 0x554000438b8382 0x111e223800082ab)) (q (w 0xefa228c45b0001 0x254c00043bf8382 0x65fd800088af 0x89201ec1c10079) (w 0x7040ba42258382 0x228433a88c282eb 0x1e6c26788b9119a 0x1e040798959086a))) (q (q (w 0x70601b81690fae 0x1be42798d811111 0x1e6c2ae86150746 0x70444781ed086a) (w 0xdc33c8169009e 0x126c22489ee88b7 0x2bfc0728369021a 0x116c43588b7113a)) (q (w 0x1e044dd86ff1126 0xdc10381690fae 0xe8c279811088b7 0x174451285bf1b02) (w 0x10d43cd8223044e 0x16444980f30f92 0x19ec0b481c108b6 0xde01b81ed0cf2))))) (q (q (q (q (w 0x9c41d1844b1131 0x2244567888f0a5a 0x5a40f680371126 0x16612581a2806f) (w 0x10c44028423064e 0x127c1d788668383 0x103c57f83e7094a 0x26ec37f84350f36)) (q (w 0x1f5c3c080f312b2 0x26b431a42239176 0x28e06e80a3014a 0xa0c08684cf0445) (w 0x29619b8acf0382 0x1bfc111caff10d5 0x2bfc43842279376 0x26ec37f8227014a))) (q (q (w 0x2b3c0e08283021a 0xc9402c40a5866e 0x2bfc08681c18886 0x26ec37f8865044f) (w 0xe8c0954325806e 0x216432a88a08257 0x157421f432791a2 0x2b3c44788990262)) (q (w 0x29419288931122 0x20243e48679006e 0xde0b4843501e6 0x289c61d863b0d7d) (w 0xbec212852112ee 0x6d444b40a58262 0x224c34d81cd01ca 0x10b20e6c037111a)))) (q (q (q (w 0xc961c0829508c2 0x21cc43a84cb1095 0x233c39888da887f 0x21d4398886e88b7) (w 0x1f2422d81b501ca 0x1196446845b81e6 0x2bfc446868910e5 0xe34201810d0812)) (q (w 0x1bfc44984650746 0x7340f681691376 0x1cea0e6c0371372 0x2194072888d036a) (w 0x8b41424403899e 0xdc0e6840288cb 0x31a0e6c0371372 0x1bfc44b888d044e))) (q (q (w 0xdc34d89b91376 0x4c40e040c7839a 0x21aa201c227087e 0x1e6c37f8403044e) (w 0x31c0e684351376 0x6ca063c0371372 0x29419b41b38b5e 0xe9444740a5813e)) (q (w 0x2940e6c865112e 0x22340b480c7006e 0x294017809e814b 0xdc4dc80c7006e) (w 0x7b40968e12805f 0x296103847c806f 0xb8a063c0bd000a 0x34445d412d8d26)))))))) (q (q (q (q (q (q (q (w 0x43414b8317025a 0x2f40e181ff018e 0x3f47b681f0825b 0x4c442781b3064e) (w 0x10d4404812d018e 0x31e70981ed1126 0x242445c8949116d 0x22fc44e8e1301e6)) (q (w 0x224c0b48037018e 0x4cc1814037805e 0x3b408384450012 0x2f40e18a76818f) (w 0x22744a488b881fb 0x242407e88bf116e 0x31c709889301e6 0x19c40b4802f006e))) (q (q (w 0x9d47094037805e 0x109417688990652 0x225c56781311126 0x22240f680c681fb) (w 0xa742ae894902de 0x224c44b80fd04f6 0x242456781311122 0xbc01b888f01e6)) (q (w 0xbe017867102d2 0x229a01bc9ff0509 0x264c25388c90c7e 0x30c427640c7892a) (w 0x14740d183c713fe 0x3f610382910442 0x18ba090c36d0241 0x4b64d688751c36)))) (q (q (q (w 0x5a63eb8781018d 0x13242e780cb1049 0x2a1c44888890b7a 0x26741ae829103da) (w 0x292c59283608197 0x240b4816f9422 0x1124230845d111a 0x19e4103802f085a)) (q (w 0x35aa0b4c2910ace 0x5bc0d1845d0aca 0x1ab45d841b3806e 0x15d40d189ff124a) (w 0xdb423289ec83e3 0x11246b581f1126a 0x1e6c0988317018e 0x6cc3eb8781086a))) (q (q (w 0x81c0b481330012 0xbc09b85670cf2 0x26ec37f82230522 0x2322063c169021a) (w 0xfcc3cd84a703a6 0x2fc19084f3086a 0x21ac07281ea82d3 0xe040cc82a302d2)) (q (w 0xc3413d81ed005e 0x61a0b4c291018e 0xc34525899d04f6 0x5a41488005054a) (w 0x18d20b4c02f018e 0x112424989e3150e 0x81c148816913de 0x5a6063829704f6))))) (q (q (q (q (w 0x5a414a803705c9 0x81c0638297061a 0x48444640c7805e 0x1bfc57f88648243) (w 0x61e1518ca882d3 0x110c02c41b383ea 0x8840d141d3826e 0x4340b489ba83e3)) (q (w 0x19e40d983030447 0x3452063c02f018e 0xbc14881b385ee 0x27bc1b48332844f) (w 0x1fc07281e51112 0x2b3c68a888f0262 0x31c432822701ce 0x72c24c40c7805e))) (q (q (w 0x1a6424e84c1106e 0x5a418d833b0f06 0x6a214ec291068e 0x1a6424e84c1106e) (w 0xa741fd82b51406 0x2dc08681310266 0x3324113831d04a2 0x4dc14881d11cfe)) (q (w 0x31c01789b91452 0x284468384048353 0xee01d8caf02de 0xe341d1820f1121) (w 0x26e40d481d303da 0x3454111802f018e 0x1baa0b7c02f03ca 0x30c430e8cad07be)))) (q (q (q (w 0xe9c0d189ff0b52 0xc1a107c2ed1372 0x117c10780051b92 0x94c23e89ef017e) (w 0x482113c1371372 0x89c4ff8f5903ce 0x11f405f845f041e 0x4dc12981d313de)) (q (w 0x5bc063802f1372 0x4941b3420f8352 0xf9c437886706d2 0x1bfc31988bb15fe) (w 0x26e4107810d1376 0x6a40b780c7005e 0x4c41b68226824b 0x5bc0928acf1a2a))) (q (q (w 0x31e01780c70352 0xfe41a785690305 0xb8a092c2910616 0xcec00483710386) (w 0xcf415a83c1068e 0x4d40998ca904ca 0xa441688411024a 0x5be083829e824b)) (q (w 0x11f20c1c0c70ce2 0x81c07e83c70712 0x105c12641a98a3a 0x19c413381a90387) (w 0x6e4171420f824a 0xffc133c9ed1226 0x7fc103847d0536 0xa761078671024a)))))) (q (q (q (q (q (w 0x9ec3d387051181 0x225c181824d038a 0x124c4f1820f053a 0x4820e2c1250ce2) (w 0xbb47ac80fd050e 0x9944ff833d0606 0x7163388e13038a 0x112444c8643056d)) (q (w 0xdb42ae89ef041e 0x2b3c68a888f00fe 0x71444b889101ce 0x49433881831c26) (w 0xe0203fc0c7005e 0x1fc0998ca901ee 0x32c7ac40f7818e 0x4c4567810d062e))) (q (q (w 0x3cc3e489bb0dfe 0x1fc09a81330026 0xbc33880f713fe 0x27fc1328451018e) (w 0x32e01780c701ee 0x482092c3290569 0x4c456780f70196 0x1fc09a81330026)) (q (w 0x31c70980c7005e 0xbe0cc86668027 0x358a03fc0210de1 0x7b444a40c79406) (w 0x21d2065c0f30f92 0x336a07bc86d04e2 0x137445d804501ba 0x7241a2842b09c2)))) (q (q (q (w 0x222c4478273109e 0x1e6c4dd86ff10ca 0xbec3eb878f086a 0x1b0434041218d36) (w 0x1a6c4f38363094e 0x225c1488893054e 0xbec23282e48307 0x7165678d1506f6)) (q (w 0x71400981831119 0x6ec0d141838cf2 0xb0c0048a77062a 0xa9c0c182090886) (w 0x9cc6c041838cf2 0x10d43cd82fb0242 0x222c39988928243 0x4c4488889111e))) (q (q (w 0x60e44682910306 0x2b3c44b81211125 0x60c161801305f6 0xe7444b4121911a) (w 0x73400981210307 0x4fa090c88d0242 0xd8c496413f9b9e 0x129c14886c10377)) (q (w 0x7160098865112e 0x29da0e4c2230241 0x8615a82950042 0x1a820e6c1f500b1) (w 0x129c432888b01ca 0x73415a4209912e 0x2b3c68a82fb0402 0x6942c68340839b))))) (q (q (q (q (w 0x156c137888f1126 0x1fa0e6c1cd06de 0x34541f8828704c6 0x7340098021159e) (w 0x71444b81c90412 0x860908013054e 0x1b02090ca1504d5 0x223c44484a706d2)) (q (w 0x840e2c865112e 0x12741604021911a 0x1e3c4e28f268393 0x4340e6c7d71176) (w 0xa442e683a3016e 0x1b3445842098ad2 0xd8c12b830f08a6 0x37fc4f3800b00fe))) (q (q (w 0x26cc0b68041094a 0x26ec37f843501ca 0x9ec22b884a841f 0x21bc43488d9022a) (w 0x124c4f182a7041e 0x236402b843a849b 0x38c43789ad08a6 0x5cc0228f2701be)) (q (w 0x9340e6817115fe 0x124c4f189bb0dfe 0x15e10483eb0d3a 0x1b7c29986010309) (w 0x37c071887119b6 0x2bfc0b980451e4e 0x26ec37f81cd02e2 0x434071c4350f36)))) (q (q (q (w 0x15e1f589b900ae 0x5c6090825304d5 0x18520c2c9b91452 0x21442ae845701d6) (w 0x7b424989e31142 0x214417d82c3113e 0x22c41d788ac81d7 0x1b5443842099136)) (q (w 0x454075804b118a 0x1704252849f0412 0x1dbc3c0878f081e 0x10d43eb86ff0f36) (w 0x26e402b81851376 0x1702025c0130042 0x1e3c4dd86ff021a 0x26e402b81850fae))) (q (q (w 0x12e01080130096 0x9c455d81ed0255 0x22b445788b50aba 0xdbc07987c91162) (w 0xea439540578ad2 0x129424f82af051a 0x48c46c8abb0c5e 0x21c443789ad10ea)) (q (w 0x1a74229820f0236 0xa9c1f5805701c6 0x124c4f180f30f92 0x12c009856906de) (w 0xefa02bc0211372 0x1dc04c80e38cfa 0x234445489650aba 0xdbc46b88b51196))))))) (q (q (q (q (q (q (w 0x1dbc4dd86ff0ad2 0x48e07987c90fae 0x8644cd871703f5 0x1744342850301e2) (w 0x2346c0807704e2 0x226c45888ad115e 0x1f643cd89bb0dfe 0x1de3eb876f086a)) (q (w 0x185a046c8351449 0x47c26c849b07de 0x114c07289b30236 0x1a8c27c8a590b82) (w 0x1e043c7812300ee 0x26ec3eb813f0dfe 0x15c4dc856906de 0x12e01080130096))) (q (q (w 0x16202bc7e9088d 0xa4447380270772 0xf0c44440778402 0x39c5678d1500ee) (w 0x84009888f1116 0x86025886502f2 0x7c13181c90d81 0x279c03f802906c6)) (q (w 0xf0c44482a71bfe 0x223c44580e71a2a 0x12c0bc88650042 0x9ec22b401f8026) (w 0x2bfc46c810d1396 0x86455886b1372 0x5c200fc01f1119 0x15c43240298ad2)))) (q (q (q (w 0x12e00f82910366 0xdc0d1822105c9 0xde45d810d1bfe 0xdec4d48a4b0add) (w 0x39401b405785f6 0x21a44c984fa806f 0x19e402b80371096 0x12c09b82a70026)) (q (w 0x16c4324037803e 0xfac0c489b9093a 0x15c01b888c80af 0x60c01bc01f0026) (w 0x33409d40578026 0x2264351840913ce 0x2424445888f150e 0xdc00982a701e6))) (q (q (w 0x15c4dc801f0096 0x7c0f28d15111a 0x2224069888e806f 0x71202bc89710ca) (w 0x11641df405b806e 0x16e02d888c80ef 0xf4585810f0f81 0x2641b4855d121a)) (q (w 0x22b44578f271366 0x24243c088691136 0x26ec37f85c101e6 0x12fa01ec7d70f1e) (w 0x125430086df00f6 0x47c08a80eb13e2 0x1e6c01e84530236 0x17040868781086a))))) (q (q (q (q (w 0x1f5c3c789bb0dfe 0x22dc01088b880f7 0x1bfc33d85ff00f6 0x26e424989e31376) (w 0x19ec2ff803c8043 0x1dc39c403d9372 0x2a1c44881e10132 0x26ec37f88991112)) (q (w 0x26e403bc0f30f92 0x860108865007a 0x78404c8e3d01c5 0x22ac44e88b90f4e) (w 0x1bfc3e4802110d6 0x16c4dc89bb01e6 0x12c01b801f0026 0x26e40a988be803f))) (q (q (w 0x1e3c028853d02c2 0x1b0412a876f0f02 0xda41d587d701ca 0x223c44588890c0e) (w 0xdc00f88651122 0x25a00fc0130096 0xc04b4021820e 0xf02010c02104d6)) (q (w 0xde2b4836f03b6 0x23044ea845307a9 0xad41948037063a 0xcb416c844507c6) (w 0x15a4148801f020e 0x2da01bc0131156 0x15a401080370242 0x7c709801f0026)))) (q (q (q (w 0xde0b7801e8043 0x223c4448949112d 0x242401ec8931122 0x55c414404b81e6) (w 0x113c25b40519136 0x1b7c368875b0cc2 0x27c40f08adf0cfa 0x60402888890756)) (q (w 0x10d43cd89bb0dfe 0x345401f81490016 0x4c02588970292 0x8601b8021003e) (w 0x22ac45f80551139 0x4c01b8021116e 0xa2a009c01f1c26 0xefa010c1a3062a))) (q (q (w 0xde1d5855d057e 0x4e00f86710025 0x7e28a83e109d9 0x14609e8c5f06c1) (w 0x142016c5110059 0x7042b383251d12 0x4c01680ed03a2 0x16e103832480a3)) (q (w 0x70203dc63d0605 0x19e405b856700b6 0x12743c0849480ff 0xf1c1ed85510fae) (w 0x27bc224851509da 0x13b43cf8550819b 0x224c115894081a7 0x126a071c4f31122)))))) (q (q (q (q (q (w 0x8c06880eb8396 0x2ccc5d48231073e 0x38c33589ed0fc6 0x144c54083f7033e) (w 0x125424e80d30a2e 0xbb419487d70f02 0x112401684cf0a6e 0x2dc00180cd13de)) (q (w 0x1fc0ff801300a2 0xc4f7863d0cf2 0x19e402880b700fe 0x1fc00189ef00f6) (w 0x8e33c8051016e 0x3ca016c30d0ccd 0xca40ce405193a2 0x22ba03fc2ed00f7))) (q (q (w 0x33645688b504e2 0x20444f681df0de1 0x33606688b081c7 0x1de43280771115) (w 0x5a2078c27d0cc5 0x127424c870d02ce 0x24b44ba83630dda 0x1f5c4dd87811b8e)) (q (w 0x4c14882070046 0x2ca4427410f8cf2 0xdec091c88b10ca 0xe9a095c7d70dce) (w 0xa14095413d83ea 0x19e409e81a30046 0x8b42c3412b83fe 0x4f40d1810f0256)))) (q (q (q (w 0x37fa087c1ff0cf2 0x8c148812b840e 0x135c53285be827f 0x2a436f87750e9a) (w 0x2bfc4d9830f0082 0x1f5c3c086e701ca 0x224444980f30f92 0x2c496836310ca)) (q (w 0x43c0f68679027e 0x2222020c2910046 0x266072838b0132 0x26604c81a50de1) (w 0x3c643480f110e9 0x26ec3eb86e70131 0x7b433c889301e2 0x8c02083cb021e))) (q (q (w 0x2262020c2070522 0x224c44b888f1efa 0x95c44884350fb2 0x106148810f0082) (w 0x26ec373809910c9 0x27fc2d589ff0fae 0xa44011813d0346 0x19e4009804103fe)) (q (w 0x222404788248047 0x35ac224888f10ca 0x68c17281f5058e 0x38c1b689ff020a) (w 0x7fc2b380410046 0x70433c80130522 0x21bc07b88708047 0x222426488248083))))) (q (q (q (q (w 0x3cbc2bf8278811f 0x9e013824b084e 0xb52011c2230045 0xb6c24d40998dca) (w 0xff42a48a8a81c7 0x19e0bc80671a02 0x19e40098023013e 0x4bc198855881e3)) (q (w 0x3c06140f782f2 0x12742fc400f82f2 0x78c2aa40c381fe 0x30c4448529111e) (w 0x27c432817901ca 0xe0423281a28187 0x30c00940ff83fe 0x8e33c80f10046))) (q (q (w 0x173420a808306dd 0x3a62041c2910616 0xca027c04f0a2a 0x29ec027838d0746) (w 0x4c2b480831d12 0xce01182f10f8a 0x104046863f0cfd 0x131c3e780d30a2a)) (q (w 0x11243eb87810dce 0xa0c0f6825313de 0x13e00985690106 0x3aa046c49d0929) (w 0x1454020804f01ae 0x234069828303da 0x1f5c3c089ef0892 0xcc2b4808304a6)))) (q (q (q (w 0x82a019c0130046 0x4c01181d10076 0x152c2d38a808077 0x23417683191b22) (w 0x117c05f81a30f02 0x11f44ff87d70892 0xec05b822713de 0x94c01981370a62)) (q (w 0xce11180130046 0xdbc2f78027016d 0x4c14884150052 0xd7c74c40278ad2) (w 0x25d435e8b7b093a 0x8c4f38dc706c6 0x9c3eb87810026 0x38a01dc2a70066))) (q (q (w 0x334020845301ca 0x10615387d70f02 0xec02081ed0381 0x32a01dc033004e) (w 0xee01d8033004e 0x106181827b0ff1 0x9c1788a010076 0x58a013c2230066)) (q (w 0xee53d86910d1a 0x68c2208e9d032d 0x13e18f85510872 0x169c08e8697032d) (w 0x25d4291854d00d2 0x56c0b5804f0a56 0x4dc00980230076 0xa440e9403b804e))))))))) (q (q (q (q (q (q (q (q (w 0xf744828ac6809f 0x296c0448e1e80d3 0xcc21780691d46 0x9c00980230076) (w 0x1a643e183ec80d3 0x94452d85250912 0x105425e804f029e 0x1a414885cd1a16)) (q (w 0x4c011842f0706 0x9c09b80330ad2 0xa403b40278076 0x26e4019803b004e) (w 0xdbc07b40278046 0x15544b781bf0a22 0xce0bc85310ab2 0x10dc01984c702f5))) (q (q (w 0x42c013403382f2 0x35201dc0130046 0x3c07987c9075a 0x15a4019803b0052) (w 0x26e40098023004e 0x9a417140238046 0x88470a81a30372 0x9e14882b505f6)) (q (w 0x2bc19d8d690071 0x385409c81a30aa2 0x10bc1fe8ac30dde 0xf940cb83b48053) (w 0xdbc168802905ee 0xb6415a8233004e 0x1054685832d088a 0x74470985690ce2)))) (q (q (q (w 0xa4401180130032 0x4cc09a8008804f 0x8c00980190053 0x28ac0904019816e) (w 0x2dc01380230032 0x20c422f86a48033 0xca40ce80278a2a 0x4c7448c3b05ae)) (q (w 0x3b422283030702 0x640118e13020e 0x4aa019c0230ce2 0x68c1258039820e) (w 0x6400982290442 0x8c08382d70066 0x41c16b8329033a 0x19c40118e130032))) (q (q (w 0x19c18940338046 0x117c4ff881e8077 0x41441882210042 0x11141818e890702) (w 0x8c08380ed05ae 0xe401140218026 0x13e19e83028073 0xb4411a862104ca)) (q (w 0x10bc01180210072 0x19c401140218026 0x64019802100cf 0x1ad43f786368043) (w 0x145427680d3176a 0xce10389ef0026 0xcc011807b05ad 0x64010856700b6))))) (q (q (q (q (w 0x1423e8e1280b7 0x84011820700b6 0x384a02dc1c10032 0x64010802300a2) (w 0x102028c1ed00b6 0xfe424989e300b6 0x10600c802300a2 0x102027c229009d)) (q (w 0x2252020c0230ce2 0x384c07987c90066 0x7b400c80210046 0x68c18c82e28067) (w 0xa6c133823113fe 0x384c4f7847d0172 0x14610381ff0046 0x7fc0dc823113d9))) (q (q (w 0xcc028889480b7 0x384c07987c903da 0x6401080230082 0xc0c66b81c28067) (w 0xda028c4110586 0x222c1d581e10cfa 0x1b9c44788911112 0x3cc3e487d70ede)) (q (w 0xb440278051006f 0x3c00c80210066 0x8c00980411c26 0x37fa010c0230ce2) (w 0x81c00c8023020e 0x5cc00688ba8067 0xf2006c7d70dce 0x840998381020e)))) (q (q (q (w 0x6401180f31212 0xf40198894807b 0x640f680f30f92 0x2ad2019c0231c26) (w 0x2a841c08683020e 0x8c00981330a2a 0xf601083170032 0x7e401e8039006d)) (q (w 0xcc709800f0032 0x23a01bc0230026 0xd9c01ec7d70dce 0x4340998381020e) (w 0xdc02d8021001e 0x8c00c80330026 0x3441b682668083 0x10401c88bb007a))) (q (q (w 0xa5c019800f006e 0x8c00c801303fe 0x199a019c021021a 0x16201bc0ad0542) (w 0xdc15a80398442 0x8a400c80330042 0x8c70980130046 0xdc092819c806f)) (q (w 0x29da01bc0330032 0x8c01b803305ba 0xad201bc0231c26 0x209201ec22903e2) (w 0x2ef417b805300d6 0x190c28c83c50c5e 0x225c44c8a87001a 0x434194888f1122)))))) (q (q (q (q (q (w 0x1f2448484350ffa 0x384c24989e301e6 0xb4401e8021056a 0x640198037001e) (w 0x61a006c0130046 0xcc01b800d015a 0x3ea006c0670046 0x8b4412888d083e)) (q (w 0x672009c1bd0de2 0x7fc00981a3074e 0xbb4194830b001a 0x109413a88988027) (w 0x4c4488acf112e 0xc2c44982ed0652 0x264c22986fa8027 0x1f5c3c086bd145e))) (q (q (w 0xc2c00981bb0033 0x86185807e8027 0xc2c47b8423004e 0x3941a288ba8047) (w 0x67434d88651116 0x2ca444540278652 0x9c176403390ca 0x8e00980230616)) (q (w 0x4c01180070041 0xe5c14085b28027 0x71c1bc84050b12 0x15ac00983810043) (w 0x3469a830b001a 0x1b9c22b81228027 0x4c23e819d0fae 0xc2c1768329040e)))) (q (q (q (w 0x115c07f88828047 0xca4011819d074e 0x2d2011c30b05da 0x117c00f40278026) (w 0x115c427803313de 0xc2c3eb86e7040e 0xc2c0098329033a 0x222a009c023004e)) (q (w 0x224444488990122 0x4e00982ec803f 0x224c13a83e91749 0x225c06284571132) (w 0xc2c44880e7159e 0x3a9c441402782f2 0xde22b807302f6 0xbb401b830b00f5))) (q (q (w 0x20240118013004e 0xc0c0068d35086a 0x67c6db86128027 0xa940e3837913ba) (w 0x8e148800d0702 0x8c0cc82910059 0x116a013c1ff0026 0xb61c488930746)) (q (w 0xa440f6888d0306 0xdcc2d28612806f 0x10654084ea807b 0x48c43283fd06ad) (w 0x1f5c373803d0082 0x9c01b80bf0522 0x7fc0cc81a3037a 0x4c13d830d0046))))) (q (q (q (q (w 0x7fc0634027801a 0x7fc0178291061a 0x11f2017c291061a 0x255c44680ef005a) (w 0x3a141ba402d8fae 0x39458781eb114a 0xa9423e812310ca 0x26ec39b87d70dce)) (q (w 0xc34013802f005a 0x9ec0f68291040e 0x27bc00f402d8026 0xb401bc0bf1126) (w 0x81c0f68027005e 0x4a013c2910026 0xe44378402d805e 0x6640d181bd0076))) (q (q (w 0x8e0ff800d0046 0x224c05884f31749 0x224456788971132 0x7c449402f82f2) (w 0xa4410381ed08fa 0x9c0168023006e 0x4c103829103da 0x4e0e0800d1a6a)) (q (w 0x7e21884430345 0xde42c4824f0809 0x15f43784023838e 0x129c36540279e92) (w 0xb644c888d1002 0x1b2a01bc291004d 0x212c4c9886b0a12 0x101201dc87310ea)))) (q (q (q (w 0x24844ef86190af6 0x34118838d076e 0xa442b580370522 0x1bca01bc00d0026) (w 0x22cc42e8453022a 0xec4968363005a 0x7fc19581a303ce 0x4ea01ec2910652)) (q (w 0xf4217892d0af6 0x8c1c082ed006e 0x3419581a3074e 0x7fc00982910ad6) (w 0x68c01183810332 0x7fc009800d0656 0x30ca011c2910ad6 0xa44052403793fe))) (q (q (w 0x26c0168392807b 0x8c41b68101108e 0xca401d80e5004e 0x68c16282870602) (w 0x9e0ff8291006e 0x364424e811710c9 0x117c0138d891502 0x112401e800507fe)) (q (w 0x4c00689ef01fa 0xa44011820703fe 0xe9c19581a2800b 0xd0c459402783fe) (w 0x62c46d88cf114e 0xbb41948005050e 0x8c01380370346 0x7fc00680130522))))))) (q (q (q (q (q (q (w 0x222c1a18888800b 0x16841bb40279122 0x222c08a85a2805b 0x71c01682b9109e) (w 0x6a40d181990702 0x7fc009800d0656 0x1401182910ad6 0x9e0138898805b)) (q (w 0xdc0d18199007a 0x140ff800d0026 0x161488023005a 0xcac1c081e70345) (w 0x2b3c68a836d05de 0x340ff8005001e 0xd540d140058026 0x34009832f0886))) (q (q (w 0x1ac47a44023800a 0x7c16184430546 0x140068013065e 0x160068d350046) (w 0x12009c50105c1 0x1c567401f8446 0x222c00988988047 0x4cc0948023109e)) (q (w 0x43400680210702 0x2b3a009c2910ad6 0x168c0bc8131043e 0x4c441f4021821a) (w 0x43400f80130b46 0xe02009c291000a 0x3454094836d05de 0x4c00f800f159e)))) (q (q (q (w 0x3469a8005001a 0x29dc2c284068027 0xe2011c30906b2 0xa41f180230862) (w 0x4c002800d069a 0xde2c18a76805b 0xf8c011802d0762 0x14006834d0052)) (q (w 0xa400240238026 0x34009834c805b 0xdc090402d805a 0x140098023005a) (w 0xf8c1894023801a 0x4c002800d069a 0xa4445402d803e 0xf8c427889903e6))) (q (q (w 0x1f5c3c78021021a 0x340168023069a 0x1600f8013000a 0x1417b800f1a29) (w 0x3469a8013003e 0x34337800d0cee 0x146f58352800b 0x394336400d83da)) (q (w 0x3e44b8865094e 0x4e030822502e5 0x73200fc0e50405 0x9640cd827f1d3e) (w 0x3cc4bc852f04b6 0x860d784930dc6 0x840f68e5b03f9 0xe8c33e8ebf0e36))))) (q (q (q (q (w 0x904473888b15e6 0x4c4128d2100ea 0x16d42b4888f04ba 0x7a010c7d70dce) (w 0x28e40d782710b22 0x242444788991122 0x3afc7b3401f81e6 0x25e438f852f0af2)) (q (w 0xc0a011c1af01e6 0xa2413f802303da 0x6bc72782d504f6 0x39424986e3111e) (w 0x8e449800510ca 0x39c014c2fb01f1 0xb60bc83ad159e 0x27f413f86470299))) (q (q (w 0x30410180a301c2 0x28e40d7859509de 0x223c44b88651122 0x124c4f180f31212) (w 0x286c00683c8806f 0x3a2c3dd400d87a6 0x73c10181f70b3a 0xac50981a30182)) (q (w 0x21944488a87035e 0x242434d85ff111e 0x19e433d800d01e6 0x360118569000a) (w 0x4e3eb86e70025 0x209425386ef1119 0x394727866d114a 0x124c3718d211bd6)))) (q (q (q (w 0x16d4009806f035e 0x21944478897000a 0x9fc17382ce8073 0x1b7461c819a8077) (w 0x3840fb81ef0aba 0x18438f80130146 0xec4f180f31212 0xee24986e3035e)) (q (w 0x75c0fb86df1dc5 0x107438f80a301c2 0x15cc24989e300c2 0xf60798909035e) (w 0x348441280870419 0x6bc01d804180de 0xee002888f112e 0xfd42ec804513f5))) (q (q (w 0x11638f86b30c2a 0x146433983d91cbd 0x13e055843b055a 0x13c0d8801509dd) (w 0x1b9c030817309aa 0x278c31888090fae 0x3cc48483c50926 0x146200ac4350ffa)) (q (w 0x1b7c43582ad1cba 0x1d46ea81050876 0xf14055801500f2 0x21cc70d886f0c62) (w 0x21b40968875135a 0x1ff448489e30076 0xe421a80f30926 0xe60068023000a)))))) (q (q (q (q (q (w 0x1b8c0d780e505a9 0x393a027c0050926 0x6bc2b9859d03b2 0x3704219806480a3) (w 0x146f584050812 0xc3c1b18d2100a7 0x3afc3df80510c5a 0x1f5c4ab867b0bfe)) (q (w 0xa242da801300de 0x3cc48480e5009e 0x16600284930dc6 0x1bc44f8f0f1059) (w 0x68c391805b80fa 0x814006800500b2 0x1662b480230072 0xf6009855d0079))) (q (q (w 0x18b44178087061d 0x3afc3df80510aba 0x17fc072804f0512 0x1b8c07989090cf6) (w 0x196002806f0926 0x269c022c9fd0089 0xb4c16a80a70556 0x22a42ae80e51176)) (q (w 0x1e403e80651142 0x19ec2ff81af007a 0x124c37180f31212 0x1082033c00500cb) (w 0x9b430f82331506 0x227c41681a30866 0x1c8c03e806f00b6 0x3402c800500ce)))) (q (q (q (w 0x3643280230072 0x1c7c0ea821904c1 0xd8c00c4039883a 0x10cc05d8deb080a) (w 0x20401c807d1112 0xb4c2ff86c7114a 0x124c37182d504fe 0x219400281af01ca)) (q (w 0x7f4383871880b3 0x5dc0ea8219008e 0x16d4072841d0e3e 0x1b1c0b28888808f) (w 0x144316830f06c6 0x11c03e8ebf0f7e 0xa2413f80590cf6 0x242437182d305aa))) (q (q (w 0x1f5c07984930dce 0x3942ff8005035e 0x223c011800d10ca 0x1b1c0408038808f) (w 0x9fc02080398bfe 0x3940d782d305aa 0x1424986e310ca 0x340118047111e)) (q (w 0x1060f68442801b 0x223c027827b074d 0x96c4494047801a 0x224a02dc1a70a5e) (w 0x219400280470042 0x88425d80368043 0x7c44940478d36 0x140108865008e))))) (q (q (q (q (w 0x6bc297401f801a 0x14431488988043 0xb3436f83290f82 0x173c027827b0512) (w 0x15a401081ed0b92 0x3cc48484351012 0x1d403c84930dc6 0x19ec00285b50026)) (q (w 0x391c6008052808f 0x13e0028d21104a 0x7c2ff804704ae 0x24243eb8957035e) (w 0x223c009806f01e6 0x33fa023c0050b6a 0x222c10d82b10cfa 0x34843218deb0ce6))) (q (q (w 0x25e421a8809112e 0x1e424986e301e6 0x16d444c801300ea 0x173c1d180050042) (w 0x840f685c90b9a 0x6bc0274053800a 0x3cc48487d712ae 0x11c029825700de)) (q (w 0x15a400682a9003e 0x142da888f0026 0x11e06e873e8027 0x82020c0410041) (w 0x286c03181ed04ae 0x1444780130442 0x219400f800d0ad2 0x8f40238ebe8027)))) (q (q (q (w 0x1f0413b8050809f 0x17fc02380790dbe 0x10e021867b035e 0x4c00f80650075) (w 0xda01dc005111e 0x2424010841d0086 0x1a6c24986e301e6 0x1f43c681888043)) (q (w 0x1433d831f007a 0x8401b82570bfe 0x34447803b0d36 0x21940028013003e) (w 0x14020888e8027 0xbca00fc00d10ca 0x34841d9873d11ba 0x393c0ea8039009e))) (q (q (w 0x164249867b0dc6 0xaa4002888f035e 0x34009817910ca 0x440224021803e) (w 0x83444888990072 0x393c02381d5150e 0x124c371888f035e 0xaa400f8021000a)) (q (w 0x460098865001a 0x7e036852b00e5 0xb2454b805d0425 0xaf400085f1059a) (w 0x44110801f1716 0x5e400681a1000a 0x3601180018026 0x2194006810d0905)))))))) (q (q (q (q (q (q (w 0x252c18b82fe8023 0x4e1e48a1b0bce 0x80c16681cf0781 0x1cdc16a827b03da) (w 0x3d9c121401f9376 0x3afc155801f00b6 0x1cdc02382d505a6 0x17aa00fc9bb1312)) (q (w 0x8621a87d90532 0x9fc10a82e714fd 0x59c03c807513f6 0x1b12011c005034e) (w 0x125c17e8475070a 0x29c0548bef042a 0x842ea85d30046 0x1e0400f823d047e))) (q (q (w 0x59c08680050fae 0x224400884831126 0x259a00fc0051a42 0xe8418785f1094e) (w 0x1014110836306e6 0x225c77e84330346 0xac037869b104a 0x120c0b380050cde)) (q (w 0x44002801f1a42 0x36200fc8650e46 0x348439140218fd6 0x19bc0084023800a) (w 0x1e0424581908057 0x8441287d700e2 0x15b4002872300de 0x7c44b80e507d6)))) (q (q (q (w 0x219401580230022 0x56417c82c2803f 0x13cc0a3884f031e 0xb7c0ce8ba50652) (w 0x225c44888931076 0x2232010c899021a 0xcc012884f079e 0x1b9c03788251116)) (q (w 0x642012c0050fae 0x225c03888250dde 0x943eb878107d6 0xae002806f07d6) (w 0x120c08681671bd6 0x4401187230ada 0xb4c0ec860a8067 0x16fc11f823b0406))) (q (q (w 0xe3444883a30ba2 0x26ec39b83eb004a 0xbc43e284350fb2 0x8fc1014025800a) (w 0x225c2e8893b0b7e 0x1f1421a87d91122 0x6b4015403785e2 0x224c0028025006e)) (q (w 0xcc241810d02ce 0x8c44c856d0e46 0x1d7a012c011003e 0x6451783850776) (w 0x64c427401982da 0x222c41284530f12 0x225c0da888c8057 0x2b7201bc66f01ca))))) (q (q (q (q (w 0x296c24e847b16fa 0x1014540836106c6 0xdc2178d8911ee 0x3941f58018806f) (w 0xaa00cc07900ea 0x6457d83b30746 0x15b4030806f006e 0x39400f80250cde)) (q (w 0x1400880230066 0x66204859e8023 0x19dc008c01110c9 0x8e3388010803f) (w 0xe8c2048a3f0aa1 0x422012ce4d1a1a 0x72c0f4805501be 0x222469088970566))) (q (q (w 0xae3eb876f111e 0x7c2da80050046 0x8c00f804a8067 0x5415b40338066) (w 0x39344ae8244802b 0xe8c0f680c904ae 0x252c50d80130792 0x532009c889000a)) (q (w 0x1b4413d899b0c8a 0x2b7c001800b04be 0x255c44b80970576 0x145401240038fae) (w 0xd14161400b9112 0x2c042888b03da 0x2843e28003111a 0xbc426a876f021a)))) (q (q (q (w 0x2a1c3eb87a303d2 0x15a444c80131122 0xe4478889000a 0x52005c5b50055) (w 0x190c0058891150e 0x348444788970006 0x1401980110596 0xbaa001c023003e)) (q (w 0x3b400484450266 0x1114175400b800a 0x2502009c00501da 0x133c120817f0d36) (w 0x1bc1e68898802b 0xff442786031712 0x223422981dd1076 0x1e0400288971116))) (q (q (w 0x54012c7d70f1e 0x560838569017a 0x5400580bd0049 0x440018023003e) (w 0x560088003020e 0xae44b833f1131 0xce08383bd0da5 0xcc08380970049)) (q (w 0x440018023003e 0xb0c1a58138804b 0x19ac29583050646 0xd6c52d822f1666) (w 0xdfc6838ecd0c36 0x5bc21784051a0a 0x7c01281070016 0xc0088005002a)))))) (q (q (q (w 0x4c456740038046 0x49a005c3ad005a 0x1241b584f1013a 0x104c68d84630746) (w 0x133c567888d0282 0x4c40144011821a 0x7e21b817a802b 0x8e001817911ea)) (q (w 0x348444980110691 0x1f5c3b786e71112 0xc43280e50023 0x640884025800a) (w 0x213c56185170aa6 0xd2406d81431076 0x222469088971132 0x1b9c0728179000a))) (q (q (w 0x10d440487d70ede 0x9439780230006 0x223200cc66f10ca 0x103459b400f801e) (w 0xd9408f8211061e 0x222c1a484a108a6 0x348444b88930cda 0x1e0437380e51112)) (w 0x9624987d70f1e 0x19bc00288650032 0x33 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1085493966248558707),(1,942112),(2,46),(3,139103322103841),(5,1139547609620176929),(6,126456052269171),(7,15533275525930963878003),(8,594278926783482660218458087446),(9,8634062628626199953542),(10,9335038877586894823539),(11,14161666199),(12,8855495628300435767411),(13,527426233476203905599208038538),(14,1035894438440067097),(15,1013430323420266529),(16,517290347319413881518372244933755430723608),(17,1139547060267868275),(18,74962256235160365598957615),(19,1135035763589234803),(21,13873086586882840395864),(23,517271073432325552969222556467180849750049),(24,539807447921874420545266802803),(28,596718230878584920175477530638),(31,1035928528602734689),(38,1558308699163549722),(42,544998783743385679),(43,12618689965582584299617),(47,76473450479735142796632178),(54,1139543211910078497),(69,1008920128266493985),(74,1013423726149107745),(76,31435871780642546117820438),(79,10469916705),(89,581901642195339221187691700257),(93,1085491219147202593),(97,8486515697084464513057),(103,121510733349021),(109,66528171450393),(115,15033630753),(118,14698537099),(129,8670956116771672834163),(133,136904298848289),(137,9150621011633428160545),(140,1013423726350442589),(152,14698127515),(162,13872960416274352840807),(165,616566683415317489398374965363),(170,8670816491989286207622),(174,30238314774542),(175,104584701487576381735501857),(186,130870426294833415283015702),(187,157231907782670),(189,10470228001),(190,1085491219952566425),(200,12618554814707104899094),(202,37480242601796606584487964),(205,222104838832168),(213,11437526317883373985814),(219,168778189127695),(283,1085496714423672977),(284,1053962723153567791),(288,9298240006267967594703),(291,1360113478899384334),(292,1360112928808026126),(298,56630151036942),(302,508963386433069073),(314,4612231017211802509372),(323,12685058205),(327,1378164161628233746),(329,69520835082761398435569738),(361,1396146674501730326),(362,1396146124410372118),(367,111230030490288337657126959),(378,114363101544503),(381,16980091037),(391,5503500310),(392,1053945678844493871),(410,120960977617053),(412,50583642456138),(420,1288072927291588630),(424,563016481593114715),(446,1040445326933696657),(452,120410080772243),(458,132506251927705),(460,10662731543242737508390),(461,1396214294466838550),(466,76171181617869204861935649),(470,139104932864033),(497,10537361542),(510,123708950945945),(512,369),(532,4206091864026900660242),(534,8338914725095779025010),(538,413),(539,123709756276893),(542,1121520013012082833),(546,100617327558790),(549,139102919409821),(555,139100167577754),(561,43985767284783),(566,563016481593032760),(572,131955220553809),(585,420),(632,986399379404505203),(692,15436898419),(728,4169428074854378496017),(752,50583642456090),(756,34155991687194967395319822),(761,66526963794000),(776,1657386792259289136),(787,13893156939),(811,1693419987324829752),(822,1896135297608646678),(864,5906153527),(867,16174415905),(875,37783396483986388672765985),(880,1842038771873669164),(881,3449143),(883,3514655),(895,3547423),(901,216059672625224),(918,3088695),(933,9187491979030776979601),(949,65289410557456870878118033),(951,3514703),(958,65288746528713412862705809),(960,3514711),(967,3514715),(979,8634112177563386011744),(1000,750222797004499303255383293958),(1003,428),(1035,7626493056676983223126425174900808),(1043,13872496542763753201761),(1052,12322906976431257542670),(1054,123709756244001),(1132,13651108587333000847410),(1140,3449209),(1145,11142297321521979711530),(1156,3481959),(1192,1085491219751624864),(1196,3481935),(1214,3449175),(1220,3547439),(1242,1058466323519627468),(1243,2941271),(1244,2039922),(1245,432),(1250,1558308699096301594),(1265,3449203),(1353,1085491219147604166),(1383,15033663521),(1400,129206173646947),(1401,9298240006267967471818),(1426,120410483581133),(1521,9298244509318174605513),(1559,986399382491603098),(1664,1013428677307007133),(1673,188022394601527),(1674,15033565217),(1680,13824811023),(1690,1892466),(1729,13577348635934797389872),(1781,129207314800794),(1796,1499256),(1798,129208052998283),(1801,1499250),(1830,1504258905692782639),(1831,170428060852262),(1850,1540350927046377494),(1858,123705595469969),(1887,222654258888719),(1922,13208332681419029930031),(1975,9150598484838728335512)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2563740 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x8c567801501cd 0x5ea00ac00302f2 0x226416f814b0e96 0x222400588910022) (w 0xc21a87d902f2 0x6443280e5000a 0xd2406d80208023 0x3944448897002a)) (q (w 0x1f643eb86e710ca 0x4400284351012 0x14f441c40118032 0x222c73a83ad111a) (w 0x9c4448d211122 0x1e043b7886501ca 0x1400180190fae 0x219400880250022))) (q (q (w 0x2c00a4011800a 0x102c2f9400b8006 0x13ac3de84f30e16 0xba4224844d0b36) (w 0x11b4689802b070e 0x5f444684a70d82 0x19bc44b80db1076 0x5743c087fd021a)) (q (w 0x2c44c87d7086a 0x5e400288891a42 0x17fc2b6800301ca 0x3c7428190802b) (w 0x1e04427866f112e 0x5743eb8493022a 0x143638d211116 0x2194008801501ca)))) (q (q (q (w 0x34840ae40118006 0x434002886501ca 0x19dc008c011001a 0x147c5798238802b) (w 0x9541d184ed09e2 0x2b3c444813100fa 0x20f400cc569111e 0x1400a80030016)) (q (w 0x5e40058019086e 0x6600280150006 0x222444580551c11 0x5400c8021911e) (w 0x54404940198022 0x13c46178389006a 0x95420483a309da 0x2b3c073813108c6))) (q (q (w 0x8e03e836902f2 0x14011817d003d 0x1b1c00a888f02f2 0x8400180191112) (w 0x30ba008c011002a 0x6a00ac13106fa 0xd8419a845f002e 0x34540768179019e)) (q (w 0xba00bc0e7159e 0xca433b84351012 0x19bc449889704ea 0x4400a83bd1122) (w 0x4c400588991a2a 0x4a00cc003159e 0x15a400682410116 0xc56781310032))))) (q (q (q (q (w 0x20f400cc00b0022 0xc0bc84370006 0x2cc08140198032 0x137a00dc1310006) (w 0x7e3eb878f0c4e 0x19dc007c00f0925 0x1782010c0190cde 0x213c22981150a02)) (q (w 0x1c00c888b1132 0x3402003c0030022 0x5e4249866d093a 0x4400c886501ca) (w 0x19dc01080070006 0xc3c1b1801e8043 0x11cc1e88194803f 0x1344e283850a72))) (q (q (w 0x394689810d061e 0x1e3c3c08865001a 0xc22980210fae 0x394086801e8047) (w 0x840088865001a 0x19c400c888b08a6 0x1a6c0898022801b 0x6444580210022)) (q (w 0xc0068acf0282 0x226432181448047 0x224c00688970046 0x8421a87fd111e) (w 0x127408c815e801b 0x1e3c3c081791a02 0x1c44580950fae 0x640018011001a)))) (q (q (q (w 0xedc5f18016800f 0x10cc00580150036 0x2b3c00380110d8e 0x19bc007400b8006) (w 0x7a005c6770016 0x434098888b08a6 0x44432800101ca 0x1c001800b159e)) (q (w 0x3a4062876a8003 0x4c0818017136a 0x39c1f18433164a 0x22c56780070d8e) (w 0x3600180110002 0x3140d180310ef9 0x24222828701d2 0xf8c706823702aa))) (q (q (w 0x9ec22b88988013 0x22443d388d906a2 0xf8c006888b0012 0x278c3388897007e) (w 0x223c000808b0926 0x4456780e70016 0x600180070d8e 0x2a4c22983a30671)) (q (w 0x13cc28b838f1116 0x42c2ab817b1ede 0x10cc00080bb12a2 0x1c00181790d8e) (w 0x16c444940018022 0x2194444888f104a 0x1e00089b88007 0x34d2004c0011c25)))))) (q (q (q (q (q (w 0x5d44dd400b8002 0x34d400e8004801b 0x384c432883b0002 0x3e00388970002) (w 0x394000800d0009 0x360058865111e 0x11e414940118012 0x37ac22483a31112)) (q (w 0x148419a844b00be 0x22342538d150262 0x404f8007112e 0x1cb416940138022) (w 0x46c0bb40158cae 0x2643dc84290dfe 0x1b843d685630ae6 0x344a00bc2e705d2))) (q (q (w 0x25f4413881708e2 0x106c20c871d11d2 0x5c12c85e9048e 0x6bc2c680150002) (w 0x5e07284a7000a 0x11542b989b71a25 0x66c3d68ebf0ac6 0xb9c17480010dc2)) (q (w 0x39400281af002a 0xf5c3e888f2802b 0x10046c18611043a 0x1e403a801504b2) (w 0x129c072858d002e 0x1b435d4015800a 0x5444540178bce 0x2234005888f0026)))) (q (q (q (w 0x1c44b869b0b6a 0x27c17d80171126 0xe9443280110002 0x4e0088865111a) (w 0x3c140f683a315e1 0x256448482491c9a 0x34843c1877f1312 0x21940d7888900ae)) (q (w 0x10cc17a4015800a 0x225c2538013002a 0x2234005888f000e 0x4e00888651a2a) (w 0x42c337843d0005 0x4c1ca8179000a 0x4404f800f0012 0xe640c640038002))) (q (q (w 0x225c12e81af0b1a 0x40028893111e 0x16d469a800f01ea 0xe5429b88650282) (w 0x4404f80090026 0xe001800f0002 0x223c21681af0735 0x344c224800b0ace)) (q (w 0x1c44b888d094e 0x124c4be86e301ca 0x4c44328003000a 0x260088001013e) (w 0x9ec21482170621 0x6ac72782d505ce 0x1154005888f035e 0x225c44684a71a26))))) (q (q (q (w 0x25f437180e5000e 0x219400180050926 0x27c17d80091116 0xe2001c0010022) (w 0x224c173828f036e 0x6bc36b8e4f05aa 0x344c22a800b111e 0x225c000888d094e)) (q (w 0x25f437180e5000e 0x222c43280050926 0x4400188990012 0x30a001c0011c26) (w 0x3404f800b07fa 0x384c001800f0002 0x2 0x0))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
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
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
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
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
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
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h55 h59 h61 h71 h79 h95 h96 h97 h107 h123
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u123 Z3249 123) 127)
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3966 u32 32) u79 79) u96 96)
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u43 := (R (R (R Z4068 u32 32) u96 96) u107 107)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have u47 := (R u63 (R u43 (R u15 Z2401 15) 43) 63)
  have good : Claims4 f s2563740 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3860,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z1053,(R (R Z2006 u71 71) u111 111),Z2870⟩,⟨⟨Z353,Z4061,Z353,Z353⟩,Z1242,(R u98 Z2152 98),Z3090⟩,⟨Z612,(R Z1442 u96 96),Z2339,Z3469⟩,⟨(R u15 Z782 15),Z1799,(R u123 Z2634 123),Z3722⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3901,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z1089 18),Z2032,(R (R Z2910 u119 119) u128 128)⟩,⟨⟨(R u1 Z417 1),Z4109,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1280,(R u43 Z2226 43),Z3196⟩,⟨(R u15 Z634 15),(R (R Z1496 u95 95) u125 125),Z2365,Z3542⟩,⟨(R u82 Z910 82),Z1850,Z2679,Z3762⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3935,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1146,Z2057,Z2965⟩,⟨⟨Z455,Z4140,Z455,Z455⟩,(R u82 Z1328 82),Z2265,(R u63 Z3236 63)⟩,⟨Z671,Z1546,(R Z2457 u47 47),Z3591⟩,⟨Z952,Z1894,(R (R Z2726 u55 55) u61 61),Z3800⟩⟩,⟨⟨⟨Z288,(R (R Z4019 u32 32) u96 96),Z288,Z288⟩,(R Z1208 u32 32),Z2109,Z3007⟩,⟨(R u15 Z529 15),(R u123 Z1387 123),Z2307,Z3328⟩,⟨(R u15 Z726 15),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3661⟩,⟨(R u82 Z1007 82),(R u98 Z1942 98),(R Z2776 u50 50),Z3831⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3873,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z1064,Z2011,(R Z2880 u55 55)⟩,⟨⟨Z393,(R (R Z4067 u32 32) u96 96),Z393,Z393⟩,Z1251,(R u98 Z2160 98),(R Z3096 u59 59)⟩,⟨Z616,Z1455,Z2345,Z3491⟩,⟨Z792,(R u34 Z1810 34),(R Z2643 u119 119),Z3735⟩⟩,⟨⟨⟨Z172,Z3908,Z172,Z172⟩,(R u82 Z1109 82),Z2042,Z2921⟩,⟨⟨(R u1 Z424 1),Z4113,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1288,(R u43 Z2230 43),(R Z3201 u61 61)⟩,⟨Z650,Z1500,Z2370,Z3560⟩,⟨Z924,Z1860,Z2691,Z3771⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3939,(R u1 Z212 1),(R u1 Z212 1)⟩,(R Z1155 u55 55),Z2064,Z2971⟩,⟨⟨Z497,Z4156,Z497,Z497⟩,(R u82 Z1334 82),Z2269,(R u63 Z3267 63)⟩,⟨Z695,(R u63 Z1566 63),Z2472,Z3596⟩,⟨Z963,(R Z1903 u97 97),(R (R Z2748 u119 119) u125 125),Z3806⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4040,(R Z299 u66 66),(R Z299 u66 66)⟩,Z1215,(R (R Z2116 u97 97) u107 107),(R Z3016 u114 114)⟩,⟨Z541,Z1403,(R Z2324 u111 111),Z3339⟩,⟨(R u15 Z736 15),(R u43 Z1763 43),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3682⟩,⟨(R u82 Z1012 82),Z1955,Z2782,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3881,(R u1 Z101 1),(R u1 Z101 1)⟩,(R Z1071 u81 81),Z2017,(R Z2884 u55 55)⟩,⟨⟨(R Z400 u71 71),(R (R Z4074 u32 32) u96 96),(R Z400 u71 71),(R Z400 u71 71)⟩,Z1262,(R u43 Z2174 43),(R u123 Z3105 123)⟩,⟨(R u15 Z620 15),(R Z1471 u61 61),Z2356,Z3498⟩,⟨Z816,(R u98 Z1828 98),Z2654,Z3741⟩⟩,⟨⟨⟨Z176,Z3916,Z176,Z176⟩,(R u82 Z1119 82),Z2046,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨(R u65 Z440 65),Z4129,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u18 Z1299 18),Z2235,Z3222⟩,⟨Z654,Z1519,Z2376,Z3575⟩,⟨Z936,Z1872,(R Z2697 u114 114),Z3786⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3949,(R u65 Z227 65),(R u65 Z227 65)⟩,(R (R (R Z1179 u71 71) u95 95) u119 119),Z2074,(R Z2990 u50 50)⟩,⟨⟨Z512,Z4161,Z512,Z512⟩,(R Z1364 u59 59),Z2281,Z3317⟩,⟨Z717,(R u63 (R u15 Z1572 15) 63),(R (R Z2482 u111 111) u128 128),Z3632⟩,⟨(R u18 Z972 18),(R u34 Z1910 34),Z2755,Z3813⟩⟩,⟨⟨⟨(R u15 Z309 15),Z4046,(R u15 Z309 15),(R u15 Z309 15)⟩,(R Z1229 u96 96),(R u34 Z2125 34),(R u127 (R u123 Z3051 123) 127)⟩,⟨(R (R Z563 u79 79) u107 107),(R Z1415 u32 32),(R (R Z2328 u111 111) u125 125),Z3445⟩,⟨(R (R u15 Z747 15) u47 47),(R Z1769 u33 33),(R (R Z2615 u55 55) u59 59),Z3688⟩,⟨Z1032,Z1965,Z2793,Z3842⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3885,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z1077 18),Z2025,Z2904⟩,⟨⟨(R Z404 u71 71),(R (R Z4078 u32 32) u96 96),(R Z404 u71 71),(R Z404 u71 71)⟩,Z1271,(R (R (R u43 Z2195 43) u47 47) u59 59),(R Z3123 u128 128)⟩,⟨(R u15 Z630 15),Z1481,Z2361,Z3521⟩,⟨(R (R Z827 u79 79) u96 96),(R u98 Z1838 98),Z2665,Z3756⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3924,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1129,Z2053,(R u123 Z2942 123)⟩,⟨⟨(R u65 Z447 65),Z4136,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u82 Z1319 82),Z2243,(R (R Z3226 u125 125) u128 128)⟩,⟨(R Z666 u79 79),Z1534,Z2448,Z3582⟩,⟨Z948,Z1881,Z2710,Z3792⟩⟩,⟨⟨⟨(R Z244 u71 71),Z3956,(R Z244 u71 71),(R Z244 u71 71)⟩,Z1186,Z2083,Z2998⟩,⟨⟨(R u43 (R u15 Z519 15) 43),Z4166,(R u43 (R u15 Z519 15) 43),(R u43 (R u15 Z519 15) 43)⟩,(R u123 Z1376 123),(R (R Z2297 u47 47) u61 61),Z3323⟩,⟨Z721,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z2486 u111 111) u128 128),Z3639⟩,⟨(R u18 Z985 18),(R u34 Z1922 34),Z2762,Z3826⟩⟩,⟨⟨⟨(R u15 Z317 15),Z4055,(R u15 Z317 15),(R u15 Z317 15)⟩,(R Z1234 u96 96),Z2140,(R u123 (R Z3068 u107 107) 123)⟩,⟨Z588,Z1428,Z2332,Z3463⟩,⟨Z777,Z1791,(R u123 Z2622 123),Z3716⟩,⟨Z1043,(R (R Z1983 u47 47) u55 55),(R Z2802 u114 114),Z3849⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3861,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1057,(R (R (R Z2008 u71 71) u111 111) u119 119),Z2871⟩,⟨⟨Z362,Z4062,Z362,Z362⟩,Z1245,(R u98 Z2154 98),(R Z3092 u59 59)⟩,⟨Z613,Z1447,Z2341,Z3472⟩,⟨(R u15 Z784 15),(R u34 Z1800 34),(R u123 Z2635 123),Z3724⟩⟩,⟨⟨⟨(R Z139 u71 71),Z3902,(R Z139 u71 71),(R Z139 u71 71)⟩,(R u18 Z1094 18),Z2039,(R Z2911 u128 128)⟩,⟨⟨(R u1 Z420 1),Z4110,(R u1 Z420 1),(R u1 Z420 1)⟩,(R Z1282 u81 81),(R u43 Z2227 43),(R Z3198 u61 61)⟩,⟨Z637,(R (R Z1497 u95 95) u125 125),Z2367,Z3543⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1852,Z2680,Z3763⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3936,(R u1 Z206 1),(R u1 Z206 1)⟩,(R Z1151 u55 55),Z2059,Z2966⟩,⟨⟨Z460,Z4153,Z460,Z460⟩,(R u82 Z1329 82),Z2266,(R u63 (R (R (R (R Z3247 u47 47) u55 55) u59 59) u61 61) 63)⟩,⟨Z674,(R Z1547 u96 96),(R Z2458 u47 47),Z3593⟩,⟨Z960,Z1898,Z2732,Z3801⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4034,(R Z294 u66 66),(R Z294 u66 66)⟩,Z1211,(R (R Z2111 u97 97) u107 107),Z3010⟩,⟨(R u43 (R u15 Z530 15) 43),(R Z1388 u95 95),Z2311,Z3333⟩,⟨(R u15 Z729 15),Z1746,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3665⟩,⟨(R u82 Z1008 82),(R u98 Z1943 98),(R Z2778 u50 50),Z3832⟩⟩⟩,⟨⟨⟨⟨Z88,Z3874,Z88,Z88⟩,Z1065,Z2013,(R Z2881 u55 55)⟩,⟨⟨Z395,(R (R Z4069 u32 32) u96 96),Z395,Z395⟩,Z1254,(R u98 Z2161 98),(R u123 Z3099 123)⟩,⟨Z617,Z1464,Z2351,Z3493⟩,⟨Z795,(R u34 Z1811 34),Z2647,Z3737⟩⟩,⟨⟨⟨Z173,Z3909,Z173,Z173⟩,(R u82 Z1113 82),Z2043,Z2922⟩,⟨⟨(R u1 Z426 1),Z4124,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u18 Z1290 18),(R u43 Z2231 43),(R Z3202 u61 61)⟩,⟨Z651,Z1507,Z2371,Z3561⟩,⟨Z926,Z1866,Z2692,Z3773⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3944,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1156,(R u43 Z2065 43),Z2972⟩,⟨⟨Z498,Z4157,Z498,Z498⟩,Z1341,(R Z2270 u107 107),(R u63 Z3269 63)⟩,⟨Z699,(R u63 Z1568 63),Z2474,Z3601⟩,⟨(R Z966 u81 81),(R Z1904 u97 97),(R (R Z2750 u119 119) u125 125),Z3808⟩⟩,⟨⟨⟨(R u15 Z302 15),Z4041,(R u15 Z302 15),(R u15 Z302 15)⟩,Z1218,Z2117,(R Z3017 u114 114)⟩,⟨Z546,Z1404,(R (R Z2325 u111 111) u125 125),Z3341⟩,⟨(R u15 Z738 15),(R u43 Z1764 43),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3683⟩,⟨Z1021,Z1958,Z2783,Z3839⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3882,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1072 u81 81),Z2019,Z2897⟩,⟨⟨(R Z401 u71 71),(R (R Z4075 u32 32) u96 96),(R Z401 u71 71),(R Z401 u71 71)⟩,Z1264,(R u43 Z2185 43),(R u123 Z3106 123)⟩,⟨(R u15 Z621 15),(R Z1473 u61 61),Z2357,Z3500⟩,⟨Z818,(R u98 Z1829 98),Z2655,Z3745⟩⟩,⟨⟨⟨Z184,Z3917,Z184,Z184⟩,(R u82 Z1120 82),Z2047,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R u65 Z441 65),Z4131,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u18 Z1302 18),Z2239,Z3223⟩,⟨Z663,(R Z1522 u32 32),Z2377,Z3577⟩,⟨Z937,(R Z1875 u33 33),(R Z2699 u114 114),Z3787⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3951,(R u65 Z237 65),(R u65 Z237 65)⟩,(R (R (R Z1180 u71 71) u95 95) u119 119),(R u43 Z2076 43),(R Z2991 u50 50)⟩,⟨⟨(R u15 Z513 15),Z4162,(R u15 Z513 15),(R u15 Z513 15)⟩,(R Z1366 u59 59),Z2283,Z3318⟩,⟨Z718,(R u63 (R u15 Z1573 15) 63),(R Z2483 u111 111),Z3633⟩,⟨(R u18 Z974 18),(R u34 Z1911 34),Z2756,Z3816⟩⟩,⟨⟨⟨Z310,Z4048,Z310,Z310⟩,(R Z1230 u96 96),(R u34 Z2128 34),(R u127 (R u123 Z3055 123) 127)⟩,⟨(R (R Z564 u79 79) u107 107),(R Z1420 u32 32),Z2329,Z3458⟩,⟨(R (R u15 Z748 15) u47 47),Z1778,(R (R Z2616 u55 55) u59 59),Z3690⟩,⟨Z1037,Z1971,Z2794,Z3843⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3886,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z1081 18),Z2028,(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z405,Z4104,Z405,Z405⟩,Z1273,(R (R (R u43 Z2196 43) u47 47) u59 59),Z3177⟩,⟨(R u15 Z631 15),Z1490,Z2362,Z3524⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z1839 98),(R Z2670 u50 50),Z3758⟩⟩,⟨⟨⟨(R Z191 u66 66),(R (R Z3925 u32 32) u96 96),(R Z191 u66 66),(R Z191 u66 66)⟩,Z1132,Z2054,Z2948⟩,⟨⟨(R u65 Z449 65),Z4137,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u82 Z1322 82),Z2249,(R (R Z3227 u125 125) u128 128)⟩,⟨(R Z667 u79 79),Z1535,Z2450,Z3585⟩,⟨Z949,Z1886,(R (R Z2721 u55 55) u61 61),Z3793⟩⟩,⟨⟨⟨Z262,Z3958,Z262,Z262⟩,Z1189,(R Z2089 u33 33),Z3001⟩,⟨⟨(R u43 Z522 43),Z4167,(R u43 Z522 43),(R u43 Z522 43)⟩,(R u123 Z1377 123),(R (R Z2299 u47 47) u61 61),Z3324⟩,⟨Z722,(R u98 Z1735 98),Z2488,Z3641⟩,⟨(R u82 Z997 82),(R u98 Z1932 98),Z2767,Z3828⟩⟩,⟨⟨⟨(R u15 Z318 15),Z4056,(R u15 Z318 15),(R u15 Z318 15)⟩,Z1235,(R u98 Z2145 98),Z3071⟩,⟨Z590,Z1430,Z2333,Z3464⟩,⟨(R u15 Z778 15),(R (R Z1793 u97 97) u107 107),(R u123 Z2628 123),Z3718⟩,⟨(R Z1044 u17 17),(R (R Z1984 u47 47) u55 55),(R Z2804 u114 114),Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3866,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1058,(R (R (R Z2009 u71 71) u111 111) u119 119),Z2872⟩,⟨⟨Z391,Z4063,Z391,Z391⟩,Z1247,(R u98 Z2157 98),(R Z3093 u59 59)⟩,⟨Z614,Z1452,Z2342,Z3488⟩,⟨(R u15 Z786 15),(R u34 Z1801 34),Z2636,Z3726⟩⟩,⟨⟨⟨Z146,(R (R Z3903 u32 32) u96 96),Z146,Z146⟩,(R u82 Z1103 82),Z2040,Z2912⟩,⟨⟨(R u1 Z421 1),Z4111,(R u1 Z421 1),(R u1 Z421 1)⟩,(R Z1285 u81 81),(R u43 Z2228 43),(R Z3199 u61 61)⟩,⟨Z638,(R Z1498 u125 125),Z2368,Z3547⟩,⟨Z917,Z1854,Z2683,Z3765⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3937,(R u1 Z207 1),(R u1 Z207 1)⟩,(R Z1153 u55 55),Z2060,Z2968⟩,⟨⟨Z486,Z4154,Z486,Z486⟩,(R u82 Z1331 82),Z2267,(R u63 Z3265 63)⟩,⟨Z675,(R Z1548 u96 96),(R Z2459 u47 47),Z3594⟩,⟨Z961,(R Z1900 u97 97),Z2736,Z3803⟩⟩,⟨⟨⟨(R Z296 u66 66),(R (R Z4035 u32 32) u96 96),(R Z296 u66 66),(R Z296 u66 66)⟩,Z1212,(R (R Z2112 u97 97) u107 107),(R Z3013 u114 114)⟩,⟨(R u43 (R u15 Z531 15) 43),Z1394,Z2320,Z3335⟩,⟨(R u15 Z730 15),(R u43 Z1751 43),Z2525,Z3670⟩,⟨(R u82 Z1009 82),(R u98 Z1948 98),(R Z2779 u50 50),Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3875,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1069,Z2014,(R Z2882 u55 55)⟩,⟨⟨Z396,(R (R Z4070 u32 32) u96 96),Z396,Z396⟩,(R Z1256 u17 17),Z2166,(R u123 Z3100 123)⟩,⟨Z618,(R Z1469 u61 61),Z2354,Z3495⟩,⟨(R Z803 u32 32),(R u98 Z1826 98),Z2652,Z3738⟩⟩,⟨⟨⟨Z174,Z3912,Z174,Z174⟩,(R u82 Z1114 82),Z2044,Z2932⟩,⟨⟨(R u65 Z434 65),Z4127,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u18 Z1293 18),(R u43 Z2232 43),Z3220⟩,⟨Z652,Z1509,Z2374,Z3572⟩,⟨Z934,Z1867,Z2693,Z3774⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3945,(R u65 Z225 65),(R u65 Z225 65)⟩,(R (R Z1177 u95 95) u119 119),(R u43 Z2067 43),Z2977⟩,⟨⟨(R Z506 u66 66),Z4158,(R Z506 u66 66),(R Z506 u66 66)⟩,Z1344,(R Z2273 u107 107),(R u63 Z3270 63)⟩,⟨Z700,(R u63 (R u15 Z1569 15) 63),Z2476,Z3613⟩,⟨(R Z967 u81 81),Z1905,(R (R Z2752 u119 119) u125 125),Z3809⟩⟩,⟨⟨⟨Z306,Z4044,Z306,Z306⟩,Z1224,(R u34 Z2119 34),(R u127 (R u123 Z3045 123) 127)⟩,⟨(R (R Z560 u79 79) u107 107),Z1410,(R (R Z2326 u111 111) u125 125),Z3385⟩,⟨(R u15 Z741 15),Z1765,Z2594,Z3684⟩,⟨Z1023,Z1959,Z2787,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3883,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1074 u81 81),Z2020,Z2898⟩,⟨⟨(R Z402 u71 71),(R (R Z4076 u32 32) u96 96),(R Z402 u71 71),(R Z402 u71 71)⟩,Z1267,(R (R (R u43 Z2191 43) u47 47) u59 59),Z3111⟩,⟨(R u15 Z622 15),Z1478,Z2358,Z3506⟩,⟨Z821,(R u98 Z1836 98),Z2656,Z3747⟩⟩,⟨⟨⟨Z185,Z3918,Z185,Z185⟩,(R u82 Z1121 82),Z2051,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R u65 Z443 65),Z4132,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u18 Z1303 18),Z2240,(R (R Z3224 u125 125) u128 128)⟩,⟨Z664,Z1532,Z2380,Z3578⟩,⟨(R Z940 u17 17),(R Z1877 u33 33),Z2700,Z3789⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3952,(R u65 Z238 65),(R u65 Z238 65)⟩,(R (R (R Z1181 u71 71) u95 95) u119 119),(R u43 Z2077 43),Z2992⟩,⟨⟨(R u15 Z517 15),Z4163,(R u15 Z517 15),(R u15 Z517 15)⟩,(R Z1367 u59 59),Z2285,Z3319⟩,⟨Z719,(R u34 Z1719 34),(R (R Z2484 u111 111) u128 128),Z3635⟩,⟨(R u18 Z981 18),(R u34 Z1916 34),Z2757,Z3817⟩⟩,⟨⟨⟨(R u15 Z314 15),Z4049,(R u15 Z314 15),(R u15 Z314 15)⟩,(R Z1232 u96 96),(R u34 Z2131 34),(R u127 (R u123 Z3057 123) 127)⟩,⟨Z565,Z1423,Z2330,Z3460⟩,⟨(R (R u15 Z749 15) u47 47),Z1779,(R (R Z2619 u55 55) u59 59),Z3706⟩,⟨Z1038,(R (R Z1979 u47 47) u55 55),Z2795,Z3847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z128 65),Z3895,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z1083 18),Z2029,(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z406,Z4105,Z406,Z406⟩,Z1274,Z2223,Z3194⟩,⟨(R u15 Z632 15),(R Z1494 u95 95),Z2363,Z3539⟩,⟨(R u82 Z906 82),(R u98 Z1840 98),(R Z2673 u50 50),Z3759⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3930,(R Z193 u66 66),(R Z193 u66 66)⟩,Z1135,Z2055,(R u123 Z2954 123)⟩,⟨⟨(R u65 Z450 65),Z4138,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u82 Z1323 82),Z2261,(R Z3228 u125 125)⟩,⟨(R Z668 u79 79),Z1536,Z2453,Z3586⟩,⟨Z950,Z1892,(R (R Z2722 u55 55) u61 61),Z3794⟩⟩,⟨⟨⟨Z275,Z3959,Z275,Z275⟩,Z1192,Z2096,Z3003⟩,⟨(R u15 Z524 15),(R u123 Z1382 123),(R (R Z2300 u47 47) u61 61),Z3325⟩,⟨Z723,(R u98 Z1736 98),Z2499,Z3642⟩,⟨(R u82 Z998 82),(R u98 Z1936 98),Z2768,Z3829⟩⟩,⟨⟨⟨(R u15 Z320 15),Z4059,(R u15 Z320 15),(R u15 Z320 15)⟩,Z1236,(R u98 Z2148 98),Z3087⟩,⟨Z597,Z1436,Z2335,Z3465⟩,⟨(R u15 Z779 15),(R (R Z1794 u97 97) u107 107),(R u123 Z2629 123),Z3719⟩,⟨(R Z1048 u17 17),Z1985,(R Z2805 u114 114),Z3858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3868,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1063,(R (R (R Z2010 u71 71) u111 111) u119 119),Z2873⟩,⟨⟨Z392,Z4064,Z392,Z392⟩,Z1248,(R u98 Z2158 98),(R Z3094 u59 59)⟩,⟨Z615,Z1453,Z2343,Z3489⟩,⟨Z790,(R u34 Z1802 34),(R u123 Z2640 123),Z3733⟩⟩,⟨⟨⟨Z159,Z3906,Z159,Z159⟩,(R u82 Z1107 82),Z2041,Z2920⟩,⟨⟨(R u1 Z423 1),Z4112,(R u1 Z423 1),(R u1 Z423 1)⟩,(R Z1286 u81 81),(R u43 Z2229 43),(R Z3200 u61 61)⟩,⟨Z643,(R (R Z1499 u95 95) u125 125),Z2369,Z3559⟩,⟨Z922,Z1855,Z2690,Z3769⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3938,(R u1 Z211 1),(R u1 Z211 1)⟩,(R Z1154 u55 55),Z2063,Z2969⟩,⟨⟨Z495,Z4155,Z495,Z495⟩,(R u82 Z1332 82),Z2268,(R u63 Z3266 63)⟩,⟨Z681,(R Z1552 u96 96),(R Z2460 u47 47),Z3595⟩,⟨Z962,(R Z1901 u97 97),(R (R Z2747 u119 119) u125 125),Z3805⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4038,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1214,(R (R Z2114 u97 97) u107 107),(R Z3015 u114 114)⟩,⟨(R u43 Z532 43),Z1398,(R (R Z2323 u111 111) u125 125),Z3337⟩,⟨(R u15 Z735 15),(R u43 Z1754 43),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3680⟩,⟨(R u82 Z1011 82),(R u98 Z1950 98),Z2781,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3880,(R u1 Z100 1),(R u1 Z100 1)⟩,(R Z1070 u81 81),Z2016,(R Z2883 u55 55)⟩,⟨⟨Z399,(R (R Z4073 u32 32) u96 96),Z399,Z399⟩,(R Z1260 u17 17),(R u43 Z2172 43),(R u123 Z3101 123)⟩,⟨(R u15 Z619 15),(R Z1470 u61 61),Z2355,Z3496⟩,⟨Z814,(R u98 Z1827 98),Z2653,Z3739⟩⟩,⟨⟨⟨Z175,Z3913,Z175,Z175⟩,(R u82 Z1115 82),Z2045,(R (R Z2933 u59 59) u61 61)⟩,⟨⟨(R u65 Z437 65),Z4128,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u18 Z1297 18),(R u43 Z2233 43),Z3221⟩,⟨Z653,Z1510,Z2375,Z3574⟩,⟨Z935,Z1868,(R Z2696 u114 114),Z3784⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z3946 u32 32) u96 96),(R u65 Z226 65),(R u65 Z226 65)⟩,(R (R Z1178 u71 71) u119 119),Z2070,Z2978⟩,⟨⟨(R Z510 u66 66),Z4160,(R Z510 u66 66),(R Z510 u66 66)⟩,(R Z1363 u59 59),Z2276,(R u63 Z3272 63)⟩,⟨Z701,(R u63 Z1571 63),Z2479,Z3620⟩,⟨Z970,(R u34 Z1906 34),Z2753,Z3810⟩⟩,⟨⟨⟨(R u15 Z308 15),Z4045,(R u15 Z308 15),(R u15 Z308 15)⟩,Z1227,(R u34 Z2122 34),(R u127 (R u123 Z3049 123) 127)⟩,⟨(R (R Z561 u79 79) u107 107),Z1414,(R Z2327 u125 125),Z3439⟩,⟨(R (R u15 Z746 15) u47 47),(R u43 Z1766 43),Z2597,Z3686⟩,⟨Z1027,Z1962,Z2788,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3884,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1076,Z2021,Z2901⟩,⟨⟨(R Z403 u71 71),(R (R Z4077 u32 32) u96 96),(R Z403 u71 71),(R Z403 u71 71)⟩,Z1268,(R (R (R u43 Z2193 43) u47 47) u59 59),Z3112⟩,⟨Z628,Z1479,Z2359,Z3517⟩,⟨(R (R Z824 u79 79) u96 96),(R u98 Z1837 98),Z2664,Z3749⟩⟩,⟨⟨⟨Z187,Z3923,Z187,Z187⟩,Z1126,Z2052,(R u123 Z2941 123)⟩,⟨⟨(R u65 Z446 65),Z4135,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u82 Z1316 82),Z2242,(R (R Z3225 u125 125) u128 128)⟩,⟨(R Z665 u79 79),Z1533,Z2435,Z3579⟩,⟨(R Z941 u17 17),Z1880,Z2706,Z3791⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3955,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1182,(R u43 Z2080 43),Z2997⟩,⟨⟨(R u15 Z518 15),Z4164,(R u15 Z518 15),(R u15 Z518 15)⟩,(R u123 Z1371 123),Z2294,Z3321⟩,⟨Z720,(R u34 Z1723 34),(R (R Z2485 u111 111) u128 128),Z3637⟩,⟨(R u18 Z983 18),(R u34 Z1917 34),Z2761,Z3823⟩⟩,⟨⟨⟨(R u15 Z315 15),(R (R Z4050 u32 32) u96 96),(R u15 Z315 15),(R u15 Z315 15)⟩,(R Z1233 u96 96),(R u34 Z2134 34),(R u127 (R u123 Z3062 123) 127)⟩,⟨Z575,Z1424,Z2331,Z3462⟩,⟨(R (R u15 Z750 15) u47 47),Z1782,(R (R Z2620 u55 55) u59 59),Z3707⟩,⟨Z1039,(R (R Z1982 u47 47) u55 55),(R Z2800 u114 114),Z3848⟩⟩⟩,⟨⟨⟨⟨(R u65 Z129 65),Z3896,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z1087 18),Z2031,(R (R Z2909 u119 119) u128 128)⟩,⟨⟨(R u1 Z414 1),Z4108,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1277,(R u43 Z2224 43),Z3195⟩,⟨(R u15 Z633 15),(R (R Z1495 u95 95) u125 125),Z2364,Z3540⟩,⟨(R u82 Z907 82),(R u98 Z1841 98),Z2678,Z3760⟩⟩,⟨⟨⟨Z194,Z3931,Z194,Z194⟩,Z1141,Z2056,(R Z2963 u125 125)⟩,⟨⟨(R u65 Z452 65),Z4139,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u82 Z1325 82),Z2262,(R Z3229 u128 128)⟩,⟨(R Z670 u79 79),Z1545,(R Z2456 u47 47),Z3589⟩,⟨Z951,Z1893,(R (R Z2724 u55 55) u61 61),Z3799⟩⟩,⟨⟨⟨Z287,Z3960,Z287,Z287⟩,(R Z1203 u32 32),Z2097,Z3004⟩,⟨(R u43 (R u15 Z525 15) 43),(R u123 Z1383 123),(R (R Z2302 u47 47) u61 61),Z3327⟩,⟨(R u15 Z725 15),(R u98 Z1739 98),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3651⟩,⟨(R u82 Z1000 82),(R u98 Z1937 98),Z2773,Z3830⟩⟩,⟨⟨⟨Z323,Z4060,Z323,Z323⟩,Z1239,(R u98 Z2151 98),Z3088⟩,⟨Z606,Z1440,Z2337,Z3467⟩,⟨(R u15 Z781 15),(R (R Z1796 u97 97) u107 107),Z2630,Z3721⟩,⟨Z1051,(R (R Z2005 u111 111) u119 119),Z2859,Z3859⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
