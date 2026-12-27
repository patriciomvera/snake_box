import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2242575 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 133051108442136) (lf 155655) (lf 155655)) (lf 26941189349415) (lf 132506252353741) (lf 16712114419)) (node (node (lf 96216999387271) (lf 102266795671606) (lf 96216999387271) (lf 96216999387271)) (lf 1515669) (lf 136903761928345) (lf 3162371)) (node (node (lf 1253401) (lf 133054732320846) (lf 1253401) (lf 1253401)) (lf 11658900734477227884572) (lf 63229100089443) (lf 3473729)) (node (lf 4362330137) (lf 14027399367) (lf 68727060930637) (lf 3359091))) (node (node (node (lf 11208302727) (lf 133051376877596) (lf 11208302727) (lf 11208302727)) (lf 96218744414351) (lf 133605361377491) (lf 66528440393833)) (node (node (lf 114910844559497) (lf 13087752250) (lf 114910844559497) (lf 114910844559497)) (lf 11437512781245968695318) (lf 53332555817045) (lf 3293463)) (node (node (lf 50031738724379) (lf 131956025983066) (lf 50031738724379) (lf 50031738724379)) (lf 8657575997) (lf 65427854876743) (lf 3408207)) (node (lf 1315106069726691362) (lf 99740291233316286277107722) (lf 7449960551) (lf 3375485))) (node (node (node (lf 1812062219) (lf 128653464518686) (lf 1812062219) (lf 1812062219)) (lf 62126769446953) (lf 16443482325) (lf 136905573990584)) (node (node (lf 14161207443) (lf 119859653066816) (lf 14161207443) (lf 14161207443)) (lf 12953526455) (lf 123709890928797) (lf 3326251)) (node (node (lf 102815008776339) (lf 136354877866086) (lf 102815008776339) (lf 102815008776339)) (lf 1663171) (lf 66527500754985) (lf 3408225)) (node (lf 126456052375686) (lf 14027432139) (lf 132507057660081) (lf 95667175669776))) (node (node (node (lf 112160656171146) (lf 100067235512366) (lf 112160656171146) (lf 112160656171146)) (lf 11289920815357025861650) (lf 66526963769417) (lf 139104060407996)) (node (node (lf 10256632912558071889926) (lf 15033983072) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 1414163272303001626) (lf 1794255) (lf 3408183)) (node (lf 8117414155484147122316) (lf 12027628456416746422278) (lf 59930565173323) (lf 3359083)) (node (lf 102816082649227) (lf 12322920480632667160590) (lf 134706483716275) (lf 86871619387416)))) (node (node (node (node (lf 1597575) (lf 95667980976156) (lf 1597575) (lf 1597575)) (lf 61026184060967) (lf 123709085524113) (lf 139104933028053)) (node (node (lf 96217938911371) (lf 113261912113206) (lf 96217938911371) (lf 96217938911371)) (lf 2007189) (lf 1794139) (lf 3260675)) (node (node (lf 119309428007049) (lf 15034138720) (lf 119309428007049) (lf 119309428007049)) (lf 12685107357) (lf 133606435250403) (lf 3195205)) (node (lf 6510092319) (lf 15638077641) (lf 110016824881924623227781164) (lf 3277173))) (node (node (node (lf 13355835527) (lf 95668115193886) (lf 13355835527) (lf 13355835527)) (lf 96218677297294) (lf 1744981) (lf 66528306077753)) (node (node (lf 936845489248256140) (lf 123157785346106) (lf 936845489248256140) (lf 936845489248256140)) (lf 101167352135846) (lf 68725718605909) (lf 3473695)) (node (node (lf 50029859659787) (lf 15033213024) (lf 50029859659787) (lf 50029859659787)) (lf 106115557171377) (lf 108203214782563297027211302) (lf 3162451)) (node (lf 56628540153895) (lf 129207314800843) (lf 7449927727) (lf 3506557))) (node (node (node (lf 5033385995) (lf 138549069316126) (lf 5033385995) (lf 5033385995)) (lf 106114751783057) (lf 14564384979) (lf 70926889558125)) (node (node (lf 7748434236364146507923) (lf 128655746220096) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 136902151184567) (lf 139103053717661) (lf 3440943)) (node (node (lf 8043618172539877081226) (lf 136355146301546) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 696393) (lf 108807456308923179341512744) (lf 3539297)) (node (lf 7046832169) (lf 14832771277) (lf 132506722107568) (lf 13087408144))) (node (node (node (lf 43432789811215) (lf 13087653934) (lf 43432789811215) (lf 43432789811215)) (lf 12550824083) (lf 123709622509769) (lf 974959)) (node (node (lf 87421443301511) (lf 16107044931) (lf 87421443301511) (lf 87421443301511)) (lf 103366643826858) (lf 1695903) (lf 3522871)) (node (lf 2080595983) (lf 118210990497927) (lf 13355938164155175485482) (lf 3539307)) (node (lf 102266259726474) (lf 62127843434573) (lf 134156727763122) (lf 102264782405656)))) (node (node (node (node (lf 106662426919046) (lf 10469531676) (lf 106662426919046) (lf 106662426919046)) (lf 61026049777679) (lf 1728595) (lf 1135043461982863572)) (node (node (lf 3288473615) (lf 12214640694) (lf 3288473615) (lf 3288473615)) (lf 65424767508531) (lf 50033349713947) (lf 3350935)) (node (node (lf 7969822186296669536392) (lf 16107880560) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 16980123837) (lf 827491) (lf 3342661)) (node (lf 6510092317) (lf 8560262142083443769480) (lf 139104396091597) (lf 3375481))) (node (node (node (lf 7305658333200028598407) (lf 10603749406) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 62125695688749) (lf 6241853525) (lf 113643749955258445950812216)) (node (node (lf 5570224147) (lf 131953878499386) (lf 5570224147) (lf 5570224147)) (lf 1515577) (lf 68725987057741) (lf 3195173)) (node (node (lf 85231410240267290920763402) (lf 133055940280416) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 12953551024) (lf 127558852821190) (lf 3359067)) (node (lf 56628540137479) (lf 1679437) (lf 70926084186217) (lf 3408255))) (node (node (node (lf 10403045515) (lf 12885426211) (lf 10403045515) (lf 10403045515)) (lf 131954281685166) (lf 14430134471) (lf 14020102025498824900668)) (node (node (lf 10537345173) (lf 138551351017536) (lf 10537345173) (lf 10537345173)) (lf 16711622809) (lf 9298167940976811344028) (lf 3211569)) (node (node (lf 121506572230797) (lf 138554572243056) (lf 121506572230797) (lf 121506572230797)) (lf 1745091) (lf 132506789404873) (lf 3342691)) (node (lf 58827026571307) (lf 15906480269) (lf 64329148555347) (lf 123154966773776))) (node (node (node (lf 25840603750407) (lf 123156980039726) (lf 25840603750407) (lf 25840603750407)) (lf 133602945163411) (lf 119311441666201) (lf 8658067553)) (node (node (lf 118209782161559) (lf 16913031292) (lf 118209782161559) (lf 118209782161559)) (lf 1548349) (lf 6510321745) (lf 3473723)) (node (lf 10671579287) (lf 7896134315035445444742) (lf 129758144512170) (lf 3342701)) (node (lf 3288703019) (lf 53331750412305) (lf 68727597867123) (lf 113259898847256)))) (node (node (node (node (lf 2617434119) (lf 123155772080156) (lf 2617434119) (lf 2617434119)) (lf 11142328842871013425166) (lf 12470512450370236071954) (lf 7986896999)) (node (node (lf 114908697059465) (lf 133053121708086) (lf 114908697059465) (lf 114908697059465)) (lf 65424633258023) (lf 1558295504352788506) (lf 3547567)) (node (node (lf 32437673631771) (lf 123159932829786) (lf 32437673631771) (lf 32437673631771)) (lf 1581121) (lf 1892455) (lf 3342663)) (node (lf 319523) (lf 50033081278475) (lf 7584211051) (lf 3506553))) (node (node (node (lf 110511187435657) (lf 119857371365406) (lf 110511187435657) (lf 110511187435657)) (lf 35737416622097) (lf 16443416787) (lf 136905641107641)) (node (node (lf 10403094675) (lf 12885450816) (lf 10403094675) (lf 10403094675)) (lf 66524279136297) (lf 139103053766861) (lf 3326245)) (node (node (lf 102814874558611) (lf 16107044965) (lf 102814874558611) (lf 102814874558611)) (lf 614467) (lf 1908841) (lf 3490139)) (node (lf 127005338427527) (lf 6241787981) (lf 111225898279995991998988336) (lf 3539327))) (node (node (node (lf 13624500363) (lf 15033172003) (lf 13624500363) (lf 13624500363)) (lf 63225878470707) (lf 972895731106496662) (lf 139104664527037)) (node (node (lf 30238650343447) (lf 1753283) (lf 30238650343447) (lf 30238650343447)) (lf 33539064487963) (lf 1843415) (lf 3162419)) (node (lf 846763051944411276) (lf 116561924391106) (lf 136355080093896) (lf 3506535)) (node (lf 58827831861259) (lf 44535523139599) (lf 13651122103080490647602) (lf 133050571571216))) (node (node (node (lf 87420906365067) (lf 131953073193006) (lf 87420906365067) (lf 87420906365067)) (lf 1548467) (lf 136903762026649) (lf 8658034753)) (node (node (lf 118209782210711) (lf 13825253454) (lf 118209782210711) (lf 118209782210711)) (lf 68723570860077) (lf 15101305041) (lf 3350935)) (node (lf 2080612369) (lf 5436416071) (lf 68727060930667) (lf 3457393)) (node (lf 7315267629) (lf 62128917192721) (lf 13724936101522781798484) (lf 10201374744))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 136349643374616) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 26941189349391) (lf 123709085556881) (lf 139104664576213)) (node (node (lf 113809185431687) (lf 105565330604086) (lf 113809185431687) (lf 113809185431687)) (lf 2007225) (lf 9150593986187843240136) (lf 3187075)) (node (node (lf 119307280507017) (lf 136353267253326) (lf 119307280507017) (lf 119307280507017)) (lf 12953559227) (lf 106993846205060452603936802) (lf 3522881)) (node (lf 6509813785) (lf 14564270279) (lf 68727060930605) (lf 3391859))) (node (node (node (lf 13355786375) (lf 136349911810076) (lf 13355786375) (lf 13355786375)) (lf 96768768688294) (lf 133605092909203) (lf 66528440393817)) (node (node (lf 792713258540826760) (lf 113262180548666) (lf 792713258540826760) (lf 792713258540826760)) (lf 11437512781245968597014) (lf 53332555817037) (lf 3244315)) (node (node (lf 32437673615379) (lf 133055537627226) (lf 32437673615379) (lf 32437673615379)) (lf 4362543153) (lf 108203214782563847118798918) (lf 3457359)) (node (lf 1368103) (lf 129206509478091) (lf 7449960527) (lf 3391869))) (node (node (node (lf 2885804043) (lf 131951999451166) (lf 2885804043) (lf 2885804043)) (lf 62126769446929) (lf 14832803989) (lf 136904768684216)) (node (node (lf 12013756563) (lf 123158187999296) (lf 12013756563) (lf 12013756563)) (lf 12416639129) (lf 139103322218701) (lf 3375405)) (node (node (lf 102815008776331) (lf 138553901154406) (lf 102815008776331) (lf 102815008776331)) (lf 1728707) (lf 57731273269289) (lf 3440993)) (node (lf 3288670247) (lf 14832738507) (lf 132506990739664) (lf 100065222246416))) (node (node (node (lf 1171471) (lf 102266258800686) (lf 1171471) (lf 1171471)) (lf 12550856883) (lf 66526963769369) (lf 1139544861982818492)) (node (node (lf 87421443301523) (lf 15436636262) (lf 87421443301523) (lf 87421443301523)) (lf 1414163272302936090) (lf 1794207) (lf 3424567)) (node (lf 990895282651824268) (lf 12027736542807803314182) (lf 13355938164705535475786) (lf 3391851)) (node (lf 129205167055019) (lf 936862535504150670) (lf 133605898215603) (lf 10200834072)))) (node (node (node (node (lf 1204363) (lf 100066027552796) (lf 1204363) (lf 1204363)) (lf 25841409253391) (lf 132505178546321) (lf 16980582645)) (node (node (lf 113811198697611) (lf 14362787894) (lf 113811198697611) (lf 113811198697611)) (lf 1499191) (lf 51133398278219) (lf 3285391)) (node (node (lf 828746454143238280) (lf 1753189) (lf 828746454143238280) (lf 828746454143238280)) (lf 16980091067) (lf 128658297348290) (lf 3227973)) (node (lf 1946361873) (lf 15638143177) (lf 139104396091627) (lf 3309941))) (node (node (node (lf 11208417415) (lf 100066161770526) (lf 11208417415) (lf 11208417415)) (lf 1450033) (lf 5973385299) (lf 66528305946681)) (node (node (lf 936845489248256136) (lf 12483076154) (lf 936845489248256136) (lf 936845489248256136)) (lf 101167352135830) (lf 68725718605901) (lf 3490079)) (node (node (lf 50031738740763) (lf 126458870415456) (lf 50031738740763) (lf 50031738740763)) (lf 106115490054320) (lf 128108608643271) (lf 3277139)) (node (lf 30239724199943) (lf 129206509461643) (lf 7449731119) (lf 3539325))) (node (node (node (lf 10403029131) (lf 11677319203) (lf 10403029131) (lf 10403029131)) (lf 132504104607919) (lf 119311441748167) (lf 68727329366109)) (node (node (lf 86321931657363) (lf 131954281152576) (lf 86321931657363) (lf 86321931657363)) (lf 136901614297241) (lf 139103053652125) (lf 3457327)) (node (node (lf 1286173) (lf 138554169589866) (lf 1286173) (lf 1286173)) (lf 11953940565911115726914) (lf 108807751456828358694338600) (lf 3162467)) (node (lf 7046897705) (lf 15906513101) (lf 1085497268139327664) (lf 113259361976336))) (node (node (node (lf 43433863553039) (lf 113261375242286) (lf 43433863553039) (lf 43433863553039)) (lf 16308986035) (lf 136904298930391) (lf 210015311806574)) (node (node (lf 100615985504407) (lf 16107724912) (lf 100615985504407) (lf 100615985504407)) (lf 103366643826842) (lf 1008926177661403294) (lf 3359035)) (node (lf 2080563215) (lf 127007083520135) (lf 130307900334251) (lf 3178861)) (node (lf 128654538793098) (lf 53331750412361) (lf 1099011914909499570) (lf 105563317338136)))) (node (node (node (node (lf 1105927) (lf 113260167282716) (lf 1105927) (lf 1105927)) (lf 11142049619144025096206) (lf 63228026200147) (lf 8121147507)) (node (node (lf 79724190736521) (lf 126456051843126) (lf 79724190736521) (lf 79724190736521)) (lf 31339772698647) (lf 1558296054712647754) (lf 3449251)) (node (node (lf 972878684850667656) (lf 16242098290) (lf 972878684850667656) (lf 972878684850667656)) (lf 139101174472861) (lf 860261) (lf 3162439)) (node (lf 6509764625) (lf 1663051) (lf 131957302051020) (lf 3408249))) (node (node (node (lf 84122371432583) (lf 13087522846) (lf 84122371432583) (lf 84122371432583)) (lf 35737416622121) (lf 7852466261) (lf 113643749955258445145505848)) (node (node (lf 3422773267) (lf 133053390143546) (lf 3422773267) (lf 3422773267)) (lf 35737953558569) (lf 68725987057693) (lf 3227941)) (node (node (lf 87421711769747) (lf 136354475212896) (lf 87421711769747) (lf 87421711769747)) (lf 12953518256) (lf 127558852821158) (lf 3391835)) (node (lf 88859811120682653817520134) (lf 5436448843) (lf 62129722695729) (lf 3441023))) (node (node (node (lf 11476787339) (lf 13825064995) (lf 11476787339) (lf 11476787339)) (lf 131954281685136) (lf 14430134423) (lf 14020102025498824769596)) (node (node (lf 117108525703317) (lf 13825065027) (lf 117108525703317) (lf 117108525703317)) (lf 136902151184537) (lf 9298167940976811278492) (lf 3244337)) (node (node (lf 121508719730843) (lf 136355683172466) (lf 121508719730843) (lf 121508719730843)) (lf 1679561) (lf 136904835915977) (lf 3408231)) (node (lf 32438747488267) (lf 1695823) (lf 64329148424243) (lf 126453501706256))) (node (node (node (lf 43432789794823) (lf 11677769774) (lf 43432789794823) (lf 43432789794823)) (lf 133603213598867) (lf 136903762043033) (lf 8658067521)) (node (node (lf 100615985488019) (lf 14362984526) (lf 100615985488019) (lf 100615985488019)) (lf 35738222026797) (lf 6510288977) (lf 3506491)) (node (lf 10671579279) (lf 8486430125394151096454) (lf 129758144315562) (lf 3285391)) (node (lf 4094009387) (lf 62127843434513) (lf 66528306159701) (lf 14362542104)))) (node (node (node (node (lf 4764917767) (lf 126454307012636) (lf 4764917767) (lf 4764917767)) (lf 11142328842320922066958) (lf 133605092925651) (lf 7986896951)) (node (node (lf 97316510998665) (lf 136351656640566) (lf 97316510998665) (lf 97316510998665)) (lf 65424633258007) (lf 14698569931) (lf 3383707)) (node (node (lf 50029859676187) (lf 14630559834) (lf 50029859676187) (lf 50029859676187)) (lf 35738222010417) (lf 57731273482311) (lf 3293515)) (node (lf 352291) (lf 58829174300683) (lf 7584211047) (lf 3539321))) (node (node (node (lf 109960827576454) (lf 123155906297886) (lf 109960827576454) (lf 109960827576454)) (lf 62126769446959) (lf 14295916693) (lf 136904835801273)) (node (node (lf 12013707411) (lf 13087801408) (lf 12013707411) (lf 12013707411)) (lf 66524279136281) (lf 121510733389981) (lf 3211559)) (node (node (lf 120407060603027) (lf 128658296356966) (lf 120407060603027) (lf 120407060603027)) (lf 680003) (lf 66528037642343) (lf 3539291)) (node (lf 127005875298439) (lf 7315529805) (lf 111225898279995991730552880) (lf 83572547584016))) (node (node (node (lf 86321394720907) (lf 15704342563) (lf 86321394720907) (lf 86321394720907)) (lf 63225610002451) (lf 1777753) (lf 139104597410012)) (node (node (lf 30238650327059) (lf 14630469699) (lf 30238650327059) (lf 30238650327059)) (lf 33539064422427) (lf 1843407) (lf 3277107)) (node (lf 990878240020267148) (lf 1630279) (lf 136355549880520) (lf 3211625)) (node (lf 90067113590792198824411146) (lf 12322920481182758551622) (lf 13651122103080490516530) (lf 136349106503696))) (node (node (node (lf 96216999387275) (lf 133052584837166) (lf 96216999387275) (lf 96216999387275)) (lf 1466517) (lf 136904298930377) (lf 8657969249)) (node (node (lf 118209782145159) (lf 126457662455886) (lf 118209782145159) (lf 118209782145159)) (lf 68723570860061) (lf 15101272273) (lf 3375425)) (node (lf 4362330141) (lf 5973286983) (lf 62129722712109) (lf 3482023)) (node (lf 7315365933) (lf 132505178595533) (lf 13724936103172250566740) (lf 126454038577176))))) (node (node (node (node (node (lf 1138823) (lf 138548666662936) (lf 1138823) (lf 1138823)) (lf 61026184060971) (lf 132505178579089) (lf 16980549875)) (node (node (lf 96217938927759) (lf 12214362166) (lf 96217938927759) (lf 96217938927759)) (lf 1548437) (lf 8265118743802991411352) (lf 3195139)) (node (node (lf 119307280490633) (lf 138552290541646) (lf 119307280490633) (lf 119307280490633)) (lf 106115557187741) (lf 106994141352965631956762658) (lf 3547567)) (node (lf 4362330129) (lf 15638012103) (lf 110016382146554406048989228) (lf 3424627))) (node (node (node (lf 10134610055) (lf 138548935098396) (lf 10134610055) (lf 10134610055)) (lf 96768768688270) (lf 133605361344659) (lf 66528440295513)) (node (node (lf 936828446616682632) (lf 14362820666) (lf 936828446616682632) (lf 936828446616682632)) (lf 11437512780695877238806) (lf 68725987057755) (lf 3408159)) (node (node (lf 50029859659795) (lf 136354072559706) (lf 50029859659795) (lf 50029859659795)) (lf 8657575993) (lf 108203214782563847118798886) (lf 3490127)) (node (lf 30239724216359) (lf 129207314784459) (lf 7449960495) (lf 3416479))) (node (node (node (lf 5033287691) (lf 133051511095326) (lf 5033287691) (lf 5033287691)) (lf 91880723694654925561987088) (lf 16443416725) (lf 1121530463204868280)) (node (node (lf 14161240211) (lf 12885729344) (lf 14161240211) (lf 14161240211)) (lf 16711622839) (lf 123709890863261) (lf 3359023)) (node (node (lf 8043618172539944263826) (lf 131957099724906) (lf 8043618172539944263826) (lf 8043618172539944263826)) (lf 1859779) (lf 66528037642313) (lf 3490145)) (node (lf 3825541159) (lf 15906480331) (lf 132506990739632) (lf 102264245534736))) (node (node (node (lf 25839664226315) (lf 105564793733166) (lf 25839664226315) (lf 25839664226315)) (lf 12282388627) (lf 136903762043093) (lf 1056887)) (node (node (lf 100615582834835) (lf 15704342595) (lf 100615582834835) (lf 100615582834835)) (lf 1414162721943142426) (lf 1761487) (lf 3473719)) (node (lf 1302559) (lf 127007486189767) (lf 13355938164705535475754) (lf 3457387)) (node (lf 129204361715851) (lf 1712209) (lf 134156727894226) (lf 95667712540696)))) (node (node (node (node (lf 1597579) (lf 102265050841116) (lf 1597579) (lf 1597579)) (lf 61026049810471) (lf 132506252353681) (lf 16712114389)) (node (node (lf 96217938911367) (lf 119858981978166) (lf 96217938911367) (lf 96217938911367)) (lf 31339772796967) (lf 51133398278171) (lf 3293443)) (node (node (lf 972861642219094152) (lf 15436791910) (lf 972861642219094152) (lf 972861642219094152)) (lf 139100906021021) (lf 133056343859394) (lf 3260741)) (node (lf 6509797401) (lf 14564270217) (lf 132507057873101) (lf 3342709))) (node (node (node (lf 13355901063) (lf 102265185058846) (lf 13355901063) (lf 13355901063)) (lf 35737416622125) (lf 6241820755) (lf 113643749955258445950943320)) (node (node (lf 936845489248239752) (lf 126456320278586) (lf 936845489248239752) (lf 936845489248239752)) (lf 101167352037526) (lf 68725718605853) (lf 3522847)) (node (node (lf 50031738707987) (lf 128657893703776) (lf 50031738707987) (lf 50031738707987)) (lf 106115490054320) (lf 128108608643239) (lf 3293523)) (node (lf 56628540203047) (lf 129207314768011) (lf 1974385) (lf 3359103))) (node (node (node (lf 11476770955) (lf 12214255651) (lf 11476770955) (lf 11476770955)) (lf 132503030849681) (lf 14564384967) (lf 68727329366077)) (node (node (lf 117108257235091) (lf 133053792796736) (lf 117108257235091) (lf 117108257235091)) (lf 12953526425) (lf 9298167940976811344076) (lf 3506479)) (node (node (lf 86322065875085) (lf 133057014022256) (lf 86322065875085) (lf 86322065875085)) (lf 1646787) (lf 108807751488355205353373736) (lf 3260771)) (node (lf 1400875) (lf 15906611405) (lf 1990771) (lf 14362476560))) (node (node (node (lf 25840603750411) (lf 14362722350) (lf 25840603750411) (lf 25840603750411)) (lf 16308920467) (lf 123709622509721) (lf 8658067577)) (node (node (lf 100615582834823) (lf 16241942642) (lf 100615582834823) (lf 100615582834823)) (lf 103366643761306) (lf 1843297) (lf 3391803)) (node (lf 17044242358287) (lf 127008023109831) (lf 130307900137643) (lf 3244397)) (node (lf 128655344099466) (lf 62127843434569) (lf 133605831098546) (lf 10201096216)))) (node (node (node (node (lf 1543626759) (lf 14362574876) (lf 1543626759) (lf 1543626759)) (lf 11142328842871013457958) (lf 63228026183699) (lf 8121147495)) (node (node (lf 97316511015053) (lf 128655075131446) (lf 97316511015053) (lf 97316511015053)) (lf 65424767508519) (lf 1558296054712647706) (lf 3482023)) (node (node (lf 972878684850651272) (lf 16644751480) (lf 972878684850651272) (lf 972878684850651272)) (lf 16980091037) (lf 893029) (lf 3211591)) (node (lf 6510092313) (lf 50033081294923) (lf 138554371817676) (lf 3424633))) (node (node (node (lf 110510650499207) (lf 113260301500446) (lf 110510650499207) (lf 110510650499207)) (lf 26941189333009) (lf 14564368595) (lf 136905641238745)) (node (node (lf 5570256915) (lf 136351925076026) (lf 5570256915) (lf 5570256915)) (lf 35737953558553) (lf 139103053766869) (lf 3260709)) (node (node (lf 87421711769739) (lf 138553498501216) (lf 87421711769739) (lf 87421711769739)) (lf 106115490054320) (lf 127558852591782) (lf 3440987)) (node (lf 100617059360903) (lf 6241755211) (lf 111225898279995991999184976) (lf 3473791))) (node (node (node (lf 13624270987) (lf 1753123) (lf 13624270987) (lf 13624270987)) (lf 1466419) (lf 118211661586583) (lf 14020102025498287898684)) (node (node (lf 1237015) (lf 13826023502) (lf 1237015) (lf 1237015)) (lf 1531963) (lf 9298154428528259072156) (lf 3309873)) (node (node (lf 121506572181645) (lf 138554706460786) (lf 121506572181645) (lf 121506572181645)) (lf 1745097) (lf 136905372803273) (lf 3424615)) (node (lf 58827831894059) (lf 44535523139655) (lf 63228563054643) (lf 128652524994576))) (node (node (node (lf 43433863536647) (lf 126455514972206) (lf 43433863536647) (lf 43433863536647)) (lf 1089973376620322962) (lf 136904298930389) (lf 8658034801)) (node (node (lf 118209782145171) (lf 119860592590926) (lf 118209782145171) (lf 118209782145171)) (lf 35738222026781) (lf 12987084341976316444752) (lf 3522875)) (node (lf 87421510402190) (lf 8486466154191170060422) (lf 129207784521898) (lf 3375473)) (node (lf 7315234859) (lf 62128917192781) (lf 68727597867093) (lf 119856968712216)))) (node (node (node (node (lf 9597689991) (lf 128653330300956) (lf 9597689991) (lf 9597689991)) (lf 97318524510375) (lf 118211795902611) (lf 7986798647)) (node (node (lf 114908697043081) (lf 138550679928886) (lf 114908697043081) (lf 114908697043081)) (lf 65424633159703) (lf 120410684874907) (lf 3162391)) (node (node (lf 32437539397651) (lf 126458467762266) (lf 32437539397651) (lf 32437539397651)) (lf 4362575929) (lf 57731273482279) (lf 3342667)) (node (lf 417827) (lf 58829979607051) (lf 7584211023) (lf 3187075))) (node (node (node (lf 109961364447366) (lf 10604027934) (lf 109961364447366) (lf 109961364447366)) (lf 62125695688721) (lf 14832836821) (lf 136905574121688)) (node (node (lf 10403111059) (lf 113262583201856) (lf 10403111059) (lf 10403111059)) (lf 66524816023593) (lf 139103053766813) (lf 3244331)) (node (node (lf 102814874558603) (lf 131956831289446) (lf 102814874558603) (lf 102814874558603)) (lf 811075) (lf 62129454243913) (lf 3318163)) (node (lf 100067236438150) (lf 7315628109) (lf 132507057856721) (lf 85771570872336))) (node (node (node (lf 112710479126669) (lf 16107044899) (lf 112710479126669) (lf 112710479126669)) (lf 63225878437907) (lf 66526963769429) (lf 139104597409980)) (node (node (lf 30238650327047) (lf 14631329882) (lf 30238650327047) (lf 30238650327047)) (lf 32439015923739) (lf 1843359) (lf 3309875)) (node (lf 990895282651873428) (lf 56630151028807) (lf 1925227) (lf 3309929)) (node (lf 90068884478223274941366282) (lf 12322920481182758551566) (lf 13651122102529593851954) (lf 138548129792016))) (node (node (node (lf 113809185431691) (lf 136351119769646) (lf 113809185431691) (lf 113809185431691)) (lf 2007219) (lf 123709622395033) (lf 8657969217)) (node (node (lf 7895918115861830975622) (lf 128656685744206) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 68723839311917) (lf 123709823844560) (lf 3408193)) (node (lf 6509813789) (lf 7047028807) (lf 68726792478797) (lf 3506545)) (node (lf 90673421238059478307651596) (lf 132505178595529) (lf 139104933028083) (lf 128653061865496))))) (node (node (node (node (node (lf 1204359) (lf 86871887822876) (lf 1204359) (lf 1204359)) (lf 26941189316623) (lf 132506252353737) (lf 16443662549)) (node (node (lf 113810124972175) (lf 13087719478) (lf 113810124972175) (lf 113810124972175)) (lf 2007229) (lf 9150593986187708924056) (lf 3227907)) (node (node (lf 119309428007061) (lf 14631485530) (lf 119309428007061) (lf 119309428007061)) (lf 139101174472891) (lf 106994141370980030466244642) (lf 3178821)) (node (lf 6509813777) (lf 14564335817) (lf 110016824868412175078228012) (lf 3539315))) (node (node (node (lf 11208351879) (lf 10603487262) (lf 11208351879) (lf 11208351879)) (lf 96768768655502) (lf 8043744303020015894674) (lf 66528306077785)) (node (node (lf 7674638247921714299016) (lf 119859250413626) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 828762948696850582) (lf 53332555816989) (lf 3440927)) (node (node (lf 32437673615371) (lf 138553095848026) (lf 32437673615371) (lf 32437673615371)) (lf 11806492703664571351088) (lf 108203214782563847118569510) (lf 3539279)) (node (lf 56628003282983) (lf 129206375243915) (lf 7449927759) (lf 3473789))) (node (node (node (lf 2885902347) (lf 136350046027806) (lf 2885902347) (lf 2885902347)) (lf 91882494649641645356941328) (lf 9003002018649834406036) (lf 2072701)) (node (node (lf 14161436819) (lf 126456722931776) (lf 14161436819) (lf 14161436819)) (lf 106115288719513) (lf 139103322218653) (lf 3408175)) (node (node (lf 8043618172539944263818) (lf 133056611369066) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 630857) (lf 66528037642281) (lf 3514795)) (node (lf 3825606697) (lf 13758980237) (lf 132506990543024) (lf 105562780467216))) (node (node (node (lf 25840603766799) (lf 11677491246) (lf 25840603766799) (lf 25840603766799)) (lf 16308953267) (lf 119311441764505) (lf 1056879)) (node (node (lf 118207768879251) (lf 15705071722) (lf 118207768879251) (lf 118207768879251)) (lf 103916399648939) (lf 1761439) (lf 3506487)) (node (lf 2080595991) (lf 127008023060679) (lf 13355938164705535279146) (lf 3506539)) (node (lf 129205167022219) (lf 53331750412365) (lf 134156727894194) (lf 100065759117336)))) (node (node (node (node (lf 1597587) (lf 105563585773596) (lf 1597587) (lf 1597587)) (lf 61026049810447) (lf 8265082710607389065360) (lf 16980549845)) (node (node (lf 7600842271574514024582) (lf 123157516910646) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 31339772796951) (lf 51133398212635) (lf 3326211)) (node (node (lf 972878684850667668) (lf 15705227370) (lf 972878684850667668) (lf 972878684850667668)) (lf 12953559197) (lf 133056612294850) (lf 3293509)) (node (lf 6509797393) (lf 15638012041) (lf 139104127639757) (lf 3252619))) (node (node (node (lf 13356032135) (lf 105563719991326) (lf 13356032135) (lf 13356032135)) (lf 26941189365777) (lf 7852433491) (lf 113643749955258445950943288)) (node (node (lf 1812127763) (lf 128655343566906) (lf 1812127763) (lf 1812127763)) (lf 100617260679318) (lf 68725987057749) (lf 3178789)) (node (node (lf 50031738707979) (lf 131956428636256) (lf 50031738707979) (lf 50031738707979)) (lf 12953551032) (lf 127008828350631) (lf 3342675)) (node (lf 56628003266567) (lf 8043708269824413548682) (lf 62129856946225) (lf 3383707))) (node (node (node (lf 13624254603) (lf 12482723875) (lf 13624254603) (lf 13624254603)) (lf 132504104607889) (lf 14564384919) (lf 14020102025498824900700)) (node (node (lf 10537312403) (lf 136352327729216) (lf 10537312403) (lf 10537312403)) (lf 16711688377) (lf 8265136760400524181660) (lf 3522863)) (node (node (lf 121506572230805) (lf 136355548954736) (lf 121506572230805) (lf 121506572230805)) (lf 1679555) (lf 136905372803303) (lf 3309923)) (node (lf 32438747504683) (lf 14832738445) (lf 65428794531939) (lf 119856431841296))) (node (node (node (lf 43433863536651) (lf 119858445107246) (lf 43433863536651) (lf 43433863536651)) (lf 133603213631667) (lf 136903762043081) (lf 8658067569)) (node (node (lf 118207768879239) (lf 16644595832) (lf 118207768879239) (lf 118207768879239)) (lf 102816283967642) (lf 6510321753) (lf 3440955)) (node (lf 1288046537603203086) (lf 127008023044231) (lf 129758144512202) (lf 3309933)) (node (lf 1053944579064422538) (lf 62128917192783) (lf 2007157) (lf 13087473688)))) (node (node (node (node (lf 4764852231) (lf 119857237147676) (lf 4764852231) (lf 4764852231)) (lf 11142328842871013457934) (lf 12470404363979179180050) (lf 8121147447)) (node (node (lf 97316511015049) (lf 131953610063926) (lf 97316511015049) (lf 97316511015049)) (lf 30239992635415) (lf 1558296054712582170) (lf 3514795)) (node (node (lf 1269787) (lf 16913186940) (lf 1269787) (lf 1269787)) (lf 1135012671898730652) (lf 958565) (lf 3293511)) (node (lf 6510092305) (lf 58829979639883) (lf 138554573168844) (lf 3449251))) (node (node (node (lf 110511187370119) (lf 14362591262) (lf 110511187370119) (lf 110511187370119)) (lf 62125695688745) (lf 14832804051) (lf 136905641238713)) (node (node (lf 5570453523) (lf 138550948364346) (lf 5570453523) (lf 5570453523)) (lf 66524816023607) (lf 121510733455517) (lf 3309861)) (node (node (lf 102815008792731) (lf 15704342629) (lf 102815008792731) (lf 102815008792731)) (lf 581699) (lf 127008761233574) (lf 3473755)) (node (lf 127005875364007) (lf 7315497035) (lf 111225898279995991999184944) (lf 3506559))) (node (node (node (lf 11476885643) (lf 14630469667) (lf 11476885643) (lf 11476885643)) (lf 32439284424723) (lf 14430036119) (lf 139104664527069)) (node (node (lf 30238247673875) (lf 1753155) (lf 30238247673875) (lf 30238247673875)) (lf 33539064487979) (lf 1843419) (lf 3326257)) (node (node (lf 121508719730829) (lf 138555109113976) (lf 121508719730829) (lf 121508719730829)) (lf 1745101) (lf 131957033582792) (lf 3457383)) (node (lf 58827026554891) (lf 61028331806795) (lf 13651122103080490647634) (lf 131951059927056))) (node (node (node (lf 43433863667727) (lf 128654538260526) (lf 43433863667727) (lf 43433863667727)) (lf 1515699) (lf 123709622493337) (lf 8658034785)) (node (node (lf 100615985488007) (lf 123159127523406) (lf 100615985488007) (lf 100615985488007)) (lf 68723839311931) (lf 15101305049) (lf 3277117)) (node (lf 2080612377) (lf 1646665) (lf 1941613) (lf 3408241)) (node (lf 4094042157) (lf 62128917192777) (lf 13724918087124272316500) (lf 123155503644696)))) (node (node (node (node (lf 10134560903) (lf 131951865233436) (lf 10134560903) (lf 10134560903)) (lf 97318524477583) (lf 133605361361107) (lf 2039929)) (node (node (lf 114910844559501) (lf 105565599039546) (lf 114910844559501) (lf 114910844559501)) (lf 11437512781245968695334) (lf 1810525) (lf 3211543)) (node (node (lf 32437539397643) (lf 128657491050586) (lf 32437539397643) (lf 32437539397643)) (lf 4362575921) (lf 65427989127239) (lf 3359055)) (node (lf 811043) (lf 99739700883462732043010058) (lf 7584210991) (lf 3219847))) (node (node (node (lf 1138699) (lf 126454441230366) (lf 1138699) (lf 1138699)) (lf 62126769446957) (lf 16443449557) (lf 136905574121656)) (node (node (lf 12013723795) (lf 14362869824) (lf 12013723795) (lf 12013723795)) (lf 66524816023577) (lf 139103322218709) (lf 3309867)) (node (node (lf 120409073885339) (lf 133056342933606) (lf 120409073885339) (lf 120409073885339)) (lf 1630403) (lf 66527500755017) (lf 3375457)) (node (lf 126455515504774) (lf 6241755149) (lf 132507057856689) (lf 86871082516496))) (node (node (node (lf 112159850864778) (lf 16643981347) (lf 112159850864778) (lf 112159850864778)) (lf 11289920813158002606098) (lf 66526426865689) (lf 139104597278908)) (node (node (lf 10256524826167014998022) (lf 15033172035) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 1414163272303001642) (lf 1794263) (lf 3359031)) (node (lf 990895282651873420) (lf 56630151012359) (lf 61030211084387) (lf 3342697)) (node (lf 90068884532266470469812234) (lf 12322920481182758518798) (lf 134706483716307) (lf 85772107743256))) (node (node (node (lf 87420906365063) (lf 138550143057966) (lf 87420906365063) (lf 87420906365063)) (lf 1548473) (lf 136904298930329) (lf 8657838145)) (node (node (lf 7896026205551422750854) (lf 131955220676686) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 68723839311901) (lf 1859683) (lf 3440961)) (node (lf 2080579601) (lf 7047159881) (lf 68726792478765) (lf 3539313)) (node (lf 1433647) (lf 132505178595473) (lf 136905641320661) (lf 131951596797976))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8f611e824310c9 0x8f43e0823b0f8d 0xfbc2ce83da847b 0x166c2ce88fa92b3) (w 0x25761c3835892b7 0x21d24afc6150a45 0x21e24b0c93d0b3e 0x25864b0859b0b52)) (q (w 0x20fa4b1c1891085 0x1e5c36449658312 0x24ca4b4c75512cf 0x1bea4b5c92b0a76) (w 0x624423496d8f5e 0x24bc23187fe92df 0x1a643814971929e 0x25ce3cb87948e07))) (q (q (w 0x60441d49758dfe 0x25e6284853092ef 0x1b124bdc47106b1 0x1e5c3a1497d8f5e) (w 0x185431647958f2a 0x1eb4335497f8a76 0x1ebc39f49818d36 0x26163d787ac9307)) (q (w 0x1cfc4c3c7af0dd5 0x262e34a87569313 0x26143c8498d8a52 0x166c4c7c66b130b) (w 0x1b124c8c61512fe 0x62441b46c592da 0x264e0f182e892db 0x15ba4cac1950fe5)))) (q (q (q (w 0x21024cbc341068a 0x6543fe49998312 0x26763d787749337 0x1db24cfc6990d59) (w 0xd2c2c3870b0f1e 0x26860d682148b0f 0x268e07681b50559 0x19aa4d2c97d0ee9)) (q (w 0x1a643dc47b78f6e 0x1ab635689a78cd6 0x26a6365877b0d51 0x24324d5c0d50555) (w 0x26be48a89ad8c2a 0x26c648a86171115 0x26ce30a86171125 0x26cc44d861d1281))) (q (q (w 0x26d60ea82169367 0x1f424dbc829105a 0x424dcc189030a 0x1e7436c427384e6) (w 0x97e0d0825f0d5e 0xc9a36cc2b7053d 0x151c2db49bb85ee 0x1542b949bd846e)) (q (w 0x261c37d49bf844a 0x162c2e149c185be 0x27160db85329387 0x17a24e3c4730c85) (w 0x162c2b749c98bfa 0x234418288b69397 0xc4c186889e939b 0x236400849cd939a))))) (q (q (q (q (w 0x274634d87a0939f 0x274e41783131091 0x1c8a4eac7470e89 0x275e3da87238ef6) (w 0x1b34392c7470e49 0x1a4e34986e293b3 0x1cfc4edc7af0e61 0x277e34b86f293bb)) (q (w 0x1a944f0c7a50dd9 0x277e4ef873893c7 0x2796454830d1269 0x424f3c6731269) (w 0x276c3d048dd91ba 0x27ae478801093d3 0x424f6c8bb0021 0x228400849ef91c2))) (q (q (w 0xd2c348871093e3 0x1ecc33549f38d72 0x269e4d386e893eb 0x27de26184bf06b1) (w 0x88a4bdc46712f5 0x136c47949f9836e 0x27f634a86ca93f7 0x5124ffc7010432)) (q (w 0x1b7a0a2c1470016 0x95417041478f5e 0x240c30b88888dbf 0x280e44380109403) (w 0x1b2c502c77b0f69 0x281e10c86cb8cd6 0x2452367c6990d9d 0x282645f888b056e)))) (q (q (q (w 0xd62505c1b7055d 0x1e943d144b98972 0x1a5e34b86aa941b 0x24ca355c4730c81) (w 0x283e44788c3056e 0x1ad4130868b0db5 0x1b6e383834a8d17 0x2846236847f1361)) (q (w 0x284e4158617108d 0x2856421859d1069 0x285e2cf85a90a91 0x1a460d086910d71) (w 0x190235cc5fd0c81 0x15c1744a198c02 0x78c1114a1b85d6 0x287e0f18572943b))) (q (q (w 0x288646786131199 0x288e4418617119d 0x289644786171265 0x1b82513c24b0659) (w 0x17f42f34a2993c2 0x28b628485709457 0x1cfc517c7af0e3d 0x28ce3d287329463)) (q (w 0x28d6339866d119d 0x28de4a1854f12a1 0x243251cc5fd0c79 0x24ca51dc9110a9e) (w 0x211a51ec6710cda 0x24ca51fc83b0cee 0x171a520c6750cf6 0x19dc4674a438b22)))))) (q (q (q (q (q (w 0x19e44994a459186 0x226a522ca450cfe 0x21e2523c88f0cee 0x1b8a524c8750a9e) (w 0xa1c32046e392ce 0x292e197847f12cf 0x9e41544a4d858e 0x6dc29a4a4f836e)) (q (w 0x294e0db822894a3 0x295641f85a71069 0x295e41a85a31081 0x2966467853b1195) (w 0x296e43285ab1179 0x297619f83450a6d 0x243252fc8690021 0x42530c8f30b4e))) (q (q (w 0x14044204a6391aa 0x14044964a65908a 0x206408d891894cf 0x24ac33b894094d3) (w 0x29b60f0822494d7 0x171c2e283890ab1 0x29c630c891294df 0x29044978677129d)) (q (w 0xc0c13182e89483 0xe1c1c585c894e7 0x1a5634a877894eb 0x29de43885a51259) (w 0x206449a84ad1231 0x1d863d7876094f3 0x29ee17d81d505c5 0x1e124d2c9a50b6d)))) (q (q (q (w 0x29f637787858f2e 0x171253fc7af0f01 0x64440a4a818aee 0x2a163d286e09507) (w 0x2a1e0e6825505d1 0x18ca3c0c9d10f01 0x63440a49d18f22 0x9dc13f82ea9513)) (q (w 0x1e4e50687929517 0x1a02371c6e3053d 0xc3578a8d8f3a 0x7440eb8a8f8342) (w 0x2a4e29c862e9523 0x18c254ac1790fa1 0x17c44234a9788c6 0x2a6e3d287829533))) (q (q (w 0xea54ec1d50435 0x2a64424403b871a 0x1a0c34080029533 0x1a0e50687768d03) (w 0x1942544ca890fe5 0x28a41524a9f8bde 0x1e943634aa185be 0x200a376c6ed1547)) (q (w 0x21f2552c2b5056e 0x2192553c8b503aa 0x204a554c861056e 0x5dc3fb4aab8322) (w 0x2abe0c68806955b 0x86a558c3fd06b1 0x1a6437a4ab3835a 0x1bd615d8a968d33))))) (q (q (q (q (w 0x1e8254bc2f71179 0x12cc3274ab5930e 0x96417788a8956f 0x15dc2b84ab984aa) (w 0x14c02a85749577 0x2afe1d488f2957b 0x1762560c58b0ae1 0x267438f4ac38bde)) (q (w 0x267612c88a88e3f 0x196a562ca29053d 0xadc4174ac78b16 0x22ec15b88ee9593) (w 0x12e625a84b89597 0x20ba4d2c9a5042d 0x2b3e4038acd8322 0x1efa568c1771031))) (q (q (w 0x1f42569c807031e 0x2a8c3c14ad582fe 0x2b5656a883a8f07 0x1d9256bca2905bd) (w 0x2b6e3788ad98ef6 0x2b7633082870cb5 0xb8256fc3110cbd 0x7542b34ae184b2)) (q (w 0x159c56d82e295c7 0x2b963d2876295b7 0x15dc3304ae78dc2 0x2bae34c82de95d3) (w 0x1f32576c5510b85 0x2a8c3b14aef8326 0x2a8e0d6829e8ec7 0x1ca2578c5770b85)))) (q (q (q (w 0x2bce38387298f3a 0x1f5a57ac3070cbd 0x8f611e88790472 0x233a57bc5790ca9) (w 0x15e42dc4af98576 0x2bf63cb875495f7 0x170a57fc43d06b1 0x11ec1ac4b018ab2)) (q (w 0x2a16542873288f7 0x2322581c255055d 0x10dc1ac4b058ae6 0x18f41418642960f) (w 0x2c2e12a82ee9613 0x8a2586c5570c79 0x2b642b34b0f83ca 0x2c4e0df82ae9623))) (q (q (w 0xcca58ac7ef0021 0x9fc1984b178456 0x1e8432a4b198666 0x1c1a34dc69b1637) (w 0x1c1e1a58003151a 0x2a3a546c279065d 0x101c1ac4b1d84ae 0x2c7e13782ae880f)) (q (w 0xbba590c5390c7d 0x27cc0d04b2384de 0x259e4b3832e93e7 0xb82592c43f0cb5) (w 0x48440a4b278d32 0x19fc4684b29920e 0xe0c1b84b2b8ce2 0x13441ab84d2965b))))))) (q (q (q (q (q (q (w 0x134e0cb87c089a3 0x1792597c7470ef9 0x197c43f4b318882 0x1a2e34581a09667) (w 0x2cd607a80fb0021 0x17b237ac6170de9 0x9941554b3784de 0x2cee3d286a49673)) (q (w 0x261633589850c61 0x1ec259ec6130be2 0x19ac2498b3f9466 0x2d0e33884a51683) (w 0x2d161ca83990e0d 0x2d1e1c483810a69 0x16525a4c27f0c81 0x1a6c3984b4b879a))) (q (q (w 0x17bc316469b8926 0x2d3e273888a969b 0xfbc1ee8a3109e9 0x15e42b14a318b3a) (w 0x153c2e44b518b32 0x2cee59d873296a7 0x2d5623e847706b1 0x101a23dc47508f5)) (q (w 0x46c24b44018802 0x2d2c2e14407872e 0x1d943bd87369697 0xe5c2b484930ecb) (w 0x9f414382e896af 0x2a400e803c96b3 0x129424b401d815a 0x2d6e2c7856e807b)))) (q (q (q (w 0x16da597cb2f0e89 0x9bc2f34b5d8482 0x2d8618f865496bf 0x14f629e83f70b69) (w 0x165a5aec54716b9 0xcbc199824f0622 0x61c0c487c110ca 0x2d8e43883571052)) (q (w 0x21b203cc07902e9 0x21b25b1cb6309ce 0x2d8e5b18b6589b2 0x2d9e14182770bd1) (w 0xbac4314b6396c6 0x2dae2c5887e96d3 0x21e25b6c2770c81 0x2dae33a866d16d6))) (q (q (w 0x21b25b7c4df10d9 0xfbc2da4b7189ca 0x2c8e0f38b2296e7 0x21e25bac6070bc9) (w 0x5f44044b7787de 0x2dee189832e96f3 0x11625bec7b10cd5 0x2dfe2728b3506e6)) (q (w 0x21fc5c0c30d1011 0x129459984a5094e 0xc141974b33893e 0x1e8c3d287b09707) (w 0x193c5c2c66b0f63 0xd2a5c4c4a5170f 0x43c3f24b8b8e22 0x2e3e0c18828971b))))) (q (q (q (q (w 0x257c3358a050ead 0x1d5e43c89610a76 0x2192502c0f10fc9 0x16f431e4b91832a) (w 0x1eb44c184f49727 0x19ac3d886549307 0x2e560f382728f63 0xb945cbc6990f71)) (q (w 0xb341994b998cd6 0x1ba638286e89737 0x1c1633582a10f72 0x13d2593c12b164d) (w 0xcca597c5b5165e 0x1e8c32a4b9d8562 0x1c7c2da4b9f8f4a 0xa925d0c3ef12b2))) (q (q (w 0x2a43e04ba38dd2 0x24603180910456 0x17925d2c3ef0b71 0x9dc31f4ba784fa) (w 0x116c59785391753 0x2eae4b08879161a 0x1dec3dac7b50cd5 0x1dee2da87798ef2)) (q (w 0x2eac5d6c87d0a76 0x17845b8886b07de 0x19bc430861d174e 0x12944b0887510f2) (w 0xdd41f14ba790fe 0x99c5d3437589ca 0xd642c7858d0aee 0x21f21f1c86916c6)))) (q (q (q (w 0xfbc2da853b0c02 0x1e943bb8b7110d6 0x17a42f7864f0f46 0x19bc2bb84a507c6) (w 0x16344b0887510f2 0x2d8c1ac858f10fe 0x263c4bf43e390d2 0xaac01581be8eef)) (q (w 0x2d9443847a38552 0x21ba1f1c3e316c7 0xf8e1f18b6f96de 0x17b25d3c3ef165d) (w 0x14245d5c5e504fa 0x21b21f1c3e3175f 0x2ec62c683590836 0x2ece437842110d9))) (q (q (w 0x11245dac6011619 0xf8c30a886d10fa 0x2c345d64bb790ea 0x12945c2864f0bde) (w 0xd641f7858f10fe 0x106c224886b10de 0x15dc43484e509be 0x2edc4b0887507c6)) (q (w 0x21925d6c8790cf6 0x1e2a5dbc1890662 0xd2c2fc870f0e7a 0x14f42da862d07ea) (w 0x14ec33d87750f22 0x2eb65d6886c8a7b 0x2d8a5dcc53b12bd 0x93c5cd4bad975a)))))) (q (q (q (q (q (w 0x60c43287c10fca 0x2eb25ddc189030e 0x2eb61f188691762 0x2e9a5dec0c10555) (w 0x1394298886b0a72 0x99c2f34ba788a2 0x2d2432f4bbf8c02 0xd6421a84371693)) (q (w 0x179a5e0c58f0bfa 0x28643008bc384ee 0x1c2c1a54bc588b6 0x2e9c2ce886a8e17) (w 0xd5c2cb4ba789ca 0x31c5d38bc7884e 0x14242bb86010bce 0x12942448879175a))) (q (q (w 0x21a41f18bc110fe 0x2e9e5d68509178a 0x31c5e2c6010bcd 0x21c426c8bc70a12) (w 0x2f045d68489174e 0xf8c5d9886907c6 0x16d4341864e974f 0x2f1e31286231767)) (q (w 0x14c4299802f06e1 0x2f2e2ad85309793 0x16d25e6c12b05c5 0x11444364bcf8a72) (w 0x14245d38bcb07c6 0x153c31e4ba7975a 0x21a45d88ba697a3 0x10e431e4ba787c6)))) (q (q (q (w 0x16342a7847b06b2 0x19bc338887910e2 0x2dac43e8bc110fe 0xf8c4348bad174e) (w 0x2dae2fe865a87c7 0x2e9e0e683930ae5 0x18e62f486390555 0x218c5d6c12b05c9)) (q (w 0x116431c8255172a 0x20a4272886906e6 0x218426f886f09ce 0x2e560e688750c3a) (w 0x2c7c31c802f08b1 0xb244324bb184de 0xb8c12a82f70556 0x2ec4431812b05ca))) (q (q (w 0x21bc2738829172a 0x21d430e886109be 0xb2c1564b95839a 0x1f941b9802f1783) (w 0x13d422d818308b2 0x2e5437587af0e7e 0x139c41484e510d2 0x129443a861d10c2)) (q (w 0x137c43784d910e2 0x1bac2278bb48dd7 0x21ac1f783e30ae6 0x21e426c887109ca) (w 0x4413886388dd7 0x116231ccb3516fe 0x13d44ac845b06b6 0x1ebc3d2873f0e42))))) (q (q (q (q (w 0x4ac24b87310e66 0x2cd431c8bb110c6 0x12943758393074e 0x21bc273882910d2) (w 0x139443583ef09be 0x218443c84d910e2 0xb7a31cc8750c3a 0x218c27a81cd1312)) (q (w 0x954137845b0ae6 0x2c3424f83c305e2 0x17f45b5865d0bd2 0x1874430863910fe) (w 0x21ac1f7887507c6 0x21e426c887109ca 0x1bae16989668c73 0x60c0c487e510ca))) (q (q (w 0x1ebc39f84f508b6 0x1cc6252866b0f5a 0x21fc5b584cb16f1 0x21bc1f786390e62) (w 0x137c438882910d6 0xf8c26c84e709ca 0x258443c886906b2 0x21c44fb8b6a8c73)) (q (w 0x21a4337867b10fe 0x1e9601980a48e67 0x18044c4c2670bd1 0x2dfe0958496966b) (w 0xf8c399863910d9 0x1c3c1a5463990f2 0x257c39e835d0e67 0x17940d084ff0d6e)))) (q (q (q (w 0x16ec2f785f5038e 0x1d643be897f0c66 0x160c3a287470f32 0x185433a8b2f09ea) (w 0x17923a2c3ef0a76 0x17bc32d477d89fe 0x1e4427a897f093e 0x9123ccc6750e7e)) (q (w 0x6240c385830386 0x1d542da85bb0a4a 0x1ecc3d787970eea 0x1b5433582458f5a) (w 0x11741a5870f0e7a 0x2eac3a284ff08c2 0x21cc4258867094a 0x21f429d86150cea))) (q (q (w 0x161a36ac3ef1052 0x16ec230845d03f2 0x219c3ba87990b6a 0x21fc29d867510e6) (w 0x13d43ca862c8e1f 0x198432e849f0bde 0x185433a866a8eab 0xfbc38787af0f5a)) (q (w 0x21d41d8887912c2 0x21ac43786d50aba 0x139c27284df10e2 0x21f44b083b109b2) (w 0x18e4436887510f2 0x18e6434835907c6 0x19aa36ac4050b8d 0x2eec31c47959306)))))))) (q (q (q (q (q (q (q (w 0x21c443684e71052 0x2e04431463996ca 0xd2a3cbc12b0236 0x644432479995e6) (w 0x219412787c08f67 0x1ce24c1c189030e 0x2e5c33547398e8e 0x2bce3d988088e8f)) (q (w 0x11945c0cb6d0bd1 0x2e5643686390bfe 0x1dde43c89610eed 0x1d5e43a86150ead) (w 0x1dde43a86150eed 0x111a4b0c581165d 0x12d432d4b9781a6 0x15bc02c83ae896b))) (q (q (w 0x1d1c1704bb18ae2 0x1d141f789608e8f 0xafc50247458a76 0x1f924b0c8651552) (w 0x2aa64bd8a05832a 0x21c430184bf0cb5 0x12fe336867710fe 0x127c252865b10fd)) (q (w 0x1c442c0834a976b 0x1b5c3ba86f90b6a 0x1eb4122837b0f5e 0x129433587570e8a) (w 0x1854439884b10ce 0xfbc43a853b0b4e 0x13245bc424590f2 0x10a4122887f0cb6)))) (q (q (q (w 0x20a443e8bbb097e 0x2eec12288288daf 0x13fc36b860310fe 0x20a4435886f1762) (w 0x139c27284df10e2 0x21f425f886d09b2 0x18e41ab8429172a 0x1252122c3e310d2)) (q (w 0x194a25fc66b167e 0x2ebc1224639956a 0x1b5e2a785c2848b 0xaa2388c9d70cd5) (w 0x19023a2c2ab0056 0xd1428647578592 0x109e1a184268a1b 0xeba1b8c33f06e1))) (q (q (w 0xcfc1b943af8682 0x8f618c823c86e7 0x7723d6c33f1659 0x19d44bf41dd8336) (w 0x152628985488f5f 0xd8a2fcc5170bf1 0xce41d04363866e 0xe7e19c839e8743)) (q (w 0x152a0efc19b03bd 0x144c2a6454b8a26 0x17ee28b85fa8a9b 0x9822fbc5170bed) (w 0x14542c44261833a 0x161628a85848b13 0x106220bc33b082d 0x66c0ed44198676))))) (q (q (q (q (w 0x6ce0cc81b283b7 0x14121b0c33706c1 0x67c2814505833e 0x141e0cf85068a07) (w 0x1bd24bfc513142d 0x22458746f58cee 0x26f633a89bc93af 0x293a12fc19d04bd)) (q (w 0x19ec51843298652 0x28c633d8ba0942f 0x2d12527c19b1521 0x19ec5974a918672) (w 0x2cb63348bc6961f 0xa3aac6770ea9 0x1a3c001468d8d1a 0x1a1634280028d1f))) (q (q (w 0xa343c6870005 0x1abc0d040038d12 0x1abe35881a08d13 0x682358c6b30341) (w 0x1adc0d046b38d6a 0x7f636181fc8343 0xd2a35ac7090695 0x1ee4335434b8e1a)) (q (w 0x1ade3ce874a8cd7 0x1a72361c79d0e25 0x1e7c342469d8f3a 0x1abe3cf86ae8d0b) (w 0x1a1a35ac79f0d69 0x1e3c35846878f1e 0x1c263c7870a8d63 0xa385c7730e99)))) (q (q (q (w 0x1dcc35940038ee6 0xd2e3b9834a8d67 0x1c5a350c73d0d41 0x1cf438d470d8e7a) (w 0x1c5e39e872c8e27 0x1cca346c73d0d19 0x1be4360471b8e7a 0x1a3e37c868e8d83)) (q (w 0x140a282c33d0a09 0xcf42834503867a 0x141628885048a0f 0x141a281c5110a05) (w 0xd1428545078a22 0x1cb61a280108df3 0x42399c8330021 0x23b4008473d91c6))) (q (q (w 0x1d3647580108e97 0x423b9c8ef0021 0x1f24008478f91ce 0x1e7e2cf89bc8f3b) (w 0x1b623dcc6731375 0x167451846d98c2e 0x26f633a8b2c9377 0x21b2518ca330e41)) (q (w 0xf342e34b2d88d6 0x14fc2a089f2965f 0x2cfe02b81ea8a7f 0x2c4e00380c11625) (w 0x159a5a2c9810df5 0x1a3436e4b7985b6 0x2cc621b8b308dbb 0x10e62f384390bd9)))))) (q (q (q (q (q (w 0x1a425cac5950b85 0xd6c5e54ba185fa 0x2f4e2ff8bd0978f 0x101a5eaca3316f9) (w 0x10443be4bd7895a 0x2f6627f85628efb 0x31c2134bdb8ec2 0x2f7e347875097bb)) (q (w 0x1a0c3284be18a0a 0x2f8e3b284988d07 0x17a25f2c68f0e5d 0x15e43d84be78822) (w 0x2fae2a78b4a97d3 0x297a5f6cae50ac5 0x11d45e94bef86de 0x2fce20a8a9097e3))) (q (q (w 0xcba5fac7a10ca5 0x2fb43904bf78562 0x15e41cb869a8e43 0x2fb62bb85c68d37) (w 0xf6a5fcc22b1739 0x2fee2ce85b50e3e 0x5725fec2cd065d 0x46c32f8809088a)) (q (w 0x572222c1170f2e 0x15dc2b74bff81a6 0x258415f8b8c9803 0xcb25c6c8650562) (w 0x9c0084c038562 0x26ae12a89aa980b 0x1dba3aec71b0eb9 0x140a3b7c5850e36)))) (q (q (q (w 0x16044f94bdf97be 0xbc41974c078b06 0x302e2bc85b49813 0x303608d84ad0929) (w 0xbaa589c0c71625 0xb1c1974c0f84aa 0x304e11583309823 0x25cc31685390b85)) (q (w 0xf8c2c94c158e6a 0x21a41ac8603176a 0x106400b8be4982f 0x125c1ee81d9016a) (w 0x15a41ed88630926 0x21dc27f826f072e 0x106c12285e50bd2 0x260430b886d10c2))) (q (q (w 0x1cfc51789db0ec2 0x10a43018c1709ea 0x212c433886906b2 0xfbc2ce887b10fa) (w 0x1c541b14be590f2 0xf742a280170d6a 0x25cc392862d12b2 0xfbc2ce89f50f6e)) (q (w 0x1f941898c109833 0x306e0c4818310ca 0x218460ec4e71052 0x129c4048c190c2e) (w 0x21e443388730942 0x21f43bb85190762 0x106260fc86f072e 0x1c6439783630692))))) (q (q (q (q (w 0x5c02080b50d1e 0x30864ac8493092e 0x285c39f8a2f13b6 0x219c1cb8c1f09ea) (w 0x2f9443c83ef1096 0x21f43bb851910de 0x2f2c1d38bee983f 0x91428484230ade)) (q (w 0x21b460f887707c6 0x2f9443d887d0eee 0xf723bbc86b10de 0x8f41cb80a900c6) (w 0x16e443b88650456 0xf442c783cb0626 0x2ed432f88090aee 0x1dd427a849f094e))) (q (q (w 0x1edc4c0872513aa 0x8f643c83ef0b3a 0x2fbe2538c1d1011 0x1e5c60ec4e71051) (w 0x276c32e8497183f 0x13d4587873f0aee 0xfbc2ce839717de 0xf0c2b74bef90f2)) (q (w 0x21dc1f185090cb6 0x188443a886117de 0x8f430a861710da 0x21f45f287770bde) (w 0x1dde43d886f10d6 0x134e2e1840509a5 0x15a42b181f50b11 0xc4c269886497cb)))) (q (q (q (w 0x202424f85910cc2 0x15dc5ec44d3894e 0x180c20d8bb50bca 0x134e43484d306b2) (w 0xd6427f86030bc9 0x170c2bb85910ac6 0x124c27a841107ca 0x2754316853909a6)) (q (w 0x1edc4b98a3315ca 0x168c43489f516fa 0x18145da44d3872e 0x21925f7c59117b3) (w 0xc4c0698a05940a 0x180c20d865f088e 0x129c4048bef06b2 0x1eca611c869093e))) (q (q (w 0x132c40487b38622 0x30962c8865b0cba 0x1e6420c4c278c0a 0x2d41f583e70f33) (w 0x2754249849709ea 0x15dc2b187670e72 0x180c20d89889853 0x185c4308c2706b2)) (q (w 0x134e43d886909a6 0x177c58083c9158d 0x181456349898a12 0x2624563c56f0786) (w 0xf8c122841b06b2 0x21f443484d310ee 0xe5c24944d390f6 0x309e13c865c9313))))))) (q (q (q (q (q (q (w 0x13fc2d183971852 0x9142f285e910ee 0x30941ac84290836 0x21b426985ef1846) (w 0x219c43988690eee 0x21ec43f886f10d6 0x1dde1428b8c89a7 0xf8c4348ac71761)) (q (w 0x168c1cb8b40958f 0x309600b83629683 0xfbc2ce83dd12b2 0xbc40f882e29853) (w 0x2ccc32f81a110c6 0x127c42588730bde 0x2ccc24585d69667 0x30a41cb848f0a06))) (q (q (w 0x1ad438d87150e9e 0x16e429d85470a8a 0x128c43388730b6a 0x19ac34c83ef0942) (w 0x1edc39289f50f0a 0x184c2ce89810eea 0x123e2bb8adc8917 0x127c43e8b338916)) (q (w 0x10c03987069857 0xd6c1ed83e107d6 0x174431685390a62 0x30742228499082a) (w 0x159c1ac850110ea 0x21cc2bb85910ac6 0xe5c309884b10ce 0x21a42e6855d0a1e)))) (q (q (q (w 0x30b624f8adc8e0f 0x30b42c5870710ed 0x25cc5198ae50e4a 0x184c4fa8b7d0f6e) (w 0x1284251849f10fa 0x2b72616cc2b10f2 0x168c43b8c2f8b16 0x127c6158879185a)) (q (w 0x30ae436886b10e2 0x1e52616c9d509e9 0x15223cac59d07de 0x17444c2862d0396) (w 0x184c4fa89730a02 0x1c243ad876d17ca 0xe5c5a084130d6a 0x1c263098b7d15ca))) (q (q (w 0x1d6e2e389831839 0xf9c38488770b16 0x275427a83e507d6 0x21fc43388730f6e) (w 0x21f4309879510f2 0x19743bb86328e13 0x1f042f7824f0a72 0xfc460a85c70b86)) (q (w 0x25cc3a084f507ca 0x1e5443c87351466 0x17bc60f865c8e6b 0x1cfc53f85d70eef) (w 0xf5c2b784f509fe 0x21dc24984950726 0x93c5c649838b46 0xf241ac840f0886))))) (q (q (q (q (w 0x14e42e285c3185e 0x21f4434862d0c62 0x25cc3bb840f8b16 0x162c43e86130e86) (w 0x13d41f2875a8887 0xc341838af28eb7 0x19740e682e510c6 0xe4c2f785d30ae6)) (q (w 0x1a644b98497081e 0x1d6c3a487430886 0x21dc2c587351306 0x1e5443c87090b46) (w 0x21ac438886d1856 0x134c43e861310fe 0x1c62207c86f10e2 0x11c221c0170d1e))) (q (q (w 0x25641ee8c29082a 0xe5c5a08567092e 0x1c945be8ae51466 0x110a269c3ef0f6e) (w 0xf7461484150082 0xfbc249849712b2 0xf7c00d816e8887 0x2a44273882900e6)) (q (w 0x140c2eb84150922 0x110c1ca871b0e9e 0x16d4313853b09a6 0x1184425886710e6) (w 0x1e14335899f08ba 0x1c945be8a3313ea 0x184c4c087750f6e 0x132c1ac407387de)))) (q (q (q (w 0x134e33084438992 0x62440488650626 0x174e60e886902fa 0x2022384c0730aee) (w 0x111620384450992 0xe5c24b84e71052 0x16442c5835910ee 0x1c2443c85d310d2)) (q (w 0x184c5be8a3310d6 0x1cd62c585d28e13 0x46c3cb84d31011 0x1cd443b474390d2) (w 0x1c242ce85a310f2 0x21b4437886b09de 0x5a4414470990fa 0x1cd624b83dd09ce))) (q (q (w 0x2df43db8a330e4a 0x1044249475b872e 0x1dd41ad89db08b2 0x21842da8bfb01e2) (w 0xe5c3ad86170c4a 0x1f942bb83e310ee 0x124a3bbc3ef08c6 0x1044431c56f0726)) (q (w 0x174a4c1c2450a12 0x125a579c86f0eee 0x158c3b38739088a 0x179427384ff1052) (w 0xd641cb86030836 0x15dc1f1859110ee 0x21e443585d310d2 0x21b4437886b15e6)))))) (q (q (q (q (q (w 0x21fc384887b10fa 0x21dc2848ac6888b 0x16742d1887510f2 0x1112563c86b0b4e) (w 0x1c2443d8ac709de 0x103e43f8871081e 0x1a3a222c6130f6d 0x11c00b8719016a)) (q (w 0x256424984970e13 0xe5c2b38a171852 0xf8c58788770a8a 0x167442588670aee) (w 0x1d0c60e4af387de 0x260c43b8397092e 0x1854436887515e6 0x1d844ed8a2f0f2a))) (q (q (w 0x2754222887b0e7e 0x21c422d83ef09ea 0x21fc43e88790b3a 0x21f424588708e87) (w 0x127c247886b10f2 0x14f42f78c188917 0x219c4398981047a 0x8f643c859d10fe)) (q (w 0x1d3c61485050e41 0x167435a871b0e2a 0x158c27f8bca891f 0x26ec3ba835b0ec2) (w 0x21d424785450b6a 0x21dc1cb823d0c2a 0x219c439857707c6 0x21e41f7859d10fa)))) (q (q (q (w 0x734516423d90f6 0x305c11e8bd88a7b 0x128c250848b10f6 0x21fc43588710e86) (w 0xf9c383423d88b6 0x25cc572886d09ea 0x2df4392873913aa 0x10f42d1844513ea)) (q (w 0x162c1ac88770852 0x116c43f88690b22 0x1972245c87d0c26 0x6442f78809062a) (w 0x93c29c88650c5a 0xfc43e085c70b86 0x27544b984f507ca 0x184c43f844513ea))) (q (q (w 0x1d0e21e8b248e43 0x125c08b812116d1 0x17bc13e83d7182a 0x170c29c865d0eaa) (w 0x132c1e488090f66 0x1c843a1835915ba 0x21c443486130916 0xf5e22d887f10fa)) (q (w 0x197c245c2790bd1 0xd64301843d086a 0x174c390c8690b22 0x21ec39087430906) (w 0x21fc435887107ae 0xf5e437840f047a 0x162c43b85a30e0d 0x1ce44b98ae510da))))) (q (q (q (q (w 0x11144fa8b7d0e4a 0x184c2c588770b46 0x120e22d887d15ba 0x219443688691551) (w 0xd64301865f0626 0x21fc43d88690b22 0x2024241887b17b2 0x127c25184a1094e)) (q (w 0x21c4207823d07ae 0x8f643f886f10d6 0x2e1a1ebc3131721 0x21ec207c6130be2) (w 0x18ba241c57707c6 0x174e2a385bb038e 0x160c2c0871b0342 0x1a54230845d0c9e))) (q (q (w 0x1ed43ca8973141a 0x184c2f889f516fa 0x682383c3ef0b3a 0x14942c187218386) (w 0x14ec28385b50b76 0x260c38d88750e9e 0x1a54230845d072a 0x1e545a18afd1466)) (q (w 0xfbc4fa8b7d0f6a 0x914208859d0906 0x129443c870710f6 0x21dc43988671096) (w 0x1d562288bca8907 0x185443688750a12 0x1c1c43d82450906 0x212c433887310ee)))) (q (q (q (w 0x120e43c84a510fa 0x8f2383c4a50e0d 0x1c1c24484ed07a6 0x21cc433884b10fa) (w 0x1ce2ce80728f67 0x21944ddc31317f9 0x133c27388290312 0x21fc24484ed15ba)) (q (w 0x1f94436835506a6 0x1c1c2bb887d08c6 0x1ecc43988671096 0x184c3ca886d00e6) (w 0x127c599407390fa 0x21f4383887f00e6 0x1ce43988671096 0x14c2383c76d0b09))) (q (q (w 0xbaa3b6c3670aa2 0x2eec41447b384fa 0x104424a4aa989ce 0x2cce5548878964b) (w 0xcc2039c86d00e6 0x2e361898b69849e 0x63443287c11012 0x2f663f281950326)) (q (w 0x14245f2c3670a61 0x14e429d887517f7 0x1d6c34a88770b6a 0x30561f7859d0f6a) (w 0x20a40be8c1b1011 0x305e30b886109ce 0x116c2bb8777182a 0x1e5c24b47778b3a))))))))) (q (q (q (q (q (q (q (q (w 0x20a43878bb7072a 0x14ec2dd822b09ce 0x260443f850910ea 0x1ed434a8b7d1466) (w 0xfbc2ce875b10ee 0x8f41a98bb110f2 0xf4c434875b10ee 0xfbc2ce848909da)) (q (w 0x21b443c887f0eee 0x305c43e807310f6 0x1c3e43e886d10fe 0x14ec29287210b75) (w 0x2bf4425887310ea 0x16743da869513ea 0x14245d8472190f2 0x1c6c3a785070e42))) (q (q (w 0x30542bb85830b02 0x1d6c43b848306a6 0xf4c433887310d2 0x21b422e84610912) (w 0x167443e807310f6 0x1c86387887907de 0x120c3adc3531761 0x15dc2bc88770a12)) (q (w 0x1c8430a89bd10ea 0x21f41e988690e1e 0xfbc039887b0912 0xe5c43b448390f2) (w 0x1c86284876c8e1f 0x2d0c01e80b50831 0x21b455484828eef 0x171c1c485c48907)))) (q (q (q (w 0x26f639083e28f2f 0x14da5dbc2c30555 0x108c52f836f0376 0x15bc5d88245074e) (w 0xe9e43485090e42 0x30561ee8c2507b5 0x124c24b89590e12 0x21dc1cb8567142e)) (q (w 0xddc1b3853912f2 0x219c2bb8af3161e 0x21d41f7859d1096 0x14243ad89828e13) (w 0x285a3adc48910d2 0x1d6c43b83971842 0x28bc4ed87610e12 0x1854436873f10ea))) (q (q (w 0x219c1f7879509ea 0x21ec43e83d31096 0x1722241c48300e6 0x120c5994709849e) (w 0x26f41d3448390da 0x285e554886c874f 0x1c5420c83491829 0x2d400186850e56)) (q (w 0x125c2498041002e 0x28bc4ed83db07ba 0x15ba001c4f50e7e 0x13bc24143498a12) (w 0x21dc5fd83e28e57 0x1ad438a8c15072e 0x15dc2da85390a8a 0x21d42ce886710e6))))) (q (q (q (q (w 0xd4c5e389589553 0x14242b78bb10726 0x2aa460a870f07a6 0x122443e886910ea) (w 0x1c5443c83ef0b3a 0x1c3e43388730d6a 0x1e2438785f90f5d 0x1a5411e83770696)) (q (w 0x1edc3da89730e4a 0x21cc43c859d13ea 0x13b443e83d310ce 0x129425084a30912) (w 0x1cac039887b0906 0x1ebe20d85e48e1f 0x1db46118359087e 0x21dc1cb856309fe))) (q (q (w 0x2fbc4348577137a 0x19824dec4a510fe 0x2b944de8aa9862a 0x129c404849f16fa) (w 0x21da4dec4a510fe 0x168c5638af38e42 0x21ec24483d3137a 0x129443f870f00e6)) (q (w 0x180c3d749bd8906 0x2b1e2fc862c8f5f 0x1f9423880390225 0xac44328961057e) (w 0x146c27883da92c3 0xddc1a58789158e 0xe5c2b187af06b2 0x162c2c888770a16)))) (q (q (q (w 0x219c43988690aee 0x21fc25084a310f6 0x2b944fa8973094a 0x169c3db872516fa) (w 0x25843e0434b90ea 0x13b443e8197047a 0xc4c2f7898510ca 0x169c1a58661176a)) (q (w 0xf4c38789bd10ea 0x202424f848910fa 0x120c252887f094e 0xd2e436872b00e6) (w 0x28bc4bc8775179d 0x21ec2478c1510ee 0x1ad438a83ef10ea 0x179a247c86710e6))) (q (q (w 0x1ad6133851b8c0a 0x123c1cb88770a12 0x21d443d837706ce 0x13b41e9823d0aee) (w 0x128425180730912 0x19a424184a510fe 0x185c430886d0c2a 0x285c43c887d0696)) (q (w 0x129c43f88091552 0x1ce241849f094a 0x15ba11ec311065d 0xe821a5c58d074a) (w 0xe861ef83db008a 0x1d7a039c07316dd 0xd4c2cb44838d22 0x179a247c34907c6)))))) (q (q (q (q (q (w 0xe1429944a18bde 0xa0c3d144a38a6e 0xd241e18bb08e1f 0x178432e472b8a12) (w 0xe2c4e1496185d6 0x9ac2f34387870e 0x4f417649bd8c0a 0x1ee25dac1e71667)) (q (w 0x18ba5e3c241057a 0x2c2134bcf8b66 0x2cfc1754bef875e 0xaf41208326967f) (w 0x195432985f5180e 0x305e2c085b497f7 0x2bcc43a43e987d2 0x2e52579c5a70b46))) (q (q (w 0x26125cac3530aa2 0x15442864c198bde 0x306e2c589c31762 0x128260ec26f0551) (w 0x1cc5b144a189fe 0x2d8e1158a8080e7 0x12de25d84b706b1 0x165a25dc24f0665)) (q (w 0x30862b78c1f879a 0x6f2611c323053d 0xbe2998531005e 0x309615782770559) (w 0x15ba615c45b0c81 0x11941ac4c318b1a 0x30ce436846588de 0x2f225f2c55317c9)))) (q (q (q (w 0xd6261ac5310706 0xcca61bc48108f2 0xf244ae4c3985a6 0x1554584495d887a) (w 0x30f62c685c29877 0xc4c61fc2d3065d 0x62440487e510ca 0x190a620c17d0306)) (q (w 0xe945ad4c4385a6 0x182c185865e96b7 0x311e1c48b08988b 0x2c22624c5390a61) (w 0x21d443c8c4b8a9e 0x3002626c5a70b3a 0x312c0394c018726 0x313e16286409897))) (q (q (w 0x259a628c287065d 0x6243f288650596 0x1cc430d88610306 0x3134625887907de) (w 0x21fc43684e71052 0x1cc43d8b6f10e2 0xfbc5dd887892cf 0x259c43a86190e62)) (q (w 0x21b42738829189a 0x2dbc43f887b00e6 0x3104414487b90e2 0x21c443d886d09ce) (w 0x1674524487b80e6 0x13fc2b849678b4e 0x21ee5b2887a9493 0xb2c5ddc2c91409))))) (q (q (q (q (w 0x104e2098bf29883 0x2e3a5c8c7091721 0x2e3e23987e509ce 0x21c4039887b10da) (w 0x312e08b817497e7 0x2fca61ec4011879 0x21ee039887b165a 0xe2c122844910d9)) (q (w 0x30d42258244965b 0x21a44bc85090706 0x11bc22482448897 0x2fce43d807310da) (w 0x1a541ee80910b75 0x1cdc1e383c10e46 0x260c1f783931762 0x154c43c848f07c6))) (q (q (w 0xf4c43485090a9e 0x21fc25284890cd2 0x180462740918a72 0x21d430e8861091f) (w 0xcca048c0911307 0x2fcc0484c4d8592 0xba048c07310f6 0x218430e88750a12)) (q (w 0x1d6a627c6431882 0x2446274c5387c6 0x2dbc5f9887b00e6 0x11cc5dd409190e2) (w 0x21d430e886d10c2 0xf4c596844b0c7e 0x21c4247844b8bfa 0xf8c3958b6a965b)))) (q (q (q (w 0x21821f1c8690aa6 0xf8c43a861d165a 0xf4c244844b0c7a 0x2445b785fd10e2) (w 0x2dda048c07310f6 0x219c43a80030a9e 0x2c3a1f1c6691096 0x1792225c3ef0af2)) (q (w 0x142e28c850b0892 0x21ec2e6886907c6 0x116c2528635072e 0x2c3e436807310ee) (w 0xfc443c8b910f81 0x219c00183e507de 0x19a443d85cd1096 0x21ec2248b348007))) (q (q (w 0x1f94001861d10c2 0x116c252807308e6 0x21b45878877072e 0x1f06048887110fe) (w 0x129c32f83151011 0x142a1f1c3e3093e 0xf5c404450b90d2 0xc24f84a70cbe)) (q (w 0x11cc3f2850b07c6 0x116c43b83970b9a 0x21b443d80730bfa 0xe04888710f82) (w 0x1dd451789db0e69 0xe5c1f785790b6a 0x153c4c143d7894a 0x1cc43d83d710f2))))))) (q (q (q (q (q (q (w 0xf5e29c88770cd2 0xf5c1f1c6010c79 0x21b4039887b10fe 0x1dd45ed8b3087af) (w 0x15dc1e685b506b2 0x154c13f865f0cba 0x3104430861d10ea 0xe5c334886907de)) (q (w 0x17f431e85390c82 0x2f62285c07310f6 0x21d430e88610596 0x21dc28588790a9e) (w 0xf5c2fe86410c7a 0x21c4001807310f6 0xbaa001cb6f0122 0x2e3c039409184de))) (q (q (w 0x21ba1ebc86d10e2 0xfbc605450b89be 0x1f0613585e88e6b 0xf9457848098c02) (w 0x1cfc3d084f50c9e 0x314c43b484b894a 0x276c4c085a315e6 0x153c5e885ef1096)) (q (w 0x1cc1e9879510f2 0x12941eb800310f6 0x15dc3ad484b90e2 0xfbc39a85b510ee) (w 0x1edc43c87750e72 0x14e44b3854f1302 0xc43d807307a6 0xf6a430c871094a)))) (q (q (q (w 0x2d43cc83eb06f6 0x2d042be803d0856 0x15dc3ad8877072e 0x1ce431e85ef0c9e) (w 0x26043db87a10e4a 0x17341e9886710e6 0xf5c001807310f6 0x21b44258871094a)) (q (w 0xe9c017475b90c2 0x168c43c88770a12 0xf4c430875b0b3a 0xe9e436848910f6) (w 0x12943ca8a1710f1 0x28123adc00310e2 0x190443882cf05a2 0x218603983d71097))) (q (q (w 0x21924b3c3c90b8d 0x16ec115831f066a 0x218a19ac2f107de 0x91612284110bbe) (w 0x139c1f587311051 0xf421580b50f32 0x91443b83971682 0x21e42aa83590762)) (q (w 0x193c3298577066a 0x21842f785ff0c6e 0x1734433887310d2 0x21c4252807310f6) (w 0x26043d0877510da 0x21d42d387b70e72 0x1d6c29c8003074e 0x21ec1eb83e310fe))))) (q (q (q (q (w 0xe436850b00e6 0x21ec1eb85fd1095 0x179a001c0730006 0x1a32039c5e517ba) (w 0x14245f24245815e 0xe9e35b8688866b 0x2d9400143d78a0e 0xf8e2c683588007)) (q (w 0x6fa285c591186d 0x18241ac47318a9e 0x190c165802e8eb7 0x218614382ea9097) (w 0x2b72431c12b02dd 0x30c2433c3590b1e 0x17c432943a38746 0x21d61aa84ce90e7))) (q (q (w 0x8fe11f82410d21 0x6a62a081a90a49 0x17de38d878b0bed 0x125a43bc3c315fd) (w 0x260e3db887b8e72 0x17da502c2b1053d 0xacc0d044338866 0x10ce219864e8bef)) (q (w 0x17921fdc3fb1561 0x1d0c1ac4a17883e 0x5ba1c3c58b070e 0x4ac24b87439676) (w 0x2bc61e18b069563 0x1424579c54f1095 0xc5b8886a960f 0x21ae38d878a8007)))) (q (q (q (w 0x2f2a0ecc1d90ad1 0x176a587c5310716 0x164456e4b2d8bde 0x9ce13982ea9677) (w 0xaa24efc9df05c5 0x182c3204b6b84aa 0x2dc6305865e96df 0xf3432e4b778622)) (q (w 0xe2c31a83590622 0x30ca5c7c43d10d2 0x2e3c2e18b918b22 0x19fc432886916ee) (w 0x19ec43c867710fa 0x1d6a5bbc67110fe 0xc44330865f0b22 0x19123adc8690aaa))) (q (q (w 0x19725c7c2cf0c16 0x2f2e1888bbb8c16 0x16fc5ecc2cf0659 0x2ddc5c783111796) (w 0x19dc43e867f10ca 0x19c443f867b10f2 0x2e44188866096ef 0x19fc432886912ba)) (q (w 0x19ec43c867710fa 0x2e3e5bb867110fe 0xf2432e844106b1 0xe242de875b0622) (w 0x196419645bd90d2 0x2f2c2e082cf0c8a 0x21945bb8b8f0b7a 0x21e433b887d0cfe)))))) (q (q (q (q (q (w 0x21c4338887f0cf6 0x196c4ae863c8b7b 0x1916302865c8b83 0xb8a32cc7250ecd) (w 0x1a343c5475b8d32 0xc5b285bc90d3 0x16f6141832e8007 0xcb243cc2830cb9)) (q (w 0xa1c31f487d8456 0x2d9628485e690ff 0x301a5bbc38b0ab5 0x48424a4b8f8bea) (w 0xac06080109723 0x2f6e0f285729797 0x85a5eec1331405 0xafc44d4be5839a))) (q (q (w 0x302e015801097e7 0x1ee2618c5090ae9 0x7341124c33968a 0x15142a38c069883) (w 0x2bee2cc8afa8a8b 0x1a3a5eec13517b9 0x1a22627c123024e 0x1a32629c22d0466)) (q (w 0xd6262ac1250252 0x162262bc4c50982 0x101452143bb8776 0x8b411981a09487) (w 0x316e30c898098b3 0x20aa62ec30905d9 0x13fc6244c5f969e 0x223c26c888a9893)))) (q (q (q (w 0x10fc21a85e498c3 0x3196040822698c7 0x202a633c1891055 0x9341124c6982fa) (w 0x31b60ca87e698d7 0x318a637c4e91111 0x13844444c718a12 0x31d621a842698e7)) (q (w 0x1f9a63bc2790cbd 0x7b41144c798306 0x11d461e847a98f7 0xb4011810a88eb) (w 0x15c41e283ae98fb 0x21ac5634c7f8aea 0x2b1e1878bfc90d7 0xcba640c13902b9))) (q (q (w 0x33c6404c83861e 0x57c05c8162819f 0x2b41c7801c8173 0x32062cb8348803b) (w 0x2f12642c38b06b1 0x189c3274c8784d6 0x1df63be8b509913 0x322e17680c305d1)) (q (w 0x29ea646c3cd1601 0x2cc5274a7b8242 0x20640bd883a8167 0x283c23987f6991f) (w 0xbc41714c91856a 0x325612c85d89927 0x8a264bc5770b71 0x1b3c10b4c998346))))) (q (q (q (q (w 0x32760bc88189937 0x17b264fc0bf0021 0x7cc54744218842 0x328e0db82ac9943) (w 0xcc2652c1bd0a6d 0x75410a4ca79926 0x3246648888e9953 0xb82655c4ff0ad1)) (q (w 0x1bb416f4ac5958a 0x32be0f48574995b 0x1fc2658c7630acd 0xdb429b4cb3832a) (w 0x32de1b38358996b 0x2a3a649cc930cc1 0x15ca0d3c1af034e 0x73458541af8aee))) (q (q (w 0x17bc34185b69617 0x1a0e32186410a72 0x85265cca9b0bb5 0x96414f4cbb8d9e) (w 0x1b163628214997b 0xcf619e8511151d 0x32fe37d8147053d 0x330601380290a6d)) (q (w 0x330e0e781d3151d 0x85416f81a316d5 0x327a5b5c6cf0d32 0x331615682a901ee) (w 0x24aa3c9c7930ca1 0x3dc0df4cc7835a 0xf8a664c2ab0552 0x15542e143e394ea)))) (q (q (q (w 0x9dc642863e9997 0x309e2c78c26990b 0x179461383431909 0x2db463185fd0bce) (w 0x15d2613c5fd0bce 0x26921e2c571078a 0x1efa4d2c67d0476 0x1f2a666c06b00ee)) (q (w 0x3336666883500ce 0x23dc41a81891179 0x33461c58556999f 0x1f1a663ccc7111d) (w 0x334e461882f030e 0x2ea62f38cd11751 0x7a400287ad1949 0x20d408c88128f5b))) (q (q (w 0x46440f4cd59146 0x14da66bc8b11086 0x79400881b918fa 0x1214135827b0f5a) (w 0x15d461a83530c76 0x126c26b84e11902 0xd0c613844900e6 0x318c2f385e5018e)) (q (w 0xd2c642449b9752 0x318c24d844900e6 0xd2e2f385e50686 0x126e05689b919a5) (w 0xd2e2f3834b16d9 0x22f23d6c3ef07b9 0x16d42db83ef0476 0x2ea60c8880696db)))))))) (q (q (q (q (q (q (q (w 0x15c25b9c67b16e5 0x19aa631c3c50b2e 0x31f617b8aeb95d6 0x321645e8077105d) (w 0x1f663ec82491199 0x89411180511809 0x33661768c8b180b 0x18ba66dc1971075)) (q (w 0xa0c2f347938f26 0x337e04689ec99bb 0x17142e483cb0b29 0x338622d810c8b2b) (w 0x42671c4e7117d 0x337a672c089011a 0x50c4f64cdf8112 0x128c1b84ce78282))) (q (q (w 0x33ae13f82e899d3 0x109a676c35b0a6d 0x139c32f85e9086e 0x886110817499df) (w 0x223a678c4e7139d 0x9dc6754cf389ba 0xfc41fc88fe99d7 0x1294253882487f3)) (q (w 0x33de20085c899eb 0x141267cc58b0b89 0x33f63488cfb8ea2 0x1e721edc39707b5) (w 0x23604680850112 0x249a3cec1b5055d 0x33fe67a88170966 0x1eea680c5fd0cb9)))) (q (q (q (w 0xc0c1974d03831e 0x264e13589929a0b 0x3412683c2cd1a09 0xf342c94d09859e) (w 0x197c32e81e30b27 0x14ca685c28319d6 0x38c0ba4d0d8a72 0x33ac19741418282)) (q (w 0x34460f185749a1f 0x29e25f3c5ef17cd 0x13fc6864a7999fe 0x34362bc884099ff) (w 0x344e32e85930cbd 0x342e1818d0b065d 0x345626b84d9084d 0x345e66081b9044d))) (q (q (w 0x3466040807b0e65 0xd6265fccbf064d 0x89a201c4030812 0x327c68dc0250056) (w 0x27dc25c84ce9a3b 0x347e22084430792 0x334631f8cd10c81 0xbaa690c59f0b75)) (q (w 0x9f41438b5900ae 0x1f404187329a47 0x20e02981ec80fb 0x14ec2db4d25844e) (w 0x34a62d4823b1a4f 0x432695c5e10a19 0x10045ca4d2d8072 0x19825cac355069a))))) (q (q (q (q (w 0x171268fc65d1a3e 0xc2c32e4d2f8a9e 0x6544174d318c16 0x6543f04d338fc2) (w 0x164423288369a6b 0x20ea69cc8331a6f 0x182c31e4d3b832a 0x34ec4fb865e9a7b)) (q (w 0xb3c168882f0fc2 0x1554305883304fe 0x34fe2c5865c9a77 0x182c69e8d3b0c81) (w 0x27dc2c8865a9a77 0x2b3a69ec83308f6 0x34dc33183150622 0x20cc2aa8d3d1076))) (q (q (w 0xcbc41746638c6a 0x2b3e403883b0322 0x201c56783111599 0x34f441d86630886) (w 0x20cc2aa86350c76 0x34e42e1463b9a76 0x18ec69d883312ba 0x2df457285648c77)) (q (w 0x64c3f0466383aa 0x34dc305865a959b 0x18ee4198d3b0c76 0x2112557caaf0fc1) (w 0xe5c24b4acf8bd6 0x34e612583309a6f 0x20fa69dc40b06b1 0x15e43bd4d3d8a9e)))) (q (q (q (w 0x7542b2477b8cde 0x350e25288389a83 0x35162d584e51069 0xe0e1c5838312f1) (w 0x20da1b6c36d106d 0x164136873306de 0xdc400384269a8f 0xdbc21187329a93)) (q (w 0xd641d28d489a97 0x2ec42128732874b 0x352c1d2835306d6 0x1646a385ed0872) (w 0xdb428488330ada 0x10941d68732874b 0xd9c1b58bab17de 0xe941e2836d06aa))) (q (q (w 0x107c5ba436b8a12 0xe941e2836b06b2 0x2dd21d6c5091066 0x141b8841f8836) (w 0xdac1ac83ad075e 0x142441983a5078a 0x142420f436b86da 0xeb666e82aa874b)) (q (w 0x11542ad802f04ce 0xe941ac858d1756 0x20cc00281e506e2 0xdac2ba834906da) (w 0x352c5d5436b8a12 0xdae1b588370a12 0x854666822b014d 0xd9c41b436d8436)))))) (q (q (q (q (q (w 0xe96300836b86d6 0xd2a20fc509184d 0xdac2848267074a 0xdae284836b178a) (w 0x16341d2c55106b1 0x156c1a98c80884b 0x180422ac605084a 0x329413385e70872)) (q (w 0x1402c81e50692 0xdac4bc85091066 0x31c0dc873296eb 0x321c2f285e703d2) (w 0x6e40f44bb18c02 0x179c063826b0e66 0x181c22a4bc58bca 0x20cc2b68bb1178a))) (q (q (w 0xdac4bc85090a6e 0x35c345445596ea 0xa8c14f8231046e 0x1e6c36786e9042a) (w 0xaec2cf82d50c5e 0x20ac509882903d2 0x20f441381bb0372 0x35e42381cd0346)) (q (w 0xf1c6a286cb06d9 0x15441ac83a30782 0x4443f0436d9066 0xdb44218b0f01ae) (w 0x84175849d084e 0x32940f480071982 0x25e429c85cd1052 0x11541a481cd0346)))) (q (q (q (w 0x19b414482870bde 0xaac50988471092 0x18143038bab1796 0x2f1413e82831066) (w 0xdac29b8b751762 0x108c41b40d78a12 0x2eac06b81b90e66 0x2dd41b585090a6e)) (q (w 0xdb6367873a81af 0x17e21e3c49f0cc1 0x8c4348845f0f1a 0x16dc3cf86330c5e) (w 0x1b940a386950f22 0x4443f082bb053e 0x7fc2cf8ca50056 0x14dc0d1883d104e))) (q (q (w 0x1efa088c82b0cea 0x16d411583f3014e 0x28544c087750b6e 0x2af41d5804f106a) (w 0x44441481b90e66 0x99c13b827b1426 0xe3c30285e704aa 0x156c58786750712)) (q (w 0x107c2c588471086 0x14dc29c85cd0c8e 0x15dc2ba836b12f2 0x13e28480d70ae2) (w 0x15c402783c50b2d 0x20da027c50901ae 0x109430385e50836 0xdac4bc8833009e))))) (q (q (q (q (w 0x13e28480d70ae2 0x20cc212826d0871 0x35c2b8836b12f2 0x13a053c04f0a12) (w 0x18142cb404f84da 0xf14053804f0bce 0x13e28480d70ae2 0x28f449a867712ad)) (q (w 0x2cac4f388c2814f 0x14044c687b481af 0xdae09089828223 0x1fca1c7c3890ab5) (w 0x1f8222ac90908c6 0x115448a445f88c6 0x127613e82a888ab 0x19422b6c7750b69))) (q (q (w 0x14c11145978f02 0x1e060f289be8d17 0x2102345c68b044d 0x26dc10b83dd174e) (w 0x20d466685ab07e2 0x34f23cdc8290f7e 0x1e7e4158a130c3a 0x260e41f804f1089)) (q (w 0x165431f843f07c5 0x22453643e38c86 0xbb40f08c9e8113 0xb4c5c1443f85d6) (w 0x26e466d87be931b 0x127c57485b89373 0xfbc4c087950eea 0x279e3068358937f)))) (q (q (q (w 0xd6251ec0d10229 0x16944da4a6d8c1e 0x30dc1688a3c957b 0x38c0748a02961f) (w 0x143e1a2850e9657 0x334a5bac3431795 0xd0443b4ba79372 0x2bc61a18af090ef)) (q (w 0x2caa03ec08700f9 0x180c25a408781d6 0x2bee3378afa896b 0x33a595c59d16e5) (w 0x19b443940cf8612 0x2bde3378af690e7 0xfa23cec0fb0f39 0x185c0d443e98b3a))) (q (q (w 0x2dce18c8c908353 0xcf23d6c59d0f59 0x19d4694433d833e 0x1e6619d87989763) (w 0x126a39ac67b0e69 0x19d44c8449b82ca 0x2cf63368b3c9323 0x1e525d9c66f1765)) (q (w 0x19d42e947958cf6 0x2f1628a8c068ba7 0x15125e5c34d1835 0x14545c745458a26) (w 0x2db633d8b6c971f 0x14fa0d3c199034d 0x16643bd453f8a26 0x4462d081108ef7))))))) (q (q (q (q (q (q (w 0xeba341c66f0d05 0x2fbe2b7857100b2 0x35021f4c66f07d1 0x168c39a4c078b4a) (w 0x26962cf89a48e6b 0x112a5abc5a316ad 0xd4c5e5444b8b46 0x2db62cf8b6c9797)) (q (w 0x44260dc67318f9 0x138c67741118c32 0x26fe33d89be98fb 0x320649a817d1049) (w 0x1492648c53b0a45 0xfc43ee4ccd8a02 0x34941114cd3920a 0x33be160832c99b7))) (q (q (w 0xeba692c7510a0d 0x9e415543c18782 0x301602b8c049a53 0x34f629984a30ab5) (w 0x340a6a0c4dd1211 0x1640f44d03831a 0x35162b8856f00b3 0x16651680590691)) (q (w 0xcba241c4830a95 0x6d4008454b8582 0x13a43e54cc5998a 0x1f441f988f69a8f) (w 0x3526263865e87e7 0x2c12674cce90a6d 0x33c2582c393072e 0x2a341554d4b8012)))) (q (q (q (w 0x353e1cb84989a9b 0x35463f981931a81 0x354e48985f1122d 0x355628784e919d1) (w 0xcca6abc3970ad1 0x27a43294d598582 0x2f41754c0d981a 0xc0c59f8a729ab7)) (q (w 0x357e181854a9abb 0x17126b0c0f10555 0x9bc66e4d638ad6 0x1d963b285689acb) (w 0xc0c539821d0659 0x1ace35986f694e7 0x357237bc1e319b1 0x1a5457d4d5d84c6))) (q (q (w 0x35a618283309acf 0xaaa6b5c26f05d1 0x30761378c1d0056 0xcba6b6c2630555) (w 0xbc41744d6f8592 0x1be41b785349ae3 0x182421e86409ae7 0x9c01282ac9aeb)) (q (w 0x35e605e82aa9aef 0xaa26bdc0f50555 0x115c29b4d7d836e 0x19b45c288729aff) (w 0x2f9e5f386529b03 0x1ce43d08d83892a 0x19426c2c7b71302 0x184c6c04bed97da))))) (q (q (q (q (w 0x2fd64c08bf49b0f 0x17626c4c2590541 0xb3c31f45978b2e 0xbdc12c85969b17) (w 0xbaa6c6c6730c36 0x21845af4d8f8616 0x136c26c837090c3 0x27fe4ff83269b23)) (q (w 0x364e26f84e511e9 0x365647d81ad1111 0x16940ea8cb11579 0x365e2a7802e9963) (w 0x1e0e2ec87830429 0x2b6a6ccc5fd0c7d 0x246256dc1d50b4a 0xd626cdc8f7072e))) (q (q (w 0x2b9c14f4d9d880a 0x186c28081ad180e 0xc1c1744ae784b2 0xedc217875c9b3f) (w 0x17641be81c90a9a 0x149429485690bba 0x14040ea8ae7042a 0x2b644c589fd0b52)) (q (w 0xa7c3708a9b0dca 0x153630e81ad04b2 0x88a372c2cf0479 0x24fa3aec1a3039a) (w 0x3643f94ae78c3a 0xa8451482e49b43 0x48409588069b47 0xf6e2d183da9b4b)))) (q (q (q (w 0x1fea6d0cda11115 0x1f426d3c1ad01b2 0x13d26d4c17f0306 0x32f26d5c4630cee) (w 0x27641ee4dad835a 0x32ec33549d9842e 0x36be1ff85c89977 0x32826d8c66f0f69)) (q (w 0x10e10c82150086 0x1fda362c6c5064d 0xa92650c83b0302 0x7726d9c0af04ae) (w 0x36d616f82e1008e 0x36de07380ef0021 0x36e606b860b1489 0x23dc6ddc4e51211))) (q (q (w 0x24d430289309b7b 0x370630089309b7f 0x24242738d611941 0x370e141827d1186) (w 0x370a6e2c07711ed 0x370e1418287065e 0x20ec48c807710c5 0x218e48484e709be)) (q (w 0x1c126e3c4e71211 0x37264478db9141e 0x24cc3098259065e 0xa1c302860b1262) (w 0x372e6e1888f0506 0x185c49886011265 0xcbc06b4dcd8c36 0x372c43186970f6e)))))) (q (q (q (q (q (w 0x223c6e68283050e 0x21c42d580d51b86 0xcb46dc87b690c7 0x1a5c4fe82170456) (w 0x20ec03b816f0d52 0xbac0e6811702e2 0x16ac43188a916b2 0x21c4141828704fa)) (q (w 0x3546e1888f1b9a 0xe8c1d248639b7a 0x23dc4958509005e 0x167c2d585a9125e) (w 0xe9643888e114ee 0x314253bc2591b81 0xdfc2a44dcb8506 0x24cc50786310c5e))) (q (q (w 0x34bc2a783e28a93 0x24ac3af85490c16 0x8ec0d68691125e 0x86c11581c3045a) (w 0x238442c8929042e 0x230c43882830bde 0x27d44b9866b0d9e 0x223c6e68dcb1b72)) (q (w 0x29dc50745499b86 0x223c6e682a3054a 0x37242ec8dc094ef 0x1a343a882570a06) (w 0x7540e781a10d22 0x216449488df03a6 0x6944fa87850bde 0x1ba453b81ad0356)))) (q (q (q (w 0x223c6e68db90cd6 0x24c412c8c1a9b83 0x37343058601126a 0x36243dc8dbe9b93) (w 0x15241038dc9141e 0x1c0c3748a771b82 0x223c6e688710cd6 0x372c6dc88c31b86)) (q (w 0x36fe26f890894ef 0x139c41d4dc19232 0x43c3fb84550302 0x24cc507898508b6) (w 0x373414182890bde 0x230c4318dc3111e 0x20ea6e4cdcb1b72 0x68409b868d00da))) (q (q (w 0xc9c17f82fd1032 0x96c0d281ab040e 0x24a446f87050546 0x19ac374870310b2) (w 0x1a442c185b69b9f 0x14cc3a8892f0a72 0x176427f85031b2e 0x68c0d6828d1256)) (q (w 0x21c442c8929042a 0x1a5433586cf111e 0x37464fa87850f6a 0x19443b883bd0b09) (w 0x8ec18d86910ca6 0x373c1598dd1045a 0x24c44c085490f42 0x37243058601126a))))) (q (q (q (w 0xbac0e681eb0aba 0x29dc4548d2316b2 0x9f42f788591252 0x223c6e68871050e) (w 0x372c6dc88c31b86 0x29de2d58dbc83d7 0x1fda0f5c1eb10e2 0x139c41d80d9021e)) (q (w 0xe944c2845b1212 0x18043038933141e 0x373414182890bde 0x7ac6e58db910c6) (w 0x8621d2cdc3111e 0xc7c19e8863834a 0x74c0e787470bb2 0xba445482590256))) (q (q (w 0x15243678785039a 0x16ac03b866b13ea 0x37448484e511ee 0xa1c13e85ef01b6) (w 0x36e44618dcd10e2 0x7ac6df89191b96 0xe944988dc3111e 0xe966e3883a83d7)) (q (w 0x147465e41eb83d6 0x19ac3c886e90c5e 0xfec4e145499302 0x123432948718c22) (w 0x2a6c50682e10bb6 0x348e334866713c2 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1425454),(14,8597119583838369095820),(23,1044962122311057582),(29,119306676412550),(30,12765709902292852490266),(33,3367562265836258044684300402368618232090345478),(39,1094503917570736158),(44,8966180598543021457582),(57,9003105606939157643476),(60,716157013214765195),(62,932325396946477086),(65,128655344099471),(67,716156463526002742),(68,842269899086880907),(70,788217355763310608),(72,1094478076094898330),(83,138555109933185),(89,2170465435547743614647060140351494),(92,990895282651816076),(103,120958829699219),(107,138553499058305),(136,4722884455657577693222),(160,842260551761551502),(162,981886983952629915),(163,3383607),(208,1819509227992186914),(211,255045873673460613462607675402),(212,108203325463027739284398121),(215,129206173646957),(217,10847144912192706764806),(236,109411845440759197577207819),(237,10994520702001000833034),(238,10994736874783114616842),(239,10994736881380184383498),(245,134705208213600),(254,124523344187269095199424524),(272,6457130633154515910806),(286,16980123832),(287,15089945614032249954338),(290,122406174359336165880971270),(303,34458075451054093767082002),(304,1378164162030886930),(313,73449401725068866288173190),(404,8523265060698026549423),(410,9187573052624927908041),(414,3652653506969536118790),(420,1094504467595583690),(421,9187577560622870315190),(432,1468216364308684806),(433,1468229558448218118),(437,316948317427434059349394677789),(438,2842927),(440,963883583378350214),(441,1035941177416278150),(442,569515289851756770775348134022),(449,1094503917571219657),(451,9335137998014409965762),(455,136355549880529),(463,12175256455500821782538),(464,6775141881294957427093696311558214),(465,1085496717980852429),(466,15033171998),(467,1598832846251032610),(470,1094498966547349654),(471,981897982156300426),(477,13429788193594314203180),(480,981899631557959818),(482,129207784546474),(483,139104060145757),(491,34458297019174949419810850),(493,12322906976431257542726),(497,623997044324500793411344203952),(500,13577366650333038239821),(505,8265069165717538734161),(508,1080977166776803345),(509,1085484072456282306),(512,1085491219483205826),(513,1013426478418247825),(515,104576031414278396255133725),(519,38690238458685345191788636),(521,2332724719933924086383570313297926),(523,1522266157712302098),(524,1522279351851835410),(527,1139547611231772903),(528,1094498968963571890),(530,72846525446946367144100034),(531,981902380739747986),(537,4237315833064303522959802078134545244209348674),(540,133605831123122),(543,58639839069350577686372486),(545,1139532215182966941),(546,1927611017379864686),(549,309519165923820841466545766479),(554,1117015867252736089),(559,5829855740962542395422),(562,1121515618656944322),(570,75264524660127665011499202),(573,1121520016837673154),(577,297137347494842340576483147810),(581,134156727763133),(583,136905506881719),(589,67707520608741791831752735),(590,134702523932838),(592,133602609111139),(593,127008761258150),(602,1139544312226996437),(603,995415927595483293),(604,1139532216458084546),(605,132504104665233),(607,38689980154716071697989658),(616,1135030266232520860),(617,9335115460773275992221),(641,194620672491619),(642,194621209362531),(643,194621209395299),(645,76473745654671819545264281),(646,16242229475),(647,16242262243),(653,139104530219186),(670,1094504467595583531),(671,299613227610234533880162254882),(674,309521583996843522005056110626),(676,174244678830568310226512848878400591822903),(677,12953551031),(678,163354646046384696539016463816118745096239),(694,124524082295756912920952912),(706,13429734148749316948012),(707,2515288693821595292415957181939756),(708,13429788193594314162220),(713,131957302051037),(714,1135039612953886896),(715,2596457949944827000563971568140338),(734,16443252924),(736,76473745668182069678317762),(745,7627097171416302116710106792591401),(763,122105197422657604107468834),(764,1675407238955417684),(765,1675407239156768852),(796,11622025295916583059516),(797,1139547611096924190),(802,139104530301116),(812,2974031),(817,316948317427506125741136240687),(821,237503102500974),(832,14351864145614343323654),(833,5050854837021437117100229696913456),(834,14499438098204019736582),(835,14647012050793696149510),(836,1747451633954258978),(837,96768768655499),(838,14942159955973048975366),(839,15089733908562725388294),(840,1842027226129039394),(841,3449143),(842,3481969),(843,3514655),(844,3547451),(845,2596457948433337581060219975884860),(846,3186967),(848,3318039),(853,1121530462063755417),(854,157788509487214),(855,1769969632091111458),(856,1787984030600593442),(857,1427696060410953762),(858,139104530219191),(859,3187043),(860,1139547611231617208),(864,3350827),(865,3187015),(866,2596420795723315028180265773383718),(869,166584602509422),(871,3547439),(874,1085497266327126161),(875,1121528814205984976),(876,11437526296992653131814),(877,14315123807345938333762),(878,11326598117525976858630),(879,1414228693312036890),(881,11179258364214034972710),(882,16980582593),(884,3547447),(885,136903694753945),(886,2580783),(890,13872496542762679066649),(891,8670843516337842946223),(892,15705358563),(897,3547457),(898,38689980154696278072508438),(899,14610325769466728251436),(900,1085495067505336465),(901,3285347),(902,3318087),(903,1103508364825346222),(904,184176788553838),(905,3318091),(907,3318099),(909,14942313105852063088706),(911,3023183),(912,8966203116541158547657),(913,3481935),(914,3514703),(916,3187027),(917,601710194387062244390360170690),(918,124804368777350),(920,9187564044322335940742),(921,711649014735487006),(922,111225787599529900205940815),(924,3514715),(926,1035908187906162790),(929,1562766114872803342),(930,101167352135815),(931,38689980154698477364199450),(933,1089951383434608754),(934,1080944184179867760),(938,74962256293718162583216328),(939,1121530462130938039),(941,1950091627960025114),(942,96768767647783),(944,3383659),(945,2973999),(946,12802535841943888937002),(950,1085494518957662409),(951,2271899778577775247328590166507564),(953,1116972981198831736),(955,57495966581664323107069747910704529482),(956,202868486226030),(957,4612217505313006092368),(958,896342341883292443312474710090),(960,1062978716488294539),(961,19608465982100990830564242369261420582),(962,3449203),(967,1053922586415644778),(969,2596457950851595156754838317400120),(970,4353940561485835731023),(971,132506990485680),(972,34458075586179676921987090),(973,454667425350373421740721181635997675683870),(974,968374537145409671),(975,8892380082307343507486),(977,1035929081647349934),(978,7674534665130284777607),(982,12322934001327489499150),(983,1139544311555875029),(984,38690238445171797396258876),(985,134702792401050),(986,233105055989870),(987,235304079245422),(988,11806479192865622130736),(992,134156727763131),(1004,8929021365024385925136),(1028,136905506832571),(1061,75264192600716640590872729),(1072,8966135536155247394970),(1073,91277957912325089730568206),(1075,9335110968169972957378),(1076,13761568335255637671942),(1077,34346715893769085497495991580828807711499473190978),(1080,5030644245473768577275681973067970),(1081,14020088512500852293692),(1082,8265136760399987286172),(1083,121510599155912),(1084,139104060145849),(1085,1932094823784333338),(1086,106115490054193),(1087,136904768463032),(1134,981864992377716826),(1196,12322934001327489499206),(1197,126457662546031),(1198,121510599205058),(1199,108203325463028289376108614),(1200,76473524271219437389439130),(1201,1080950779504500801),(1202,1035914782559707201),(1203,1085497267401105584),(1204,2941231),(1205,9150621011627119288416),(1206,117658348167233),(1207,1116979577060335681),(1208,9150666047626010296409),(1209,3449209),(1210,3088705),(1211,1008893184392568857),(1212,1094503917638443206),(1213,977399330331181209),(1214,3383599),(1215,13282155690358707970088),(1216,227057742037102),(1217,1058432781501906974),(1218,38690090871222506388914232),(1219,3383611),(1220,12765628834750780817487),(1221,3481959),(1222,1121502422637977753),(1223,207266532737134),(1224,544999334170386520),(1225,1094503914685292719),(1226,117657945514049),(1227,15839617219),(1228,1053929181337624641),(1229,1053925882802741313),(1230,8264979077780931534899),(1231,3547423),(1232,91277958128501720202207274),(1233,828762948495417479),(1234,34156139369243293977493518),(1235,170982649020526),(1236,2482463),(1237,101167351095319),(1238,126458199482487),(1239,136354878636151),(1240,136353804632183),(1241,136354878374007),(1242,91277958146518317734944782),(1243,6125748266591521449312779784929294),(1244,123155906691137),(1245,139101174210713),(1246,139104530219195),(1247,5131915130846125058483526889496624),(1248,1445688469694595114),(1249,1139543212648366288),(1250,1044962122311065775),(1251,1121523864993988761),(1252,1139547611231568050),(1253,1139543212648317130),(1254,851266649557827642),(1255,117657543196806),(1256,124524082331790107717861432),(1257,6973580914923319853086),(1258,3514721),(1259,1058442130840871051),(1260,272370990074094809471269552142),(1261,3383643),(1262,2892123),(1263,1562782060006162458),(1264,3416379),(1265,2580767),(1266,8264992611671437213754),(1267,1121531011081502914),(1268,3121499),(1269,1134987379708313724),(1270,864771402066083904),(1271,1008886590141939808),(1272,837749804301860922),(1273,247613398103517356856353030178),(1274,230906032734318),(1275,1139534415615557826),(1276,1040432131049119914),(1277,15101247566),(1278,3481903),(1279,2596420795723315028180265773350926),(1280,1117005969500332110),(1281,819735405792378934),(1282,11437814556505862979622),(1283,38689980154691879489028110),(1284,1117010368218447929),(1285,1040432131183337622),(1286,3416445),(1287,9150593972441799458873),(1288,1013429225385042039),(1289,1116992773750186014),(1290,1080977170870689822),(1291,1099011914909573333),(1292,136905506881720),(1293,103366643826827),(1294,1058448728581857446),(1295,1062978718233223343),(1296,1117025761380720704),(1297,1116998272918937664),(1298,1117015865104982112),(1299,1085473625686343855),(1300,2580791),(1301,1139547611231699122),(1302,1094504467595583658),(1303,3383631),(1304,2842959),(1305,3416411),(1306,136352327803005),(1307,9298280537558256320614),(1308,1139547611231748312),(1309,1121524414682103910),(1310,972878685119127688),(1311,1117015863494451230),(1312,136355549806721),(1313,1139543210634641553),(1314,136354475802753),(1315,1117015865105063990),(1316,129758144053347),(1317,1121520015226896537),(1318,1121520015226888345),(1319,264949393987743655112111964166),(1320,1044962120432017583),(1321,1040432130981970062),(1322,1035941174596984862),(1323,1053955573106466846),(1324,9150666030030670061632),(1325,927847088032440384),(1326,15503745190),(1327,783706608773414958),(1328,126458200178799),(1329,927821796849270862),(1330,8929278060856559296542),(1331,8634085096041432768608),(1332,8265123215508995563547),(1333,1117019166458519654),(1334,1139545409590984898),(1335,1117025214578606256),(1336,133055269232743),(1337,7121285486749557317799),(1338,132505715417264),(1339,123152752181295),(1340,1135030266030686301),(1341,94905289007702009469853725),(1342,3039547),(1343,3383667),(1344,132506721845357),(1345,117658213949505),(1346,2842935),(1347,103366642786347),(1348,117658214400097),(1349,12550873242),(1350,12953518259),(1351,247607956756593337525648572422),(1352,2028466290842674116885172300431366),(1353,113647623803040771750133816),(1354,1008885487810895901),(1355,7600923318221502128187),(1356,9298275992726473170974),(1357,3416435),(1358,91277958146518317667762190),(1359,14020628948305098670140),(1360,292171985335607490481655955478),(1361,93696104915636708130045999),(1362,1116976274834137143),(1363,9150422825756194070571),(1364,139104060407965),(1365,927827291655487553),(1366,1008889885857407005),(1367,711654513232846878),(1368,27808651491856696255627278),(1369,91277958128501720135057422),(1370,3121467),(1371,114852675792886373586575389),(1372,67706118485021866007650355),(1373,129207784259693),(1374,11142315338119512449038),(1375,1058466323318267982),(1376,1139543212648317098),(1377,13651694061332678328370),(1378,292171985335611996830599266330),(1379,12953297049),(1380,7084261359569871495198),(1381,1116999922856960055),(1382,711652310518054929),(1383,73752813870667485261217822),(1384,1008892084880662553),(1385,711654512695975966),(1386,1008893187614048281),(1387,1400652473420890154),(1388,3481963),(1389,32644945066126123295170586),(1390,16980476124),(1391,139104597278913),(1392,11585073225236054728730),(1393,109411845445267745006903343),(1394,3416427),(1395,1089997561647743031),(1396,139102986403949),(1397,38689980154698477364199466),(1398,1085497268072218825),(1399,117657408643097),(1400,121510196502728),(1401,75264524642109967362801817),(1402,1139544860908855483),(1403,14020088508102268911676),(1404,9150449786876590481433),(1405,13577366650333239574576),(1406,3449191),(1407,995414828352340162),(1408,9150670557827942711496),(1409,100616455241779),(1410,71333707672649395509747776),(1411,616567590700050082070653157529),(1412,16712007896),(1413,102814672379947),(1414,9187577558973267247304),(1415,9187397389694505525384),(1416,15680227917992938782762),(1417,1035943925054292115),(1418,684627416971264024),(1419,12953518129),(1420,1581232),(1421,15200693646215699202108),(1422,16616688732438838669006218255830958086),(1423,1094477526070509718),(1424,136905573728361),(1425,8966176068551893532811),(1426,1558361475721682970),(1427,15975290228387871080479),(1428,981902376980406299),(1429,13577312604388730871887),(1430,13651694061332678197298),(1431,1085489020191482032),(1432,133605831188693),(1433,846779545692643467),(1434,136905506832567),(1435,1094498968359362743),(1436,101167351906451),(1437,139104395952333),(1438,4612231017211601027128),(1439,8633923006042299809963),(1440,38689980141205272815878223),(1441,37783285790007848596029514),(1442,176480207159406),(1443,127007620407462),(1444,1139547611298758872),(1445,9298244509318241820880),(1446,113648066524898540779274328),(1447,12215115830),(1448,13356005721448725102666),(1449,1121528813870252208),(1450,1013429226861772953),(1451,32342381650910976496230442),(1452,16443203754),(1453,1139539913509396685),(1454,911162559004888583535338201129),(1455,1099011914909311159),(1456,114852675792881974466060337),(1457,132506721296433),(1458,1099011915513651378),(1459,16309174457),(1460,132504104698001),(1461,8782738975628045114824239985582122),(1462,911186135677808726171221499951),(1463,139104932790456),(1464,139104932823228),(1465,67707852753721205614714937),(1466,116009685147786),(1467,136355549880537),(1468,896301837887633367096686501915),(1469,139101174431901),(1470,228707009478766),(1471,12765561280205473407007),(1472,1121530463943065810),(1473,106115422945437),(1474,209465555992686),(1475,38690238445175096065491036),(1476,316950433342874386968502607963),(1477,15052993570294320398402),(1478,1139543209829179537),(1479,2535600817311215543840439949131810),(1480,12765561280206010277917),(1481,9187577559523492823249),(1482,9298244509318174744777),(1483,73752592536779443454320793),(1484,38689980154697927004340250),(1485,12953452697),(1486,12953452601),(1487,15385161086952794718268),(1488,123617277192009961460531234),(1489,15975411822828426936342),(1490,911162558709727166456853553200),(1491,123158188507280),(1492,711654509541597214),(1493,16309305554),(1494,11584965138294637936671),(1495,133606435250386),(1496,111225640025577860217970735),(1497,309520072839573508968824930384),(1498,1058449279075721355),(1499,100617260572822),(1500,108203325476542386793103430),(1501,139104932954300),(1502,950360688727310483),(1503,136905506963639),(1504,1121496923670519958),(1505,134156727894201),(1506,309519165997517732023195992098),(1507,96718677800186443045756969),(1508,70126220951341723301773506),(1509,626470808782878213465190285513),(1510,11584965138844997730335),(1511,7626502960197445134178155145658417),(1512,1121530463808970968),(1513,9187573055923462799573),(1514,190773858320494),(1515,104576695564619044209549341),(1516,136902151209136),(1517,1062978718233125003),(1518,6715331001493094449206),(1519,262474119589653374185372729350),(1520,282281160218219458583758716934),(1521,1634856698018086938),(1522,11142603596533210669070),(1523,940907878668048017364253040700),(1524,316950433342860876169553346620),(1525,76171514199766513923891408),(1526,940907275312159028905834872892),(1527,8707921672962785788108),(1528,9187573055923462873301),(1529,9150404751430072582169),(1530,38690238445175096065359932),(1531,12953550905),(1532,12952477745),(1533,34714232180086052712446159812967899255549509206050),(1534,12953551001),(1535,8117526762517462991001),(1536,129207783759947),(1537,106115489988665),(1538,7158129430351393734795),(1539,13355929156955920621615),(1540,12953518141),(1541,873790147065430154),(1542,2596457949339478538940431663882269),(1543,103366643630131),(1544,106115490046105),(1545,12953550897),(1546,827042477755675723274213998664),(1547,911162559152462536124746301517),(1548,74051429362879340076531768),(1549,37783285789990254262239274),(1550,1094477526137757831),(1551,138554573168861),(1552,9298240006267967611082),(1553,93696104744499372198600742),(1554,12282282134),(1555,1139547611231772898),(1556,827042477866356197062320144456),(1557,136905573728345),(1558,15827882929327587393616),(1559,139104396075228),(1560,1094503917571096746),(1561,316950433342847340628438089776),(1562,70126220951343373106135234),(1563,1121515617918664857),(1564,136902151110809),(1565,136905372664009),(1566,72846451646454874102145218),(1567,136902151209113),(1568,96768768458795),(1569,1121523865061171353),(1570,139104932823227),(1571,136903694885065),(1572,127006881423459),(1573,87421241901083),(1574,136902151168176),(1575,123615100291544634567647238),(1576,16443252920),(1577,14315123796898765725730),(1578,122407096840658888262115334),(1579,1013431425616593053),(1580,14905419607257471377442),(1581,1860057022566613095),(1582,102815746990234),(1583,12214255646),(1584,12214599734),(1585,1135039063265132714),(1586,792729752825897095),(1587,819742000110116918),(1588,819740900598399007),(1589,1085463728873414798),(1590,819738701575233590),(1591,100066229076022),(1592,1094503917571219669),(1593,120408737693750),(1594,981904030141407378),(1595,139104597278899),(1596,819738701575143455),(1597,8633913992245169733770),(1598,76473561196211341052076178),(1599,8670987648019868237962),(1600,1135030261869674527),(1601,12953518237),(1602,7600923336362504347663),(1603,136905506963643),(1604,940873120095347690419899826265),(1605,103366643761299),(1606,74962293182699961126068424),(1607,1008893188419354689),(1608,886401642488316187993707397190),(1609,94910011955220149545811994),(1610,111829992268435379385229367),(1611,111229919737759704493457456),(1612,96218677100583),(1613,15975375790182915981326),(1614,1008892084880662545),(1615,873796744135131270),(1616,1008893188150919233),(1617,1040432681274695830),(1618,8523413684433464967302),(1619,11585424569778663931930),(1620,91277958146518317734944806),(1621,13356465086961449254954),(1622,1364623676401926186),(1623,8670987639222433071242),(1624,32644945066125572801159182),(1625,927825092632232001),(1626,1040455773166624934),(1627,8523364152535621886146),(1628,15385116046009188368434),(1629,38689980154691879489060902),(1630,93696104969681552993083430),(1631,2596440602763943594268512651444262),(1632,127008760782983),(1633,2028404386283742739526497329102854),(1634,58639691477383589835980938),(1635,8486511180284925698087),(1636,8486331036855090659487),(1637,1121528814205796553),(1638,886400735683257500131486654502),(1639,1008919579114848334),(1640,1121530463741853880),(1641,9298086833846011830353),(1642,7600896314770914394139),(1643,8855274911783164182555),(1644,7158183480145401471146),(1645,1053944579198673062),(1646,133605830893746),(1647,7084337941660231131200),(1648,689133216292995161),(1649,12886204480),(1650,873794545648812175),(1651,7084391984856363483200),(1652,8523413693231168536710),(1653,12550873258),(1654,127008760971335),(1655,106115490046128),(1656,87420973432966),(1657,100066229223478),(1658,1134992874514653275),(1659,8892375602350840627376),(1660,1139543212648366256),(1661,224308023312483),(1662,34458149445222359743397922),(1663,127004733939811),(1664,1139547611231781052),(1665,83572548182045),(1666,12953542840),(1667,12953542809),(1668,16711688379),(1669,1139542660073611439),(1670,8633787863964255625246),(1671,106115490078890),(1672,1058470170803527855),(1673,1139544862251368636),(1674,123709286932626),(1675,1040455770549117063),(1676,6457072074813548388382),(1677,96768768532615),(1678,7158142941701373878410),(1679,9335115465721481019580),(1680,111225898279992691584794671),(1681,8458074324795659931765518274879538),(1682,224308023345251),(1683,911162559004888583535338512432),(1684,103916198355094),(1685,134705611301043),(1686,7969898747490334834833),(1687,1121528814205984944),(1688,139104932954299),(1689,864778000075071518),(1690,711652310518341662),(1691,12765628834750780792858),(1692,132504104698031),(1693,8892285521561663324305),(1694,1117024664487215270),(1695,1139544862318485692),(1696,14362599520),(1697,8043492053604476100638),(1698,1062978719843827886),(1699,87420838723600),(1700,1139544861244358813),(1701,107213055213706),(1702,106115221610646),(1703,12765628834200420999194),(1704,117658415726609),(1705,1135040161366614133),(1706,73148646203360733948010630),(1707,109411845440759198718222378),(1708,12953510064),(1709,846779546229465235),(1710,1053948428227633326),(1711,12953542839),(1712,968375087236792473),(1713,8892389116999019921579),(1714,1094498966815842487),(1715,15680295474736128458800),(1716,106115422879901),(1717,1094478076094898346),(1718,102816686727318),(1719,136902151209143),(1720,102816283967549),(1721,8634121186418619629703),(1722,1139547609755197624),(1723,101167351849095),(1724,828762948696760467),(1725,968375087236792467),(1726,1040432681274720431),(1727,1040455773166289047),(1728,37783396506510984752103484),(1729,63145348115199028455494669118218928154),(1730,40378910957826702979635957540736958490),(1731,4612231017211601059900),(1732,93696104969681552993083414),(1733,136905574121665),(1734,309520072913351472564232740919),(1735,139100771729562),(1736,123708481527942),(1737,14429143118),(1738,8486430115490425069607),(1739,9187564043226314096814),(1740,1139547611231748280),(1741,8265123242997524987979),(1742,8892285521561394888849),(1743,1139516821147631786),(1744,963870386016215063),(1745,292171682993472122382104870934),(1746,711654509138894875),(1747,69518842685763405895426071),(1748,123154966241305),(1749,12987052816778924785689),(1750,767558491911829442152278450223),(1751,1085495067438088337),(1752,1909594969401598062),(1753,93696104717477773628891155),(1754,777516413555760094553181634604),(1755,968380582781444234),(1756,134705208361089),(1757,15034081376),(1758,15033172046),(1759,15034179680),(1760,15033172058),(1762,8265069139324829949967),(1763,15033688160),(1765,2007233)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2242575,get4 s2242575 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2242575 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16bc19381c50d61 0x1af436087710b0a 0x11c0fa83bd03ba 0xb8416f8653041a) (w 0x145438186990f42 0x17642cb878714fe 0x66417b86690cce 0x205425e865e838b)) (q (w 0x244a0fac917120e 0x17bc6154dc38c36 0x16ac2d288fc9857 0x30ce3398c329b93) (w 0x2d526e6c579180d 0x11b440a84c511b2 0x373e12880a888db 0x29ce1318a730551))) (q (q (w 0x2eaa6e8c2490661 0x30326e9c3450686 0xbfe17f84ad0ce6 0x31aa606c26f0bd1) (w 0x277c24b4dd5810a 0x245c6a488149baf 0x5d26a4c2f705ea 0x17c41eb4dd981d2)) (q (w 0x13bc329865503f2 0xc9a1ebcb7d141a 0xfd460b497592ea 0x305e258853e87eb) (w 0x2bda6edca711301 0x2bec3d082f709e2 0x12bc5c54ddd8eea 0x129448344af8962)))) (q (q (q (w 0x32b410a4ddf8ca6 0x33f62f88cfc995b 0x13d26f0c26905d5 0xae43484c899912) (w 0x20540be88369bc7 0x379e09c89ce9bcb 0x14926f4c4a306b1 0x13844834deb835a)) (q (w 0x244c6a98c949bdb 0x37be27088f2992b 0x18746e185091219 0x184c28489129be3) (w 0x241a6f9c915135e 0x15dc29e4df5872e 0x37de09589068a7b 0x2fec5c583b90b69))) (q (q (w 0x17d41bd823f171e 0x25cc648862f0c66 0x1a544c58703141a 0x36c43358b7d13ea) (w 0x90629d82f70482 0x33a21dcc1e50449 0x29f416f4c919982 0x6d44e74df98bb2)) (q (w 0x14245308b7c836b 0x37ee2f384db1be2 0x22fa6fec1270d01 0x27845e64dff8312) (w 0x2f3626b8dfb120e 0x22fc17b86731116 0x24226fdc1cd106e 0x222c4878dff179a))))) (q (q (q (q (w 0x20dc45f82f70ce6 0x153c31f4bcd839a 0x3454260815a9c03 0x15c6ff89090bd2) (w 0x15740f6800b009a 0xc5c41b88a5179a 0x2f363238287050a 0x12ac0fc837f0edd)) (q (w 0x1944318862f0952 0x28246a988730f72 0x16744888e01122a 0x135c4798a61120e) (w 0x306c6ff890909b6 0x19cc323890b11ae 0x1bec37789731b86 0x96416f89870f42))) (q (q (w 0x22fc17b888b1226 0x381623f86409c07 0x52c0ad846d021d 0x381e0c489088297) (w 0x13402b80ff0296 0x15740f680050016 0x2f340c087f31c06 0xc5c143827f050a)) (q (w 0x20dc45288bf0c8e 0x1ac43834317839a 0x2f360c087f28e0f 0x243a704c1850f99) (w 0x4ac3ad4dfb9bf6 0x29844838e0b8cd6 0x19cc706c4db09ae 0x572707c1cd05ee)))) (q (q (q (w 0x1bcc39c8495093e 0x4ac17f82e3102a 0x135c68a8907018a 0x383c5d7841105ee) (w 0x181c144890f039a 0x37ec2f78837117e 0xbfe41b8dff1212 0xbfc68ac6011361)) (q (w 0x20dc6ff89091bf6 0x37ee707883685ff 0x32546a98cff0c5d 0xb4465e89150346) (w 0x370c3238e030562 0x1bbc3c2869312e6 0x96416f81810fe6 0x22fc17b86731226))) (q (q (w 0x28ec3084e0f9116 0x2f245f7859d06ae 0x236426d84d711e6 0x1d3c38d83770a32) (w 0x140c2168577077a 0x19443298c1b09fe 0x383c2f785d90bb6 0x1e143d08dfb0a32)) (q (w 0x96416f86ef130e 0x242417f89131b86 0x222c48588d71bfe 0x22fc17b86730c8e) (w 0xbfe48781cd106e 0x10b64888a3b0b29 0x1d6c33546118a32 0x241c2d18e0a8eb7)))))) (q (q (q (q (q (w 0x19cc26d84d711e6 0x37fc48481cd05ee 0x37fe41b8dfb917e 0x8740028d910a69) (w 0x28ec3088b9503da 0x241a5cac5191222 0xb8c6c8c12b09ae 0x15e42b287690d32)) (q (w 0x26c40c48909172a 0x13fc37c8dff0cd2 0x22fc17b86470bce 0xbfc2ae81cd106e) (w 0xbfa5cac8a5062e 0x229441b83171bf6 0x37fe5c286509bf7 0x34546fd4e0b8af2))) (q (q (w 0x157c3354b95972a 0x245464a8d530ca2 0x22fc17b86730c8e 0x306a2afc88b1b86) (w 0x14ca68ac1cd0b42 0x243451d8611043a 0x7342cc8c1a9bf7 0x34546fd4e0f914a)) (q (w 0x157c707855d0c8e 0x261c34c87850f42 0x143c12c82df0dde 0x15745ca89131b86) (w 0x222c0e6831705fe 0xbfe45288bf05ee 0xea4483812b0079 0x136c48443178726)))) (q (q (q (w 0x29845cac1890abf 0x172411587b89a2b 0x25e43d583810e06 0x17bc1ac84250ca2) (w 0x15dc2c685e70872 0xbdc3398a2d0a12 0x12a429f85249bf7 0x88c6c281a30956)) (q (w 0x262c11581f10256 0x1ed46198e0d120e 0x235c2f384ff09ae 0x2424486891510aa) (w 0x23646fd8d150312 0x383633982f7106e 0x18bc32885391501 0x30cc3c887a10456))) (q (q (w 0x345470685ef1302 0xbdc33988d91bf6 0x30ca540c915106e 0x24342cd86730482) (w 0x244463184ff0a12 0x235c48a8a091502 0x22fc32388551216 0x2a0616886408483)) (q (w 0x6043f98e0d88fe 0x383e41b81891212 0x30cc3d0822b17d9 0x17bc2ff84011302) (w 0x23640c489091c1e 0x20dc68a82f70ce6 0x384623f8e0697db 0xac415a87f31432))))) (q (q (q (q (w 0x13f250cc83717da 0x1fcc24f840308fe 0x90c0c086530f9a 0x17fc4c08c330f42) (w 0x6244848e0f0bde 0x20dc17b867311b2 0xa346da42439222 0x1ac427f86bd0a4a)) (q (w 0x19442bb85830ae2 0x1ed43d086991316 0xbdc33989810cd6 0x190c2f785390566) (w 0xad43f98e110c82 0x286448882430562 0x2154485890d1a2a 0x90e487883703fe))) (q (q (w 0x142450cc6010695 0x22fc44582410486 0x37c450c4241921e 0x222c12089b10487) (w 0xc5c2af4241921e 0x4ac17086f30e72 0x29842ba83a9120e 0x244c12c82f70a1a)) (q (w 0x140c62787508abf 0x36241708c950032 0x51c4c38a7f0db2 0xbdc323885511ae) (w 0x6648982591b86 0xdfc1de85af0edd 0x21cc32881f90862 0x1e843dc86310c5e)))) (q (q (q (w 0x354c00c86fb0f22 0x242c46b89151412 0x22fc17b86730c8e 0x664458dc31226) (w 0x1e1c1dec6e91979 0x2f2427f85d9038a 0x2f4461d84db0bde 0x153c0c4890908ea)) (q (w 0x9646e1890f11b2 0x2e5447941c59226 0x714488859d08eb 0x27ea0e2c90f0abe) (w 0x11fc3218a3b0b3a 0xad43f981891212 0x146400c81c50562 0x222c48788bf0abe))) (q (q (w 0x14741de87aa8033 0x354c3c986511b1a 0x19cc32389151412 0x370c48988bf05ee) (w 0x19cc6ed41c59116 0x311c5c98556877b 0x17bc24f84fd0c7a 0xef43d086510caa)) (q (w 0x23640c4890908f6 0x15dc48682f70ce6 0xf142b88577038a 0x20dc45f890d0a1a) (w 0x1d1c0b38704838b 0x22fc17b867302cf 0x244c12c8dc3106e 0x29f46da43bd9116))))))) (q (q (q (q (q (q (w 0x1ac427f86bd0bb2 0x19442bb85830ae2 0x28ec2f789810f42 0x381c23f86430c82) (w 0x282415982b50fe6 0x71428c83bd0562 0x19cc42a890b0032 0x243c41b88bf05ee)) (q (w 0x222c48982591b86 0x11d20e2c1ff0482 0x13f2120c8bf0b46 0x194c23ac45b093e) (w 0x10e42f78403130a 0x157e4c087a10bce 0x10442d7c12b1a9d 0x23cc26b85ed120e))) (q (q (w 0x24245be8a3309b6 0x1be441b86730312 0x222c486861d0aba 0x1af641b8241117e) (w 0xf7406d83790f31 0x12a4151849907c2 0x4ac1cb8b7f0956 0x89448381a300c6)) (q (w 0x136c26b88f30446 0x1ba43918a330456 0x19ac3da8b7d1866 0x173441b86731216) (w 0x33dc1268e088953 0x1e1e46c854f17e2 0x4ac1cb8be30ac5 0x13fc20884d7120e)))) (q (q (q (w 0x1e4e2bc85e70bd2 0x1e4a53ec03906b1 0x23cc3c389110c02 0x381c25489b109b6) (w 0x37d2254c8371116 0x14144798b5109ae 0x1e843a8876109b6 0x15e43418651047e)) (q (w 0x190432185ef1476 0xad43f98e0708fe 0x146425482b11412 0x242c2e682410d7a) (w 0xbdc339888b10aa 0x12a60e28837117e 0x135c341cdf70e8d 0x19cc0c489090d7b))) (q (q (w 0x244c12c8dc305ee 0x20dc45f890d0b42 0x17bc70547879116 0x11fc32186411476) (w 0x282415a87f31c0e 0x146412083bd0562 0x7142548dc30f0e 0xbdc339888b05fe)) (q (w 0x71641b88a5117e 0x20da17fc241121d 0x65448444a98d06 0x13a453046838fe6) (w 0x24441108dfa8f0f 0x1c060859d19d2 0x13a421380c511e6 0x142427184390bda))))) (q (q (q (q (w 0x190a110c8d90f0e 0x14243c9ca3b186a 0x23cc53085a70b3a 0x8841588a0909d2) (w 0x32f2110c8bf11b2 0xb7c0d186ef0d26 0x21412681cd044e 0x65c48887cd1baa)) (q (w 0x137447989090b3a 0x96433482f709d2 0x16346974b939226 0x1f34321824d186e) (w 0x16740cb89111476 0x13a426e88f31212 0xac450482b50fe6 0x8843c385191726))) (q (q (w 0x22fc44588d9121e 0x2e4e27488f28443 0x273a110c2210b46 0x1e045ba4b9580ae) (w 0x21437c822702ea 0x15dc3e685e70bd2 0x19540cb81170bde 0x8ac2528d850ca6)) (q (w 0x30cc48389090f42 0x19cc27184dd1302 0x71411088bf05ee 0x222c486861d114a) (w 0x13d41ea852297c7 0x104422d85391686 0x17a4320863f09fe 0x129432985ef0bce)))) (q (q (q (w 0x242439f87a11316 0x241c4c087b511e6 0x282427184e909ba 0x243430e8be30562) (w 0x22fc17b86731116 0x2f8e45281c50442 0x38e071813302e9 0x4ce2f68439084d)) (q (w 0x26045a187a117cd 0x31ac4884be7894a 0x2fb62b48b51039a 0x1ee457b822b0c21) (w 0x1da43b087030f42 0xe5c5f389b117da 0x4cc27f8509121e 0x1f3440a808501c6))) (q (q (w 0x6540cb81910fe6 0x23cc17b86730c8e 0x137448484a509d2 0x3752308c4e3120e) (w 0x377416f8911039a 0xa443b487610d32 0x243c1cb8be717da 0x38c09984ff0a12)) (q (w 0xc8c3e68815010a 0xad43f981970322 0x241c47989090c22 0x2f8c27184e909ba) (w 0x22fc17b86731116 0x184645281c50442 0x8a406a81a30549 0x1f340428be382ea)))))) (q (q (q (q (q (w 0x1ba408b81cd032e 0x19ac3a38c1b1212 0x244c6e1825909ba 0x19cc44582210c22) (w 0x71445288bf05ee 0x89468d8b94838b 0x2fc42004221817a 0x28cc6c1440196a6)) (q (w 0x68c1114611941a 0x2fb613f8332972b 0x89c0e681a31541 0x278c0b74aa1844a) (w 0x205261dc2e313c7 0x5e43f98c47958e 0x31ae12487cd02fe 0x345641b81c51632))) (q (q (w 0x2e4a6a7c30f1029 0xb3c3204d838b3a 0x241a6dac6011b1b 0x63c6a04dd589c6) (w 0x1f3468a8ac7102a 0x34546a881c50492 0x34560e282490f9a 0x2c626a8c0850f99)) (q (w 0x24420e2c1c51a2a 0x136c12688f30b3a 0x6240c289090f9a 0x90612088369a2b) (w 0x376e41b8d15117d 0x1b621c0c3810b91 0x24543498ce90346 0x142420086ef1a2e)))) (q (q (q (w 0x4ac17f891105c2 0x23cc53089070b3a 0x62448484db09ae 0x22fc17b888b11b2) (w 0x28f400f80fe85ff 0x9b413d8277021e 0x20dc6ed82fe803f 0xbfe45281c504aa)) (q (w 0x9dc00c81cd1c05 0x71417f824104fa 0x1a0200cc837114a 0x2f4c1ac424181ba) (w 0x2d4c202840b186e 0x12a4508801e85ff 0x5ec484881509ae 0x19cc0e282550312))) (q (q (w 0x20dc45288bf05ee 0x20dc45f8bcd0032 0x381c23f810e8803 0xac450480bf0176) (w 0x10041de8275179a 0x22fc0e288370032 0x844e74019914a 0x9ec0ba810b026a)) (q (w 0x2a84113827701aa 0x1f34042824d01c6 0x6540cb88150fe6 0xbdc12a888b0322) (w 0x360c4888669117e 0x350445281c50032 0x7345f140bb8032 0x19ac60d81170dd2))))) (q (q (q (q (w 0xef617b86730e8e 0x2eac2258df1121d 0x116c63a85391476 0x26c430e86410c7e) (w 0x9f427488f3077a 0x38c4838277094a 0x1fcc3e6808509c6 0x6440ca8197102a)) (q (w 0x71412a888b114a 0x350405d8019117e 0x35440ba40bb8032 0x2fc00c88bf032e) (w 0x71405d82750186 0xcba00cc0191a82 0x9dc51340bb84ee 0x9e405d427584f2))) (q (q (w 0x2a4a00cc1c50032 0x2c942f441c58bde 0x1006302865e877b 0xea508c019122e) (w 0xa14087810b0042 0xbfc486403b84fe 0x222c46c89b10c3a 0x2a8616c8704944f)) (q (w 0x1e44592c1c90c5d 0x31d618a840097c7 0x17ea68bc4a71721 0x30bc48745fb885e) (w 0x30be2ce85a31222 0x24342a883fd0b91 0x168c2d0835911e6 0x16442c5890f0c1e)))) (q (q (q (w 0x103427e43fd91b2 0x360e13e865e9aa3 0x244a6edc55519ed 0x131c445825918ea) (w 0x5ec40a81891212 0x20dc00c8917114a 0xc545084ddd917e 0x245c0bd8815098e)) (q (w 0x22fc0c489090032 0x30bc0b34a11906e 0x131c4458a111b86 0x6448b817b102a) (w 0x24246ee84db11e6 0x229445f88370312 0x182420184fc82cf 0xac45048e0508fe))) (q (q (w 0x11fc6a84ddd91b2 0x19e433e89151222 0x42c04d81629aa3 0x1c1406a80d10506) (w 0x35440bd88151a2a 0x6043f981850f9a 0x244268ac1891212 0xff6330859d07fa)) (q (w 0x1ba40e68b951979 0x34541fe866b1732 0x28444898dc304b2 0x35440b382f11a92) (w 0x23cc483812b1bba 0x205426d84d7098e 0x5ec48487f30f9a 0x20dc0c48181030a)))))))) (q (q (q (q (q (q (q (w 0x6448b888b114a 0x19fc6a04167917e 0x34560cb8d409423 0x45c3a38c2f1725) (w 0x3502617c0d102ba 0x30bc6a4c7f3032a 0x244c6e1831504b2 0x5d2617ca1118ea)) (q (w 0x30bc4524d5181aa 0x59c00c89171116 0xff44794c2f917e 0x2e621fec4e90cbe) (w 0xa0c0854ddd825e 0x58c32f81710136 0x1f346a480d102ba 0x269c65e4d499a2a))) (q (q (w 0x68c30289131b86 0x222c1fe865f044e 0x35244528019122e 0x345418e87cd010a) (w 0x245c5088c2f05e2 0xff60b388bf0032 0x59c45f81911a81 0x197a1fec3fd102a)) (q (w 0x29844c04a118bfa 0x28f42bb8878985f 0x11543ba80390b72 0x1e541f7898108b6) (w 0x93418a89110b3a 0x19fc1158d150f9a 0xb742b348799212 0x1ce456c86d9092e)))) (q (q (q (w 0x27d43db87b50d26 0x243c0d185a3072e 0x1e5c2bb858b19b6 0x35441514d49914a) (w 0x89c05181a302a2 0x34543e680850072 0x1e544fa84550d26 0x21e46a489110b3a)) (q (w 0x19fc24f88d90886 0x282454189151212 0x6448b888b1362 0x13a447983fd117e) (w 0x138c48384dd1212 0xe4587487982ce 0x34540ca87cd0fe6 0x236422184cb11b2))) (q (q (w 0x137448488791506 0x245c45f816707fa 0x31ac41b41678032 0x21e60bb87f287fb) (w 0x11526a4c3110661 0x23cc2ce89bf17fa 0x2424635883709d2 0x92c488822b1362)) (q (w 0x13741fe4c6b8622 0x245c0b38b1918d6 0xb3c19743fd8032 0x59c37283fc98d7) (w 0xb7a00cc019122e 0x34ba0b3c2150532 0x23644888a3b07c6 0x381c45f43e3921a))))) (q (q (q (q (w 0x16ac4fd43fd906e 0x195423a86329beb 0x171c2e485770a72 0x8e448887cd081a) (w 0x1e443d0822b0476 0xbdc33989811866 0x37de0e9868088eb 0x26c45048df508e9)) (q (w 0x21b26fdc8bf122a 0xa3c0b74e039bea 0x30cc3db84a90d2e 0x241c09582f70ce6) (w 0x2d2c27e4e09906e 0x244451d840d160e 0x2b6a583c47f121a 0x382e2bc8adb872e))) (q (q (w 0x2fc467b4e0f921e 0x243446c89111476 0xd2c2bb8a9e97e3 0x3746fb4a9f945a) (w 0x95c0b782e318a6 0x12a470486970d32 0x242c46b87b70cd6 0x4ac17b867310aa)) (q (w 0x13f2254c837120e 0x154c2018359098a 0x37c41a5884b0bfe 0x24346e1847f11b2) (w 0x2c1c707888b0c3a 0x1dc254861d1b86 0x136c48388f30256 0x1fcc3e6881509ae)))) (q (q (q (w 0x222c0c0818502f6 0x380c41b88bf05ee 0xff443689171bf6 0x2e4a1fec019114a) (w 0x2c1e43684a98b56 0x86c29481d50a0d 0x1a7406f80150036 0x32f412b8c530d6e)) (q (w 0x33de0d6829f0546 0x15dc2e3840517dd 0x142448384a50caa 0xf5c59e4df789c6) (w 0x13a46fb8913192a 0xbdc42a890b0aba 0x1e144c087a11212 0x30cc115867313ea))) (q (q (w 0x241a1ebc90d122e 0x138c28288f31aae 0x96462986b709d2 0xf5c48781d51836) (w 0x1f341198b7d15ca 0x24240ca8cf70472 0x1b3c37489f515fa 0x21540b286730cd6)) (q (w 0x30cc11d89111216 0x26c45048b07122e 0x21b445f83fd122a 0xf5e452888b0032) (w 0x241c12b812d0e8d 0x1d434484e30d02 0x86415981d3039e 0x242c46b8c33042a)))))) (q (q (q (q (q (w 0x1b3c0d682f710aa 0x37de339861d0cd6 0x6546fb832319ed 0x1b3c0b288551216) (w 0x27d457e866b0dd2 0x13a447986730c3a 0x36cc3a34df7921a 0x36ce33586e904ae)) (q (w 0x1b5a6fdc5391b5d 0x190c61b858d080a 0x146446c89111476 0x13d425283a09c13) (w 0x120c22d871d06fa 0x160c2c086430d22 0xfbc2dd85b90a72 0x30cc15882b31c12))) (q (q (w 0x146430f88551216 0x1dd43db89d50e4a 0x16062ae86731302 0x8ac11d82d107c5) (w 0x1fcc27488f30b02 0x14640cb87cd032a 0x8522c0c9171bee 0x19ac3678c33051a)) (q (w 0x301a38ecc1b0ce6 0x1adc69785050aee 0x8ac11d8c531222 0x75460d82590e3a) (w 0x2df45728581121e 0x146433988551216 0x19422c0c9171bee 0x261c50681670a7a)))) (q (q (q (w 0x19cc37d86fd12fa 0xdfc241453d85ee 0x8542dd84f5039e 0x1ea4367869513aa) (w 0x19cc32987ab0f4e 0x12946ea46fd85ee 0x23cc1f786fd0e3b 0x1fcc3e68e0909d2)) (q (w 0x65c15882b3052a 0x242c29e87b9032a 0x37dc28c861f10aa 0x28ec017453d9b86) (w 0xd2c2f7853d0476 0x370c6fb85191be2 0x21b448b8b070b02 0x261c0b3453d9116))) (q (q (w 0xa5465646fd92fa 0x1bf437d87b90522 0x8ec2164cad85ee 0x243c0ea8cad0456) (w 0x37dc28c85810a7a 0x229448483d7160e 0x245c00c886d1116 0x6a21ebc3fd117e)) (q (w 0x1a34344874f0a0e 0xf341ac442d8d02 0xf5a29ec5c714ea 0x2a7a1ebc3fd09ba) (w 0x2b5c14f43fd8a12 0x179c66e8c508b03 0x9644898a9f8a12 0x19a4445858104aa))))) (q (q (q (q (w 0x16a448685a5121e 0x1a3c257865495af 0x118406d8577007e 0x18cc1508349195e) (w 0x25cc34987a1062e 0x1bcc37789870e72 0x14cc12a853905be 0x242c46b8509153e)) (q (w 0xf5c452888b10aa 0x243c33489170ce2 0x23cc2d4890d0b4a 0x245400c886d0b56) (w 0x14cc4b98a928693 0x37e416f84ff0dde 0xd244898d5304b2 0x242433888a51116))) (q (q (w 0x16a44868669122e 0xd2648a801910da 0xd22257c46112fd 0x222c56b81a30356) (w 0x6443683d7114a 0xc5c542829e8693 0x245c54f8c3104aa 0x1b846918dec92ff)) (q (w 0x244c6a98259197a 0x2454334891712fe 0x222c1a481cd041a 0x243c48483d7114a) (w 0x23cc2d4890d0b4a 0xd2600c886d0b56 0x13412783ff0151 0x19c6188caf0f9a)))) (q (q (q (w 0x1ce4109831700c6 0xb7c37886f313fa 0x245c2848a9f04aa 0x243c2cf8911114a) (w 0x23cc2d4890d0b4a 0x1a32542c86d0b56 0xa94036807101b6 0x1d3c4fe86930426)) (q (w 0xb7c28186f10dde 0x244c6a982591bf2 0x222c42a88d7150a 0x169433483d7114a) (w 0x245400c886d0b52 0x2a4e0958dec950b 0x2a1410882931876 0x16ac4798909114a))) (q (q (w 0x20dc1a4801910da 0x2c9c4834a859116 0x95418b83a90e76 0xea648b8a9f1862) (w 0x16143d084b10ca5 0x325412c859714fe 0x140c1d489131aa6 0x73c6f187510ee2)) (q (w 0x242c1a48a85039a 0xf5c452888b10aa 0x245c4848671106e 0x1694487859f0cd2) (w 0x16ac47985a9121a 0xd2648a801910da 0x1fca109c6e30425 0xd64638801f0306))))))) (q (q (q (q (q (q (w 0x236410981a30946 0x19a448488371116 0x16a448685090746 0x16ac479859f1222) (w 0x7e12a85a5121e 0xffc054804d03d1 0x8443e6897f049e 0x2a7c00f806300ce)) (q (w 0x244433489091116 0x24342d2890f0b3e 0x20542d588f30b52 0x20dc48b834905f6) (w 0x229400c886d07ae 0x18c4257862e803f 0x140c64a8a7f0f22 0x242c34887510ebe))) (q (q (w 0x1694334867110aa 0x354c48b82f90b52 0x18bc1278dfa83d3 0x51c03387910f9a) (w 0x7a40d2829f0426 0x7c4898d5304b2 0x20dc1eb888b114a 0x19a448b89090ce2)) (q (w 0x16ac479859f1222 0xd2448a801910da 0x1642df802e803f 0x61c3e642118a12) (w 0xac4195824f0427 0x2444484801f0747 0x20dc1a482f10b3e 0x7e00c886d07ae)))) (q (q (q (w 0x2f7a1d1c3a312fd 0x5bc64a80db01ba 0x1b9c37086971536 0x2a3a1d4c85511ae) (w 0x36c1ffc0dd0572 0x244c1d482a5197a 0x74c16d82d70746 0x7c0e6820f041a)) (q (w 0x235c1a482f105f2 0x222c45288551216 0x242441b83d7122e 0x243c2cf89110cd2) (w 0x23cc2d4890d0b4a 0x245400c886d0b56 0xbc413b832a803f 0x222c54f82550b02))) (q (q (w 0x243c33483d7114a 0x21b42d4890d0b4a 0x9e4195420f8032 0xf5c10782b1153e) (w 0x16a448685a5121e 0x7a2107c01910da 0x32f42c0814717c6 0x81433489170ce2)) (q (w 0x244c12c8d530412 0x814104820f173a 0x222c48a801f0456 0x21b448483d7114a) (w 0x93c6d7401f8032 0x23cc00f8a3b0426 0x167c2d485ab1222 0x20dc1eb801910da))))) (q (q (q (q (w 0x2a4c171401f9212 0x14942fa8c1683d3 0x13fc0d686510caa 0x15cc2ba890d0aee) (w 0x7a40e681cf1862 0x19c442a88d7062e 0x3374143832a841f 0x6b448685090bce)) (q (w 0x85c10d82550456 0x374216421385be 0xa7a1a4c2dd02de 0x36cc1a482a507fe) (w 0x1ba43db8697035a 0x74c4fa8afd0cd6 0x13c432a4349839e 0x28b41c9857707ba))) (q (q (w 0x7341a4890d1862 0x83c47980770426 0x222c42a890b11ae 0x1ce4392891510da) (w 0x19ac34c86cf0f6e 0x27d457e89810f42 0x245c48486711362 0x852107c55d0b9a)) (q (w 0x24340d682139826 0x10ec59881608747 0x1345d584e1084e 0x30c4657800b00ae) (w 0xf5a0b0c0190a12 0x69414f43a9958e 0x109e34483ff8572 0x20540c183a90fe5)))) (q (q (q (w 0xf5c00c820f05f6 0x83e45289171212 0x8ac0b68b9d0545 0x24340d682150436) (w 0x243c0ea81e88753 0x14140fc8c06885b 0x313c34087510d12 0x2af410d81ab034a)) (q (w 0x146421688f300ee 0xb8c09181270752 0x173442a890b11ae 0x91a1d4c90f03aa) (w 0x1b4c2828dcd030e 0x69434886b10ea2 0x21544858abd0436 0x2df457286cf0632))) (q (q (w 0xbe4338866b03aa 0xbc40ea82128877 0x48c12b8b988427 0x84e0d28212895f) (w 0x1b403886810d12 0xe8c28c84af0876 0x7541d482f105f2 0x235c2e6820f121e)) (q (w 0x21b444588551216 0x1ba436783d70032 0x2df4572866b0d32 0x245c48486711362) (w 0x5b4152420f914a 0x69419e43a38436 0x49c17c83a30356 0x1b3c2578b9905be)))))) (q (q (q (q (q (w 0xea633586990dd2 0xae406d80dd0679 0x1ba40d68549054a 0x32f215cc2590cd6) (w 0x1d446f18691034a 0x242c2ae82b90a06 0x74c33586e910aa 0x20dc12c83a9039e)) (q (w 0xcf60ea890e8573 0x325412c83a90572 0x1e1410789131aa6 0x222c48a89b113ea) (w 0x20dc452801910da 0x7c48b89090ce2 0x241c03b8dee841f 0x8c41f143a98256))) (q (q (w 0x69416986810d12 0x8ac0d6843b8356 0x60c10b821b0fe6 0x242c46b81270752) (w 0x72429244b190aa 0x1a043a886890a0e 0x86c03680710d1e 0x582278c1ad042a)) (q (w 0x5ba0b0c8a5062e 0x165e10d8585852e 0x24340b088f300ee 0xbec17c881509e2) (w 0x12c45cc82e305e2 0x215448588d70aba 0x17341eb801910da 0x1edc39c8697095e)))) (q (q (q (w 0x1a644fa8afd0d9e 0x245c44586710cd6 0x15fc12344b1914a 0x194436881c70af2) (w 0x5b42f786850546 0x86c2f3807100ce 0x14640d686f9042a 0x8ac21d87f28da3)) (q (w 0x1dc55e81830436 0x954368842d11e6 0x235c17182df024e 0x19c418c88551216) (w 0x3682216c90f122e 0x71c19582a305a6 0x1b403886810d12 0x235c10a821b0456))) (q (q (w 0x71e44588551216 0x49c03685851731 0x6ac0d286890d02 0x10b417882f9038e) (w 0x1ba434c87a10962 0x260425786970d9e 0x242c46b87b70cd6 0x64436888b10aa)) (q (w 0x245c33883d7114a 0x71e4458243024f 0x90e60384a10ca1 0x15e4488824f07c5) (w 0xb4c0c387cd0486 0xb7c0c182550fe6 0x1b1c4f08ae5141a 0x10b630e89170ce2))))) (q (q (q (q (w 0x37343f982d307c5 0x1d4456c85050306 0x30ec16f8c4f0de2 0x8ac0d5829d0532) (w 0x235c21682170436 0x18742e6891710aa 0x244451d8dae885b 0x1d3c389839e8877)) (q (w 0x14141da84a5073f 0x1e846e6856715ee 0xb7c378898715b2 0x15e41188237163a) (w 0x242c46b822b0876 0x141211bc8f310aa 0x159c1df84a5073e 0x15fc0fe8655180e))) (q (q (w 0x120a0fec7a10ce2 0x15e457d85b707ee 0x2154485824f1222 0x33fc2db439f8ce2) (w 0xe7c21d85791b9a 0x6943788ad903fa 0x19c410a81670346 0x243447985cd0c3e)) (q (w 0x59e37e87750c3a 0x59c36389e103d1 0x19c47987cd046e 0x10b4036807100ee) (w 0x6443681c7121e 0x17341eb88a5122e 0x19e44581270c3a 0xb92091c1231bf9)))) (q (q (q (w 0x694344812313c6 0x49e0d5829d0532 0x59e16c829b02dd 0xbc40c18c3f0fe5) (w 0xcaa033c3d700ce 0xb4c484817d1a9e 0x60c10c87f30456 0x19c40d6866b0d9e)) (q (w 0x150c1b041c79212 0x2c7428385250a52 0x1a14170874f0e2a 0x1c403b83a90d1a) (w 0x24340d68db3038e 0x215448588d707fa 0x74c0e685cd1116 0x1a640ea890f039e))) (q (q (w 0x2bf44c087a10cd6 0x71e484867113ea 0xcac344822b10c5 0x36c06e82d30d02) (w 0x235c0c1816f0fe6 0x14920f4c8551216 0x15d402184ff0396 0x58418b80db121a)) (q (w 0x82c47982a5053e 0x7a4101807100ee 0xbec16d82d7102a 0x1ba457e81c705e2) (w 0x27d434b87390d9e 0x242c46b87b70cd6 0x19c41eb888b10aa 0x73c0e981cd122e))))))))) (q (q (q (q (q (q (q (w 0x242403381d5121e 0x10e00c886d114a 0xf141ac8553005d 0x37c4486834b0bfe) (w 0x243c02181618c3a 0x236403381cd03aa 0x64436888b114a 0x48c34440439212)) (q (w 0xe8c17c81ab034a 0x1ba43678b9905be 0x311a033c66b0d32 0x19ac34c8ae10232) (w 0x19c40c187f3106e 0x2fdc65e41c7906e 0xb6c0f4820b03fb 0x74c0e781c705e2))) (q (q (w 0x1a5c36786e900ce 0x370c12c87b70cd6 0x7c10780431226 0x242c46b89090ce2) (w 0x64436888b10aa 0x20dc1eb88a5122e 0x64701875a803f 0x229441b801f1b22)) (q (w 0x245c48a866d1362 0x142466e832e8087 0x235c2ae84f1121a 0x173443688551216) (w 0x12bc02182f905e2 0x2bf433586cf1116 0x19b45cc825513ea 0x380c4d88917122a)))) (q (q (q (w 0x20dc00f8d910032 0x2c720e3c8a507ae 0x165c03680710426 0x1a5c36781c7121e) (w 0x235c3db866b1732 0x21b444588551216 0x20dc6c880191c06 0xbe448a866d1362)) (q (w 0xf5c45289170086 0x8d43e64043803e 0x14242af8b1d0432 0x243406e828f052e) (w 0x242c46b834902de 0x74c2e688d910aa 0x1a5c0ea890f039e 0x95433586cf0f6e))) (q (q (w 0x27ea0e3c66d0e8e 0x222c0e381e980ee 0x36c12041c79b22 0x5bc10582a48407) (w 0xb5c1ff86890406 0x19ac34b86e9038e 0x215448588d70f6e 0x74c3368d911116)) (q (w 0x24544d88043039e 0x380c41b891710da 0x10e4528019003e 0x86c11581ad17e1) (w 0x19bc0f481c7842e 0x1bc44f089fd16fa 0x1b3c2cb420f906e 0x84e3db866b0d2e))))) (q (q (q (q (w 0x368416986011c09 0x1b3411ac69702de 0x222c109866f038e 0x222c10782e503d2) (w 0x86a0e3c8371b22 0x30ec378829d13fa 0x59c172420f85c6 0x1b1c36689e10d2e)) (q (w 0x83c17c81270436 0x242c46b81c703d2 0x20dc6c8888b10aa 0x59e2838524824f) (w 0x1a3429c81c78e9e 0xa5c486847f1886 0x5bc1fe8da101ba 0x27d434b87a115fa))) (q (q (w 0x215446b87b71302 0x84e48785cd1116 0x74c0d581a51639 0x8ac58c4237839e) (w 0x242c46b82370432 0x1bca120c88b10aa 0x8d66c882e1046a 0x1a3429c81c71475)) (q (w 0x368406e847f1886 0x19bc57e869702de 0x90410986c90d9a 0x235c11a8257046e) (w 0x173444588551216 0x7540e981cd1b22 0x84e61f8da0838f 0x2444486821117e1)))) (q (q (q (w 0x1edc152866f035a 0x5bc35386970d26 0x71c17882d70426 0x243c41b8d911116) (w 0x380c021812703aa 0x229448b83d7003e 0x5820e3c01910da 0x71a0b0c88b11b2)) (q (w 0x754487816103d2 0x21b40218127039a 0x7c7018837122e 0x10e452801907ae) (w 0x242c46b866d00cd 0x370c41b891710aa 0x3622093c91304b2 0xf8c15882d31b42))) (q (q (w 0x85c10d822b035a 0x1bc437789fd0d26 0x364417281e91116 0x5864458259106e) (w 0x24540b0866f00cd 0x215448588d7024e 0x9646e18837122e 0x3252093c88b1226)) (q (w 0x244c4fa82b90f0a 0x354c48b866d1b86 0x71e35e883682c3 0x5bc6d082d31495) (w 0x9065fb8d88846b 0xb84178888b0426 0x1a9435389e10d26 0x9646e18d91046a)))))) (q (q (q (q (q (w 0x58448a81e91226 0x49c0ea890f1116 0x10c43688371c06 0xf5c00c88a5003e) (w 0xa40168174803f 0x128c29b84e906e2 0x1952021c1170a12 0xcc434482f10afe)) (q (w 0x1294097812d0d02 0x215448588d7120e 0x10c48784e30ce2 0x2434653822b1212) (w 0x68c0d681ab034a 0x12a410b821b0456 0x58623084f4824f 0x17d45f383d91522))) (q (q (w 0x275416f865304aa 0x2df450689e10f6e 0x109a109c4a50ce2 0x1a0410982f905b2) (w 0x23cc4838075025a 0x235c02084e909c6 0x19ac37488551216 0x84e48486710952)) (q (w 0x69401e80451639 0x138c10a89070356 0xbc417c83310456 0x49c10982e505c6) (w 0x1ce442a890b11ae 0x2df450689e10f6e 0x19c4254866b0d9e 0x106424941279212)))) (q (q (q (w 0x15cc34483930e52 0x195432985770bea 0x138c48384a5025a 0x242c16e82db07fe) (w 0x1edc39c85cd10aa 0x19ac3748b7d141a 0x73448486710952 0x84e0ea890f039e)) (q (w 0x8d633884a51b09 0x12a43a382551baa 0xa66484828f8ce2 0x2434284821118c5) (w 0xcc41158219035a 0x1b3c445829905e2 0x7c1eb84a90cd6 0x73448b89090ce2))) (q (q (w 0x21b445281d5121e 0x95411a42118032 0xcba11ac6710e8e 0xbc416b8299940a) (w 0x138c48382350573 0x49c10982110416 0x222c254866b0dd2 0x7c452801910da)) (q (w 0x245c484867107ae 0x37a093c9b1122a 0x1a7410a87050356 0xcbc344822b0562) (w 0xb7c17882f90662 0x19ac3678b7d13c2 0xb6c38e8d868427 0x215448580b50426))))) (q (q (q (q (w 0x19ac37483ff02ca 0x84e12c89090ce2 0xac435b85490a05 0x73c178832f0d12) (w 0x84c5cc8ae103aa 0x32542ed83ff0dea 0x278454d86e90f22 0x12a45be866b1302)) (q (w 0x49c4898d5304b2 0x215448589151362 0x229400c886d1116 0x242433883d7003e) (w 0xc3c6354127922e 0x8d62718b290427 0xb8c16ec2f118d5 0xa3a18bcb7d13c2))) (q (q (w 0xc5c108820b0572 0x222c33586e9046a 0x245c4848671114a 0x7c1eb84a9024e) (w 0x2292108c01910da 0x49c1eb801f046a 0x138c2f78dde851f 0x222c3388df10696)) (q (w 0x17bc51d8d8a8573 0x1c743298af7062f 0x261c3d082b9121e 0x222c30e867105c6) (w 0x241c4ed803c8573 0x15d427187a10726 0x7544878df107fa 0x19c443682b9039a)))) (q (q (q (w 0xb74445861d121a 0x644528211051e 0x24241eb801f122e 0x7545754211824e) (w 0x16a418b428f8b4a 0x1e845be86530b3e 0x354215cc98713c2 0xc5e10c82a500c6)) (q (w 0xae21a4c1a5151d 0x23cc2708907094a 0x8d457087470b56 0x9646e189090ce2) (w 0x49c10882dd1226 0x64436888b114a 0x49e1eb801f122e 0x2c743478d250351))) (q (q (w 0x137409341a984ae 0x33dc193401f803e 0x1ba457e8211832a 0x19ac4fa87030d9e) (w 0x8d62d4861d0cfe 0x8d215cc19519ed 0x21544858a090312 0x8d644588bf1212)) (q (w 0x16a430e867f0421 0x243c12a828e8423 0x13fc1b0cc271456 0x17f431f85390a4a) (w 0x16a44fa8afd035a 0x24421b8c88b0c3a 0x8ec29c839f99f2 0x6c10c85270456))))))) (q (q (q (q (q (q (w 0x73c0d0868d002a 0xb7c152890f03a6 0xdc44898259051e 0x2bf410882b10566) (w 0x278438186cf0dd2 0x62433589f51b66 0x215448588d716fa 0x16a430e89090cfe)) (q (w 0x2422108c88b035a 0x84411a437192da 0x64436801f117e 0x162c02c4211914a) (w 0x167c2d28911121e 0x8d600f801910da 0x754487858b1459 0x37c00a821b039a))) (q (q (w 0x8b448881a10d42 0xc9c151823b0466 0x1c0c36786e9032a 0x8d433581891b66) (w 0x222c45288551216 0x19fc00f801910da 0x81433543a99212 0x32f465f85810dd2)) (q (w 0x22941d4891304b2 0x19fc00c886d1116 0x4bc6ea42059212 0x80416f82e3163a) (w 0x1c0c41b8327045a 0x2df4335818913c2 0x215448588d7046a 0x2434484867f114a)))) (q (q (q (w 0x21b444581a50356 0x270419343a98032 0xc9a104c209041a 0x1c0c16f820d8402) (w 0x8245be866b13c2 0x8141d4891304b2 0x64436888b114a 0x282448689090cfe)) (q (w 0x81645f82111362 0x8ac11d8d2f1221 0x7542b282150aee 0x82627f8509121e) (w 0x19ac57286cf06c2 0x1bec193436196fa 0x16441ac43b58dfa 0x2f446978a75086a))) (q (q (w 0xed4115823b1222 0x17a46f8890f03aa 0x236412a82911456 0x37c461342918bfa) (w 0x10ec61a43bf9116 0x244451d87cd17a2 0x824115823b0472 0x1bc44fe8ad9042a)) (q (w 0xefc48781d505be 0x222c46c83610522 0x28b2104c5fd121a 0x73461b890f0b1e) (w 0xb7c35c87f3051e 0x278415882b5051a 0x222c46c8b7d0752 0x19fc48682350412))))) (q (q (q (q (w 0x64436801f1212 0x142c3f94291914a 0x24440ca8bd11a5e 0x7541da822b0476) (w 0xa441df8295121e 0x23642fe82350412 0x64436888b114a 0x2434484867f003e)) (q (w 0x170430483fa8413 0x28ec479858b0dae 0x23642cf85ab1222 0x17ec2ee4291921a) (w 0x1e3428182958bb2 0x1a2434886b7056b 0x83414f43618566 0x1ba416f81cf06c2))) (q (q (w 0x19ac4f08a9b0e06 0xa3c487829116fa 0x8244898dc304b2 0x222c45288551216) (w 0x7c323801910da 0x81430f89090cfe 0xae2102c8bf0422 0x541198b1d00da)) (q (w 0xa8c16b821b042a 0x1b3c3748afd0db2 0x16a40d6866b13ea 0x852104c2f30cfe) (w 0x83636c82d7063e 0x14242f381c50a65 0x162411d8abc838b 0x15a42b283b7008a)))) (q (q (q (w 0xb5c58e81c5121e 0x1a443b888d704aa 0x84642a82f31216 0x71425184431b05) (w 0x242433f88d90a12 0x81417a881505e2 0x26c448a88bf114a 0x91215cc01f1412)) (q (w 0x7542b48b990092 0x84438282b9121e 0x68434486b70a0a 0x8340d181ab034a) (w 0x2b9436786e912e6 0x8d45be866b13ea 0x2434179867f0b9a 0x24544d88a090412))) (q (q (w 0x191c48488bf040a 0x222c00c886d003e 0x235c4858855114a 0x110c2a88870841b) (w 0x162c330865d0992 0x16ac488890f11e6 0x84646c859f0b4a 0x105c34681d31bb9)) (q (w 0x17642ee85f30162 0x91638b8b7d1536 0x48c057819501bd 0x91428181d51732) (w 0x68434486a10d6e 0x1ba465e83ff0356 0x964108866b0e0a 0x824486820d1226)))))) (q (q (q (q (q (w 0x222c42a890b11ae 0x19fc00f801910da 0x205417982f11212 0x22fc452820505ea) (w 0x48e50489b1122a 0x82631e8c371329 0x1cc27f85250a72 0x284426484cb097a)) (q (w 0x187448488d90bfa 0x32f2039c1ad0b52 0x2bf40398913063a 0x6b433589f50dd2) (w 0x242433f861d0b52 0x1ce17a881505e2 0x110c26585530411 0x242446c85fd1422))) (q (q (w 0xa444874209921a 0x32a41b0420d8b4a 0x964179829f0636 0x159c25e8ae88423) (w 0xa460978049120e 0x4b405a8b2d03e9 0x7545cc82910d1a 0x1adc3c682950a06)) (q (w 0x6940d086890d22 0x1b3c37482110356 0x2df43358ae51536 0x244c6e18259041a) (w 0x242c46b80730412 0x242433f864710aa 0xbd440a82f305e2 0x22fc10281230c3e)))) (q (q (q (w 0x64436888b114a 0x5d441b4073803e 0x18c08b80d502da 0x7d6188832a8247) (w 0x8ac09182a30562 0x81617182150436 0xe7a104c1ad0b52 0x149c11585390a76)) (q (w 0x16a400a801b0432 0x8641158cf8841b 0x14e429d80171222 0x1d4428385250a52) (w 0x6a410682a31bc6 0x243c10481d3039e 0x16a442a890b11ae 0x75410241a9835a))) (q (q (w 0x73c1068a8e840b 0xb7c1ff82a503a6 0x6b442a890b11ae 0x82412c81a88413) (w 0x1ba457e8205121e 0x27d46d989e10d9e 0x16a40d68b7d0cd6 0xc442de865c8353)) (q (w 0x1694488890f0b16 0x7c00c886d0b3e 0x95428d420980e6 0x1b3c102890f0a12) (w 0x19ac3748b7d13c2 0x81633b81a9121a 0x48c10c822b03e9 0xa7c106c2a50562))))) (q (q (q (q (w 0x1ba436782050e8e 0x20da102c6770cd6 0x2ca408c821189c6 0x2d1c57642b9902a) (w 0x15ec33089110886 0x1d3c2828c070aee 0xc4c148868d163a 0x714171890f0572)) (q (w 0x95412b828d046e 0x236442a890b11ae 0x6ac0d1890d0b9a 0x16dc48842b9834a) (w 0x14cc56085770a72 0x80418dc509145a 0xa3c16f890f039a 0x243410281a30572))) (q (q (w 0x2df457289e10352 0x26043ba89f512e6 0x83465e42058cee 0xac45bd420d84b2) (w 0x2bc40a870506c3 0x6ac0d0868d023a 0xffc0e981cf041a 0x244c12c8ae105be)) (q (w 0x278436786e9040a 0x235c1048b7d0cd6 0x222c45288551216 0x1cc00f801910da) (w 0x242448a86771362 0x1e5c25a8d9c823b 0x24443e6858b0b8e 0x8ac46c8231045e)))) (q (q (q (w 0x8360368210840b 0xc44108c58b0c89 0x8c629d8911045f 0x117438587890bf1) (w 0x149431786330a0e 0xe7e4b98afd0cee 0x2c721d4c22b0431 0xa8c10683b5802a)) (q (w 0xefe42a890b11ae 0x1d4652836511e5 0x32ba1b2c86d0026 0x2c7401f806f157e) (w 0x86c10a820506ca 0x229442a890b11ae 0xd6400c886d1116 0x7c5ad82550872))) (q (w 0x1a22102c8d90a12 0x1b9403943658406 0x47608e83c5803e 0x1b6038806d0d19) (w 0xe7c10a81f71bc5 0x1494283875105ae 0x2bf40d6861d0b52 0xe3))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1425454),(12,117660227911855),(14,8597119583838369095820),(15,138552827920566),(23,1044962122311057582),(29,851272149062828176),(30,12765709902292852490266),(33,73450914551752538660790299),(39,1094503917570736158),(44,8966180598543021457582),(51,11693407055853687609605208276125465695437935886367),(54,122406174417886809864421391),(56,21143129992194576634623288406679954075418778963961833282986018),(57,1008923977161588918),(60,716157013214765195),(62,932325396946477086),(65,128655344099471),(67,716156463526002742),(68,842269899086880907),(70,788217355763310608),(72,1094478076094898330),(83,138555109933185),(89,2170465435547743614647060140351494),(92,990895282651816076),(93,12953551027),(103,120958829699219),(107,138553499058305),(113,716158662683549838),(136,4722884455657577693222),(142,1008923976758902844),(145,117649556299791),(147,1135030265762496694),(153,8966135553199758000274),(160,842260551761551502),(162,981886983952629915),(163,3383607),(165,557128634059094674256763715724),(176,106390195037559124419805257),(179,7261979135322630092742351079137318),(208,1819509227992186914),(211,255045873673460613462607675402),(212,344401316087698974253724667579684520124463),(215,129206173646957),(217,10847144912192706764806),(218,7896030718497972699274),(226,62478645009326373880391983208275558456),(227,4564072046915732760891743606890546),(236,109411845440759197577207819),(237,10994520702001000833034),(238,10994736874783114616842),(239,10994736881380184383498),(244,1013427567056904207),(245,134705208213600),(250,139101174431920),(254,767581161964239435991836188710),(257,117570471175457090184601610),(258,27588553265066224858244290666987885135847550681126),(260,1008923976758902895),(262,986405969292550155),(263,19774497650927663692629253369895272462),(264,1139544312562671804),(265,16711688349),(272,7895999193299775840398),(279,1139544312562671809),(280,626471110792877598896059916391),(282,8966158068996992581743),(283,2028404386284037923464322595741730),(286,16980123832),(287,15089945614032249954338),(288,767581161964239435991836188694),(289,517289350215702010939158209096960151347247),(290,303068672879390393240234846529140355167987555962642438),(303,34458075451054093767082002),(304,1378164162030886930),(313,73449401725068866288173190),(314,132504104624303),(327,38689980141187678482087983),(328,492770908477786761150072973655565331030027),(330,921139219441970304837766365234),(332,93698872310087817749741606),(346,67798133153083089578358374365624320050),(348,1267266427288148266128600538838180394967093916676835193519706556719143),(366,16711688253),(383,616567590700032047328494035089),(395,422000316564089023448872336517447322820646),(397,500937685872195551511750101697816060346416),(404,8523265060698026549423),(410,9187573052624927908041),(414,1053959964508676139),(420,16616688722532900244807008468609351686),(421,9187577560622870315190),(432,139101174210617),(433,1468229558448218118),(434,2028404385074706225933328278806538),(437,316948317427434059349394677789),(438,2842927),(440,123159664902209),(441,1035941177416278150),(442,569515289851756770775348134022),(448,1085495067035623600),(449,1094503917571219657),(451,9335137998014409965762),(455,136355549880529),(464,6775141881294957427093696311558214),(465,422000315732401271932901431418968512651291),(466,15033171998),(467,1598832846251032610),(468,11142630618130907709454),(470,1094498966547349654),(471,981897982156300426),(474,136123914096138966376498939951768081129482),(476,1058442681200525451),(477,13429788193594314203180),(478,104581086502245966033936410),(479,28319036446186796537492376553263150510871803117583),(480,981899631557959818),(482,1121519466880385206),(483,139104060145757),(493,12322906976431257542726),(500,13577366650333038239821),(505,8265069165717538734161),(506,911162559152462536124746440781),(508,1080977166776803345),(511,93696215663654594706530345),(512,139104530170044),(513,1013426478418247825),(515,104576031414278396255133725),(519,38690238458685345191788636),(521,2332724719933924086383570313297926),(524,1522279351851835410),(527,1139547611231772903),(528,1094498968963571890),(530,72846525446946367144100034),(537,4237315833064303522959802078134545244209348674),(543,58639839069350577686372486),(545,1139532215182966941),(546,1927611017379864686),(549,309519165923820841466545766479),(554,1117015867252736089),(559,5829855740962542395422),(562,1121515618656944322),(566,1013431426757107740),(570,37388878126627524564205742632028536879),(573,1121520016837673154),(577,297137347494842340576483147810),(581,134156727763133),(583,136905506881719),(589,67707520608741791831752735),(590,134702523932838),(593,127008761258150),(596,117658415390767),(603,995415927595483293),(604,1139532216458084546),(605,132504104665233),(607,38689980154716071697989658),(616,1135030266232520860),(617,9335115460773275992221),(641,194620672491619),(642,194621209362531),(643,194621209395299),(646,16242229475),(647,16242262243),(653,139104530219186),(670,72845935070059668730036400),(671,299613227610234533880162254882),(674,309521583996843522005056110626),(677,12953551031),(678,163354646046384696539016463816118745096239),(694,124524082295756912920952912),(704,292171985335611996830599299110),(707,2515288693821595292415957181939756),(708,13429788193594314162220),(713,131957302051037),(714,1135039612953886896),(715,50184157882390651834442914861095796750),(727,104576031409769848825667615),(734,16443252924),(736,76473745668182069678317762),(745,7627097171416302116710106792591401),(763,122105197422657604107468834),(764,1675407238955417684),(776,8458366497383761163934009743867930),(796,11622025295916583059516),(797,1139547611096924190),(802,139104530301116),(812,2974031),(817,316948317427506125741136240687),(821,237503102500974),(832,14351864145614343323654),(833,123159664853057),(834,14499438098204019736582),(835,14647012050793696149510),(836,1747451633954258978),(837,96768768655499),(838,14942159955973048975366),(839,15089733908562725388294),(840,1842027226129039394),(841,3449143),(842,3481969),(843,3514655),(844,3547451),(845,2596457948433337581060219975884860),(848,3318039),(853,1121530462063755417),(854,157788509487214),(855,1769969632091111458),(856,1787984030600593442),(857,1427696060410953762),(858,139104530219191),(859,3187043),(860,1139547611231617208),(864,3350827),(865,3187015),(866,2596420795723315028180265773383718),(869,166584602509422),(871,3547439),(874,1085497266327126161),(875,1121528814205984976),(876,11437526296992653131814),(877,14315123807345938333762),(878,11326598117525976858630),(879,1414228693312036890),(882,16980582593),(884,3547447),(885,136903694753945),(886,2580783),(890,13872496542762679066649),(891,8670843516337842946223),(892,15705358563),(897,3547457),(898,38689980154696278072508438),(899,277331515939669825595971534882),(900,1085495067505336465),(902,3318087),(903,1103508364825346222),(904,184176788553838),(905,3318091),(907,3318099),(909,14942313105852063088706),(910,963857739821097053),(911,3023183),(912,8966203116541158547657),(913,3481935),(914,3514703),(917,601710194387062244390360170690),(918,124804368777350),(920,9187564044322335940742),(921,711649014735487006),(922,111225787599529900205940815),(924,3514715),(926,1035908187906162790),(929,1562766114872803342),(930,101167352135815),(931,38689980154698477364199450),(933,1089951383434608754),(934,1080944184179867760),(938,74962256293718162583216328),(939,1121530462130938039),(941,38689980154698477364133914),(942,96768767647783),(944,3383659),(945,2973999),(946,12802535841943888937002),(950,1085494518957662409),(951,2271899778577775247328590166507564),(953,1116972981198831736),(955,57495966581664323107069747910704529482),(956,202868486226030),(957,4612217505313006092368),(958,896342341883292443312474710090),(960,1062978716488294539),(961,19608465982100990830564242369261420582),(962,3449203),(963,126458199793775),(967,1053922586415644778),(969,5050891987919620723788153239765094),(970,4353940561485835731023),(971,132506990485680),(972,34458075586179676921987090),(973,454667425350373421740721181635997675683870),(974,968374537145409671),(975,8892380082307343507486),(977,1035929081647349934),(978,7674534665130284777607),(982,12322934001327489499150),(983,1139544311555875029),(984,38690238445171797396258876),(985,134702792401050),(986,233105055989870),(987,235304079245422),(988,11806479192865622130736),(992,134156727763131),(1004,8929021365024385925136),(1028,136905506832571),(1061,75264192600716640590872729),(1072,8966135536155247394970),(1075,9335110968169972957378),(1076,13761568335255637671942),(1077,34346715893769085497495991580828807711499473190978),(1081,14020088512500852293692),(1082,8265136760399987286172),(1083,121510599155912),(1084,117657944973341),(1085,1932094823784333338),(1086,106115490054193),(1087,136904768463032),(1134,981864992377716826),(1196,12322934001327489499206),(1197,126457662546031),(1198,121510599205058),(1199,108203325463028289376108614),(1200,76473524271219437389439130),(1201,1080950779504500801),(1202,1035914782559707201),(1203,1085497267401105584),(1204,2941231),(1205,9150621011627119288416),(1207,1116979577060335681),(1208,9150666047626010296409),(1209,3449209),(1210,13909421528067460235312),(1211,1008893184392568857),(1212,1094503917638443206),(1213,977399330331181209),(1214,3383599),(1216,227057742037102),(1217,1058432781501906974),(1218,38690090871222506388914232),(1219,3383611),(1220,12765628834750780817487),(1221,3481959),(1222,1121502422637977753),(1223,207266532737134),(1224,544999334170386520),(1225,1094503914685292719),(1227,15839617219),(1228,1053929181337624641),(1229,1053925882802741313),(1230,8264979077780931534899),(1231,3547423),(1232,91277958128501720202207274),(1233,828762948495417479),(1234,34156139369243293977493518),(1235,170982649020526),(1236,2482463),(1237,101167351095319),(1238,126458199482487),(1239,136354878636151),(1240,136353804632183),(1241,136354878374007),(1242,91277958146518317734944782),(1243,6125748266591521449312779784929294),(1244,123155906691137),(1245,139101174210713),(1246,139104530219195),(1247,5131915130846125058483526889496624),(1249,1139543212648366288),(1250,1044962122311065775),(1251,1121523864993988761),(1252,1139547611231568050),(1253,1139543212648317130),(1254,851266649557827642),(1255,117657543196806),(1256,124524082331790107717861432),(1257,6973580914923319853086),(1258,3514721),(1259,1058442130840871051),(1260,272370990074094809471269552142),(1261,3383643),(1262,2892123),(1263,1562782060006162458),(1264,3416379),(1266,8264992611671437213754),(1267,1121531011081502914),(1268,3121499),(1269,1134987379708313724),(1270,864771402066083904),(1271,1008886590141939808),(1272,837749804301860922),(1273,247613398103517356856353030178),(1274,230906032734318),(1275,1139534415615557826),(1276,1040432131049119914),(1278,3481903),(1279,2596420795723315028180265773350926),(1280,1117005969500332110),(1281,819735405792378934),(1283,38689980154691879489028110),(1284,1117010368218447929),(1285,1040432131183337622),(1286,3416445),(1287,9150593972441799458873),(1288,1139547611231649980),(1289,1116992773750186014),(1290,1080977170870689822),(1291,1099011914909573333),(1292,1121529913650462902),(1293,103366643826827),(1294,1058448728581857446),(1295,1062978718233223343),(1296,1117025761380720704),(1297,1116998272918937664),(1298,1117015865104982112),(1299,601711704769352810455912030327),(1300,2580791),(1302,1094504467595583658),(1303,3383631),(1304,2842959),(1305,3416411),(1306,136352327803005),(1307,9298280537558256320614),(1308,1139547611231748312),(1309,1121524414682103910),(1310,972878685119127688),(1311,1117015863494451230),(1312,136355549806721),(1313,1139543210634641553),(1314,136354475802753),(1315,1117015865105063990),(1316,129758144053347),(1318,1121520015226888345),(1319,264949393987743655112111964166),(1320,1044962120432017583),(1321,1040432130981970062),(1322,1035941174596984862),(1323,1053955573106466846),(1324,9150666030030670061632),(1325,927847088032440384),(1326,15503745190),(1327,783706608773414958),(1328,126458200178799),(1329,927821796849270862),(1330,8929278060856559296542),(1331,8634085096041432768608),(1332,8265123215508995563547),(1333,1117019166458519654),(1334,1139545409590984898),(1335,1117025214578606256),(1336,133055269232743),(1337,869297544769233071),(1338,132505715417264),(1339,123152752181295),(1340,1135030266030686301),(1341,94905289007702009469853725),(1342,7822338328239730204809),(1344,136905573990553),(1345,117658213949505),(1347,103366642786347),(1348,117658214400097),(1349,12550873242),(1350,12953518259),(1351,247607956756593337525648572422),(1352,2028466290842674116885172300431366),(1354,1008885487810895901),(1355,7600923318221502128187),(1356,9298275992726473170974),(1357,3416435),(1358,91277958146518317667762190),(1360,2596440616364395971932587259289622),(1361,93696104915636708130045999),(1362,1116976274834137143),(1363,9150422825756194070571),(1364,139104060407965),(1365,927827291655487553),(1366,1008889885857407005),(1367,711654513232846878),(1368,27808651491856696255627278),(1369,91277958128501720135057422),(1370,3121467),(1371,114852675792886373586575389),(1372,67706118485021866007650355),(1373,129207784259693),(1374,11142315338119512449038),(1376,1139543212648317098),(1377,13651694061332678328370),(1378,292171985335611996830599266330),(1379,12953297049),(1380,7084261359569871495198),(1381,1116999922856960055),(1382,711652310518054929),(1383,73752813870667485261217822),(1384,1008892084880662553),(1385,711654512695975966),(1386,1008893187614048281),(1388,3481963),(1389,267427390608980069483643527194),(1390,16980476124),(1391,139104597278913),(1392,11585073225236054728730),(1393,109411845445267745006903343),(1394,3416427),(1395,1089997561647743031),(1398,1085497268072218825),(1399,117657408643097),(1400,121510196502728),(1401,75264524642109967362801817),(1402,1139544860908855483),(1403,14020088508102268911676),(1404,9150449786876590481433),(1405,13577366650333239574576),(1406,3449191),(1407,995414828352340162),(1408,9150670557827942711496),(1409,100616455241779),(1410,71333707672649395509747776),(1411,117659422417007),(1412,16712007896),(1413,102814672379947),(1414,9187577558973267247304),(1415,9187397389694505525384),(1416,15680227917992938782762),(1417,1035943925054292115),(1418,684627416971264024),(1419,12953518129),(1420,1581232),(1421,15200693646215699202108),(1422,16616688732438838669006218255830958086),(1423,1094477526070509718),(1424,136905573728361),(1425,8966176068551893532811),(1426,930969599633477189226906132521),(1428,981902376980406299),(1429,13577312604388730871887),(1431,1085489020191482032),(1432,133605831188693),(1433,846779545692643467),(1434,136905506832567),(1435,1094498968359362743),(1436,101167351906451),(1437,139104395952333),(1438,4612231017211601027128),(1439,8633923006042299809963),(1440,38689980141205272815878223),(1441,37783285790007848596029514),(1442,176480207159406),(1444,1139547611298758872),(1445,9298244509318241820880),(1446,113648066524898540779274328),(1447,12215115830),(1448,13356005721448725102666),(1449,1121528813870252208),(1450,1013429226861772953),(1451,32342381650910976496230442),(1452,16443203754),(1453,1139539913509396685),(1454,911162559004888583535338201129),(1455,1099011914909311159),(1456,114852675792881974466060337),(1457,132506721296433),(1458,1099011915513651378),(1459,16309174457),(1460,132504104698001),(1461,8782738975628045114824239985582122),(1462,911186135677808726171221499951),(1463,139104932790456),(1464,139104932823228),(1465,67707852753721205614714937),(1466,116009685147786),(1467,136355549880537),(1468,896301837887633367096686501915),(1469,139101174431901),(1470,228707009478766),(1471,12765561280205473407007),(1472,1121530463943065810),(1473,106115422945437),(1474,209465555992686),(1475,38690238445175096065491036),(1476,316950433342874386968502607963),(1477,15052993570294320398402),(1478,1139543209829179537),(1479,2535600817311215543840439949131810),(1480,12765561280206010277917),(1481,14362599502),(1482,96768768688167),(1483,73752592536779443454320793),(1484,38689980154697927004340250),(1485,12953452697),(1487,15385161086952794718268),(1488,123617277192009961460531234),(1489,15975411822828426936342),(1490,911162558709727166456853553200),(1491,123158188507280),(1492,711654509541597214),(1493,16309305554),(1494,11584965138294637936671),(1495,133606435250386),(1496,111225640025577860217970735),(1497,309520072839573508968824930384),(1498,1058449279075721355),(1499,100617260572822),(1500,108203325476542386793103430),(1501,139104932954300),(1502,950360688727310483),(1503,136905506963639),(1504,1121496923670519958),(1505,134156727894201),(1506,309519165997517732023195992098),(1507,96718677800186443045756969),(1508,70126220951341723301773506),(1509,626470808782878213465190285513),(1510,117657945251871),(1511,7626502960197445134178155145658417),(1512,1121530463808970968),(1513,9187573055923462799573),(1514,190773858320494),(1515,104576695564619044209549341),(1516,136902151209136),(1517,1062978718233125003),(1518,6715331001493094449206),(1520,282281160218219458583758716934),(1522,11142603596533210669070),(1523,40378910957826702979635960289516142652),(1524,316950433342860876169553346620),(1525,76171514199766513923891408),(1526,12953559216),(1527,8707921672962785788108),(1529,9150404751430072582169),(1530,38690238445175096065359932),(1531,12953550905),(1532,12952477745),(1533,34714232180086052712446159812967899255549509206050),(1534,12953551001),(1535,8117526762517462991001),(1536,129207783759947),(1537,106115489988665),(1538,7158129430351393734795),(1539,13355929156955920621615),(1540,12953518141),(1541,873790147065430154),(1542,1099011913835569335),(1543,103366643630131),(1544,106115490046105),(1545,12953550897),(1546,827042477755675723274213998664),(1548,74051429362879340076531768),(1549,37783285789990254262239274),(1550,1094477526137757831),(1551,138554573168861),(1552,9298240006267967611082),(1553,93696104744499372198600742),(1554,12282282134),(1556,827042477866356197062320144456),(1557,136901546647641),(1558,15827882929327587393616),(1559,15238046550459954495606),(1561,37783285789990254262288432),(1562,70126220951343373106135234),(1563,1121515617918664857),(1564,136902151110809),(1565,18136064199188363872485390),(1566,72846451646454874102145218),(1567,136902151209113),(1568,96768768458795),(1569,1121523865061171353),(1570,139104932823227),(1571,117660697436188),(1572,127006881423459),(1573,87421241901083),(1574,136902151168176),(1576,16443252920),(1577,14315123796898765725730),(1578,122407096840658888262115334),(1579,1013431425616593053),(1580,14905419607257471377442),(1581,1860057022566613095),(1582,102815746990234),(1583,12214255646),(1584,12214599734),(1585,1135039063265132714),(1586,792729752825897095),(1587,819742000110116918),(1588,819740900598399007),(1589,16711688380),(1590,819738701575233590),(1591,100066229076022),(1593,120408737693750),(1594,139104530170013),(1595,139104597278899),(1596,819738701575143455),(1597,8633913992245169733770),(1598,76473561196211341052076178),(1599,8670987648019868237962),(1600,1135030261869674527),(1601,12953518237),(1602,7600923336362504347663),(1603,136905506963643),(1604,63145469524914422804438884659992690768),(1605,103366643761299),(1606,74962293182699961126068424),(1607,1008893188419354689),(1608,8523413693231168536719),(1609,94910011955220149545811994),(1611,111229919737759704493457456),(1612,96218677100583),(1613,15975375790182915981326),(1614,1008892084880662545),(1615,873796744135131270),(1616,1008893188150919233),(1617,1040432681274695830),(1618,8523413684433464967302),(1621,13356465086961449254954),(1622,2535595863433667105373334754680874),(1623,8670987639222433071242),(1624,32644945066125572801159182),(1625,927825092632232001),(1626,1040455773166624934),(1627,8523364152535621886146),(1628,15385116046009188368434),(1629,38689980154691879489060902),(1630,93696104969681552993083430),(1631,2596440602763943594268512651444262),(1632,127008760782983),(1633,2028404386283742739526497329102854),(1634,58639691477383589835980938),(1635,8486511180284925698087),(1636,8486331036855090659487),(1637,1121528814205796553),(1638,886400735683257500131486654502),(1639,1008919579114848334),(1640,1121530463741853880),(1641,9298086833846011830353),(1642,7600896314770914394139),(1643,8855274911783164182555),(1644,7158183480145401471146),(1645,1053944579198673062),(1647,7084337941660231131200),(1648,689133216292995161),(1649,12886204480),(1650,873794545648812175),(1651,7084391984856363483200),(1652,8523413693231168536710),(1653,12550873258),(1654,127008760971335),(1655,106115490046128),(1656,87420973432966),(1657,100066229223478),(1658,1134992874514653275),(1660,1139543212648366256),(1661,224308023312483),(1662,2535600817310809674953263623241762),(1664,1139547611231781052),(1665,83572548182045),(1666,12953542840),(1667,12953542809),(1668,16711688379),(1669,1139542660073611439),(1670,8633787863964255625246),(1671,106115490078890),(1672,1058470170803527855),(1673,1139544862251368636),(1674,117658415013905),(1675,12765583798204147130397),(1676,6457072074813548388382),(1677,96768768532615),(1678,7158142941701373878410),(1679,9335115465721481019580),(1680,111225898279992691584794671),(1683,911162559004888583535338512432),(1684,103916198355094),(1685,134705611301043),(1686,7969898747490334834833),(1687,1121528814205984944),(1688,139104932954299),(1689,864778000075071518),(1690,711652310518341662),(1691,12765628834750780792858),(1692,132504104698031),(1693,8892285521561663324305),(1694,1117024664487215270),(1695,1139544862318485692),(1696,14362599520),(1697,8043492053604476100638),(1698,1062978719843827886),(1699,87420838723600),(1700,16980123824),(1701,107213055213706),(1702,106115221610646),(1705,1135040161366614133),(1706,73148646203360733948010630),(1707,109411845440759198718222378),(1708,12953510064),(1709,846779546229465235),(1710,1053948428227633326),(1711,12953542839),(1712,968375087236792473),(1713,8892389116999019921579),(1714,1094498966815842487),(1715,15680295474736128458800),(1716,106115422879901),(1717,1094478076094898346),(1718,102816686727318),(1719,136902151209143),(1720,102816283967549),(1721,8634121186418619629703),(1722,1139547609755197624),(1723,101167351849095),(1724,828762948696760467),(1725,968375087236792467),(1726,1040432681274720431),(1727,1040455773166289047),(1728,37783396506510984752103484),(1730,40378910957826702979635957540736958490),(1731,4612231017211601059900),(1732,93696104969681552993083414),(1734,136905573990593),(1735,139100771729562),(1736,1013427567862210587),(1737,14429143118),(1738,8486430115490425069607),(1739,9187564043226314096814),(1740,1139547611231748280),(1741,8265123242997524987979),(1743,1139516821147631786),(1744,963870386016215063),(1745,292171682993472122382104870934),(1746,711654509138894875),(1747,69518842685763405895426071),(1748,123154966241305),(1749,12987052816778924785689),(1750,767558491911829442152278450223),(1752,1909594969401598062),(1754,136905506881729),(1755,968380582781444234),(1756,134705208361089),(1757,15034081376),(1758,15033172046),(1759,15034179680),(1760,15033172058),(1761,133055269232695),(1762,8265069139324829949967),(1763,15033688160),(1764,128656685785135),(1765,2007233),(1767,72543223887199209354543244),(1768,106115489980561),(1769,1990851),(1770,14362599514),(1771,27808651491857247890653210),(1772,716157013416067207),(1773,75264524615080672010715312),(1776,103366643630227),(1777,123617129618052973334986786),(1778,117658348650593),(1779,7896048723000072159366),(1780,8523413692131522920614),(1781,886400735498763035597200613423),(1785,1117021915439612023),(1786,123709420331055),(1791,38690238445175096065491004),(1792,1121530463808970936),(1793,123709420847215),(1794,1121530462734844057),(1795,123159664140319),(1796,616565172479381369903186583664),(1797,2535581007247460636865639045521434),(1798,136905574064281)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2242575 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe7e0fb81cf0429 0x242c2ae823100e1 0x1c62e6864710aa 0xf3421b8ac7099d) (w 0x115432f865d0bd6 0x19dc31786330bde 0x91a1ebc909122a 0x1ac458e86d300ca)) (q (w 0x541eb853b0a82 0x215448588d70546 0x24540d6861d0632 0x11742fc406584aa) (w 0x1a3431786330f16 0x541df820d0392 0x1be460182a300ca 0x86c10a822b00e2))) (q (q (w 0x215446b825705ae 0x187428c82f10c8e 0x242448a86770b9a 0x16a40d6839f12e6) (w 0x1574118816680cb 0x48c10d40718b9a 0x1c448781d51732 0xa7c1528de30ea2)) (q (w 0x1ba457e839f00ca 0x19dc33589f50d9e 0x242442a890b122a 0x1b940d685a90c3a) (w 0x474039801f114a 0x19600c886d1116 0x19dc33586e903f9 0x1b94038c2f1122a)))) (q (q (q (w 0x16a40d680651226 0x21b444588a50c3a 0x1cc484801f0032 0x11424c4065823a) (w 0x7241028b1d120e 0x17b42f784110c5e 0x242c46b85090bce 0x25cc3db873910aa)) (q (w 0x5410a825513ea 0x86c44586e90546 0x19ac367801910da 0x17bc5924167914a) (w 0x15dc022865d163a 0x37a0fecc070ad2 0x17bc350806d0dea 0x13fc28285e70e9e))) (q (q (w 0x540b3890f03fa 0x8541158c030546 0x95c16c82d70436 0x215448588d704aa) (w 0x1ba45be8ae505e2 0x1b3c1cf89f512e6 0x244c48a86770cd6 0x194486820900e2)) (q (w 0x2424039811d1362 0x2294445801910da 0x1cc4458299003e 0x19ac374811d05e2) (w 0x245433b89b10412 0x1145f040159212 0x7ec55e8567180e 0x17bc5e7407183ee))))) (q (q (q (q (w 0x11432e8589157a 0x301c2b48577076e 0x1a4435b87710a0a 0x243c0388b1d0d12) (w 0x95c16b828d038a 0x215448588d704aa 0x68c48682f10c8e 0x37e2e681a50356)) (q (w 0x12e41ac86030cbd 0x20dc095890716b6 0x236428480430946 0x18bc2d985888087) (w 0x197434785ef0ee2 0x15a42bb83b70092 0x2052024c647180e 0x1220fdc11f0522))) (q (q (w 0x2af4038868f19f6 0x235c1508123015e 0x12617881fb10aa 0x124038c2b11811) (w 0xbc45cc8043121e 0x1b3c5be8ae5121a 0x27d44b9866b0dd2 0xc6c48740438b9a)) (q (w 0x10c0e681d50402 0x2df4572890d01be 0x27d44b9866b0d9e 0x6ac0d189810eea) (w 0x9141d385028087 0x85c0fb80498342 0x215448588d70246 0x9645cc866b0d9e)))) (q (q (q (w 0x1c455040df8cee 0x9645cc855d01be 0x7dc34440df8cee 0x48c0578abd0d02) (w 0x215448588d71b12 0x19dc33586e90d9e 0x37c48781fb00e2 0x2df457282f11732)) (q (w 0x1c648982590cee 0x73c0248bf70e09 0x244c12c807103aa 0x540d581a50086) (w 0x24544d886770412 0x229442a890b11ae 0x7c00c886d1116 0x47417880731212))) (q (q (w 0x164c508401580ca 0xf1400a40659a02 0x1c63a882b4802b 0x2052039cdd5106d) (w 0x162c2e340df96f6 0x86c02083b4823b 0x47448781d505c6 0x8b448887cd081a)) (q (w 0x8ac11d82390466 0x1ba419386d90546 0x19ac4f087030d9e 0x215448588d716fa) (w 0x7ee0d685a90cf2 0x24443e6840d0239 0x7f6115823b0472 0x81665f8581067a)))))) (q (q (q (q (q (w 0x24444be87751761 0x16a40fe858b042a 0x8cc1da42098aee 0x85410d82a3008a) (w 0x2b9436786e90ace 0x243c022cb7d0cd6 0xb5c33085770412 0x19e442a890b11ae)) (q (w 0xbcc17881ad0b52 0x7ec17a8815098e 0x8264d386d883f7 0x19e42d481ad03f6) (w 0x24442a383b483f7 0x25cc560862f0546 0x74c0e785ef028e 0x179c37d86ff039a))) (q (q (w 0x142419389ff0d8a 0x215448588d703fa 0x96448982550cf2 0x171c2bb8044841b) (w 0x8b448887cd081a 0x1b14115823b0472 0x235c106890f03aa 0x8d433c88551216)) (q (w 0x7ec48682591226 0x24544d888bf1412 0x64436801f002a 0x712106c8a51116) (w 0x71633c81fd12ea 0xb8a118cb45064d 0x1da440a8699023e 0x154460389f718ea)))) (q (q (q (w 0x14142e385c90aee 0x1f3458e86b7081a 0x8e41168c531222 0x243c118822b0476) (w 0x6ac0d28237038a 0x244c11a820d0346 0x242c46b825504b2 0x243433c88d910aa)) (q (w 0x26c445f8a0903f6 0x21b400f8015122a 0x47e452888b0032 0xb8416f80af1985) (w 0x1bec0a389870542 0x235c48781fd064e 0x6940d588551216 0x47c1478679040a))) (q (q (w 0x26c445f8a090cf2 0x21b400f8015122a 0x47e452888b0032 0xd6425181a302cd) (w 0x19e446c85090b1e 0x8d416b82d905e6 0x26c450481fb121a 0x198400c886d122a)) (q (w 0x2054263865f0c06 0xbc400a88bf05ea 0x222c12c8913023e 0x1120a3c01f114a) (w 0x19e442a890b11ae 0x1adc2828662808b 0x243c02281a50d12 0x8d43308577028e))))) (q (q (q (q (w 0x242c12c82d71226 0x7ec486867910aa 0x21b448a89b11412 0xbcc178888b0032) (w 0x47c17a8815098e 0x5400f88bf114a 0x14243018de8808b 0x51c0248912828f)) (q (w 0xffc15081a30356 0x24442cf89a70db2 0x198432f858b0b1e 0x215448588d7121e) (w 0x7ec486867911b2 0x19e41044049898e 0x2bc148868c828f 0x2df43828b9915ca))) (q (q (w 0x20da0b3c85511ae 0x59c0d041c59b42 0x7540a381ab034a 0x205402280490b4a) (w 0x47c17882f305ea 0x242c45f8a090cf2 0x21b444588a510aa 0x245400a801f0032)) (q (w 0x8d448640459362 0x12600c886d0b52 0x1ba417181230545 0x86c5be866b13c2) (w 0x142428d411f8d96 0x222c48981a9121a 0x222c12c8255121e 0x47e0ea811e8247)))) (q (q (q (w 0x278457289730571 0x9644898b7d13ea 0x222c091811f035a 0x48e26e8836823f) (w 0x278417181479b22 0x7a441b41678d8e 0x7540b3821b09ba 0x6a621e853c82cf)) (q (w 0x23cc6c880771875 0xa5c26e84db106e 0x8bc48781d502ce 0x244c08f86751222) (w 0x10a08fc88b04b2 0x5dc40a4043835a 0x1fcc2008123098e 0x245408f82f117fa))) (q (q (w 0x222c12c89131362 0x59e356816e823f 0xc445fe41fb906e 0x81615d87f303fb) (w 0x9644898049023e 0x64436888b114a 0x11448a8015003e 0x7f46d08122823f)) (q (w 0xb7c37786930542 0x13740e342099116 0x243c11789110cea 0x222c102820903aa) (w 0x222c021829e838f 0x368a021c9a7038e 0x48c4458d911b42 0x8bc5fe890f03aa))))))) (q (q (q (q (q (q (w 0xbc402186751222 0x71c1788bf7038e 0x6443688a50092 0x26c448a8015003e) (w 0x2a3a021c11f008a 0x36c0e981cf07fe 0x1c145cc86e901ba 0x73c1b240498cd6)) (q (w 0x85c104c1d3038f 0x23cc03b8d490456 0x1a4c106c2a109b6 0x1bc437781a513fa) (w 0x37d46c88ae1158a 0x222c4d88913106e 0x8be46b890b10aa 0x1974118c4ff1585))) (q (q (w 0x754487858b1582 0x278454d82e5039a 0x1b841ff820c846b 0x8bc17882350d8e) (w 0x364402486751222 0x242c46b88371bea 0x26c448a888b10aa 0x12643684dd1226)) (q (w 0x235c5cc820903f5 0x1dc2d588551216 0x2452104c8f3106e 0x47c0218049040a) (w 0x6444588a5008a 0x3832021c015003e 0x20dc45f8bcd0bfa 0x4ac0d28208808b)))) (q (q (q (w 0x135c3748907197a 0x96441b84db0cd6 0x8c45e840499116 0x1e144868a3b0a66) (w 0x2b1437781a3035a 0x96423f8d9115c2 0x19f45e683211222 0x12644588370092)) (q (w 0x9646e184db0411 0x20dc6c8888b1226 0x370c02482b3064a 0x229470180451226) (w 0x7c00c886d1116 0x137445f8043002a 0xc445084045802a 0xb3c35c847b0986))) (q (q (w 0x10c00a801f11b2 0xc4461f4049808a 0x1a4c6c48da1023f 0x222c6c88ae10dde) (w 0x1fcc0bb80de840b 0x20dc10282b1023e 0x1a5c0f4816e81bf 0x30fc6d082410dce)) (q (w 0x20dc6c880df05e2 0x244c6e184dd1116 0x229402180450092 0x7c00c886d1116) (w 0x4ac3084019802a 0x9dc1574043894a 0x2984022c1b71946 0x1e040da82268093))))) (q (q (q (q (w 0x20542bb808501c6 0x34540c886550f9a 0x30cc4c0822b0f42 0x1fcc075867f0092) (w 0x242445282f7032a 0x23462040df8032 0x345412a82711836 0xe5c6198be70456)) (q (w 0x19fc06f890f0b46 0x23cc00c88a505ee 0x26ba046c909094a 0x1fcc075808d008a) (w 0x13a42718907032a 0x644848e07106e 0x29bc28c8c14811b 0x13d4230871b076e))) (q (q (w 0x31642e386c307ca 0x24442fa857718a6 0x8ec39286530caa 0x1edc39f87a10456) (w 0x242c46b89811866 0xbdc48a867f10aa 0x1fc4e740df9212 0x21ea03cc17500f2)) (q (w 0xb8465786f30726 0x9c403c8117026a 0x22946f983ad04aa 0x2d5a03fc01901d6) (w 0xeb406484ff0822 0x45c03c82710196 0x243c0ea83971bae 0x65c40a87cd00fe)))) (q (q (q (w 0x1fcc07580df0322 0x23cc48384a5032a 0x20dc25484e909c6 0x64046886d1c0e) (w 0x229448b82f71212 0x12940248d8680ff 0x3ac27484e3120e 0x244c0c488370032)) (q (w 0x126452890905ee 0x124583871d1b01 0x184c0c488370d06 0xbdc484807f1226) (w 0x12648a88a5122e 0x1fe07582670555 0x1fcc158801906e2 0x23648a8049057e))) (q (q (w 0x361c0758ca30f0d 0xbdc00c89090e3a 0x1c746c38b07114a 0x2344898e07106e) (w 0x12415882bf0fe6 0x245c17b8909122a 0x1b7c0214049914a 0xe5c5bf40438256)) (q (w 0x37e2028d3a811b 0x6543f982cb00fd 0x641b880491212 0x47e09a8cc480ff) (w 0x328c154868b1a39 0x47c0ba4135836e 0x47e075808501c6 0x1e840e68abb0ca9)))))) (q (q (q (q (q (w 0x14345388c5b1836 0xbdc33f8e09121a 0x242438e8913114a 0xb2c07582ab04aa) (w 0x1e4c48641b58032 0x243c287828f14e2 0x242433f88d9036a 0xaac12a88a505ee)) (q (w 0x6d600c82cb01d6 0x86417080631895 0x194a0f4c97d130e 0x1cfc3d084f51856) (w 0x19fc11d83ef03d2 0x21b458381b505ee 0xab412a81a3023e 0x3ac38e88f30556))) (q (q (w 0x1fcc3e684e90596 0x6540cb8837102a 0x12403f81890322 0x6445288d9122e) (w 0x1972024c909117e 0x244a03fc28304fe 0x3944e741b58c26 0x28441c5844283d3)) (q (w 0xf72102c6b91b32 0x102c576420980d6 0x8be2d588f2841b 0x8c62a8840b0b91) (w 0x47e46c82c3023d 0x8d620586051795 0x19743308443097a 0x3382120c8d90b16)))) (q (q (q (w 0x37cc3ca803901a2 0x19846a2849f0886 0x90448888f311b2 0x37cc35a8912848b) (w 0x16e43ba89810c26 0x16ac00c82450aee 0x24441f7891510da 0x244411d88f30482)) (q (w 0xc54075867f0482 0x91600c811f10da 0x5d408b8b0305c9 0x2af410a80630346) (w 0x2c4c064424783aa 0x95408b80790196 0x91c18f828f05c6 0x2df43da89e113fa))) (q (q (w 0x64440a867f135e 0x1fcc07581970f9a 0x13a447985ab032a 0x242400c8189106e) (w 0xa4643688a503aa 0x91a106c20d09a5 0x30a2123c6cf0d32 0x1c34221891106ee)) (q (w 0x15dc3a78661041a 0x15a42b386130a0a 0x236439387690cd6 0x2ffc1ac42978a32) (w 0x8c408b85910886 0xc7c48882e3041a 0x1a64123822b0476 0x7541488397052e))))) (q (q (q (q (w 0x236448a8245121e 0xc54075867f114a 0x23cc08f886d0b56 0x1f34271890709d2) (w 0x20540ca87f3032e 0x62441b80190322 0x182c66842459212 0x190a148c0190596)) (q (w 0xa5e16585530902 0xa4414b844316e1 0x90600c88d90482 0xa465be8ae50ad1) (w 0x1dfa14cca710a02 0x15dc5b6823b048e 0x2f2433085391476 0xa6448682970886))) (q (q (w 0x243c28781d5072e 0xb2c10289130482 0x16ac2718907048a 0x23cc18a811f10da) (w 0x1fcc3e684e901d6 0x6540cb8837102a 0x229446c81890322 0x22fc484867f0032)) (q (w 0x9fc15440498092 0xd74291411f84f2 0x90624f8b7e840b 0x2b8a122c9af185d) (w 0x122123c5ab072e 0x4d42ac429789b6 0x9342e480ad0212 0x184c4c7862c8543)))) (q (q (q (w 0x14e402c89131aa6 0x23642c68c3d1602 0x1bb41714059922a 0x243c159c1d5157a) (w 0x21b42d5807700b2 0x2d5423e805d0542 0x236422d847f08ee 0x245c17b86730032)) (q (w 0x22940a3829711e6 0x6043f9817b102a 0x20dc0c287cd081a 0x16602488bf09ba) (w 0x8c42bb82451635 0xb0c51e42458f2e 0x9166ed8244852f 0x13141ac8039052d))) (q (q (w 0x16427e82b58982 0x20543e687f3081a 0x20dc0bd81850302 0x12400c88d909ba) (w 0x2b6c4364059917e 0x1742c682a1121e 0x236423f8a7516aa 0x135c4838019114a)) (q (w 0x12420685c70aee 0x131412283588543 0xa8427e849f0982 0x20543e687f3081a) (w 0x23cc0bd81850302 0x137426d8147106e 0x19cc17b80590456 0x12445288d9122e)))))))) (q (q (q (q (q (q (q (w 0x16445544059917e 0x131c20684fd16aa 0x60440a87cd0fe6 0x137441b817b030a) (w 0x12445f88d900b2 0xaac08180a480b3 0x58c08f8279043e 0x273a122c2c301a2)) (q (w 0x1ec155814b0186 0x4240198103020a 0x17412280ad0152 0x30e46c84fd16aa) (w 0x2712050c0a1052d 0x30cc1c789af1be6 0x91645280190562 0x26404e822102b5))) (q (q (w 0x1c0204cc10f022a 0x9143dc890f1ace 0x34c05080990562 0x30c1f284fb0806) (w 0x245c00c88a511b2 0x244426d88f30b3a 0x1f340bd881500b2 0x20dc0c087f3030a)) (q (w 0x28645f804909ba 0x41404780510295 0x2a408480330206 0x2d5402e8251015a) (w 0x37cc5e4410389fa 0x11d4082c38f135e 0x24542ce88d90562 0x136c4798e0b121e)))) (q (q (q (w 0xbdc0a384d7120e 0x229402c8911122e 0x20dc0c287cd0812 0x42602488bf09ba) (w 0x43c06a810503f5 0x102420180d30212 0x382c487810309f6 0x2364050886d00ee)) (q (w 0x51c48b82f70cfa 0x167426b8907114a 0x16448884db11e6 0x6143e6817b102a) (w 0x137441b81810fe6 0x100a050c8bf0092 0xb2c27e8e050c1a 0x6446c80a108fe))) (q (q (w 0x6043f981850f9a 0x22fc02484dd106e 0x34c16180988143 0x21b406184fb0806) (w 0x2364050822b0476 0x205402c89110032 0x1fcc0c287cd02f6 0x12426e88370302)) (q (w 0x236415a4099917e 0x26427b81850f9a 0x5ec40a81810fe6 0x22fc02484dd106e) (w 0x236443340998032 0x27842bb8c928143 0x2af41cb86c71962 0x1dc050890f03aa))))) (q (q (q (q (w 0x30c23e847710da 0x23cc024801909fa 0x1f340bd8815114a 0x20dc0c087f3030a) (w 0xc540b140a1917e 0x34c1618115013a 0x27646c84fb0806 0x30c436823b0141)) (q (w 0x20543e687f3013a 0x241c0bd81850302 0x135c26d8147106e 0x22fc00c88a509ba) (w 0x26402c89110092 0x20540bd812280b3 0x22fc04c8059098e 0xec15340498092))) (q (q (w 0xb04024403b84f2 0x12464180598032 0x153c12587a28133 0x16411e409d8592) (w 0x1b7413040598092 0x30e0f08b328143 0x1f0c44683f118e5 0x81c11380028207)) (q (w 0x41611580630346 0xc02084cc9b0cd5 0x13c52a41478d66 0x166447f414b94ae) (w 0x153c44b41fb8b46 0xfbc3eb42219126 0x37aa122c3f90f96 0x16a447d42618a0e)))) (q (q (q (w 0x19bc49742a18b56 0x10f41c58484854f 0x2fd215ac6410c7e 0x2fcc3f342b9894a) (w 0x2be43f542bf954a 0x182c54042d7954a 0x16a40d68a0685b3 0x162c46442f58c3a)) (q (w 0xc062cf85a51196 0x1694421858b1081 0x184c335431b8b3e 0xc9659f82e88643) (w 0x23fa19ec58f186d 0x16ac6e4859f0b16 0x16ac2cf88fe86cb 0xe3e11d8ba486e3))) (q (q (w 0x1eca1cfcd431091 0x2d0447243a78612 0xeb21dac33b11b6 0x98c5db43ad8a12) (w 0x8ec31d8842876f 0xf160e98b1c877f 0x204a1ebc2550e8d 0xb621f1c8f50242)) (q (w 0x144c31643f7986e 0xac415643f98a2e 0x186c03843fb8346 0x24ac20f89310d22) (w 0x223c0d681a5046e 0x24b446f88591252 0x1c630f8935039e 0x68c03880f11781)))))) (q (q (q (q (q (w 0x202c30b882280e3 0x24ec5da873c87fb 0xd1419f85308803 0x102e13583248813) (w 0x56432083cf186d 0xb4418483a702ba 0x105e46c83a781a2 0x9bc60e872d0265)) (q (w 0x109e09e8de68267 0x42a216c3e50149 0x1d14156802104f6 0x279c320443581da) (w 0x10e65878c370072 0xc5421c84cb0cbd 0x56a21cc2d10c16 0x1554321443b80ba))) (q (q (w 0x2b223acc3706b2 0x34408544778072 0x34418a815c88f7 0x1206553894888fb) (w 0x86a242c37906c5 0x2fba250c29f150e 0x2acc1b144a9868a 0x1a3c35f871903be)) (q (w 0xcdc092812918aa 0x38634f80e0824b 0xb2c6b0827d0c81 0x99c6b0412988e6) (w 0x1d1400841df8586 0x4e44f744af9436 0x151469044b1827a 0xc7c5f282ec896b)))) (q (q (q (w 0x162c49644c185e2 0x1b42fb82a28987 0x73c12b823702de 0x1d6c3a386970dd2) (w 0xbdc33987b70cd6 0x24bc17f87d080db 0x2384115823b0472 0x1d1c4d5816e846f)) (q (w 0xf8212bc7b70d2e 0x80c1cc83dd090a 0x45c38c848582de 0xbf42608ba10d12) (w 0x682262c0770b56 0x24bc62a86510b06 0x19042a7816f0bde 0x283c5b98293138e))) (q (q (w 0x69426283270562 0x1b3c3d082190356 0x260434b87250e06 0x216449487b70cd6) (w 0x16ac26f891911be 0x1dc17a892b126a 0x139447b888f01ae 0x45c14e816e898b)) (q (w 0x1b3c4cf82ed0432 0x16dc4d2877f039a 0x36dc1b78458853b 0x177c1758a1b0962) (w 0x238431e802f0bc2 0x142464344d388e6 0x24bc14e8579125a 0x16ac26985390a9e))))) (q (q (q (q (w 0xc27288f700ee 0x185c499861b1262 0x20642628309111e 0x1dc17a892b02f6) (w 0xc70384e511ee 0x62449a80d7111e 0x24ac11b8930853b 0x185c30e861b1266)) (q (w 0x16ac18484a0846f 0x206427288f700ee 0x13fc67644a182f6 0x366c2b483e1098b) (w 0x315424244d391ee 0x16ac62c8c530e1a 0x12840d581ad00ee 0x1c9436786e90646))) (q (q (w 0x8dc3db866b0d2e 0x216449480d7053a 0x16ac26f891911be 0xc70384e511ee) (w 0x51a14ec189111e 0x5bc149832703e6 0x7340d282ed022e 0x1c0c36782170432)) (q (w 0x24a43db866b0d2e 0x23dc03b85ab10b2 0x279444788a909ca 0x10e452241479032) (w 0x5ec4dc8819028e 0x51e32388e102ca 0x311431e85530885 0x5ec23985fd1032)))) (q (q (q (w 0x186c499892b1262 0x23840a386170c3a 0x130a0a3c88f1152 0x2794495820d09a6) (w 0x20640d181ad0402 0x1ba456c817b0942 0x19ac3da87250d9e 0xb645228a0f0f6e)) (q (w 0x24bc3e88a4312f6 0x8ac11d8239046e 0x223c14e8647028e 0x1dc2d584df11c2) (w 0xc70384e511ee 0x1cc20a3c1891152 0x24bc08982ad0042 0x19f423982cb138e))) (q (q (w 0xb62106c0f1148a 0x10d4398429388e6 0x3c416589c7055a 0xc8e07883b6853b) (w 0x6244548e07028e 0x14240f5834a828f 0x283c30b8c328697 0x1d1a21ac88f1266)) (q (w 0x24c221cc61b04b2 0x24ac21a84390696 0x35c2d5888f05ea 0x24d417b82b3125a) (w 0x4ac27288f700ee 0x381c26f8919028e 0x95a1a5c1890006 0x10d617b8c330562))))))) (q (q (q (q (q (q (w 0x1bec10c83fb0f71 0xfee378898713fa 0xb8449882550759 0x185449583fb0c26) (w 0x3c40948933086a 0xbdc159892d0b56 0x139447b8077126a 0xc26f89190256)) (q (w 0x62406b8e070696 0x3741e2434b828e 0x1b41d6c75b0e8e 0x237c42c8929046e) (w 0x1b6119822d05ee 0x1e840ea87070ca1 0x361c4c0875b0956 0x24c21e2c6130be2))) (q (q (w 0x4a449983c503be 0x8b4119806d111e 0x24d417b834b0476 0x16ac42c892901ae) (w 0x4ac00184e511ee 0x381c26f8919028e 0x366c658406d8312 0x107c680892d0aee)) (q (w 0xbcc0e983488697 0x85c10c80db01ba 0x1c0c367816f064e 0x185c3db866b0d2e) (w 0x21644948933141e 0x8620e9c88f11be 0x1b3c3c281d500e2 0x96433589f51732)))) (q (q (q (w 0x74c1a589310c36 0x1dc2d582f51256 0x246409584e511ee 0x1c6447864709be) (w 0x1c4179c2931489 0x24ac20f893080e3 0x223c17a81d30872 0xbc417982b3125a)) (q (w 0x23dc03b85ab00e2 0x137c48c812b09ca 0x8640d18c2480e3 0x77c49883210d9e) (w 0x139447b80770b56 0x4a4106893301e2 0x381c0a3800300e2 0xeb2038c06d0312))) (q (q (w 0x1edc34b816f063e 0x8b409580770b56 0x216449482370466 0xb0c12b41d391be) (w 0x77c4988613063e 0x291449981d3111e 0x23dc03b85ab05b2 0x137c48c812b09ca)) (q (w 0x8ec4978a4312f6 0x238411c87d10456 0x381c0a3806d00e2 0x20e2036c0030312) (w 0x23d2038c4e109d2 0x1c6038883509c6 0x1ca0a3cc3515e5 0x1b441b407380da))))) (q (q (q (q (w 0x5d40748a6283a7 0x2aac0a08137176a 0x8362d58dc91146 0x4c634386a30261) (w 0x206c09b8dd90801 0x68c674422d8282 0x95407483170e5a 0x4dc5da82eb02ea)) (q (w 0x4c2119c14109d2 0x2d0439c803d016a 0x129433f87b70322 0x4dc20b4237872e) (w 0x3a44e742579506 0x1e609b8bb500f2 0x4dc5da808702e9 0x74c12b8048810f))) (q (q (w 0x95406a870485e7 0xd2609b82eb02ea 0x13a44818813056e 0xadc11b89488697) (w 0x35418b87050332 0x1b3c175817504aa 0x12941da866b0dd2 0x19fc24481910696)) (q (w 0xeb61cb881c8333 0x66408b8137007a 0x6441a587b70e72 0x8dc44a41998cfe) (w 0x202c0378075010e 0x18c42688851112 0x1e43e643c58322 0x1d403588150332)))) (q (q (q (w 0x6441e2834b00de 0x8bc0a089b10cfe 0x209203cc06309d2 0x227415b81910692) (w 0x19fc117807912ae 0x1244d884e900c6 0x1b400181d305e6 0xeb4409407980e6)) (q (w 0xbb408b8137007a 0x1ce43678217039a 0x19fc3db866b0322 0x8cc40a419989d2) (w 0x64436786e9045a 0x157433f82f50cd6 0x664043880a845b 0x13a444485ab0322))) (q (q (w 0x8bc1168198810f 0x21e4d884e9010e 0xbb40e6822f0211 0x95c4d8808702e6) (w 0xc33f81d309d2 0x1e648b807900e6 0x21e2d581d7046d 0x348203cc0790091)) (q (w 0x138c446419987de 0xcf416c422d9056 0x9ac63e42339a62 0xbaa12bc5fd0282) (w 0x95c0b982f384d6 0xf3423c84ce84af 0x4dc69882d9188a 0x256451d433d85da)))))) (q (q (q (q (q (w 0x14dc299839706b6 0x6b4479890d121e 0x1edc65d87250346 0x13a433f8dc90a1e) (w 0x273c00482328693 0xb62119c1e70282 0x23ec36b866112ba 0x16a41b8836511aa)) (q (w 0x8cc03181090b56 0x734274867f0692 0x122412b833d1b86 0x1b40018073106e) (w 0xd2609b8a828467 0x25041cb8cab19d1 0x6b415b89031292 0x32ec3828ad90346))) (q (q (w 0x3540748dc90f6a 0x13a433f806302ea 0x9540e68109039a 0x37241a482eb05da) (w 0xd621a5c4e90cfe 0x1cb41e6843d006e 0x197c087810b068a 0x2d646758c7f0cba)) (q (w 0x322c0b8814304f6 0xde27482e905da 0x3a40088acb0e09 0xbac0ba825501aa) (w 0x5045c985ab0692 0x122401b81e70cfe 0x19720a0c9b10696 0xd94084414384fa)))) (q (q (q (w 0x18c0b982eb0286 0xd2c01b81cd0282 0x20dc27482331362 0x122403680030cfe) (w 0x1e4024888b00e6 0x1ce0da8914806f 0x20dc1a4826305d5 0x42607583b680f3)) (q (w 0x86203cc06d00f1 0x32ec367808700ea 0x5062d5867f0cd6 0x122020c041042d) (w 0xf201bc03700f2 0x1b3c04382370082 0x1edc33581ab0e72 0xe5c2d5867f0282))) (q (q (w 0x15e41f78bb28083 0x1e7c2f7884300f3 0x20d44e386410a72 0xb4423984e709ca) (w 0x139c27288350b56 0xe7c42480411426 0x139441a8831104e 0x139c41584df1072)) (q (w 0x13bc60c865e8083 0x1d40984087893e 0x45c05a84c100de 0x6440438b41092e) (w 0xa4c42382b7064e 0x19ac39c87030d9e 0x209c416867f0f6e 0xe5c41585ab1062))))) (q (q (q (q (w 0x20d426f88391082 0x2ea20a0c4e709ca 0x284431e85530886 0x20fc42284730bfa) (w 0x50430e861b1426 0x20ac41988410082 0x734524404189ce 0x262c0d68cbb0a4a)) (q (w 0x66442141418f6a 0x15dc0a0883f0a9e 0x190429c85ef170e 0x26043ba839f138e) (w 0x20d42d584df1092 0xb4423984e709ca 0x32ea0a0c4e71056 0x19ac37486d9150e))) (q (q (w 0x13cc2098c148333 0x17c459e85d708c2 0x1d4438c88450a06 0x69441f8ba1009e) (w 0xc9c0cc81ab035a 0x1e140a08847056e 0x19ac4fa87250e06 0x20f4413867f0f6e)) (q (w 0x20ac27288350b56 0x137c41c88490aba 0x186c4c1414189ce 0xfac0b041b58c3a) (w 0x125c209849482c3 0x1c14057813083cf 0xbac260825500de 0x21140b081e7022e)))) (q (q (q (w 0x6b4193883f009e 0x1b3c0c880870356 0x66439c89d50e06 0x20b433f87b70cd6) (w 0x16ac41e8831104e 0xa4c42382b7036a 0x20ac02081b50282 0x20d426f8839105a)) (q (w 0x20b2020c4e709ca 0x10407884e7076e 0xde0368003006e 0x2442020c58d0da9) (w 0x15dc5b040878476 0x26043d0822b0b8a 0x95461140af8cfe 0x28ec08b81ad05d6))) (q (q (w 0x12941cb80af092e 0x23cc445890f122e 0x19ac39c86e9120e 0x372411d867f0f6e) (w 0x4c627484e3010e 0x5066e18a270f99 0x8ac04381311116 0x35d423a41318472)) (q (w 0x1f2c5218c4505a2 0x290c1fb419991aa 0x2432119c8e70faa 0x244c1cb8d970532) (w 0x24440cc8233120e 0x95c19e850f039a 0x8ec115867f0262 0x13a46e484e30472))))))))) (q (q (q (q (q (q (q (q (w 0x74c01b80490006 0xf84262890c8263 0x80410381ad0ad2 0xc9412a86d90346) (w 0x23cc4878915072e 0x1ba456c888b120e 0x1edc33587b50e4a 0x13a46e484e30cfe)) (q (w 0x4c402480031362 0x2f22098c1d3006e 0x34bc11882ed0ad6 0x1f2c47d81730a9e) (w 0x16ac2d4820d11aa 0x1294057417389d2 0xd643068a80815f 0x5040578c370aaa))) (q (q (w 0x1f3444589170082 0x21c0b988d9120e 0x50627182390456 0x1c5c38d83950eed) (w 0x18bc2f885f518b2 0x129405781610a72 0x215448b89151412 0x27543c888d71216)) (q (w 0x23cc3db89810e72 0x26c433f8907045e 0xc01b8141010e 0x4c40e984e309d2) (w 0x347c1e484a88283 0x4742c583890cc2 0xc0a0808719f2 0x138c27480370456)))) (q (q (q (w 0x347a043c13103a6 0x33e408e858b0712 0x21e04380488263 0x21c41b81090091) (w 0x414611408780da 0x15dc2e383e507ba 0xbb412a81cd0ace 0x2b6401e811705d6)) (q (w 0x1ed439287390dd2 0x8ac33f87b70cd6 0x1e7c2ca4109872e 0x20d411588410212) (w 0x2124415883909ca 0x2a02084c4e709be 0x15dc5c381418bde 0x6b429284ff17de))) (q (q (w 0x262c29c854f107e 0x20d42d581b50f6a 0x1adc130883e82e7 0x2a644228c53009e) (w 0x5cc42382b70c5e 0x1ed429c87911316 0x6d44bd80af1302 0xe7c084855d0082)) (q (w 0x20cc115867f1092 0x8ec421883d104e 0x137c41c82390f7e 0x20ac27288350b56) (w 0x131441f410989ce 0x81c0d6856907c2 0x2b6414f81a30402 0x19ac3da87250dd2))))) (q (q (q (q (w 0xc941cb82550f6e 0xadc09885ab1082 0x4241df88471426 0x20cc115867f1056) (w 0x139441a823b1086 0xc8c27384df1072 0xdc04384e7105a 0x23fa01bc06d0006)) (q (w 0xc5a043c8fd0af2 0x1ba43678cbb1616 0xc2440a41098cd6 0x12401b81910263) (w 0x139c1848ba88333 0x664273882d00da 0x243201bc03700da 0x185441f419994e2))) (q (q (w 0x7546ab41d3908e 0x24e447489f28403 0x34ac668420790ba 0x19541f38706841b) (w 0xb54024422f89ea 0xc544034233806e 0x133a11bc4e70322 0x19843cb84410886)) (q (w 0x91c42042578cba 0x290c12b85770b16 0x8ec11c88430f7e 0x95e41c88330456) (w 0x1064423845d0c59 0x140428e872f1a02 0x2d441f868f14ca 0x110c5a084970946)))) (q (q (q (w 0x198427f85ef093e 0x15dc2b481a30cba 0xe5c65d806f00ea 0x21040ea89b7048e) (w 0x20c4413883305aa 0x19ac36787b70e72 0x1ed456c89810f22 0x8d4221406f8b56)) (q (w 0x162c32e86610f36 0xa0c51e40759066 0x197433084430072 0x26fc2bb845b1372) (w 0x1bc03a8843071e 0x8dc12b8191100e 0x1edc392883305aa 0x26043ba866b0d9e))) (q (q (w 0x137c41c87b515b2 0x139441a85ab0cfe 0x13fc567406f89ce 0x15a420885d104aa) (w 0x7541cb8b41051e 0x17bc2d587b515b2 0x4a40b9882a80eb 0x20cc4bd84df09ca)) (q (w 0x13c537417389ce 0x10140b98a99108a 0x210c3df80af0b8e 0x15dc115823b0472) (w 0x21044c087a10caa 0xbdc2d582b900ea 0x137c41c839f1092 0x139c33f84e5106a)))))) (q (q (q (q (q (w 0x20ac0e78b6a809f 0xadc15e8bfb045e 0x1aac42381610c56 0x1d40278c330562) (w 0xe7c17b82b90bde 0x1c0c3d0806f1092 0x1edc335898113aa 0x20f441a88390b56)) (q (w 0x139426f88271062 0xc33f823309ce 0x1efa027c03700da 0x8ec11c884305fe) (w 0xb644248cad0456 0x210441f884503aa 0x6d430e861b08e6 0x20cc334882b1426))) (q (q (w 0x77c422406f89ce 0x1bc27388470c26 0x13c119806f0252 0xde0368003006e) (w 0xe92027c54f028d 0x366201bc06d006e 0x17044e1406d85a2 0x203a037c54f0b16)) (q (w 0x127c253865f139a 0xdc67140758c8e 0x51e27288be815f 0x6b40ea821b190a) (w 0x16a430e866b0d9e 0x14044de88cc82e7 0xf942e385770ac6 0x1eb41ee822b1196)))) (q (q (q (w 0x3214460839705ea 0x22fc27284df117a 0x1ed456c87b70e4a 0x5cc44f85a90c3a) (w 0xbc421782b8839f 0xf9c34082ed0db6 0x7340eb80b5022e 0xf41ee837906be)) (q (w 0xe5c1f0821b1686 0x137c45e8c851182 0x73c46888bf09ca 0x1ce43678173113e) (w 0x23143db866b0e4a 0x18742d488b910a2 0x5ce4648865035a 0x23040e7c4df117d))) (q (q (w 0x231c37c8172845f 0xe4c3d688ca82e7 0x28e2119c5751582 0x33e452c423588e6) (w 0x14342928539046a 0x22f4463823309fe 0xd7c092423589ca 0xf741f08b7f07d6)) (q (w 0x8de25285a9007a 0xf5427a8c890865 0x149429485cd06fa 0x15cc27f850d0aee) (w 0x8dc1c983950aea 0x7c411a88d1094a 0xbd410d822b039a 0x137c45e8c851182))))) (q (q (q (q (w 0x1e844c588bf09ca 0x1c9439c89d50d9e 0x1edc33589810f6a 0x230c45c8851118a) (w 0x6b430e85a9105e 0x8d62ae8883118e 0x45c407830d12c1 0x5ca11bc16f02fa)) (q (w 0x219405788c3046a 0x13aa0b9c0371106 0x35c0e782358526 0x2bc0b98147148a) (w 0x122411a4173806e 0x73e01b822f015e 0x840d183a90155 0x8665285371982))) (q (q (w 0x227c3b58203046d 0x7440eb85770776 0x143c2b4856303aa 0xd6c3e3802109fe) (w 0xf741f083e507e2 0x1c943678ad90f5a 0x1edc33587b50d2e 0x220c45c8851072e)) (q (w 0x191c43288c90b4a 0xfc401087c683a3 0x8ba010c35b07ca 0x230c0e78a2303a2) (w 0x321445e8173105e 0x73e01b8865015e 0x232c39a871f0f59 0x11cc4258af30a72)))) (q (q (q (w 0x230c244839709d6 0x8bc4328c85117a 0x74601b80af02e6 0x21941f0802107b9) (w 0x841cb822e8043 0x1edc33587250d9e 0x5cc46181d11446 0x2bc64288bd0b4a)) (q (w 0x227a0e8c03710ca 0x2dfc4078117074e 0x22ec39c8bd7007a 0x194a0ebc4a5072e) (w 0x227c2f785e11ae2 0x232c0e681d517a2 0x1d9c3d48b510ad2 0x13fc2d2847303ae))) (q (q (w 0xbba0ebc4a5072e 0x45c44f81cd04d6 0x2b6401e8b7f0ad2 0x288c3db87b50e72) (w 0xe5c25284eb03ae 0x169441788c30912 0x143c11784ff117a 0x2bc0e788d103a2)) (q (w 0xdc43288c902e6 0x746300863e839f 0x73e01b8147039d 0x1dd40108c0116d9) (w 0x19ac4c087250d9e 0x296c45e88650f6e 0x186c50c88cc83af 0x14e4465888303ae))))))) (q (q (q (q (q (q (w 0x13ac239884b15e6 0x73c0b988c30912 0xdc43280af190a 0x8d661a884a8407) (w 0x80e01b8203045d 0x49211bc2d1138d 0x86c0d581e70256 0x15dc2c18573039a)) (q (w 0x2db41ef839306f6 0x232c1f787ad0f2a 0x129411b85390a9e 0x13ac23982d911a2) (w 0x230c42888c50912 0x321445e855d105e 0x1ce43928865015e 0x1dd433586cf0f6e))) (q (q (w 0x1424466861b1302 0x220c0e781730406 0xdc117803714b6 0x233450b88c0824b) (w 0x19542f785f1094a 0x1c6c0d081f70ca2 0x162c21288d10852 0xf7c46583e707d6)) (q (w 0x14dc29c835b03ae 0x86c0d181a50a66 0x15bc0e68577042e 0x231401083930aea) (w 0x22ec43288b910a2 0x1edc39288bd1106 0x26043d0866b0d9e 0xbc432e402194b6)))) (q (q (q (w 0x4ac2ec84390bde 0x165c2ec41a584b2 0xba42f78117039a 0xc2c0a1865d1b1e) (w 0x1a5c41781a5113e 0x1e1433586cf0f6e 0x8bc2c588cd13ea 0xb940e3816e8287)) (q (w 0x69612c812b07fe 0x203c2ee89cd181d 0x5bc0be81170922 0x1a5c4328c85105e) (w 0x296c4fa87850f6e 0x2d3403a41ab913e 0xd8c230816106fa 0x36c06e868f0e32))) (q (q (w 0x23141cc81a50356 0x20bc46188b910a2 0x1a5c4328c85117a 0x1a6437487b713aa) (w 0x296c4c087910cd6 0x1eb41ef822f0c8e 0x230c0a188cb07de 0x219464288bd0a32)) (q (w 0x296c3db8725119e 0x3740f34075919a 0xbc4175811702de 0x1a5c25282b902c2) (w 0x17c43db89d50e72 0x95412c889f045e 0x1d446885f10bb2 0x8427f8509119a))))) (q (q (q (q (w 0x214446289f50f0a 0x22f441788831186 0x233c4328c8514b6 0xdc05781251446) (w 0xdc0a381cf02e6 0x13c2398af28043 0x1b62a7806c809f 0x365c2878db900dd)) (q (w 0x291433d88cb00da 0x230c0b9802101ae 0x22fa010c0371176 0x1b601b80210252) (w 0x15a40ea83b7113d 0x137c07888c1072e 0x14043da8ad9117e 0x185445e88650b52))) (q (q (w 0x1d60ef88be80df 0x1b4467806f119a 0xdc01088c71192 0x2e22037c037028e) (w 0x15c446885770be2 0x2be22287250466 0x86c0d182c30559 0xc8436780af039a)) (q (w 0x137c0788c851182 0x1b446788bf09ce 0x230c466850d0c32 0x219446385a90042) (w 0x1d401b88bd00de 0x203a037c0370042 0x51c037407582fa 0x7545d6406f806e)))) (q (q (q (w 0x232c14e88be81b7 0x1bc52288c30cf6 0x22fa037c0370042 0x35b444f40dd806e) (w 0x1694190869901b6 0x4964608865105e 0x75406d86ed0435 0x494466826f113e)) (q (w 0x358415682550346 0x169403688cf148a 0x3214417802101e2 0x137c460886509ce) (w 0x129c2034125806e 0x37416181248253 0x49601b88c90042 0x16940ea876516fd))) (q (q (w 0xdc0a381248287 0x2b7443b8572824b 0x23444bd84710b1e 0x176420885f108b2) (w 0x2bc27f852f0bba 0x9540d1821b039a 0x3c445d8d61055a 0x1e1446783210d9e)) (q (w 0x233426f88c113ea 0x139c64282c31442 0x8443288c301ba 0x4940368a4500de) (w 0x1b601b8a5b117a 0x8403681df01b9 0x1b64f4864e8043 0x82037c13d13d9)))))) (q (q (q (q (q (w 0x20aa010c037028e 0x2be42280378c36 0x37630d86191125 0x37606e8ae71131) (w 0x2a72092c25901b5 0x24044a38077035a 0x22cc4228899127e 0x8f401041479b92)) (q (w 0xbc412c828e82e7 0xcbc4538923123e 0x6960b284e3045a 0x520d5c1ad1999) (w 0x1a6406d41c789be 0x75e0e38924839f 0x139c3b481cf1075 0x139c00a42038ad2))) (q (q (w 0x22546d6893a845f 0x293c2b44233915e 0x22d400d8541072e 0xcdc12d88a31156) (w 0xa7c65e82a30a4a 0x2bf434981ad0222 0x14045be8ae513ea 0x22041008888846f)) (q (w 0x2df45728501046e 0x20fc09288928403 0x51c1198201115a 0x27844fa8693045e) (w 0x372433586cf16fa 0x137c00c420181ba 0x8ce0d68cbd114e 0x8ce11981c71119)))) (q (q (q (w 0x51c11981c71239 0x1a4c3678201045e 0x3746e489f50cd6 0x841668172828f) (w 0x8ce27381268403 0x1404532807711f9 0x14e4115852505ea 0x8cc27589c70666)) (q (w 0x37244fa8afd0912 0x49a119c1ad01ba 0x8e648f823789be 0x149429c89c7024d) (w 0x6b411982390a02 0x3746e489f515fa 0xe5c11b888c824f 0x22540ea85010ad2))) (q (q (w 0x2b9409388811112 0x49e06e8dc916fa 0x7540d68b171975 0x8ce4598899128e) (w 0x49e06e8dc9024e 0x95e12c8c09051d 0x22b4449893b127e 0x302415c426181ba)) (q (w 0x25244a585f10472 0x15a424885dc851f 0x1e140ea82591732 0xa665be8ae513ea) (w 0x79c2b480b30bb1 0xd7c1cb8629094a 0x228c42788b5116e 0x2b9451987850532))))) (q (q (q (q (w 0x4441be833716fa 0x140429281cb0a26 0x2ce0d689f515fa 0xa942ec816d1531) (w 0x75412c821b1732 0x1b3c4fa87850d26 0x137c00f416d8cd6 0x2cc0d2816d114e)) (q (w 0x37240d6828f0a02 0x69c03b821a8167 0xe5c1cd825d045a 0x15942b485d90afe) (w 0x22740ea85010be2 0x221444488951136 0x1e1405988811122 0x1b3c5be8ae513ea))) (q (q (w 0x51c1198dc90cd6 0x3746e48261024e 0x139c0be88408167 0xc92093c81d121e) (w 0x51e31f828704fa 0x2bf40d68ccd024d 0x22320b6cdc913ea 0x139c26f882b17ae)) (q (w 0x225444e880b1116 0x2df4519816d1112 0x139c486416d9b92 0x24320d3cbd7107e) (w 0x206c0d3891d09be 0x5b447d893b1286 0x3746e48b7d1466 0x21145eb892282db)))) (q (q (q (w 0x28cc48984e709be 0x251c4aa882116fa 0x51c29c816d1202 0x3740018dc9131a) (w 0x45c0f388f2834f 0x32ec08480170336 0x139c199822b05ea 0x5e0d68b7d1466)) (q (w 0x45c0e6830305d9 0x28cc1cb84970ad2 0x33d42808b7d15ca 0x20d40be88128337) (w 0x2e0c67a80170336 0x375200bc1ad0222 0x2d8c17a419b89ce 0x14ec03b8ab71222))) (q (q (w 0x20dc40a8d53122e 0x293a0e5c539122a 0x1dc2ec821b04b6 0x249c41c85410be2) (w 0xd7c0e584df124a 0x1e144c087a10a26 0x140433586cf13ea 0x66c0d68111066e)) (q (w 0x72c6c988f28397 0x6b4088837d002e 0xc9200bc5131706 0x1764329825505e2) (w 0x227440585f10966 0x69c28080171136 0x1e144c087a102da 0x49c06e8dc913ea)))))))) (w 0x8410080b31706 0x178006 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1425454),(10,123159665131702),(11,22107821764915134850515652103863701764201249562721),(12,14362820790),(14,8597119583838369095820),(15,138552827920566),(16,123158188638361),(23,1044962122311057582),(27,819742001586921502),(29,6973698022809229508752),(30,12765709902292852490266),(32,1085496716571312273),(33,69292378558581835830669461811630661663),(34,127005875363990),(36,14362869946),(39,616566985868164847139856695449),(44,16980295866),(50,9335174031211019190460),(51,11693407055853687609605208276125465695437935886367),(54,12802616916633994494044),(55,58035339130936131205513280),(56,6040436766),(57,136355683942519),(58,864776896872185887),(60,2535588436701786180969014537977935),(62,932325396946477086),(63,16980476089),(65,128655344099471),(67,8855491110951476633678),(68,842269899086880907),(70,104576031414278396255363103),(72,1094478076094898330),(76,14362820765),(78,75264524651099022461124785),(80,282270278373142358882592571398),(83,138555109933185),(87,1089971175985963038),(89,188590895076747333253162769792619566051810427185930287),(92,990895282651816076),(93,12953551027),(97,846779546028187787),(103,120958829699219),(107,138553499058305),(109,94904624852840169098043423),(110,133056343490679),(111,1085484072456175761),(112,14462490561363849658374),(113,716158662683549838),(129,6715263414508972548150),(130,3288653839),(132,31073929685923611224775718043784699942),(142,1139543212648169648),(143,12685074598),(145,15101247518),(146,777461105236545825004641968159),(148,104576031436796394391986205),(152,117660429279260),(153,601704753445912548736354107530),(154,8523269561548874842287),(160,136903694426229),(161,264948790484262715057731133471),(162,981886983952629915),(163,9187532518576061087918),(165,1094487969752801310),(176,106390195037559124419797065),(179,38689980154682532230774798),(185,1139533863376502937),(204,133056343752823),(205,1302618),(208,1819509227992186914),(210,329432215013310764238518642893036530122799),(211,188591534572922091832103708325281302642714380025725025),(212,8892326058356624605360),(213,7261394826717245441077138673819695),(215,129206173646957),(217,10847144912192706764806),(218,1058432781837066270),(226,963870386419859479),(227,123160000676022),(231,130870167986375387045552159),(232,136905507012792),(233,1117019162029252638),(235,9150593969143264772186),(236,109411845440759197577207819),(237,10994520702001000833034),(238,10994736874783114616842),(239,133605092679833),(244,7896030706402270986374),(245,134705208213600),(250,139101174431920),(253,131955220668523),(254,16980123801),(256,139103254724761),(257,2497976123350037201466028207107722451007954986),(258,886400735498763035597200810057),(259,72539681625894416395108392),(260,100949364581849158054699025),(262,9187559539076998037683),(263,19774497650927663692629253369895272462),(264,1139544312562671804),(265,16711688349),(272,9187527987483609186358),(278,100061598367774),(279,123157786050719),(280,1085494517279621265),(282,5050894465311299326960153295962265),(283,1135030266098041014),(284,76170960720856717403701338),(286,16980123832),(287,15089945614032249954338),(288,12766142244557404200991),(289,517289350215702010939158209096960151347247),(290,1080977169931051089),(291,109411771653779054783848495),(299,3914960654129209589005296400261167),(303,34458075451054093767082002),(313,73449401725068866288173190),(314,132504104624303),(328,38689980154724318504894506),(329,139104932782233),(330,921139219441970304837766365234),(331,972878135363313800),(336,126457662529583),(339,1080987064529297504),(345,32340979549718945017839630),(346,75264635291046463315312792),(348,316950433342874386967764361276),(351,1116992773347090489),(363,1116998270905163831),(364,139104932790425),(366,16711688253),(377,133603280773274),(378,4722830383871055749134),(384,9335119959969285799983),(397,9335119941277587988510),(400,1945625415889346670),(402,1053945679448522926),(404,8523265060698026549423),(410,9187573052624927908041),(432,139101174210617),(437,316948317427434059349394677789),(438,2842927),(440,131955220668463),(441,1035941177416278150),(442,569515289851756770775348134022),(448,1085495067035623600),(449,1094503917571219657),(451,9335137998014409965762),(463,9298140884736309698590),(464,6775141881294957427093696311558214),(465,422000315732401271932901431418968512651291),(466,15033171998),(471,981897982156300426),(474,70730203804397573748940867),(475,102816619372694),(476,1058442681200525451),(478,104581086502245966033936410),(480,981899631557959818),(483,139104060145757),(491,54104153325722758409576474),(493,12322906976431257542726),(497,8043708243427744768027),(500,13577366650333038239821),(505,8265069165717538734161),(506,911162559152462536124746440781),(507,1139547608614191257),(508,13872528070710259392600),(510,1116992773615968284),(513,1013426478418247825),(516,15571148995),(517,1094503364929478830),(519,38690238458685345191788636),(521,2332724719933924086383570313297926),(528,1094498968963571890),(530,72846525446946367144100034),(531,963873135131844742),(534,653100020690649169),(540,38689869474234035106930714),(541,8117490716677812420753),(543,58639839069350577686372486),(545,1139532215182966941),(546,1927611017379864686),(549,309519165923820841466545766479),(554,1117015867252736089),(559,5829855740962542395422),(562,1121515618656944322),(566,1013431426757107740),(571,7674750854955567030412),(573,828748653367836808),(574,1139531662541144217),(576,9150639005139001606187),(577,297137347494842340576483147810),(581,134156727763133),(583,136905506881719),(589,67707520608741791831752735),(590,134702523932838),(599,58639839069355527435075730),(600,8264983604474263158880),(602,4103511361873140064044612982703355929423110178),(603,995415927595483293),(604,1139532216458084546),(605,132504104665233),(607,38689980154716071697989658),(616,1135030266232520860),(617,4036889536562251340249938813047715844208279566),(642,194621209362531),(643,194621209395299),(646,16242229475),(647,16242262243),(653,139104530219186),(671,299613227610234533880162254882),(674,309521583996843522005056110626),(677,12953551031),(678,163354646046384696539016463816118745096239),(694,124524082295756912920952912),(707,2515288693821595292415957181939756),(714,1135039612953886896),(727,104576031409769848825667615),(734,16443252924),(745,7627097171416302116710106792591401),(776,8458366497383761163934009743867930),(796,11622025295916583059516),(797,1139547611096924190),(802,139104530301116),(812,2974031),(821,237503102500974),(834,14499438098204019736582),(837,96768768655499),(839,15089733908562725388294),(841,3449143),(842,3481969),(843,3514655),(844,3547451),(845,2596457948433337581060219975884860),(853,1121530462063755417),(855,1769969632091111458),(858,139104530219191),(859,3187043),(860,1139547611231617208),(864,3350827),(869,166584602509422),(871,3547439),(875,1121528814205984976),(877,14315123807345938333762),(882,16980582593),(884,3547447),(885,136903694753945),(890,13872496542762679066649),(891,8670843516337842946223),(892,15705358563),(897,3547457),(898,38689980154696278072508438),(900,1085495067505336465),(903,1103508364825346222),(904,184176788553838),(905,3318091),(912,8966203116541158547657),(913,3481935),(914,3514703),(917,601710194387062244390360170690),(918,124804368777350),(921,711649014735487006),(922,111225787599529900205940815),(924,3514715),(926,1035908187906162790),(929,1562766114872803342),(930,101167352135815),(931,38689980154698477364199450),(933,1089951383434608754),(934,1080944184179867760),(938,74962256293718162583216328),(939,1121530462130938039),(941,38689980154698477364133914),(942,96768767647783),(944,3383659),(945,2973999),(950,1085494518957662409),(951,2271899778577775247328590166507564),(953,1116972981198831736),(956,202868486226030),(957,4612217505313006092368),(958,896342341883292443312474710090),(961,19608465982100990830564242369261420582),(962,3449203),(967,1053922586415644778),(970,4353940561485835731023),(971,132506990485680),(972,34458075586179676921987090),(974,968374537145409671),(975,8892380082307343507486),(977,1035929081647349934),(978,7674534665130284777607),(982,12322934001327489499150),(983,1139544311555875029),(984,38690238445171797396258876),(986,233105055989870),(987,235304079245422),(988,11806479192865622130736),(992,134156727763131),(1004,8929021365024385925136),(1028,136905506832571),(1072,8966135536155247394970),(1076,13761568335255637671942),(1077,34346715893769085497495991580828807711499473190978),(1081,14020088512500852293692),(1082,8265136760399987286172),(1083,121510599155912),(1084,117657944973341),(1086,106115490054193),(1087,136904768463032),(1134,981864992377716826),(1197,126457662546031),(1198,121510599205058),(1199,108203325463028289376108614),(1201,1080950779504500801),(1202,1035914782559707201),(1203,1085497267401105584),(1204,2941231),(1205,9150621011627119288416),(1207,1116979577060335681),(1208,9150666047626010296409),(1211,1008893184392568857),(1212,1094503917638443206),(1213,977399330331181209),(1214,3383599),(1216,227057742037102),(1218,38690090871222506388914232),(1219,3383611),(1220,12765628834750780817487),(1221,3481959),(1222,1121502422637977753),(1224,544999334170386520),(1225,1094503914685292719),(1227,15839617219),(1228,1053929181337624641),(1229,1053925882802741313),(1230,8264979077780931534899),(1231,3547423),(1232,91277958128501720202207274),(1233,828762948495417479),(1236,2482463),(1238,126458199482487),(1240,136353804632183),(1241,136354878374007),(1242,91277958146518317734944782),(1245,139101174210713),(1246,139104530219195),(1251,1121523864993988761),(1252,1139547611231568050),(1253,1139543212648317130),(1255,117657543196806),(1256,124524082331790107717861432),(1257,6973580914923319853086),(1258,3514721),(1259,1058442130840871051),(1260,272370990074094809471269552142),(1261,3383643),(1262,2892123),(1263,1562782060006162458),(1264,3416379),(1267,1121531011081502914),(1268,3121499),(1269,1134987379708313724),(1270,864771402066083904),(1271,1008886590141939808),(1272,837749804301860922),(1274,230906032734318),(1275,1139534415615557826),(1276,1040432131049119914),(1278,3481903),(1280,1117005969500332110),(1281,819735405792378934),(1285,1040432131183337622),(1286,3416445),(1287,9150593972441799458873),(1289,1116992773750186014),(1290,1080977170870689822),(1293,103366643826827),(1294,1058448728581857446),(1295,1062978718233223343),(1297,1116998272918937664),(1298,1117015865104982112),(1300,2580791),(1302,1094504467595583658),(1303,3383631),(1304,2842959),(1305,3416411),(1306,136352327803005),(1307,9298280537558256320614),(1310,972878685119127688),(1311,1117015863494451230),(1312,136355549806721),(1314,136354475802753),(1315,1117015865105063990),(1318,1121520015226888345),(1320,1044962120432017583),(1321,1040432130981970062),(1322,1035941174596984862),(1323,1053955573106466846),(1325,927847088032440384),(1326,15503745190),(1327,783706608773414958),(1328,126458200178799),(1329,927821796849270862),(1331,8634085096041432768608),(1332,8265123215508995563547),(1333,1117019166458519654),(1334,1139545409590984898),(1337,869297544769233071),(1338,132505715417264),(1339,123152752181295),(1340,1135030266030686301),(1341,94905289007702009469853725),(1342,7822338328239730204809),(1348,117658214400097),(1349,12550873242),(1350,12953518259),(1351,247607956756593337525648572422),(1352,2028466290842674116885172300431366),(1354,1008885487810895901),(1355,7600923318221502128187),(1356,9298275992726473170974),(1357,3416435),(1361,93696104915636708130045999),(1363,9150422825756194070571),(1366,1008889885857407005),(1367,711654513232846878),(1368,27808651491856696255627278),(1370,3121467),(1372,67706118485021866007650355),(1374,11142315338119512449038),(1379,12953297049),(1380,7084261359569871495198),(1381,1116999922856960055),(1382,711652310518054929),(1384,1008892084880662553),(1385,711654512695975966),(1386,1008893187614048281),(1388,3481963),(1390,16980476124),(1391,139104597278913),(1392,11585073225236054728730),(1394,3416427),(1398,1085497268072218825),(1399,117657408643097),(1400,121510196502728),(1401,75264524642109967362801817),(1402,1139544860908855483),(1403,14020088508102268911676),(1405,13577366650333239574576),(1406,3449191),(1407,995414828352340162),(1408,9150670557827942711496),(1410,71333707672649395509747776),(1412,16712007896),(1414,9187577558973267247304),(1415,9187397389694505525384),(1416,15680227917992938782762),(1418,684627416971264024),(1419,12953518129),(1420,1581232),(1423,1094477526070509718),(1424,136905573728361),(1425,8966176068551893532811),(1428,981902376980406299),(1429,13577312604388730871887),(1431,1085489020191482032),(1432,133605831188693),(1434,136905506832567),(1435,1094498968359362743),(1436,101167351906451),(1437,139104395952333),(1438,4612231017211601027128),(1439,8633923006042299809963),(1440,38689980141205272815878223),(1441,37783285790007848596029514),(1444,1139547611298758872),(1445,9298244509318241820880),(1447,12215115830),(1448,13356005721448725102666),(1449,1121528813870252208),(1450,1013429226861772953),(1451,32342381650910976496230442),(1454,911162559004888583535338201129),(1455,1099011914909311159),(1458,1099011915513651378),(1459,16309174457),(1460,132504104698001),(1461,8782738975628045114824239985582122),(1463,139104932790456),(1466,116009685147786),(1467,136355549880537),(1468,896301837887633367096686501915),(1469,139101174431901),(1470,228707009478766),(1471,12765561280205473407007),(1472,1121530463943065810),(1473,106115422945437),(1474,209465555992686),(1475,38690238445175096065491036),(1477,15052993570294320398402),(1478,1139543209829179537),(1479,2535600817311215543840439949131810),(1480,12765561280206010277917),(1482,96768768688167),(1483,73752592536779443454320793),(1484,38689980154697927004340250),(1485,12953452697),(1487,15385161086952794718268),(1489,15975411822828426936342),(1491,123158188507280),(1493,16309305554),(1495,133606435250386),(1497,309520072839573508968824930384),(1498,1058449279075721355),(1499,100617260572822),(1500,108203325476542386793103430),(1501,139104932954300),(1502,950360688727310483),(1503,136905506963639),(1505,134156727894201),(1506,309519165997517732023195992098),(1507,96718677800186443045756969),(1512,1121530463808970968),(1513,9187573055923462799573),(1514,190773858320494),(1515,104576695564619044209549341),(1516,136902151209136),(1517,1062978718233125003),(1518,6715331001493094449206),(1524,316950433342860876169553346620),(1525,76171514199766513923891408),(1526,12953559216),(1527,8707921672962785788108),(1532,12952477745),(1533,34714232180086052712446159812967899255549509206050),(1534,12953551001),(1538,7158129430351393734795),(1539,13355929156955920621615),(1540,12953518141),(1541,873790147065430154),(1542,1099011913835569335),(1544,106115490046105),(1545,12953550897),(1550,1094477526137757831),(1551,138554573168861),(1552,9298240006267967611082),(1554,12282282134),(1558,15827882929327587393616),(1563,1121515617918664857),(1564,136902151110809),(1567,136902151209113),(1569,1121523865061171353),(1571,117660697436188),(1572,127006881423459),(1574,136902151168176),(1576,16443252920),(1579,1013431425616593053),(1582,102815746990234),(1583,12214255646),(1584,12214599734),(1585,1135039063265132714),(1586,792729752825897095),(1587,819742000110116918),(1588,819740900598399007),(1589,16711688380),(1590,819738701575233590),(1591,100066229076022),(1595,139104597278899),(1596,819738701575143455),(1597,8633913992245169733770),(1599,8670987648019868237962),(1600,1135030261869674527),(1601,12953518237),(1602,7600923336362504347663),(1603,136905506963643),(1604,63145469524914422804438884659992690768),(1606,74962293182699961126068424),(1607,1008893188419354689),(1608,8523413693231168536719),(1611,111229919737759704493457456),(1612,96218677100583),(1614,1008892084880662545),(1615,873796744135131270),(1616,1008893188150919233),(1617,1040432681274695830),(1618,8523413684433464967302),(1623,8670987639222433071242),(1625,927825092632232001),(1626,1040455773166624934),(1627,8523364152535621886146),(1628,15385116046009188368434),(1630,93696104969681552993083430),(1632,127008760782983),(1635,8486511180284925698087),(1636,8486331036855090659487),(1637,1121528814205796553),(1639,1008919579114848334),(1640,1121530463741853880),(1641,9298086833846011830353),(1642,7600896314770914394139),(1643,8855274911783164182555),(1644,7158183480145401471146),(1645,1053944579198673062),(1647,7084337941660231131200),(1649,12886204480),(1650,873794545648812175),(1651,7084391984856363483200),(1652,8523413693231168536710),(1653,12550873258),(1654,127008760971335),(1655,106115490046128),(1656,87420973432966),(1657,100066229223478),(1662,2535600817310809674953263623241762),(1665,83572548182045),(1666,12953542840),(1667,12953542809),(1668,16711688379),(1669,1139542660073611439),(1670,8633787863964255625246),(1671,106115490078890),(1672,1058470170803527855),(1673,1139544862251368636),(1675,12765583798204147130397),(1676,6457072074813548388382),(1677,96768768532615),(1679,9335115465721481019580),(1683,911162559004888583535338512432),(1684,103916198355094),(1686,7969898747490334834833),(1687,1121528814205984944),(1689,864778000075071518),(1690,711652310518341662),(1691,12765628834750780792858),(1692,132504104698031),(1694,1117024664487215270),(1695,1139544862318485692),(1696,14362599520),(1698,1062978719843827886),(1699,87420838723600),(1701,107213055213706),(1702,106115221610646),(1706,73148646203360733948010630),(1707,109411845440759198718222378),(1708,12953510064),(1709,846779546229465235),(1710,1053948428227633326),(1711,12953542839),(1712,968375087236792473),(1713,8892389116999019921579),(1714,1094498966815842487),(1716,106115422879901),(1717,1094478076094898346),(1719,136902151209143),(1721,8634121186418619629703),(1722,1139547609755197624),(1723,101167351849095),(1724,828762948696760467),(1725,968375087236792467),(1726,1040432681274720431),(1727,1040455773166289047),(1730,40378910957826702979635957540736958490),(1731,4612231017211601059900),(1732,93696104969681552993083414),(1734,136905573990593),(1738,8486430115490425069607),(1741,8265123242997524987979),(1743,1139516821147631786),(1746,711654509138894875),(1747,69518842685763405895426071),(1748,123154966241305),(1749,12987052816778924785689),(1752,1909594969401598062),(1754,136905506881729),(1755,968380582781444234),(1756,134705208361089),(1757,15034081376),(1758,15033172046),(1759,15034179680),(1760,15033172058),(1761,133055269232695),(1762,8265069139324829949967),(1763,15033688160),(1764,128656685785135),(1765,2007233),(1767,72543223887199209354543244),(1768,106115489980561),(1769,1990851),(1771,27808651491857247890653210),(1776,103366643630227),(1778,117658348650593),(1791,38690238445175096065491004),(1792,1121530463808970936),(1794,1121530462734844057)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2242575 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17c42598c090ca5 0x5c4a089431036 0x3746e489810f42 0x8040598b83034e) (w 0x42200bc0210006 0x125c4228117162e 0x2e0c410839717ae 0x244a084cb7d1466)) (q (w 0x424088c92309be 0x255441081ad0966 0x226449f8901128e 0x840598b83002e) (w 0x80406e80031b92 0x206200bc021059a 0x20ec48c8bd7158e 0x2df427384df1466))) (q (q (w 0x23dc49689351212 0xc6e48021002e 0x212200bc20101ba 0x15a42738769039e) (w 0x7542808397003e 0x2ce44e88b704b2 0x2ce0598237124d 0x4a448b84e71091)) (q (w 0x137c48b41098ce2 0x1d6439c8109124e 0x51c41285390a4a 0x6b428080b3131a) (w 0x250c4aa89051296 0x3746e48671113a 0x2422059c0a705a6 0x75428083970406)))) (q (q (q (w 0x1762084cdc104b2 0x73432481171572 0x12b42b485631a6e 0x2b9454d8dc1072e) (w 0x14943ac87530e72 0x26340a388190a72 0x6b428081091152 0x223c498892b126a)) (q (w 0xb4c05988f7125a 0x3741008017014e 0x5e0018dc90042 0x21040be8ac71039) (w 0x129c1b540b3845e 0x203206ec807105a 0x2b1c06e8129024a 0xc0108397045e))) (q (q (w 0x3765be8a3313c2 0x9645cc8ac707c5 0x2cc06e88a303aa 0xc6e484890042) (w 0x2b1c094880a81bb 0x3744448b4f1056 0x2cc6e48b7d1466 0x226a06ec0210006)) (q (w 0x184c30d80190526 0x32440ba410981ba 0x2e640d180d5022e 0x75412c8cbd1b12) (w 0x138c0d288a70562 0x27d4349850f09ce 0x5f441641259b92 0x95a0a3c80d024f))))) (q (q (q (q (w 0x4945638147059a 0x42401080b3002e 0x2b1c63440b38006 0x42401080b3045a) (w 0x5b626f888c8167 0x424059861b0032 0x14e403c82208167 0x1aac4e384a50bde)) (q (w 0x222444a889d05a6 0x184c30d801f1136 0xc6e4802101ba 0x1e605980170a32) (w 0x3764238a990c5d 0x37403b8c131579 0xb4c178802f0a72 0x96412b82df0562))) (q (q (w 0x26043c8800303aa 0x19ac3678b7d13c2 0x37411b88a681bb 0x96403340dd8042) (w 0x23e4038890503aa 0x37445188d310a6 0x8e46e48021024a 0x143c00b80b300f2)) (q (w 0x2ac08140678006 0xd6c01183df07ca 0x68c29b8ce91922 0x137c10b821b0456) (w 0x8b444681d500ee 0x8e403388811112 0x19ac3da86cf0e46 0x5c28780031b92)))) (q (q (q (w 0x7a011c0790166 0x1e4011861b02da 0xc1c5fe401f8166 0x19e68380208047) (w 0x7e0108d07003d 0x2082038c30517f9 0x8bc4228ac70252 0x2df44a38a330042)) (q (w 0x1e40e3892280f3 0xc00f89011b92 0xcb411589d880f3 0x83c4a682f107de) (w 0x1dc095839715e6 0x211449182d308e6 0x185c27384df12a6 0x22cc0ea80791b86))) (q (q (w 0x143c0018dc90042 0x251c4808899002e 0x139c4894079803e 0x28cc09480b3908a) (w 0x1c4410894716fa 0x5f442240dd8222 0x208406e8dc309ce 0x2264480807900e2)) (q (w 0xc6e48021003e 0x96406d83a4803f 0x27844548dc11262 0xc6e4892d16fa) (w 0x7c498888f0c36 0x2f5c011893480f3 0x20644968dc71076 0x28cc03c80711b82)))))) (q (q (q (q (q (w 0x223c498861b16fa 0x3724010801f11ee 0x1b944a4401f8006 0x129c6eb40719296) (w 0x22d44118aa70242 0xbc45fe40798dca 0x8433b8ac700f2 0x29c51b823481bb)) (q (w 0x19c433d851911e2 0x42637289028207 0x139c08180dd072e 0xb9206ec6770042) (w 0x4a412c873b0d32 0x22d44118aa70256 0xbc461f8a3f1136 0x1c41cb8ac700f2))) (q (q (w 0x42401086770ce2 0x19dc338807101ba 0x143c00b801f0042 0x28dc16989c680f3) (w 0x3742758079014e 0x5c28c850f0912 0x19ec33b867100e2 0x75a03cc021003e)) (q (w 0x7c03c86770dca 0x13c4a840798042 0x19c433d88f1014e 0x1e4372895281bb) (w 0x143c010867701ba 0x134a03cc01f002e 0x1c8c56c821b0346 0x1dc06d86f113fa)))) (q (q (q (w 0x23dc2448dc71076 0x24c412c8dc103aa 0x19bc027892e8207 0x22a2027c935014e) (w 0x1e4496888f0206 0x1e600b80031b92 0x1e400f802301b9 0x376010850f002e)) (q (w 0x3744708023009d 0x143c00b801f00f2 0x5f440e40178042 0x5f440b401f9082) (w 0x185c44640239072 0x5f41fe404f924a 0x5f40c387bc80f3 0x40e1888d1281bb))) (q (q (w 0x9e4084c2870bcd 0x114c224810e8223 0xa142f48015024b 0x5c1978279050e) (w 0x1e450941298042 0x84166812880f3 0x5b656380208253 0x69633d867112a1)) (q (w 0x25120d3cc811091 0x102a0e3c8b103aa 0x255a0e5c0210606 0x5a0e7c89d0c2e) (w 0x116200bc1290396 0xb1c199412988b6 0x37606e8ad28397 0x2b1c01d81d781d6))))) (q (q (q (q (w 0x8400b82c70976 0x8400b82c7065e 0x228c03b882c83cf 0xfbc57d88488407) (w 0xb8c66a8cd702d2 0x8543bf86c713c2 0x5a610181d516d6 0x335466b83ef15f5)) (q (w 0xacc0b7882c8407 0x1a5c3ba81a70406 0x5a410c86cd12fa 0x34a406a80eb003e) (w 0x8ac563811f0346 0x3724197833305e2 0x8400b82c70006 0x7e03381e70402))) (q (q (w 0x206407581191075 0x8ac1598ac70076 0x1ac197833305e2 0xee16384bb0fa2) (w 0xc01d8d5d1151 0x24c201dc92d0042 0x90c328866b0b9e 0x19bc3b487ab180e)) (q (w 0x9e449a8b6b0af2 0xb1c19781fd05e2 0x22a40e5822b03aa 0x24bc0108dc9125a) (w 0xc00b88f70076 0x5e0108d07003e 0x37200fc0eb1a99 0x12ec117803b958e)))) (q (q (q (w 0x2b1c64e40678042 0x19c0b4c7d11076 0x19e01084bb045e 0x195444e843912a9) (w 0x7341c985730aee 0x1ce46d2875b092e 0x51c4c087a10f6e 0x4942f480790046)) (q (w 0x9e41428a790d56 0xcbc1788ac7050e 0x5426f81a506e2 0x19c0108003002e) (w 0x4420a3c22f02e6 0x4ac21c89310a12 0x24ac00a84df1232 0x8bc41d807705ea))) (q (q (w 0x22a449a892f0cde 0x5cc0a388f7111e 0xbc4115806706e2 0xc00b832f0666) (w 0x6d441540158042 0x20ec54a8818802f 0xb3400a406781ba 0x341401040158042)) (q (w 0x5601082cd002a 0xea00fc2c7003d 0x12ec0b482c70976 0x8400a801f058e) (w 0x51e4d4816e81bb 0x5a603b81190432 0x23dc454883b1032 0x68c15580d51bca))))))) (q (q (q (q (q (q (w 0xb1c563811f04f2 0xdc40108015003e 0x7e115800301ba 0xb1c00f82791ac1) (w 0xb1c1998021002a 0xb1c1978021002a 0xb1c6828021002a 0x344a00ac021002a)) (q (w 0x5b46f2401f8c0a 0x8600a84e909ca 0x242206ec671122d 0x5600a84e50042) (w 0x860c481830fd5 0x253a0b6c1891a69 0x1fea0b9c8970c2e 0x1f7a0dac7e70c3a))) (q (q (w 0x2abc0f3c18302fa 0x13b40ff80150403 0x80c189854a8407 0x83e010882e8407) (w 0x13b40ff80150406 0x229459482e08407 0x8b657787f28443 0x340c3ef81930f79)) (q (w 0x8ce160823c845f 0x80e10184e7117e 0x2efc13385090f45 0x541878200846b) (w 0x8de2a584ed03fe 0x1eea11cc1871599 0x8e611c87bf0306 0x243a121c2c91905)))) (q (q (q (w 0x88212bc81514f6 0x1842110c7490d32 0xbc411082551652 0x245c4528741065e) (w 0x88627184e7120e 0x241c48b82571149 0x541218a8884af 0x8dc27384ed03fe)) (q (w 0x27f40e382148487 0x95c27a86f107de 0x139c22a88f30442 0xdc42718a790456) (w 0x13b400a822f049e 0x142408f81a309d2 0xccc13c8cc90222 0x71e11b81ff065e))) (q (q (w 0x8563f8818d1025 0xf64458836b103d 0x13d40cd82150f2a 0x26044fe873f0432) (w 0x68c0e380730f6a 0x29e4127811f06e2 0xccc1158c83045e 0x115427184e9065e)) (q (w 0x13b40ff80150486 0x66e160823709ce 0x66a0e3c2c91a09 0xc3c2a5419b9abe) (w 0x24140438654842b 0x80c0cd820e8443 0x338c27681ff002a 0x2d020cdc2030336))))) (q (q (q (q (w 0xf2426642038c2a 0x3d407d872c846f 0x184c30a893e8487 0x96e30c895284af) (w 0x97645b81d51295 0x95e12b825b1281 0x14ec12dc98113a1 0x2604325856c84c3)) (q (w 0x185429d89910f2a 0xa1c6b7428587de 0x3960728b38851f 0xa4e2cf84b50b71) (w 0x56214cc3190335 0x2e1a026c04d00ae 0xeac008429d8af2 0x2bdc49042a58682))) (q (q (w 0xade0068d4a855b 0x356a15ec61b1979 0x186c6c440bf817e 0xbbe131886085a7) (w 0x349a17fc66f07e9 0x19dc0b043178cea 0xc8e13f8d2882c3 0x1dba196c5130905)) (q (w 0x67c67e43378a2a 0xcf62d589d8833f 0x322215cc6710571 0x19b414943498cee) (w 0xd2e1fc886a8527 0x17921b1c67d17f5 0x3c15b43658a12 0xdae2cd8bb8856f)))) (q (q (q (w 0x67a18bc59b062d 0x19c4021419f8a2e 0xde61f883dc8087 0x12e432f8b3b14d9) (w 0x228c035837886f7 0x15e449643898f8a 0xe9e1a185e4871f 0x361a1d4c1211049)) (q (w 0x24cc498893514f2 0xa1c04e863e8757 0x243a04ec2c904f2 0x169c47f43ad872e) (w 0x4d21ddc95b127a 0x23da1dfc1b714ba 0x152a1e2c92b0b4e 0x92c58c43d98652))) (q (q (w 0x9821f3c00307c7 0x6dc66d42618b36 0x60c40143d987b2 0x1aec00081b287d7) (w 0x60ce86af04be 0x42888515180d 0xb8c10d81f70386 0x60ea8abd01b6)) (q (w 0x36a0d9c5a311f5 0x48469b41f784aa 0xfc61388d7a84bf 0x34ca1dcc07b0771) (w 0x1be417743f58042 0x6fc58f42ef9646 0xfe66e98010837f 0x1ba1fdc9631195)))))) (q (q (q (q (q (w 0x20bc0be880f0272 0x3c40f4406f99ce 0x1d603a882e83d3 0x1d40c88189100d) (w 0xff64b288c680eb 0x4e41ffc1890e65 0x27b2037c07500de 0xe405243ff87fe)) (q (w 0x101651883da8803 0x101e45685a71145 0x31da063c0c71779 0xbbc1fc441784fa) (w 0x6ce0d9893a85df 0x6cc2d085a711f9 0x1d409e806e8367 0xfe659884cc80df))) (q (q (w 0x13d401e83b30a7d 0x96c39f8a330bea 0x18544c08b7d130a 0xbdc021425b894a) (w 0x359460e43b393c2 0x107e1c283728833 0x16da219c6cf0435 0x2bc4610443590fa)) (q (w 0x28a457044559756 0x185c44a446185a6 0x10162028d3688eb 0x254216bc2d71105) (w 0x249a23cc6750cda 0x120e4a589051a6e 0x25121d4c3a9124d 0x247a242c1fb0b3a)))) (q (q (q (w 0x19bc4a742ad855a 0x2d0442044918cda 0x1252250c839106a 0x74c25044a38256) (w 0x240c30a88fa894f 0x24b44cd88c88953 0x8e456a87f68967 0x24b40c488c88473)) (q (w 0x13060c488c0896b 0x2342202c12b0809 0x131642484c38312 0xbdc5bf89e915ed) (w 0x24644968d9b1076 0x20e2269c8c3125e 0x12d442044c18982 0x22b45f588b489c3))) (q (q (w 0x20b2278c61d0c2e 0x276c69b45038312 0x2df457b81728a17 0x14464ed8a330f42) (w 0x147609082fb1bad 0xb6c57b4523872e 0x1ce43d085671a6e 0x36c43db898115b2)) (q (w 0xab216dc5790cde 0x1ea2156c8c105ee 0xab41f78527985a 0x62442445319242) (w 0xfbc2938af68a67 0x149e17b81891086 0xfbc5bf89dd09e9 0xe5c29388cb105e))))) (q (q (q (q (w 0x149e276853109c2 0x210a23ac4751291 0x34da29ec921011a 0x1d844ed839716f2) (w 0xf5e1eb8d848a7f 0x14241e68b3109a9 0x75429144d58e56 0xd4c1aa84cc8a47)) (q (w 0x334c10487dc8a83 0x168c4644209920a 0x168c47a4543917a 0x139c5d34547923e) (w 0x1b2c10d454989b2 0x1ec22acc1ad0c3a 0x2d2c2e3879f0aee 0x15f43cc455f893e))) (q (q (w 0x2754096856302c2 0x1edc1eb84a115ca 0x13fc4238a1316fa 0x13342148b3117a6) (w 0x173424f855f0792 0x21041cb883d1076 0x20413880108abf 0x6dc113868b055e)) (q (w 0x9342af827181e2 0xfd400a84e709b2 0x333c2a480d71076 0x157e17b84d909ce) (w 0x17a41e484370999 0x9542f785770b8e 0xb843298655049a 0x75434c87a10006)))) (q (q (q (w 0x34dc6eb873b13b6 0x127c25a812b072e 0x93400a456d81ae 0x13341e483cd0b8e) (w 0x157c1fa86f91662 0x333c2a4856d1076 0x157e17b84d909ce 0x288a2bdc54f0b29)) (q (w 0x9c6126857b04e2 0x2ac4000c29b0001 0x9c40018c8501b6 0xfd446485cd0a32) (w 0x220a138c82f0256 0x1874467829b891e 0x230c13888c70c2a 0x1cec34c86cf072e))) (q (q (w 0x28cc5be873715b2 0x333c417812b1a6e 0x35c24f88c909ce 0x9c62a4855f09b2) (w 0x9c42afc4c11231 0x333a138c4e709b2 0x150c17b814b0ada 0x13642a482710a8e)) (q (w 0xf341fc427189ce 0x2a3a1fcc72b0a12 0x14941af81f90386 0x18ac27f895f064e) (w 0xf2427a8bef0c4e 0x19542bb8b0107ca 0x275457e812f025a 0xf5c15c8703141a)))))))) (q (q (q (q (q (q (q (w 0x19ac5be87b713ea 0xbdc24f884703a6 0x20fc4138831107a 0x5c0a082b88a87) (w 0xfd42a1883b091e 0xfe406b85411076 0x139c66782f704e2 0x123c447414189b2)) (q (w 0x24ac30a861d1266 0x504095818907ae 0xfe406b849f05ee 0x2e620a0c4d904e2) (w 0x2e2c05b86c103ba 0x10426684290f32 0xe5400a81ff049a 0x2dfc25181610732))) (q (q (w 0xf5c51989d505f2 0x127c30a8b7d0f6e 0x4ac26c855d0b9a 0x150e2208b80891f) (w 0x541268041099a 0x2df451984a30822 0xa6a2a3c4d9093e 0x123c46785470c3a)) (q (w 0x20bc4638ba707ea 0x231445e88b91186 0xfe406b84e70282 0x2cba0a0c4d904e2) (w 0x5042af429b8792 0x231a0a0c4d909ce 0xf140c488bd0b4e 0x9c41fc814114aa)))) (q (q (q (w 0x128a0a0c4d909ce 0x1ee2138c12b13be 0xd7c0fc895f0c52 0x19540b08a91066e) (w 0x275457e812d0bea 0xae45a18703141a 0x2df43db89f507ae 0x211c41f81d30cd6)) (q (w 0x20f44188827106a 0x9c617b82711076 0x2eaa247c61517a9 0x2b1c11c454789fe) (w 0x1526268830f16d2 0x8de5f58bd3046d 0x50427384d90a91 0x15261278b188283))) (q (q (w 0x32322b6c29907cd 0x1606266857f8792 0x1f4400180691369 0x23dc115824f0496) (w 0x9d42f445859076 0xa6c26684370882 0x1626001824b04eb 0xa842c4458d9b92)) (q (w 0xa150c58d07f2 0x1f3a2c4c2991a72 0x722c6c18716d2 0xf2412785cb1872) (w 0x24d200ec3cf079a 0x139c42484d90986 0x16222c9c1410987 0x28cc5be81cf061e))))) (q (q (q (q (w 0x24d4268849f0906 0x9dc25d41cf814e 0x11040c385e90fba 0xfe42bf84cd086e) (w 0x4ac49a8541039e 0x50449384e71092 0x73e26c85930542 0x13340c3801d0fb9)) (q (w 0x12ee21b85428543 0x21242c981cf0542 0x13642738141126a 0x22f417b82208283) (w 0x34dc17b88c8839f 0xa865be8a3307ae 0x232416dc39705b5 0xa8454b45439196))) (q (q (w 0x185446342a187ae 0x121447e4589919e 0x5841b141fb83f6 0x24b442d89451292) (w 0x121624886550a2a 0x15e42c9c4e71085 0x150c17b8655090a 0x275409581cf076a)) (q (w 0x1edc1508703141a 0x7ec248866b16fa 0x150e2738cce890b 0x284c23a85110119) (w 0x18945d9408d8922 0x15e41f785118c46 0x165e4208843108e 0x139c26985270312)))) (q (q (q (w 0x12140fd84910a86 0x14442934543893e 0x23241f7857909ce 0x22f446188cb119e) (w 0x124424f84850a86 0x189439a448583f6 0x1e843d389810d2a 0xab4492891f0a62)) (q (w 0x121448c88f51242 0x7ec248849f09b2 0x4841eb42ad8282 0x128c25042fb85f6) (w 0x14466098afa890b 0xc0c38dd10f95 0x10442f284ff180e 0x17bc27388350946))) (q (q (w 0x23f41108b8705e2 0x2b9451988f7010e 0x12440fd8b7d141a 0xb6e16d853c8a63) (w 0x2e640b7807703b9 0x2e2c05b80b10d82 0xe641ca82f90f32 0x2dfc251804308ba)) (q (w 0x21043ca81610256 0x24b449b89451292 0x14c41da84e705b6 0x267c34c8a3313aa) (w 0x17343358b7d0f6e 0xa058c1fb0922 0xed614c81dd87b2 0x124447b84a91402)))))) (q (q (q (q (q (w 0x14fc3ba85108953 0x2341f7857905e2 0x236512817308ea 0xb5449783b51279) (w 0xc56c824682e7 0x24ac5bf83d90e6e 0x91e1cb82d51076 0x27545bf859709e9)) (q (w 0x12443d087a913b6 0x1884311844a876b 0x91c1f783b50c9e 0x124430a81730af2) (w 0x12a41cb81fb011a 0xdf4196417385aa 0x1cd457d851f0392 0x1cdc57b869505f2))) (q (q (w 0xfbc5bf8405076a 0x24cc423885f129e 0x12a40fd839702e6 0xf6449d417385aa) (w 0x252414c86150006 0x139c0468173125a 0x127c26c80b10952 0x5040fd849105aa)) (q (w 0x189c3bd408d855a 0x2c61f78795053a 0x185414c81dd1239 0x136448c80b1009e) (w 0x23d44908925123e 0x127c0fd82ad011a 0x2360a0849105aa 0x2e3a0b9c4ff06d5)))) (q (q (q (w 0x20ec418882702c2 0x77609584e7106a 0x7745e384e7105d 0x1954329812b0b26) (w 0x2834335870307ae 0xeec3db89d516fa 0x2f1432685d283bb 0x1e540b08b2b08ba)) (q (w 0x231c461853b07de 0x214445e88b91196 0x1dd43c881dd05ee 0xeec3db898113aa) (w 0x24ac27383fc83bb 0x77624881dd0c2a 0x24cc46784e712dd 0x127c26c83f903ba))) (q (q (w 0x520eec08d0282 0x1ffc123c3310492 0x61c0c182f10fae 0x2df449788430086) (w 0xcba156c66b0d32 0x1254178841116ce 0x2df4519849f07ae 0xd7c347437d8922)) (q (w 0xbfc27f8b8b06d6 0x58429d845508ba 0x20d44188827050a 0x4b441d883d107e) (w 0x275424f812f0256 0x2bf44c087750f6e 0x4be24883bb13ea 0x20d417fc1830fe1))))) (q (q (q (q (w 0xdf21b5c8f706bf 0x77427382ad025e 0x13641fc83bb0a82 0x4be0a08491011a) (w 0xbc43ed82471005 0x211c02181870306 0x1a64097893309ce 0x774248866b16fa)) (q (w 0x23426c83f90776 0x8544d9412f8282 0x136426883f9025e 0xe82097c08d03ba) (w 0x68448e871306ba 0xfb42bb85830e56 0x2f1c1b18655068e 0x1edc3818a0d0e4a))) (q (q (w 0x157424f866b16fa 0x167442b891b11b6 0x1caa0d0c2f711ea 0x68430a891d183e) (w 0x68649289210922 0x2f120eec4d907f1 0x1adc28385250386 0x5842dd845d0db6)) (q (w 0x24641f782851656 0x1dd457e83e909b2 0x1edc4c089f513aa 0x236c2ae85cd093e) (w 0x23d42ce88571236 0x2340ee891d0a76 0x24940a089210922 0x77448e8615025e)))) (q (q (q (w 0x236046812f124a 0x73c27382db1081 0x2df40958a33141a 0x50424f81fb0542) (w 0x135462b83f8825f 0x70e046812f066a 0xbdc0e7c12b07ad 0x8120eec8bd106a)) (q (w 0x10ac05b879906fe 0x4ac25187951732 0x231c46184ff039a 0x15bc2b988cb105e) (w 0x145417b83b10786 0x2e1c32984cd0aee 0x77458685ef0882 0x4bc26c854109ce))) (q (q (w 0x27d45198a0d15fa 0x127c0e183bb16fa 0x4be04681410b9a 0x1cd40e4837f0659) (w 0x1cfc3ba8afb09ea 0x230c2bc853f07de 0x214445e88cb1192 0x23220e1c2f705f2)) (q (w 0xd6c62441dd9332 0x1a541ed85630e6a 0x1e843d38a2f0ec2 0xe5c57b857907de) (w 0x333c0ee83fb048f 0xfe40e184e709a6 0x50424f851909b2 0x4bc334808d0c3e))))))) (q (q (q (q (q (q (w 0x24ec30e88948387 0x15e40368d368543 0x158c29083fc80db 0x1e84517876107b6) (w 0x258c57b857907de 0x19a426981dd072e 0xab61658d6083bb 0x5c41d82db87ea)) (q (w 0x7342f082e30256 0xf0c34c85731842 0x194c26687ab079a 0x333c0ee85ef0882) (w 0x4bc0e184d909ce 0x2c3424f8141011a 0x13642a081c3011a 0x27a469b41dd8282))) (q (q (w 0x95416d432d95ee 0x194c3d5869905c2 0x220c586849f0bde 0x231c461812b0c3a) (w 0x4bc04681dd105e 0x136427385410386 0xab401041dd8282 0x220c58688c304fa)) (q (w 0xbdc41788c70c3a 0x13642a084e703ba 0x2340a0812f0386 0x19bc33988ca825f) (w 0x10a097c141025e 0x7dc2f3414193c2 0x50c39d84ff0d32 0x50e09583971a6e)))) (q (q (q (w 0x8e20e1cd0d1085 0x36d409741dd802a 0x187444b412f811a 0x139c26041f7927a) (w 0x4bc16dc4d91232 0x1364268808d0426 0x4be0c187f4811b 0xcd627385331269)) (q (w 0x255a1a3c08d0985 0x2b1c402435d88f2 0x134449a88490306 0x2341a384d909ce) (w 0xd1e58083ba811b 0x24ca1b1c52709a5 0x22f21bec8cf12de 0x24ba1d0c8f71966))) (q (q (w 0x18540e7438f871e 0x9c20e7c92b1076 0x17d40b0882f0f32 0x2754095812d0a2e) (w 0x18543db83d70572 0x35c2e681cf07fa 0x220c1468528825b 0x2dfc27a8d6107aa)) (q (w 0x28cc4ea8afd04aa 0x1edc4fa8b990562 0x4ac30a825b16fa 0x22e4461882f118e) (w 0x4b417b82f910a2 0x15cc27f81cd01ae 0xdf42ae85ad0ade 0x230c17b81ce825b))))) (q (q (q (q (w 0x232c1d98842839f 0xff430a828516fa 0x35c1be812d039e 0x73e65088c2825b) (w 0x73a12dc9891081 0x7411c41cf87ea 0x1d0429f8b9e84e3 0xfbc2bc84f50e7e)) (q (w 0x7de33882a103ee 0xa163ff81831085 0xa146c1831071 0x18c03b80a90492) (w 0x1edc34b8da902de 0x24ac447861d01b2 0x1e5414242a18256 0x5c0c181b48573))) (q (q (w 0xa343fa41b58572 0x6a41268ba68767 0x116c24f8ccf06c6 0x54053895d09ce) (w 0x10f427b8541090e 0x68446043b5811a 0xfe42bf8347025a 0x121c5638ccf076a)) (q (w 0x1344273845b093e 0xec42a0887712ba 0x10f427b84cd079a 0x18d42f2412d811a) (w 0x6865f585c30df2 0xd1e06b8363199d 0x17bc17880bb0bd1 0x24bc095806d065a)))) (q (q (q (w 0x2d42036c92d1076 0x14fc123432d872e 0x10a0e1c8410386 0x1d0434c81c305ba) (w 0xfbc27a87490e7e 0x10e03681fb050a 0x70e3fa828d1231 0xae437c8bbf03ed)) (q (w 0x7ec0e1806d0086 0xf340d0834706d6 0x11244ae843d099a 0x4b4239849f08b6) (w 0x10e04684f709ce 0x6840218671054d 0x13341e6844912ba 0x4b4046843d09ee))) (q (q (w 0x1b6095882e8087 0x11cc0d0c4e7039d 0x70e04684f7025a 0x7de164820d0555) (w 0x20ec497866f0541 0xeec48c88f70fee 0x8340da835e841b 0x15bc0e1827103ee)) (q (w 0x4b4239804307f2 0x257443b83cd079e 0x139c2278541099a 0x10f422d849f09ee) (w 0xcd44684043811a 0x121a096c4d90086 0x13642a084d1158e 0x4b6096808d087a)))))) (q (q (q (q (q (w 0x139c0dac1831091 0x24d40968473100a 0x10e046804309b2 0x104437987391a2d) (w 0x4b612f8818811b 0x70e03a8c8f1185 0x24b46cd8b7f1075 0x284c0c48a22841b)) (q (w 0x96e251825a84bf 0x9c647b85a31259 0x8c2142c20d17aa 0xc5400f4231849a) (w 0xfd400a81c30462 0x13645d38a45050a 0x9343cb42a189ce 0x32c073810c85bb))) (q (q (w 0x104430285e4866b 0x6cc5be8a33090a 0x127c22182a10df2 0x139c0e18a450086) (w 0x77c3fb41b389b2 0x2894461883b0302 0x97a150c4d909ce 0xa841fa84e703be)) (q (w 0x139c2af84e70366 0x162c3cb41b389b2 0xf343d784ce868f 0x2df21afc72b0a12) (w 0x128c35a8a33144a 0x24bc1b2859d0822 0x1cac28487210cae 0xd8e47b8043093e)))) (q (q (q (w 0x210a1dac35310e9 0x2e421ebc83507de 0x24cc40c892b091e 0xf6e03d83fe87b3) (w 0x2dfc0fc83950b0d 0x1ce422e8b2b0b76 0xfbc3ca853b0eea 0x162446589810f6e)) (q (w 0x231445c882f119e 0xb762c582dc83f3 0xda404081a30061 0x79400885251b6e) (w 0xe45f7857309fe 0x17941ea817286d3 0xda42bb86570b6a 0xe4c16e892f12d6))) (q (q (w 0x2bf42518b7f0822 0xe419a87750e72 0x26043db89f5002a 0x6041e2892b0fee) (w 0x24cc461883b06c6 0x291424f82a11232 0x6cc1ac8ba7199e 0x139c0e184cb0992)) (q (w 0x28f20b9c04309b2 0x1cac28486571786 0xda41dc83ae8543 0x2cac2dd85770456) (w 0x27d429d877515fa 0x74c42183d71302 0xff40fc8189108e 0xcd416e82a10776))))) (q (q (q (q (w 0x13041fa80150072 0x13241ac837702e6 0x333c5d381c30996 0x157426c84e7148a) (w 0x10c323849f0366 0x19ec33f88ca82e7 0x2df430e888e8367 0x128c3fb8a330596)) (q (w 0x24bc41d867d0302 0x74e48c88c31256 0x7e622982771391 0x139c150c4d90385) (w 0x23dc0a1883a85bb 0x2f0a1b1c92d1232 0xb7422185530df2 0x5cc2fe863d0d72))) (q (q (w 0x162c03f43698086 0x1ae41da835f161a 0x74a1eac4d90bfa 0x116420882d907ea) (w 0x15542a983850776 0x7e41b483d50886 0x1ae431e84d909ce 0x10c24f81730bfa)) (q (w 0x240c0a1807082e7 0x19dc4928677147e 0x19dc481414386c6 0x8c48c41d391ee) (w 0x7e60be88388047 0x75424086771259 0x246216cc2d50006 0x128a1b1c9250cee)))) (q (q (q (w 0x23d441a8a0117aa 0x96c095874286d3 0xa161008284870b 0x2eaa03cc0791449) (w 0x7f414243d58df2 0x8e0118a4100f2 0x80440c8aad1075 0x1e40fe804280f3)) (q (w 0x5cc142c4d909ce 0xfb61898d3887d3 0x1016021817307d2 0x116429a802b0379) (w 0x110c1ea855106ce 0x1dc00083848057 0x284c28c80db0256 0x2b645be89b308ea))) (q (q (w 0x1cdc51986cf0d32 0x10441b4825b0e76 0x10140018dc90056 0x139c02185cd093e) (w 0x369c219400187d2 0xe14221876d0e76 0x1dc20885df04b6 0x5401582d90286)) (q (w 0x74c51f83ed0006 0x127c0008667148e 0x13640b980430c8e 0x20e2000c3e909ce) (w 0x136400089190b1a 0x5cc1f4831309ce 0x374411c40018086 0x50e189801e8057))))))))) (q (q (q (q (q (q (q (q (w 0x10c0b983e90002 0x96e563802a8003 0x10c18984e709b2 0x1dc06c816e86d3) (w 0x223c41d87f70256 0x8ac64b807e870b 0x13cc4b88331065e 0x1a5c1b583850572)) (q (w 0x29044c087b70eea 0x2f0c5bd42b986e2 0x26cc39585090cae 0xda400180150572) (w 0x84427384d9093e 0x96a108c0430626 0x5409742b98626 0x246441c82b9025f))) (q (q (w 0x10c1f480010422 0x627384d902e6 0x1e215cc6770531 0x40ef84d909ce) (w 0xc4c608802a86d3 0x8541b4436b8086 0x3632000c1730002 0x10c0b980010bfa)) (q (w 0x5ce23489f68003 0xda61da835f0afd 0x28cc496812d11ed 0x4b624f8b7d02e6) (w 0x13dc1b8c4e70385 0x13dc0d043858002 0x10c1c284cb12f6 0x92c00a43858002)))) (q (q (q (w 0xed426784870536 0xe14000843d09ee 0x8341b6858487ab 0x24b41ac84e714ea) (w 0xf5426384cb04e2 0xe14000843d093e 0x77c512420d8086 0x10f41da812d090e)) (q (w 0x83426c8a4103f6 0x8340a180430002 0xda2096c043070a 0x812106c3870996) (w 0x2bf42f2834b09fe 0x27d42f7842f0f22 0x104430a89911302 0xf64495896b0762))) (q (q (w 0x173424f835f099e 0x24cc21e845b0c8e 0x24bc2ce8a4111be 0x4b426c88f7041a) (w 0x10d2102c0430002 0xac43ba865d0aee 0x264413089810bde 0xe0c495896b0c2a)) (q (w 0x167410283130886 0x23dc1068a41125e 0x116c09684d91266 0x4b602183850002) (w 0xe1400a824b0351 0x133c1e483b5090e 0x4b42768001087a 0x139c0ef8022840b))))) (q (q (q (q (w 0x127c1da8487040a 0xe14000843d0086 0x8e2011c12d09da 0x1c2411c420596d2) (w 0x257409684ed09ce 0x110c1c584cb12f6 0x40118043070a 0x10c1c280230286)) (q (w 0x50e14283848047 0x8440cd836b0005 0x132c1c38a4109ce 0x4b427680230286) (w 0xe1418c80010086 0x205c27381f88047 0x10c00081731232 0x139c146412d8046))) (q (q (w 0x4b4265897b0fea 0x10c00081731232 0x110c0a140238046 0x10c000802308de) (w 0xd4426c84cc8003 0x374c0004023869e 0x255c33c88d08003 0x9bc3874043946a)) (q (w 0x2fa4464412d96be 0x10c4688a231196 0x28045c282208287 0x17bc3be417383f6) (w 0x2df414e8b4115ca 0x12441ae41f9872e 0x84626c84d0841b 0x121a110c06b0ab1)))) (q (q (q (w 0x9862a0843d17d6 0x20b2139c0c304e5 0x227c454818909ce 0x3192142c00109b2) (w 0x4e4008428d8372 0x9ca1a5c13d053b 0x934146834b0612 0x136414284e7174e)) (q (w 0x3ec58f435d8422 0x15c14e41bb8376 0x98202bcd6b0122 0x10f423984cd0792) (w 0x543fb4091846e 0x230c273883b0302 0x541fa423789b2 0x8de11b84e704c3))) (q (q (w 0x24aa1aec35d09b2 0x80e49689330406 0x2cc426c85410b01 0xa121afc35d0df2) (w 0xd7437c835f190e 0x92c26c827486bb 0x13fc2be856284eb 0x13342148b310f32)) (q (w 0xe2405a824f0536 0x1cfc3918d3702c2 0x26043da8a3315ca 0x220430b8b4316fa) (w 0x127c26c88a90532 0x9d400188ab0b9a 0x22bc1cb85a306ba 0x445b866d1146)))))) (q (q (q (q (q (w 0x102a05ac001116a 0x9d405a835f860a 0x24205ac21106ba 0x13c4388409189b2) (w 0xf2400e88810712 0x22a426686710532 0xc2d1839709b2 0xda645188af116e)) (q (w 0xdae47b86711209 0x1be45988c8706d1 0x413a80b50122 0x34e41af409186ba) (w 0x404888a7060a 0x67a048c21106ba 0x1e84196864f16ba 0x1cdc4ed869515b2))) (q (q (w 0xe5c34d849305fa 0xd2439a40b58af2 0x1d844ea87750f42 0x67e1f785790ece) (w 0x22a40cf85470659 0x22d405a841109b2 0x22bc45b889f1162 0x14640fd849f1146)) (q (w 0x4e439640b58086 0x35ca13ac0c304e6 0x9d40dc832d8ab6 0x2eaa13ac0b50612) (w 0x2e9a13ac2750eaa 0x28940fc435d9b9e 0xfd449a892d125e 0x139c02181fb199e)))) (q (q (q (w 0xc2402b4043802a 0x9d424f80430376 0x24405a84d90a82 0x2bea02bc0010422) (w 0xfbc3b08775063e 0x11c2858774816b 0x1b0411f81db15f6 0x2d442b385050ea2)) (q (w 0x15e41f782fd016a 0x22c44548397048e 0x22bc45588b7113e 0x14640fd884f1146) (w 0x21c2b2404783fe 0x21e0fd890511fa 0x2b640438b570965 0x73424a873705a2))) (q (q (w 0x13fc17582e9022e 0x178c2ef86410612 0x136424f88090822 0x21c2248808810f) (w 0x127c2e684d9008e 0xdbc0dc8536810f 0x30c14e8272816b 0x11c0438c868377)) (q (w 0x24400085cd093e 0x11e108805709b2 0x73a02bc38f1269 0x11c11b4087802a) (w 0x13c058404789b2 0x11e02382da809f 0x22d4440861703f1 0x228c45788b71162))))) (q (q (q (q (w 0x76a11bc20d03f6 0x108c36089f1007e 0x7cc5d580b50ea2 0x2d442b384ff0a0a) (w 0xe5c2bc8247033e 0x22dc45888b51152 0x173424f88a3115e 0xfe0ff851903f6)) (q (w 0xdbc0dc855b0a69 0x136401f83050376 0xc14c8236807f 0xfc1af820d1152) (w 0x424f84d90a82 0xfe02380910422 0x6ec0dc832d0169 0xa64027419f860a))) (q (q (w 0x150448c819f10de 0x247c490892509b2 0xfc47a8927114e 0x844000849f041a) (w 0xfe023809103f6 0xfa027c30518d5 0xfe10880470426 0x1a5439a84d91151)) (q (w 0xe5c29d84930e6e 0x22dc45888b5115a 0x11e24f88a3115e 0x139c5d380810f49) (w 0x139c1fa8202833f 0x80a0cfc19f0742 0x129c0a181730312 0xbc40a982ef09ce)))) (q (q (q (w 0x7ec24f819f0376 0x10440238423041a 0x410880911756 0x136426683cf0792) (w 0x50e01f86f91662 0x127c0a1812d0085 0x1be45d58411008e 0x13640008091007e)) (q (w 0x125408b82f28087 0x10644d98b7d1466 0x83437c81fb0376 0xe8c4444143860a) (w 0x156444a41539b2a 0x54c5a080771276 0xbb417581cd04aa 0x1a4c4fe8495022e))) (q (q (w 0x2df44fa87b51466 0x4b44d984a10006 0x10c18284e70286 0x844000849f008e) (w 0x1044048820d03f6 0x10e01f86f91756 0x185426c80b11231 0x247c4908925123a)) (q (w 0x83402188f5124e 0xfc04881fb093e 0x220430e81f88087 0x22c44568bbf0cde) (w 0x127c45188af116e 0x42023c6f903f6 0x321c02340b183c2 0xfc37c80910002))))))) (q (q (q (q (q (q (w 0x60c48c403f8086 0x263441c87f509b2 0xfc45382db09ce 0xfe10880010086) (w 0x2b1c021c1830fd1 0x136445484e7105a 0x11e0008211050a 0x287a021c0150085)) (q (w 0x1f02048c3cd0786 0x4b626684370882 0x11c01f84d90122 0x6b46d3883e8287) (w 0x27d43498705053e 0x54c636888e82a7 0x2a8a0a9c9b3057e 0x54c463888305ae))) (q (q (w 0x54e4d989f50d26 0x1504023857f0259 0x4b601f84d907f2 0x2820b9cc67111d) (w 0x4c19d80b70732 0x45c1a58495092e 0x6742e682f105d6 0xfd449740a184aa)) (q (w 0xafc05083270476 0x28410788c28143 0xe840a98a330df6 0x26cc0538b7d1302) (w 0x60c40240a18776 0x5405040b79092 0x424f800309ce 0xfe40a180470422)))) (q (q (q (w 0x286096803f09b2 0xcbc08b82830779 0x9ac182849f05d6 0xeec4d98b7d1466) (w 0x11c108812d0142 0x1364053803f07f2 0x10dc2208c0c8143 0x2c7c013835c825b)) (q (w 0x139c2bf8453037e 0x13341e783c90a82 0xfe4096870f181a 0x12ba096c26f007e) (w 0x108c09683050582 0x284137870f181a 0x11c0a184d907f2 0x24d2023c03f0422))) (q (q (w 0x22a2050c1a5054e 0x2022096c89f0a06 0x21c04884cd086e 0x11c26c84e7025a) (w 0x2c32043c001007e 0x150426684650882 0x133423284ba8123 0xa096c4d9008e)) (q (w 0x7412587c50442 0x155c621401d8536 0x1e5422d81830fd2 0x15cc0e6801d1162) (w 0x19c409683cd0786 0x2204454882d0c3a 0x228c45b8407115a 0x15040238001093e))))) (q (q (q (q (w 0x139c01f84d907f2 0x844043804f010e 0x794121401d808e 0xf0c2b7857303ee) (w 0xc2b68091079a 0x22dc45486710532 0x9bc18284ae809f 0x21c16483f1009e)) (q (w 0x11c26c83f9003a 0x7601f82110002 0xc1412d403f85b6 0x20e426c8919025e) (w 0x229c108803f09ce 0x10a00ec01d0002 0x20b40c387c51ba2 0x49a01fc31309ce))) (q (q (w 0x227a021c80d09ce 0x10c45440478a06 0xa1401f800109b2 0x426c88a9003a) (w 0x35cc2a8801e807f 0xc340dd81b9016a 0x10c37c89bc8087 0x540b68ca08087)) (q (w 0x139c2638043009f 0x7416e803f0886 0x13c1868992810f 0xfc27384c7010e) (w 0x982027c01d05ba 0x10e27388c30086 0x230c021899304c1 0x131c2738443009e)))) (q (q (q (w 0x7401f82dd061a 0x13e1838d128087 0xc1c198824b0815 0xfc0218307003e) (w 0x15ac03f4087803a 0xc1c6cf832f137a 0xfc021808704d6 0x11244e4401d803a)) (q (w 0x10e0518ba6807f 0x1c144c280d50251 0x239a043c6170b46 0x19e404380918ade) (w 0xd0419f88bb1596 0x340078b371406 0x17bc2f682550012 0x23bc1a283430bca))) (q (q (w 0x19dc1b080868147 0x136447084cf0122 0x195c2fe88ef0146 0x179450182550bde) (w 0x22840118b370bda 0x3c1a0834f11aa 0xd0c19f8351001a 0x400e83450012)) (q (w 0x185c30d89528003 0x2264309889a803b 0x2ad44394023803a 0x3d4008408785c2) (w 0x244a048c2af0f3a 0x89400140a389b2 0x4a61a283a6824f 0x1f1a096c4ad0a39)))))) (q (q (q (q (q (w 0x4846eb412f82fe 0x54e13c87a28287 0x20020cec0270381 0x11cc375419f832a) (w 0x370a00ec01d1b86 0x136449841bf89ce 0x23340df80af0312 0x766e1828b003a)) (q (w 0x13640dfc1831261 0x2bc00e88011b86 0x766e184e70516 0x2be162849d0c81) (w 0x7444c827d0559 0xb2413e82aa83b7 0x20020f9c01d1132 0x24c40ed81f78306))) (q (q (w 0x226446687570146 0x6dc05741db803a 0xc0ed81f98332 0x28c49886650532) (w 0x76e00e8899119a 0x23b409a83291add 0x24c433282990006 0x226446682c90146)) (q (w 0x28c0df4203803a 0x80c0cc84731002 0x18fc0f980f9108a 0x80c0cc846f0aae) (w 0x226446682c90b5a 0x76c42241bf803a 0x23343ab81f301f2 0xc0fc801d1132)))) (q (q (q (w 0x28c49886650532 0x6fc00e8899119a 0x4d40c387d8837f 0x24c414c800304ae) (w 0x139c42288ed0146 0x7444c8665119a 0x233416081bf00e6 0x21120dfc01d1132)) (q (w 0x4d427382c703ee 0x92c476825700e6 0xa6400181bf129a 0x24c400e88990cca) (w 0x92c62688cd0146 0xa6400181bf129a 0x7444c8665119a 0x211209ac0a31262))) (q (q (w 0x3c41fa41bf8312 0x139c0cc41db81f2 0x7ce00e88991946 0x1d2c0db89d71aa9) (w 0x3e407980f70332 0x6fc00e889903e6 0x3ce09a80a31262 0x24c407982cb033d)) (q (w 0x7444c81350146 0x3cc022825681e7 0x1cc0ed801d1132 0x24c400e889901e6) (w 0x7609a83190146 0x1ce002800b01f9 0x654079c0151001 0x28c4988135003a))))) (q (q (q (q (w 0x110c06f8400803b 0x45c0b740f78992 0x4d60058c0481f3 0x13f20ccc28d0695) (w 0x5fc3f5419f96aa 0x76e26c88be837f 0x22fa07dc0fb13d9 0x7de0f081f38122)) (q (w 0x230a0fcc1b70a6d 0x2eec06b419b8336 0xe744344203948a 0x125c14a81b1082a) (w 0x1ce43c285251a2e 0x1bc437986ef1316 0x233412c8ae10a02 0x199446486f90222))) (q (q (w 0x191c522861f0cce 0xbc446188b910a2 0xc544078121118e 0x23417141b181ae) (w 0x15cc28681cd0bd2 0x230409081b10ade 0x203c24f84b910ee 0xc5413c8add0c82)) (q (w 0x332c29c828704fe 0x35c52286d70b86 0xbc446181b31176 0x2574320408d8406) (w 0x486143827f15ba 0x29120d8cce3105d 0x80c45d80d70242 0xad407584ea841f)))) (q (q (q (w 0xaac10f844f06ea 0x220c08f87450f46 0x190425c808d10ee 0x9fc13c8add113e) (w 0x1b5c665830b050e 0x6cc101820f0b8e 0x35c52288bb1186 0xdc433f8908811b)) (q (w 0x35c470865b0886 0x19fc33e892f1996 0x29143058a45011a 0x48432e40eb81ae) (w 0x238406b8a451b72 0x236075808d0cfe 0x25da075c8e107ed 0x164407587f71b8e))) (q (q (w 0x234461867d125e 0x82075ca4501ae 0x6c40758a4505a2 0x22fa010c0eb0cfe) (w 0x36e4010864108ca 0x6cc45d8591148a 0x3ac33f80d7011a 0x197a046c1db0043)) (q (w 0x182c5a440d784fe 0x48631d884681d7 0xc5432f860b1229 0x19e401084d9098e) (w 0x5ec09041b1811a 0x84046867909ba 0x840d884d9102a 0x19f401084d91222)))))))) (q (q (q (q (q (q (w 0x2343398917011a 0xeba010c02109b2 0x954172408d8786 0x6b412c87828243) (w 0x10220d8c6670cca 0xd6c1f041b38a9e 0x80e0c088c283b7 0x347a107c5a11259)) (q (w 0xbea108c58b132e 0x1364479421f895a 0x19bc482422189b6 0x9bc6bc8132846f) (w 0x8fe65c8b7c8267 0x3f2121c2870915 0x13645268b35018e 0x99c155874509ba))) (q (q (w 0x286c09982ea818f 0x87c6c288a505e2 0x33ba099c4ad0912 0x27f417882190456) (w 0x5bc35286a90c22 0x26b46be800300ee 0xaac06a811b0266 0x12b413382a90346)) (q (w 0x24543368215102a 0x59427582c1018e 0xa063c3d30912 0xf4c2d58a611afa) (w 0x31c11989168237 0x31e16082670236 0x361c48a8a4d10f1 0x85440a854b05e2)))) (q (q (q (w 0x4ce1e9816509d6 0x4ca10cc2c11519 0x245c25682190236 0x205406389130466) (w 0x31e24482c1042a 0x2aa08dc3051ba1 0x3782099c0810066 0x30c09989cf084e)) (q (w 0x48c4844219849a 0x5ee0c8817b048f 0x22fc10c8257902a 0x5ec09842199ba2) (w 0x4c610c8303117e 0x72e02481cb0031 0x5d210cc30316d1 0x22407182271816))) (q (q (w 0x205441b8137010a 0x86445f81910312 0x72c098840d1212 0x91a044c24d11b2) (w 0x22fa071c1950302 0x2243f980e30432 0x2241f380488113 0x5dc123408983fe)) (q (w 0xccc16387f3031a 0x6404c824f102a 0x38c45f41318092 0x137400a40e38a92) (w 0x2b40a8819e8433 0x109c19280330082 0x1034545827f04ee 0x4c404488d9002a))))) (q (q (q (q (w 0x22fc12b80e30fe6 0x5ec45f42478a92 0x317212bc54902f7 0x14e02d80a900a6) (w 0xf4401c8c57033d 0x23a12dc0a90156 0x136c10c842700a6 0x14e46c801504b6)) (q (w 0x2b408983d116a9 0x96c0298033004a 0x205400a840d0b8e 0x38c3f9824704ae) (w 0x14e098808911b2 0x940b184f70219 0x2a2a071c033012a 0x2d540cf8a3d02a2))) (q (q (w 0x38c052824780ba 0x38e06883090066 0x109c0ac809b048d 0x6043f980d101c6) (w 0x22fc46c84dd106e 0x4c402983090a92 0x86441b4053881a 0x24240ca81890fe6)) (q (w 0x152445f808900a6 0x14c12b881480a7 0x884063890680a7 0x640be890909ae) (w 0x9240e54089902a 0xa640c680030fe6 0x19bc04c88150032 0x14c4888059122e)))) (q (q (q (w 0x26404488371a82 0x85a02ccd5f0033 0x7341108077028e 0x714545811719d6) (w 0x167c11584dd106e 0x244458c824910da 0xc0c19782cd00a6 0x2a2a02cc0590032)) (q (w 0x60c40a8837026e 0x1fcc02c8909031a 0x64181832f059a 0x43202cc17b0033) (w 0x22621f81590126 0x222049cb110f69 0x6402488d90612 0x2d52044c059102a))) (q (q (w 0x23a04cc4f70876 0x1fcc4e780cb0112 0x20dc02c88150302 0x562044c019117e) (w 0x10fc086409b8612 0x33c62b81570072 0x236404c80490136 0x6043f989cf0196)) (q (w 0x6445f84dd106e 0x432063c059102a 0x315c0ab8039017e 0x32c04c8049019e) (w 0x20540c087f3139e 0x137441b88d900b2 0x373a067c019117e 0x31c067815b09f2)))))) (q (q (w 0x273c06580990112 0x14c02c881511b2 0x20dc0c087f309b6 0x22600c88bf09ba) (w 0x16440a805b0135 0x22406880190092 0x6043f98059102a 0x6445f84dd106e)) (q (w 0x2b404082508113 0xcc029809b814a 0x1fcc06984030112 0x22fc26e88370302) (w 0x236402c88150032 0x18f 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1094496220117393614),(1,1425454),(10,15033811097),(11,1058445978594369566),(12,14362878097),(14,16241320050),(15,1139544312495554748),(16,1572993),(17,136355683680375),(21,8265010643115799986328),(23,1044962122311057582),(27,819742001586921502),(29,869281599769935969),(30,12765709902292852490266),(31,9335174031209475530930),(32,1085496716571312273),(33,67706930240863943617773704),(34,127005875363990),(35,864793393640513594),(36,14362869946),(38,846770748727132299),(39,9335151511563211907259),(41,16174989457),(43,9298240005718076661856),(44,14362484765),(50,9335174031211019190460),(51,123155906789520),(54,7084261343077666873371),(55,7084391984306607669345),(56,1053948423999258730),(57,963857191877664907),(58,105563720745057),(60,123155906789528),(62,932325396946477086),(63,16980476089),(65,128655344099471),(67,309521584070553912365539541018),(68,1013427574238486662),(70,995415378242396298),(72,64986920965243517535568010),(73,38689980154724868864688170),(76,557138609062179067750801113233),(77,72543223887183266100347015),(78,9187564022333110149297),(80,138554573062273),(81,16242188402),(83,138555109933185),(87,136903694672038),(88,7158178969948368552070),(89,16241279006),(90,1040455773166362759),(91,1134993977717522529),(92,990895282651816076),(93,12953551027),(95,103366643605651),(97,846779546028187787),(99,8301998688161951260812),(107,139104597278905),(109,94904624852840169098043423),(110,138552827453537),(111,1085484072456175761),(112,14462490561363849658374),(114,101167351931027),(117,139104932823256),(121,1089994266803847192),(123,5132046383623117748109281030422668),(124,1288114707659669518),(125,64986847178252377344000064),(129,1139544862251368641),(130,3288653839),(132,133605830926514),(136,16309305533),(141,869297544165040273),(142,1139543212648169648),(143,12685074598),(144,1414228693244788762),(145,15101247518),(146,968389930710671508),(147,96768432914478),(148,16376553667),(150,4612095886679368613917),(151,864770297587556377),(153,7674638264415126954119),(154,873795096478441611),(160,1032515439619671655611281924127),(161,27808651491857247890653213),(162,981886983952629915),(165,1094487969752801310),(169,1035931830493569198),(176,12987052816778924777545),(179,38689980154682532230774798),(180,2231260668761317775154563434913814),(182,86871619936321),(185,1008906382692851766),(204,571986937951972009837962944657),(205,8265006136764238659631),(206,126456052375695),(207,8302025739450220822681),(208,123159732289688),(210,138554572284001),(211,1135030262004154492),(212,8892326058356624605360),(213,7261394826717245441077138673819695),(215,129206173646957),(216,21436154476303134535663187721095340074),(217,136905372786883),(218,1134993975838253081),(221,73449401725068867697614982),(223,864774695634067473),(225,123158188507292),(227,136902151200951),(231,123158188507288),(232,136905507012792),(233,1117015866715676750),(235,6752210976642339831905),(236,109411845440759197577207819),(237,12323321318042268942350),(238,123156980547728),(239,133605092679833),(243,85772108308511),(244,824242854582894726),(245,134705208213600),(249,480378770434379116791022567488),(250,139101174431920),(251,3935262888607544025323172042948672),(252,1040455772025577647),(253,131957100494959),(254,16980123801),(256,86871888822369),(257,1008911876089962521),(258,8892339555960024711320),(259,72539681625894416395108392),(260,6774948791664450684210395380006959),(262,138555110064257),(263,1053965465556934752),(264,9335137998013873062076),(265,16711688349),(266,12953510045),(268,11678245017),(271,601677549331139985397229510685),(272,1843278),(278,117657945899105),(279,85772108693601),(280,1085494517279613073),(281,16980123831),(282,9187573052621773529262),(283,1135020364452995150),(284,123155906756752),(286,16980123832),(287,38689980181750315121000498),(288,12766142244557404200991),(289,16309174461),(290,1080977169931051089),(302,9298212957725321977899),(303,9150449851754555039841),(312,1053965471932342368),(326,1040428282691068039),(327,136905640911031),(328,38689980154724318504894506),(329,61147023406922231373257586619579752482),(331,972878135363313800),(332,869295341987176495),(333,132505983885488),(336,118210386182300),(338,1058459725509836934),(345,32340979549718945017839630),(346,75264635291046463315312792),(347,1597599),(348,869295341517414447),(350,11437499272096421175334),(361,11437499272096421175318),(364,74962034901235487602073643),(378,4722830383871055749134),(383,927825092632231967),(384,9335119959969285799983),(395,13577348635934797389872),(397,9335119941277587988510),(400,1945625415889346670),(401,12685074582),(402,1053945679448522926),(404,8523265060698026549423),(410,7969961800084342595720),(411,277331515939597768003812868140),(414,24181431311148993462222862),(419,1139543212648112304),(420,7708187196958688130282974519984208),(433,1117015867520983130),(434,1099011915513651410),(437,1135030265225158734),(440,123159732289692),(441,1035941177416278150),(444,100949364658410351719751694),(445,9335137989217176010940),(446,1117015865776390264),(448,1085495067035623600),(463,9298140884736309698590),(466,15033171998),(468,9298140883638609731611),(469,5111781311527983705351632295034940),(470,1053959966656421963),(471,981897982156300426),(473,981871590386704474),(475,102816619372694),(476,1058442681200550027),(477,131956832059503),(479,1040432681274704047),(480,981899631557959818),(482,1035951073422860384),(483,139104060145757),(491,8855364983771751915550),(493,475421871420022898149662179425),(497,16174817455),(499,16174817326),(501,1116976278525452319),(505,8265069165717538734161),(506,105563720712289),(509,1080969474289303649),(510,1035933478015516769),(511,7084261373319203307617),(513,1013426478418247825),(516,15571148995),(519,38690238458685345191788636),(521,2332724719933924086383570313297926),(523,16980345011),(527,1049465170840576134),(528,1094498968963571890),(530,72846525446946367144100034),(531,963873135131844742),(534,653100020690649169),(540,38689869474234035106930714),(543,58639839069350577686372486),(545,1139532215182966941),(546,1927611017379864686),(559,5829855740962542395422),(560,34758831188952601950634006),(562,1121515618656944322),(566,1013431426757107740),(571,7674750854955567030412),(573,828748653367836808),(574,1139531662541144217),(576,9150639005139001606187),(577,856730678146176996341057290266),(589,67707520608741791831752735),(600,8264983604474263158880),(602,1053965470992777247),(603,995415927595483293),(604,1139532216458084546),(607,38689980154716071697989658),(608,981890282487029850),(610,1135012669817847905),(616,1135030266232520860),(624,1053965470993203306),(646,16242229475),(647,16242262243),(653,139104530219186),(657,309517351981630540618521763869),(674,309521583996843522005056110626),(676,16174817425),(677,12953551031),(678,163354646046384696539016463816118745096239),(684,38689684975265351035338766),(701,9298280541963685781680),(714,1135039612953886896),(727,104576031409769848825667615),(734,16443252924),(776,8458366497383761163934009743867930),(796,11622025295916583059516),(797,1139547611096924190),(802,139104530301116),(812,2974031),(821,237503102500974),(834,14499438098204019736582),(837,96768768655499),(841,3449143),(842,3481969),(843,3514655),(844,3547451),(853,1121530462063755417),(871,3547439),(882,16980582593),(884,3547447),(890,13872496542762679066649),(891,8670843516337842946223),(892,15705358563),(898,38689980154696278072508438),(913,3481935),(914,3514703),(918,124804368777350),(921,711649014735487006),(924,3514715),(926,1035908187906162790),(930,101167352135815),(931,38689980154698477364199450),(934,1080944184179867760),(939,1121530462130938039),(942,96768767647783),(945,2973999),(950,1085494518957662409),(953,1116972981198831736),(956,202868486226030),(967,1053922586415644778),(970,4353940561485835731023),(974,968374537145409671),(977,1035929081647349934),(982,12322934001327489499150),(986,233105055989870),(987,235304079245422),(988,11806479192865622130736),(1004,8929021365024385925136),(1081,14020088512500852293692),(1087,136904768463032),(1134,981864992377716826),(1198,121510599205058),(1203,1085497267401105584),(1204,2941231),(1212,1094503917638443206),(1213,977399330331181209),(1216,227057742037102),(1218,38690090871222506388914232),(1219,3383611),(1225,1094503914685292719),(1230,8264979077780931534899),(1232,91277958128501720202207274),(1233,828762948495417479),(1240,136353804632183),(1245,139101174210713),(1253,1139543212648317130),(1255,117657543196806),(1257,6973580914923319853086),(1258,3514721),(1264,3416379),(1267,1121531011081502914),(1269,1134987379708313724),(1270,864771402066083904),(1271,1008886590141939808),(1272,837749804301860922),(1274,230906032734318),(1276,1040432131049119914),(1278,3481903),(1281,819735405792378934),(1285,1040432131183337622),(1287,9150593972441799458873),(1289,1116992773750186014),(1290,1080977170870689822),(1293,103366643826827),(1294,1058448728581857446),(1298,1117015865104982112),(1302,1094504467595583658),(1310,972878685119127688),(1311,1117015863494451230),(1312,136355549806721),(1315,1117015865105063990),(1318,1121520015226888345),(1320,1044962120432017583),(1321,1040432130981970062),(1323,1053955573106466846),(1325,927847088032440384),(1327,783706608773414958),(1329,927821796849270862),(1331,8634085096041432768608),(1332,8265123215508995563547),(1333,1117019166458519654),(1337,869297544769233071),(1339,123152752181295),(1340,1135030266030686301),(1342,7822338328239730204809),(1349,12550873242),(1356,9298275992726473170974),(1357,3416435),(1370,3121467),(1379,12953297049),(1380,7084261359569871495198),(1384,1008892084880662553),(1388,3481963),(1390,16980476124),(1391,139104597278913),(1392,11585073225236054728730),(1394,3416427),(1398,1085497268072218825),(1402,1139544860908855483),(1405,13577366650333239574576),(1407,995414828352340162),(1410,71333707672649395509747776),(1412,16712007896),(1415,9187397389694505525384),(1418,684627416971264024),(1419,12953518129),(1420,1581232),(1424,136905573728361),(1438,4612231017211601027128),(1439,8633923006042299809963),(1448,13356005721448725102666),(1449,1121528813870252208),(1458,1099011915513651378),(1460,132504104698001),(1463,139104932790456),(1466,116009685147786),(1467,136355549880537),(1469,139101174431901),(1470,228707009478766),(1471,12765561280205473407007),(1478,1139543209829179537),(1482,96768768688167),(1483,73752592536779443454320793),(1484,38689980154697927004340250),(1485,12953452697),(1489,15975411822828426936342),(1491,123158188507280),(1495,133606435250386),(1498,1058449279075721355),(1499,100617260572822),(1501,139104932954300),(1512,1121530463808970968),(1514,190773858320494),(1516,136902151209136),(1517,1062978718233125003),(1518,6715331001493094449206),(1526,12953559216),(1527,8707921672962785788108),(1532,12952477745),(1554,12282282134),(1563,1121515617918664857),(1571,117660697436188),(1576,16443252920),(1583,12214255646),(1584,12214599734),(1585,1135039063265132714),(1589,16711688380),(1591,100066229076022),(1596,819738701575143455),(1597,8633913992245169733770),(1599,8670987648019868237962),(1601,12953518237),(1612,96218677100583),(1615,873796744135131270),(1617,1040432681274695830),(1618,8523413684433464967302),(1623,8670987639222433071242),(1626,1040455773166624934),(1627,8523364152535621886146),(1632,127008760782983),(1635,8486511180284925698087),(1639,1008919579114848334),(1640,1121530463741853880),(1644,7158183480145401471146),(1647,7084337941660231131200),(1650,873794545648812175),(1652,8523413693231168536710),(1653,12550873258),(1654,127008760971335),(1655,106115490046128),(1656,87420973432966),(1657,100066229223478),(1667,12953542809),(1668,16711688379),(1669,1139542660073611439),(1671,106115490078890),(1672,1058470170803527855),(1673,1139544862251368636),(1676,6457072074813548388382),(1677,96768768532615),(1679,9335115465721481019580),(1686,7969898747490334834833),(1687,1121528814205984944),(1691,12765628834750780792858),(1692,132504104698031),(1694,1117024664487215270),(1695,1139544862318485692),(1698,1062978719843827886),(1699,87420838723600),(1707,109411845440759198718222378),(1708,12953510064),(1711,12953542839),(1712,968375087236792473),(1713,8892389116999019921579),(1716,106115422879901),(1719,136902151209143),(1722,1139547609755197624),(1723,101167351849095),(1726,1040432681274720431),(1727,1040455773166289047),(1731,4612231017211601059900),(1743,1139516821147631786),(1748,123154966241305),(1749,12987052816778924785689),(1752,1909594969401598062),(1754,136905506881729),(1755,968380582781444234),(1757,15034081376),(1758,15033172046),(1759,15034179680),(1762,8265069139324829949967),(1764,128656685785135),(1765,2007233),(1768,106115489980561),(1769,1990851),(1776,103366643630227),(1791,38690238445175096065491004),(1792,1121530463808970936),(1794,1121530462734844057)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2242575 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x31c02e8155033d 0x205446c80d30806 0x20dc0c087f300b2 0x31e00c88bf09ba) (w 0x31c04c8a8b0229 0x6043f980890066 0x12446c84dd106e 0x16440a8019117e)) (q (w 0x7342b983ac8113 0x16e410b83dd0aee 0x1aa434a89fd0e46 0x167411d807702de) (w 0x27c18481628133 0x35404c80031a36 0xf9427d83c1021a 0x4f408b80211222))) (q (q (w 0x14c110813f120e 0x6043f9803309b6 0x109c45f8137106e 0x12402c88150112) (w 0x17404d40998032 0x14c46c8099033e 0x20dc0c087f30066 0x22421388bf026e)) (q (w 0x640248059102a 0x43401280a48133 0x26423684f902a2 0x20dc0c087f30066) (w 0x22421388bf026e 0x640248059102a 0x222c17a890c8133 0x21b45bb8d770a6a)))) (q (q (q (w 0x9c115847f020e 0x13f403180810052 0x53c20180a5015a 0xcc04c80d3029a) (w 0x4dc41b81810fe6 0x14c46c8089084e 0x6445f80490042 0x10fa013c059102a)) (q (w 0x2140ba80e90612 0x1fcc41b8219026e 0x9c48481950312 0x12445f8059102a) (w 0x22fa00cc8d90032 0x65c0c7822d188e 0x9e00c87cd1212 0x20dc0c28ac7117d))) (q (q (w 0x9c00c87cd09ba 0x20540bc81228053 0x9c00c87cd0052 0x1fcc0bf81228053) (w 0x9c00c87cd0052 0x9e012810c8033 0xe42014c0630859 0x9fc43f4049805a)) (q (w 0x16616781d080a7 0x2162bc866f1bfd 0x226112819d0445 0x24a04cc60b1a25) (w 0x2682049c5a3072e 0x1364488409b8b52 0x2962848c7e813f 0x7241bf8431040d))))) (q (q (q (q (w 0x294a063c62f0c62 0x39c00c40cf9982 0x3a65d1866a81c7 0x41e30d82591731) (w 0x7a2098c2c114e5 0xe3457f40ed81da 0x6a209bc10b021e 0x381407e413d92ba)) (q (w 0x6244f740fd88d6 0x4fe03d89ed0e66 0x1fea0a3c4d9139d 0x53641f892b0306) (w 0x24220a7ca671255 0x35fc67441578532 0x3f607e864082b7 0x24ba0bac39f1075))) (q (q (w 0x55a0bdc24507e6 0x29dc1d54157814e 0x297c15c87728303 0x71c50d80bf13de) (w 0xc0c13187450556 0x205fc2c10262 0x2eda000c4df09ca 0xccc124827903ae)) (q (w 0x3742098c2c7065e 0x8bc0c2c24917da 0xe4c09641318262 0x4b62b8856f039a) (w 0x6760ff83e719a1 0x14341d5812d041d 0x24644958819126a 0xf141528bda825b)))) (q (q (q (w 0x87c37c80c116ea 0x185409681110486 0x24640ce8933014e 0x1d14155892b1b7e) (w 0xa1c49a88191afa 0xc441878279023e 0x2fc16088a905e2 0x482060c2c1065e)) (q (w 0x1a546d84111839a 0x24cc2cd8615062e 0xa1c1948cd11256 0xcbc49a892f0456) (w 0x7fc11983e70666 0x30616080c10aee 0x30606082150261 0x48606081570005))) (q (q (w 0x4b641d8a3f0531 0xa62098cad10fed 0x13941198dbb01ba 0x2da06ec0c10006) (w 0x2de00182990ce2 0x24d447b85231031 0x29e44548919125a 0x33bc127820882af)) (q (w 0x50c39b82f10e46 0xea441283970906 0x22dc493894b04ba 0x55c14c867106d6) (w 0x37241608c8314f2 0x2fc060800301ba 0x5405b40dd8466 0x33ba05bc0c10466)))))) (q (q (q (q (q (w 0x14340a98d450b7e 0xb0411a8e010c7e 0xbc418781808287 0x7ac0a180030a96) (w 0x8cc05f80c1016e 0x2d943d1415381ba 0x2dc0f5815304ce 0x2de06e82c10182)) (q (w 0x139c090828f0285 0x2fc06e8233016e 0x152411c40b78182 0x5405b84e3017f) (w 0x19dc45440b78182 0xdaa06ec48105b2 0x133a0a1c1d30dca 0x163c15a8d7509be))) (q (q (w 0x26432e865f16f6 0x290405083110c16 0x2dc16080c1002a 0x54e1818bd88133) (w 0x23fa08fc11f1add 0x19dc3ed4157846e 0xa646de41818fa2 0x88406080990006)) (q (w 0x7e188801e833b 0x37420cfc4df0031 0x24d20d4c0150626 0x26401041c58312) (w 0x50e0a180208133 0x4d2072c2c301c9 0xb3c0104135801a 0x7262738018838f)))) (q (q (q (w 0x156204cc0990335 0x16840d5419b8b52 0x72e276802a8357 0x8320e8c1e30449) (w 0x168c6ab41d3838e 0x6ae30e81aa83af 0x2120f4c66d081d 0x2b2441540858b32)) (q (w 0x1744bd810c840f 0x159c3b1821a8413 0x197c14c81ea841f 0x139c0bb812c8433) (w 0xa6440c81210fee 0x3040018215002a 0x8640014121814e 0x2902096c0c10622))) (q (q (w 0x486090812d016e 0xa641198dbf09a1 0x29040608003042a 0x1f5a05bc0b70242) (w 0x75a060c7db0cea 0x62090c4990baa 0x2de05b812d89b2 0x8664118675103d)) (q (w 0x245c23582870ead 0x8cc05b8d6f126a 0x282110c66f0cf6 0x27e1108233013e) (w 0x886412866f103d 0x29343f981770245 0xa1c3ab846b102a 0x48e05b8d6f042a))))) (q (q (q (q (w 0xb246b7828719a1 0x47c05b4215816e 0xe942d58168823f 0x20646b7832301aa) (w 0xa6445482c91906 0x8540db8003013e 0x674091811f0346 0x2dc1648b17016e)) (q (w 0x2746b7409f9abe 0x27604f80b71ab2 0x20ea04fc2010261 0x105c63140b78402) (w 0x440f28a2d084a 0x106c2f380b512f2 0xd94284842308a2 0x2e6a08fc1290002))) (q (q (w 0xff40a681238496 0x136408f83bb1256 0xc2d384e709ca 0xa1c5b441298b56) (w 0x52c0c383fd0fa6 0x13642d3892b0776 0x4c609484e709ca 0x794516842518c5)) (q (w 0x108c228801112f2 0x181c3028baf1ba6 0x4c40a6c509016a 0x4a62d580030252) (w 0x12d4091c123017d 0x168c001812903f6 0x13940a584d90b56 0x48c667412989ce)))) (q (q (q (w 0x48e09484d909ce 0x13946e4800303f6 0x48e27281228263 0x48c1dd814d023d) (w 0xbfa08fc13109ca 0x4a447b811f002a 0x136427384e50296 0xaec06c8704823f)) (q (w 0x48e41d87f71266 0x5240a2804b02c5 0x185c15d89848097 0x223c51281228253) (w 0x14602881488247 0x23dc49680570125 0x70a098c0a11232 0x81c423414582be))) (q (q (w 0x53632c83dc8297 0x20ea0b4c97b0669 0x5043f4419d9b8a 0x67407c815c8283) (w 0x374419780030502 0x20640e7883b061e 0x1fdc06c81771b52 0x3e63db86971076)) (q (w 0x73445481e30261 0x89c11487b9049a 0x68c49a8063020a 0x57418488a8820b) (w 0x4140b781170256 0x2e9c0e180d11232 0x416461883b0546 0x6ec0b180330411))))))) (q (q (q (q (q (q (w 0x136400a80010612 0x165406341bb81a2 0x13fc29685ef16a2 0x24b42f685e9072e) (w 0x4fc25580a50846 0x894308828d00f6 0x7c412a80890446 0xb8c11582e1039a)) (q (w 0x22a43dc82f70256 0x23dc41d88e10376 0x2b9433586990f22 0x41406a88c316fa) (w 0x27d434980f9002a 0x444787b70d2e 0x260437d81c309ca 0x24d426f8919023e))) (q (q (w 0x283c5d384e709b2 0x29c2738a251266 0x90c4c9408989b2 0x87c49684111152) (w 0x20645348d37092a 0x540448ac714f2 0x28943db873901f2 0x20ec08f8001111e)) (q (w 0x29c27288f709ce 0x136426f8919126a 0x2740ef81ce8113 0x13642738089014b) (w 0xc5418881c28113 0x139c04486050cbe 0x3aa044c4d90002 0xfe0008417007e)))) (q (q (q (w 0x36d432082d1039d 0x139c30085e90892 0x80a063c4d90112 0x9e435587f7065e) (w 0x22430080c704ee 0x22626c84e71076 0x692063cadf12ad 0x139c063803f017e)) (q (w 0x19dc338800109b2 0x18144ab403f8112 0x11cc01f40eb8c02 0x19dc07580c71b6a) (w 0xfe04480010ce2 0xb3c2248243065d 0x6143ee40c79b6a 0x6d44028015030e))) (q (q (w 0x13642738adf1092 0x3ae6e580890002 0xa4a07cc3eb108d 0xc58c845d0456) (w 0x1ffc0e583ef0f2a 0x12943f687e316d2 0xbc41818140820b 0x26045be8775020a)) (q (w 0x3e430b81830fea 0x41617f823918f2 0x2fc23187951085 0x20d40ba8a130fc2) (w 0x31c32380f9020a 0x47c26c84df09ca 0x139c075803f0112 0x2b1c0c28066807f))))) (q (q (q (q (w 0x1364273803f002a 0x42c2278114807f 0x112422981128113 0x224144827b0bd2) (w 0x31e07380c88113 0x32626c803f06e1 0x9b4025c04b02b9 0x137c135827b04f2)) (q (w 0x3ae00080c909ce 0xa0c02e8a7d0111 0x90c2f481630c0e 0x374c0688ba701d6) (w 0x139c26c803f039e 0x12a044c0010192 0x108c09281bb04fe 0x3446e9808908a6))) (q (q (w 0xfc0648ba7039e 0x426c84e709be 0x627384d9014a 0xfe11c8ac700cd) (w 0xb0c07289a30021 0x29600080188113 0x432064cbd51a6d 0x49a075c1130502)) (q (w 0x35a082c06300ee 0xf2c5a940d78506 0x3bc4f641139a5e 0x18e4171411f81ce) (w 0x49e04e88be824b 0x11ea09fc4e50031 0x19c403841418586 0xa82038c0210cee)))) (q (q (q (w 0x29400e4163813a 0x9c4064401d8c36 0x3ca064c92d11ee 0x2cc05189310306) (w 0x6961a3821081e7 0x200446687d91735 0x3cc0c18189030e 0x28e05980a31262)) (q (w 0x1ca059c1a50239 0x16fc1618a5108ae 0x282c04e857304a6 0x1ec6be81b70446) (w 0x337c4f68a5300aa 0x22fa02ac09d14a6 0x27402a807381ea 0x7940f940559416))) (q (q (w 0x2740db88bb00aa 0x1543ce88be80ab 0x4bc3f54055813a 0x20bc64f80f100f6) (w 0x9dc6728c251aee 0x1540db88bb04ca 0x3092079ca53013a 0x3cc0f2826501f6)) (q (w 0x49c02a81b7013a 0x22fa02ac09d10ca 0x15404140f3996a 0x3c407e81ce8107) (w 0x6dc04e8ce909ce 0x6dc02a850f01e6 0x2c002809d10ca 0x3c40df882e81eb)))))) (q (q (q (q (q (w 0x1f1c0798ce909ce 0x309407a8d3d049a 0x31ec002827d04ee 0x143c0db8083044e) (w 0x98c04e886500aa 0x27445d81f68107 0x139c0bf882e81eb 0x1f1c07987eb19d2)) (q (w 0x7b4345824d0586 0x35f401680f51a7a 0x143c0fc80831416 0x27443281b700aa) (w 0x20c1628d7c81e7 0x20e079809d10ca 0x33c529808b02b5 0x6dc04180550a1e))) (q (q (w 0x42045c09d10ca 0x33c45d808b00e6 0x219404180550a1e 0x2744328045013a) (w 0x27400088be808b 0x16743ff4045808a 0x184c2f8808480e7 0x10e4246823e8107)) (q (w 0x185c2f882591b0e 0xaf43ae82de810b 0x96437486990117 0x19dc3728802819f) (w 0x11742a2834881e7 0x2cf431784f309de 0x1e843c8873f0be2 0x201207ac6711302)))) (q (q (q (w 0xa2079c67101e6 0x85c58a85b9006a 0x4e42bb844302a2 0x1fc57a8bb5039a) (w 0x1ffc675822b1516 0xcc42de87e51a26 0x8e40158b69065e 0x1fdc07987ef03ce)) (q (w 0xd04688402982ca 0x19ec4474035868a 0x1b9406e40f3912e 0x1c4096892c81bb) (w 0x22a4338825c81f7 0x7540ff802101ba 0x19bc3eb40dd81f6 0x342401040fd8fba))) (q (q (w 0x29c1838d0e823b 0x4b406e8021023a 0x19bc42140dd839a 0x19c44a1411d9092) (w 0xc0c01041279256 0x1c6038892c825f 0x54604d89690355 0x27444786711139)) (q (w 0x2c840a8415b8042 0x2ee05d802082ff 0x171a0c3c4dd0239 0x6961a985911a3e) (w 0x2ea0d5c3310041 0x19dc45a40bb84f2 0x19c445b41b59152 0x2fe415e41bb9152))))) (q (q (q (q (w 0x1bbc4fe86930136 0x8412c82df0de2 0x42405141bf835a 0x56c05d80dd037e) (w 0x6ec28c86f905e2 0x153c0294109825e 0x14e0538109024e 0x14c0108c6b014d)) (q (w 0x13744154053825a 0x49e2f680a28213 0xd64188860f0cbd 0x2b740adc0210b22) (w 0x4b40ff81dc8377 0x6fc1888b68837f 0x23ba0dfc02100a6 0x28a0e5c8e10cee))) (q (q (w 0xc4401040a5814a 0x50c27481be83ab 0x108400c4143825a 0x159a0dfc39706c6) (w 0x15920a6c667029a 0x6b4280821b0ec6 0x1db400c41dd8cce 0xe5c0cf836283bf)) (q (w 0x50c06e83e5029a 0x14c01086e500e2 0x83c0df80a2829b 0x1be453581ad03ba) (w 0x50c05d80dd0cce 0x1b9404e8a4700e2 0x77a0cfc0530042 0x1b1c572856509fe)))) (q (q (q (w 0x15442e4822b042e 0x53403880dd0cce 0x33b41f041bf833e 0x83c3b381a30e4a) (w 0x77633383970ace 0x7741b184b90375 0x50c06e85cd0a1e 0x14c37281cb00e2)) (q (w 0x67e0cf81bf0042 0xd6422084370bd1 0x8ac2e381a502b6 0x15943b486cf042e) (w 0x67c051851b09fe 0x374333814d037e 0x7540e580710176 0x53602980210dca))) (q (q (w 0x1ac0d5824f0301 0x7ac32e406b8042 0xdec1b1839706f2 0x72c038866715da) (w 0x1b940ea824f0302 0x6c40da415b8042 0x140432e85ef064a 0x2ec0ff815b14d6)) (q (w 0x1c9404e8a4700e2 0x37411582170d9a 0x15dc32280a30cce 0x7540a1806b029a) (w 0x56e02980210dca 0x176412c83250369 0xcf42b0865d0bde 0x1914051815b07ca)))))))) (q (q (q (q (q (q (q (w 0x8ac10b86c71536 0x3740ff86670cca 0x27452380710176 0x754035814d0aee) (w 0x8402986e50286 0x840ea833080d7 0x14e096805300d6 0x22a2035cb3f1b3d)) (q (w 0xcba038c8b10cf6 0x19bc4a2414383a6 0x17bc0bf414d9296 0x16c42a681b10562) (w 0x2b942b485650672 0x14040a886c70a26 0x26e30f86670136 0x546495867b1279))) (q (q (w 0x344a0adc637065d 0x544017815b00a6 0x37404e80710136 0x19428780a30456) (w 0x7fc05d806b00a6 0x84198812d0042 0x19620488e2805f 0x3ca017c02f01f5)) (q (w 0x8404e8053025a 0x19ec470402f805e 0xc44017406b91d6 0x4b4520402f8042) (w 0x82017c02f00a6 0x136c0ab40719632 0xcbc17882b300ee 0x284010811903a6)))) (q (q (q (w 0x8ac029802f029a 0x4bc0a1409b80e2 0x26c45b80bb8042 0x22c206ec053005e) (w 0x374337809b0176 0x320a04dc053005e 0x88401080bb83a6 0x61c029802f0136)) (q (w 0xbe029802f0142 0x14e40186750ffd 0x26e01081c718a1 0x4b401084e7017d) (w 0x26e04d81c70d56 0x62000c0010145 0x11945b7409b8136 0x284017858f038e))) (q (q (w 0x1ae096809b00d6 0x4b404d8bbb0141 0x284010806b0622 0x1ae00c812d0136) (w 0x840ea85bd1a7d 0x1ac520802f014e 0x34e4520402f825a 0x1ae010802f0006)) (q (w 0x862053c5bd0041 0x29c32f84c70316 0x7f402982490182 0xc0d5824b00d6) (w 0xcba029c021005e 0xc440108053038e 0xf8c10640538042 0x84017800300a6))))) (q (q (q (q (w 0x92c26e80a080d7 0x14c010802f0006 0xbc001824b023a 0x28603880530042) (w 0x2ea035c09b00d5 0x26e010806b00a6 0x3f404d81790441 0xc01080710492)) (q (w 0x284029806b005e 0x26402288c68043 0x14e1098200805f 0x20bc42487b91059) (w 0x16743bc85ba80d7 0xa0c08140718042 0x96410580e88137 0x28601081070c36))) (q (q (w 0x29e419807711a9 0x143a05dc45f108d 0x842dc40c18b9a 0x3a6010864e81bb) (w 0x1942079c0210b6d 0x173428640fb8042 0x40e010898081fb 0x27d208ec0210cd5)) (q (w 0x845be412f8042 0x53601087b68287 0x11120a8c0210f69 0x843a341578042) (w 0x5fe010832082b7 0x8a0c0c0210871 0x840cd40238b9a 0x62e01084be830f)))) (q (q (q (w 0x41a0cdcdd30145 0x16405141078042 0x67e010829080b3 0x59a049c0210125) (w 0x8409441678042 0x48e01081228253 0x492064c0210191 0x8404241258042)) (q (w 0x7e00f80a28043 0x482042c50103ad 0x34e468540a3872e 0x107c1c04121860e) (w 0x57a0d2c45906e6 0x3ea05cc0b90292 0x139c41540fb8aee 0x223a0a4c80b02fa))) (q (q (w 0x52600c814909b2 0x31ba0afc4710031 0x118c27389b10f2a 0x2da444b82131136) (w 0x220c3e1880b0626 0x6540c9818d1056 0x4220d5c49f0306 0x223c263880b02ee)) (q (w 0x3182084c7e70356 0x5f463041778322 0x2b1c441419198be 0x131c4478109032e) (w 0x220a0d5c1911016 0x7240d4c1730352 0x202c26381ab0f86 0x6a2084c1090322)))))) (q (q (q (q (q (w 0x2f7423e4191825a 0x35c23d41a98066 0x6440d4847d02e2 0x7f444141718212) (w 0x5c60b8880b02ee 0x1f9c405818d18c1 0xa0c32f417782e2 0x31820c6c31316f6)) (q (w 0x4240c68883032a 0x4260bb81710fce 0x31820b8c2cd0fcd 0x4243e181710326) (w 0x65c630417196f6 0x4243e181711106 0x63c679882a82e3 0x1f0c0b8880b02f2))) (q (q (w 0x2b1c0a441098212 0x220c0e481728293 0x317a0a4c12d0292 0x223c0a487e70306) (w 0xfc5d34149825a 0x341ff88e0807f 0x3c0b440098012 0x3c22180390032)) (q (w 0x5a626581cf174e 0x4de00782cd026d 0x17c0658159017a 0x5a41898b8d0472) (w 0xd6202fc00b0996 0x2f612780df08ee 0x5a6127859112cd 0x2f406680e3026d)))) (q (q (q (w 0x184007809f017b 0x70c005806702d2 0x2f410040cd80be 0x5a403080cd1076) (w 0x2c02f81c300ce 0xb340fa405f801e 0x19c127883b0402 0x2e6c04f40618386)) (q (w 0x70c033824f00c2 0x812033c9bb00c3 0x19c05ec0610626 0x34b423888be80cf) (w 0x55402d83ff004a 0x18402f849b0156 0x6245d381cf0072 0x38e0af81ce819b))) (q (q (w 0xa8c1b381ad07f9 0x47401686e901fe 0x16fc1808391005b 0x97c158807f01aa) (w 0xa5c08a810d0212 0xc0688b0f01c6 0x132c0c480cd049a 0x73c01c805f0012)) (q (w 0x27ba066c061174e 0x16c086811581de 0x12c4028413782aa 0x344075815901de) (w 0x12f409b80f7062a 0x37c06681cf0072 0x17c0048359174e 0x19c03084c90996))))) (q (q (q (q (w 0x3fc2df804880a3 0xa5c0758a3d00fe 0x126030803900be 0x16c086802513dd) (w 0x12424d80ab02aa 0x3340e7803900a2 0x241ac8ba701be 0x18426484cb00be)) (q (w 0x241ac815f00ce 0x132402f8067039e 0xd62012c0610996 0x132441984cb01c6) (w 0x23a024c02500c2 0x16c03e8d19004e 0x9e05680ab02aa 0xc6c1c8825f0059))) (q (q (w 0x52c06a807f0b7e 0xa5c0758a3d0212 0x124013824d0006 0x73c06f80390c76) (w 0xd6441d805f174e 0x132426580251066 0x2b1c05e402580c2 0x344a012c061004a)) (q (w 0x94189832f0506 0x20a46e8803e804f 0x36ac423402d8626 0xcbc16783d70fc2) (w 0x7fc24f84e5002a 0x210c2cf81030e7e 0x5e04e80170032 0xb2024c56b1a79)))) (q (q (q (w 0xc4c0128027002e 0x3465b8ca4802f 0x13940464005800a 0x6f2002c005195e) (w 0x1400c4027813a 0x8ac0384005813a 0x14e419887ff07de 0x139429a80150fe2)) (q (w 0x60c013801906ce 0x104c3f840278c36 0x9c5bf801309ca 0x167c0a6818b0e72) (w 0xac1bb812b0006 0x1ffc18984430fea 0x73c04f84df0fee 0x1f8c3fc87e9004a))) (q (q (w 0xd1430d849f09b2 0x2840b3401382ca 0x4ac01580030b3e 0x2464454892f0626) (w 0x131c25e8025039e 0x27a013c1650c36 0x13a016c165025a 0xa0c0d18cc70092)) (q (w 0x1ba41518c6b00fe 0xcbc08e82b119d6 0x60c013892f0b3e 0x42430d802501b2) (w 0x274189802b0006 0x59401684c7039e 0x13240098004804f 0x96406d87fd0996))))))) (q (q (q (q (q (q (w 0xa43f487f50d32 0x47436781030eea 0x167c25e81090c36 0xac00180250ffe) (w 0x131c0e78313013a 0x16013802d02ca 0x73400280fd0ae9 0x36c08383930ffa)) (q (w 0x1fa412c812b16fe 0x1a643ba87390052 0x474081814d0d9e 0x9c3fa87ff0b3e) (w 0x186c25e8025093e 0xc4c01580030212 0xb426381cf013a 0x682002c01902ca))) (q (q (w 0x20ea009c019098e 0x131c00281c9002e 0x72405b40138026 0x160028013025a) (w 0xc740e68c99053d 0x4bc3498ae1020e 0x96430d814313c2 0x5e12c808a8027)) (q (w 0x9e1a6855b00c9 0x1bda014c0990089 0x154c584402d806a 0x1260958180808b) (w 0x40a027c4d90029 0x2744478775003a 0x22a408c8180803b 0x3cc29c830300b2)))) (q (q (q (w 0x320c11582f11032 0x741678333065e 0x20ec04e888f00ae 0x24b449785990392) (w 0x4844ce401d8dca 0x7e04e888f003e 0x14611182490471 0x8ac18b8d3d1255)) (q (w 0x13fc58c8933125e 0x15c02881cd0aca 0x2b9415181a3003e 0x50c09186930eea) (w 0x1fdc06c812f0206 0x72441d888f059a 0x2894496892f0b32 0x7e158801d013a))) (q (q (w 0x92457d813f02f5 0x20c178832b0456 0x24d40818775014a 0x2894499801f047a) (w 0x24b44978599003a 0x204200ec3e3013a 0x2b1c3f6401f82fa 0x1460c481831172)) (q (w 0x572016c3090059 0x237a02bc4b70276 0x7e46f801f00a2 0x7e00f84d911ad) (w 0x7e00f81c91061 0x14630d8001117d 0x44418619005d 0x3782017c8bf00a2))))) (q (q (q (q (w 0x427540518612 0x17e09e81a480b3 0x27454c86f51055 0x40c4178791000a) (w 0x211c3f08613032a 0xbb402880b0800b 0x19600f868480c3 0x3d2033c01f066d)) (q (w 0x5940b1401f803e 0xa604e802880e3 0x69c4028ac711a1 0x24d442481830312) (w 0x13640e2407d89b2 0x1144f340839092 0x11661b82d10c82 0xf9a045c39b03b1))) (q (q (w 0x61411c408f8b56 0x40427681c9039e 0x73c05f88428133 0x27e001859f0202) (w 0x16ac2a484e911fd 0x26404f80030b3e 0x296a050c4ed0306 0x27c0ca80a109d2)) (q (w 0x351c27681830132 0x26400185ab013e 0x26627681930306 0x27e531859d0e99) (w 0x43a050c08107b5 0x6423980ed0596 0x361c0c0837d0292 0xfd406984ed00b2)))) (q (q (q (w 0x1314252859d00ea 0x11c1e984890016 0xb4c0b583de8157 0x4bc0a487230d26) (w 0xac401780291b62 0x1164087835b06e6 0x640738467083a 0x2ac17b882f014a)) (q (w 0x34c1aa84ed008e 0x16741e9807507ea 0x29600384c507de 0x10dc13480c70031) (w 0xfd4069813902ba 0xbdc03640ab80ea 0x13140558047014a 0xd4417880570982))) (q (q (w 0x1d41fa80d306aa 0x41c3ae829e80db 0x9340a4869304b2 0xbc0278029025e) (w 0x408783730562 0x39c233841d08b2 0x1c2768ba70032 0x1304417812b07a6)) (q (w 0x34c1aa835100ae 0x88a014c07507ea 0x19a027c5750a5e 0xf40b080e9072a) (w 0x261c39c89d50f42 0x13c0e682e50de6 0x964168837d0be2 0x107422c8001021e)))))) (q (q (q (q (q (w 0x34c21480e708ce 0x934270807507ea 0x12942768ba707f6 0x15409581490032) (w 0x131417c82f7105e 0x1384001824d0166 0x168c2d583fd07f6 0x13b45d385a70b3a)) (q (w 0x2c1e983af0982 0xbc402b804706ae 0xfd4069835506a2 0x16c1ff405580ea) (w 0x1d41fa80a90266 0x15e2768ba70142 0x492033c60d17a1 0x127c08b81e900aa))) (q (q (w 0xa0c13b8447018e 0x4087841d0be2 0x7340f28db70022 0x15d405a84c50aee) (w 0x34c1a889cb0ade 0x19c1be84e5199e 0xb402383f508ce 0x1d42768ba7049a)) (q (w 0x14ac6b1804e8003 0x119c073841d08b2 0x440268224805b 0x434087803304fe) (w 0x13e23380d306a2 0x13c07783b90021 0x401680a106a2 0x2e9c1fa8075049a)))) (q (q (q (w 0x66c008400189da 0x137c09588dc809f 0x41c00c84e70e66 0x273a033c9f1039a) (w 0x29646a807589ca 0x1e3c00880670b46 0x2ae65781ee8153 0x4ac0748ab505c9)) (q (w 0x27bc3998577094a 0x1364273856f11ba 0x23bc4f585f109be 0x139404f81b31396) (w 0x96400c80670152 0x27c41a0872d039a 0x7e405540678022 0xcfc3968067110e))) (q (q (w 0x19e02780110682 0x2744e784d90011 0x2a626f89ce813f 0x4404fc2b7013d) (w 0xf8c0a980268157 0x14dc10e85190012 0x4419f872d194a 0x51c0b280ab00ce)) (q (w 0x9c0e48832804f 0x33c405340278022 0xc0c3800300ea 0x9c39e81cd1406) (w 0x19e008809f0022 0x89a03ac0a50021 0x2404e82490382 0x440338027025a))))) (q (q (q (q (w 0x33c439980690f92 0x27e03180750022 0xffa052c619009d 0x1f2447582e716d2) (w 0x14041bc87ad024e 0x1cb40a6819f0e4a 0x139c0e685a70686 0x9c39e8397139e)) (q (w 0xd43c7809f00ea 0x2a446e80670022 0xd6013873d014a 0xffc083809d110d) (w 0x13c67887330256 0x2a446e803513e2 0x9c39e80750b4e 0x2382013c1cd0022))) (q (q (w 0x3c0088027028e 0x5d2007c0910f3a 0x3a008c49f0cc2 0x6dc1df81e504ee) (w 0x11945e8400f93f2 0x113c05740278226 0x5416581b71946 0x194070403589b2)) (q (w 0x283c2bd8130809f 0x28c24f829f15ba 0x24b404985770192 0x223c30d8919039a) (w 0x45c0288a6880cb 0x53c14689ef00ca 0x744968397033e 0x1f440e681e10346)))) (q (q (q (w 0x1a4082822703a2 0x53439c891900c6 0x54456c811d0dd2 0x18200ec88f0c36) (w 0x76a030c1b90612 0x3044968537072e 0x1864708061143a 0x45c0958a8b1151)) (q (w 0x6741878167065e 0x20ec12480030b56 0x4ac230406391ee 0xccc17888a90562) (w 0x36403183311ad2 0x8e404e81490c36 0x20ec0e780790fee 0x25ec13f810e80c7))) (q (q (w 0x27bc02080cb01ce 0x16741dc828d125e 0xbc40c08271078a 0x70c00a88f711c2) (w 0x1640318b19174e 0x137c48c812b09ca 0x19626c84e71076 0xdf45f785f101f5)) (q (w 0xebc03e8045005a 0x8c402080b306b2 0xa3449787a113de 0xf142ce89870772) (w 0x23840c08ae104e2 0x2c645d3801511ee 0x4ac272805900c6 0x139c41d84df1232))))))))) (q (q (q (q (q (q (w 0x24ba016c06509b2 0x23dc138859d0166 0x7345ca82bc8083 0x10408e81070dd2) (w 0xb417b831d126a 0x5441d812b00ca 0x24640318b191186 0x139c26f84e500b2)) (q (w 0x664030402d89b2 0x740cf8725029e 0x13841388397029a 0x238466c86f7039a) (w 0x18c00a88f71076 0x2e9c0e180591232 0x70c01688a90612 0x139c26f828b1632))) (q (q (w 0x13a00ec4d909ca 0x4140b783e10036 0x53c042808b039a 0xe5c09588591256) (w 0x27e40888a0a8037 0x16bc20a801a805b 0x223c04e883b09c2 0x6c1dc80888037)) (q (w 0x1ce434c8ad9005a 0x4740a886970e4a 0x40447b88e1029a 0x2e9c02c8063002a) (w 0x2464095888f013a 0x3c1e2401b9076 0x2464031801504e2 0x139c26c84df00b2)))) (q (q (q (w 0xedc454400f89ca 0x223c078800f0036 0x16448c8063003a 0x136427284e709be) (w 0x223c01a8932801f 0x186430d86131256 0x137c02c891900c6 0x6e27284e709b2)) (q (w 0x56c22182f70105 0x95413c804b0072 0x3440a0859d0256 0x24bc45480e5176e) (w 0x230c5d3824d076e 0x238404e807101e2 0x18c00a88f71076 0x139c26f80591232))) (q (q (w 0x6c00784d909ca 0x2e42388442803b 0x25403d893501d6 0x70c00982f7012e) (w 0x238401f82491186 0x6c0078063002a 0x5240c082f105aa 0x20ec48c812b003a)) (q (w 0x139c26f84e500b2 0xc74169402d89b2 0x604374802d01aa 0x230c00e8149023a) (w 0x18c00a803f0492 0x6c00784e500b2 0x20ec26f89190256 0x45200ec4d909ce))))) (q (q (q (q (w 0x874018402d81ce 0x42c0758ceb089a 0xb406880810066 0x7445483090186) (w 0x23dc126892f0b3a 0x5401f82490386 0x2464031801b001e 0x139427384df00b2)) (q (w 0x1444f7402d89b2 0xc24061802d0962 0x24bc2ce801d1152 0xfc124824d0386) (w 0x18c00a801b001e 0x139402c88f71232 0x3e26c84e709be 0x341c134806f05d5))) (q (q (w 0x1e00784e7000e 0xc402e821d0085 0x3ac675844d12f6 0x34407780330216) (w 0x2840e183ff0012 0x3c273803f1a0e 0x1e00384d9002a 0x1c0618d070385)) (q (w 0x1e26c801509ce 0xcc4004c2490075 0x3bc01980ea8037 0xac403f806a803b) (w 0x7439980e7021e 0x15dc008879508b6 0x40c37d877501ba 0x137c02c8089006e)))) (q (q (q (w 0x70c068822b000e 0x9341fd83ef0b3a 0x5400d8ccf174e 0x20cc00784d909ca) (w 0x18643ca401189ce 0x6dc087883f08b6 0x4c41580f10586 0x8a40ac849f022e)) (q (w 0x13402d807b0096 0x16441780110016 0x344003804709be 0x9341fd859d0386) (w 0x5400d8ccf174e 0x139c26c84e5001e 0x12c58282408023 0x1f2009c00b009a))) (q (q (w 0x2c1401e8b7f078e 0x2240a48107039a 0x1ce406e85770026 0x22ec081814d0eea) (w 0x440c4812b005e 0xfec068859d07de 0x130402c822b049a 0x70c2728ccf09be)) (q (w 0x5400d8047174e 0x1c00784e709b2 0x35c4bd810e8023 0x129405c807d00ba) (w 0x137c2608007093e 0x22ec0e180d1174e 0x3c00a801b023e 0xd62009c4e709b2)))))) (q (q (q (q (q (w 0x43c6968283172e 0x174016c0c512f6 0x137c05c804b02ba 0x70c0688ba7000e) (w 0x5400d811f1176 0xc627384d9001e 0x1b402a802907f5 0x167400f4029808e)) (q (w 0xa41ac829b07f6 0x110c1be807d010e 0x34b41ff82b105a2 0x2e9c667801d021e) (w 0x4ac0e180d10022 0x47c428802f0982 0x22ec044814904b2 0x11c26f84e500b2))) (q (q (w 0x139c26c80150036 0x6240188013000e 0x1e541fd4029801e 0xc4014845b027a) (w 0x62401788bb0026 0x3c00a801b199e 0x4427384d909ca 0xdf452b8d868027)) (q (w 0x39c02f80270002 0xbdc399841d0882 0xa6c03e801d099a 0x2e9c02c8025027a) (w 0x20cc0088007008e 0x5400d8013105e 0x127c27384d9001e 0x627284df011a)))) (q (q (q (w 0x110c00b831f00d5 0x39c0878d2d0562 0x1ba434c801d0e66 0x40c08e845b0df6) (w 0x41fd8a150f2a 0x11c5d38ccf093e 0x70c0688011000e 0x524007801b105e)) (q (w 0x544198089006e 0x137c27280590026 0xb2000c4e709b2 0x12c0ae805d01ce) (w 0x4c41980010172 0x70c00384df01a2 0x3c00a801b174e 0xd62000c4e709b2))) (q (q (w 0x5141e4803901a6 0x4d402b804302b2 0x34005805b00f6 0x70c5d380110002) (w 0x5400784e70036 0x2458c400189b2 0x12946c34007802a 0x1674355807d06fa)) (q (w 0xfec143831504fe 0x13041788015049a 0x1c5d381c3199e 0x139402c800f0002) (w 0x2627384d909be 0x1eac095814b019d 0x129412c8873010e 0x1f4023814906fa))))) (q (q (q (q (w 0xc541848d610d56 0xbc400a8279050e 0x400381c30982 0x137c2728059001e) (w 0x9fc00484d909ce 0x8403e40018002 0x46c17883130fd2 0x1e427280590056)) (q (w 0x52411c84df0766 0x73c02980f9013a 0x139c007800109b2 0xc1402487e8800f) (w 0x6bc04d400985e2 0x73406e839300fa 0x85c1f787ad003e 0xcbc11587ff0562))) (q (q (w 0x1dc004833116d2 0x1c943ba80070006 0x5fc0ab81030d9e 0x52411c83b300f2) (w 0x137c02c809d0046 0x13640e7805301f2 0x1f8c27287f109ce 0xe000800f0306)) (q (w 0x1fc4001808f00e5 0x73c00784e50306 0xe26c84e70002 0x17bc54c89d30cbd) (w 0xaec0948b3d000a 0xc3f080bb0132 0x5b404e814901f2 0x40e7807900a6)))) (w 0x137c26c8059001e 0xc84e509ce 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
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
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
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
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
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
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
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
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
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
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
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
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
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
  intro h16 h31 h43 h61 h84 h86 h90 h95 h111 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u90 (R u82 Z903 82) 90)
  have u114 := (R u90 (R u82 Z914 82) 90)
  have u26 := (R u90 Z1288 90)
  have u34 := Z1712
  have u98 := Z1713
  have u47 := (R u111 Z2382 111)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u111 Z3255 111) 127)
  have u123 := (R u127 (R u111 Z3258 111) 127)
  have u119 := (R u127 (R u111 Z3260 111) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2242575 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3937,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1130,Z2051,(R u90 Z2995 90)⟩,⟨⟨Z332,Z4034,Z332,Z332⟩,(R u90 (R u82 Z1328 82) 90),Z2269,Z3317⟩,⟨⟨Z565,Z4111,Z565,Z565⟩,(R Z1525 u26 26),Z2499,Z3617⟩,⟨(R u16 Z783 16),(R u98 Z1826 98),Z2767,Z3833⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3958,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1167,Z2102,Z3073⟩,⟨⟨Z398,Z4052,Z398,Z398⟩,(R Z1364 u31 31),Z2330,Z3428⟩,⟨⟨Z628,Z4129,Z628,Z628⟩,(R u16 Z1622 16),Z2608,Z3682⟩,⟨(R (R u18 (R Z900 u2 2) 18) u26 26),Z1877,(R u63 Z2817 63),Z3873⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3976,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1200,(R u98 Z2160 98),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨(R u65 Z447 65),Z4069,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u90 Z1421 90),Z2368,Z3525⟩,⟨⟨Z656,Z4156,Z656,Z656⟩,(R u98 (R u65 Z1692 65) 98),Z2656,Z3759⟩,⟨(R (R Z967 u81 81) u84 84),(R u98 Z1932 98),Z2901,Z3900⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u86 86),Z4017,(R (R Z298 u66 66) u86 86),(R (R Z298 u66 66) u86 86)⟩,(R Z1260 u26 26),Z2240,(R (R Z3227 u125 125) u128 128)⟩,⟨⟨(R Z536 u43 43),Z4086,(R Z536 u43 43),(R Z536 u43 43)⟩,(R (R Z1470 u31 31) u61 61),(R u127 (R u111 Z2422 111) 127),Z3574⟩,⟨Z722,(R Z1768 u43 43),Z2706,Z3801⟩,⟨Z1063,(R Z1984 u47 47),Z2947,Z3919⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3943,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1136,Z2055,Z3003⟩,⟨⟨Z340,Z4038,Z340,Z340⟩,(R u90 (R u82 Z1334 82) 90),Z2276,Z3323⟩,⟨⟨Z611,(R Z4115 u43 43),Z611,Z611⟩,(R u90 Z1532 90),Z2525,Z3633⟩,⟨(R u16 Z787 16),(R u98 Z1837 98),Z2779,Z3847⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3963,(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R Z1181 u95 95) u119 119),Z2117,Z3086⟩,⟨⟨(R Z403 u80 80),Z4056,(R Z403 u80 80),(R Z403 u80 80)⟩,(R (R Z1389 u95 95) u123 123),Z2335,Z3464⟩,⟨⟨Z633,Z4133,Z633,Z633⟩,Z1643,Z2620,Z3697⟩,⟨Z926,Z1892,(R u63 Z2824 63),Z3878⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3980,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1216,(R u111 Z2197 111),Z3188⟩,⟨⟨Z455,Z4074,Z455,Z455⟩,Z1427,Z2374,Z3539⟩,⟨⟨Z670,Z4160,Z670,Z670⟩,(R u34 Z1720 34),Z2670,Z3764⟩,⟨(R u18 Z983 18),(R u98 Z1942 98),(R (R Z2910 u119 119) u128 128),Z3905⟩⟩,⟨⟨⟨Z309,Z4021,Z309,Z309⟩,(R u90 Z1267 90),Z2254,(R u63 Z3241 63)⟩,⟨⟨Z543,Z4095,Z543,Z543⟩,(R (R Z1495 u95 95) u125 125),(R u127 (R u111 Z2428 111) 127),Z3579⟩,⟨(R u16 Z726 16),Z1781,(R Z2726 u61 61),Z3809⟩,⟨(R (R Z1070 u81 81) u86 86),Z2014,(R (R Z2961 u123 123) u125 125),Z3924⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z3947,(R (R (R u65 Z34 65) u66 66) u81 81),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,Z1148,Z2064,(R Z3012 u114 114)⟩,⟨⟨(R u16 Z361 16),Z4042,(R u16 Z361 16),(R u16 Z361 16)⟩,Z1345,Z2294,Z3328⟩,⟨⟨Z615,(R Z4120 u43 43),Z615,Z615⟩,(R u90 Z1539 90),(R u34 (R u18 Z2551 18) 34),Z3641⟩,⟨(R u16 Z793 16),Z1850,Z2793,Z3858⟩⟩,⟨⟨⟨Z139,Z3967,Z139,Z139⟩,Z1186,(R u34 Z2128 34),Z3094⟩,⟨⟨(R u1 Z421 1),Z4061,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1394,Z2343,Z3489⟩,⟨⟨Z639,Z4138,Z639,Z639⟩,(R (R (R Z1656 u80 80) u95 95) u128 128),(R (R Z2641 u119 119) u123 123),Z3733⟩,⟨Z937,Z1905,Z2870,Z3882⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3987,(R u65 Z231 65),(R u65 Z231 65)⟩,(R (R Z1230 u84 84) u86 86),(R u111 Z2207 111),(R Z3199 u61 61)⟩,⟨⟨(R u90 Z497 90),Z4078,(R u90 Z497 90),(R u90 Z497 90)⟩,(R u90 Z1436 90),Z2378,Z3546⟩,⟨⟨Z706,Z4164,Z706,Z706⟩,(R u98 Z1732 98),Z2679,Z3774⟩,⟨Z1027,(R u98 Z1950 98),Z2920,Z3909⟩⟩,⟨⟨⟨Z317,Z4025,Z317,Z317⟩,Z1277,Z2258,(R u63 Z3267 63)⟩,⟨⟨Z548,Z4102,Z548,Z548⟩,Z1500,(R u16 Z2450 16),Z3594⟩,⟨(R u111 Z763 111),Z1794,(R (R Z2748 u119 119) u125 125),Z3817⟩,⟨(R u18 Z1077 18),Z2020,Z2966,Z3928⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3952,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1154 u31 31),(R Z2088 u43 43),(R u63 Z3029 63)⟩,⟨⟨Z386,Z4047,Z386,Z386⟩,Z1356,(R (R Z2302 u47 47) u61 61),Z3339⟩,⟨⟨Z621,Z4124,Z621,Z621⟩,Z1606,Z2594,Z3651⟩,⟨(R u18 (R u1 Z833 1) 18),Z1867,(R u63 Z2808 63),Z3863⟩⟩,⟨⟨⟨Z185,Z3971,Z185,Z185⟩,Z1190,(R u98 Z2151 98),Z3113⟩,⟨⟨(R u65 Z437 65),Z4065,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1403,Z2363,Z3496⟩,⟨⟨Z650,Z4145,Z650,Z650⟩,(R u34 (R u1 Z1666 1) 34),Z2647,Z3739⟩,⟨Z962,(R u34 Z1916 34),Z2883,Z3886⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3999,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1248,(R Z2220 u123 123),Z3221⟩,⟨⟨Z518,(R Z4082 u43 43),Z518,Z518⟩,Z1453,(R u127 (R u111 Z2414 111) 127),Z3553⟩,⟨(R Z718 u80 80),(R (R u98 (R Z1745 u66 66) 98) u114 114),(R (R Z2697 u84 84) u114 114),Z3791⟩,⟨Z1043,Z1962,(R Z2934 u61 61),Z3915⟩⟩,⟨⟨⟨Z328,Z4030,Z328,Z328⟩,(R u90 (R u82 Z1319 82) 90),Z2265,(R u63 Z3271 63)⟩,⟨⟨Z557,Z4106,Z557,Z557⟩,Z1509,(R u111 Z2463 111),Z3613⟩,⟨(R u16 Z779 16),(R u34 Z1800 34),Z2755,Z3829⟩,⟨(R u18 Z1089 18),Z2031,(R Z2990 u26 26),Z3932⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3938,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1132,Z2052,Z2997⟩,⟨⟨Z333,Z4035,Z333,Z333⟩,(R u90 (R u82 Z1329 82) 90),Z2270,Z3318⟩,⟨⟨Z600,Z4112,Z600,Z600⟩,(R u90 Z1527 90),Z2511,Z3619⟩,⟨(R u16 Z784 16),(R u98 Z1827 98),Z2768,Z3835⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3959,(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R Z1177 u95 95) u119 119),Z2106,Z3074⟩,⟨⟨(R Z400 u80 80),Z4053,(R Z400 u80 80),(R Z400 u80 80)⟩,(R Z1366 u31 31),Z2331,Z3445⟩,⟨⟨Z630,Z4130,Z630,Z630⟩,(R u16 Z1623 16),Z2615,Z3684⟩,⟨Z917,Z1881,(R u63 Z2820 63),Z3874⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3977,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1202,(R u98 Z2161 98),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨(R u65 Z449 65),Z4070,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u90 Z1423 90),Z2369,Z3527⟩,⟨⟨Z658,Z4157,Z658,Z658⟩,(R u98 (R u65 Z1694 65) 98),Z2657,Z3760⟩,⟨(R u18 Z971 18),(R u98 Z1936 98),(R (R Z2906 u119 119) u128 128),Z3901⟩⟩,⟨⟨⟨Z300,Z4018,Z300,Z300⟩,(R u90 Z1262 90),Z2242,(R Z3229 u128 128)⟩,⟨⟨Z539,Z4092,Z539,Z539⟩,(R (R Z1471 u31 31) u61 61),(R u127 (R u111 Z2424 111) 127),Z3575⟩,⟨(R Z723 u80 80),(R Z1770 u43 43),(R Z2721 u61 61),Z3803⟩,⟨Z1064,(R Z2007 u119 119),Z2958,Z3920⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3944,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1141,Z2056,(R u90 Z3004 90)⟩,⟨⟨Z342,(R Z4039 u43 43),Z342,Z342⟩,Z1341,Z2281,Z3324⟩,⟨⟨(R Z612 u80 80),(R Z4116 u43 43),(R Z612 u80 80),(R Z612 u80 80)⟩,(R u90 Z1533 90),(R (R Z2537 u81 81) u114 114),Z3635⟩,⟨(R u16 Z788 16),(R u98 Z1839 98),Z2781,Z3848⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3964,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1182,(R u34 Z2119 34),Z3087⟩,⟨⟨(R Z404 u80 80),Z4057,(R Z404 u80 80),(R Z404 u80 80)⟩,(R (R Z1390 u95 95) u123 123),Z2337,Z3465⟩,⟨⟨Z634,Z4135,Z634,Z634⟩,(R (R Z1653 u80 80) u95 95),Z2623,Z3703⟩,⟨Z934,Z1894,(R u63 Z2826 63),Z3879⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3981,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1217,Z2198,Z3194⟩,⟨⟨Z486,Z4075,Z486,Z486⟩,Z1430,Z2375,Z3540⟩,⟨⟨Z671,Z4161,Z671,Z671⟩,(R u34 (R Z1729 u2 2) 34),Z2671,Z3765⟩,⟨(R u18 Z985 18),(R u98 Z1943 98),(R Z2911 u128 128),Z3906⟩⟩,⟨⟨⟨Z310,Z4022,Z310,Z310⟩,(R u90 Z1268 90),Z2255,(R u63 (R (R (R Z3247 u31 31) u47 47) u61 61) 63)⟩,⟨⟨Z544,Z4096,Z544,Z544⟩,(R (R Z1496 u95 95) u125 125),(R u111 Z2430 111),Z3589⟩,⟨(R u16 Z729 16),Z1782,Z2733,Z3810⟩,⟨(R (R Z1072 u81 81) u86 86),Z2016,(R Z2963 u125 125),Z3925⟩⟩⟩,⟨⟨⟨⟨Z88,Z3949,Z88,Z88⟩,(R Z1150 u31 31),Z2070,(R u63 Z3019 63)⟩,⟨⟨Z380,Z4044,Z380,Z380⟩,Z1349,(R (R Z2297 u47 47) u61 61),Z3333⟩,⟨⟨(R Z616 u80 80),(R Z4121 u43 43),(R Z616 u80 80),(R Z616 u80 80)⟩,Z1542,(R u34 (R u18 Z2557 18) 34),Z3642⟩,⟨(R u16 Z795 16),Z1852,(R (R Z2802 u86 86) u114 114),Z3859⟩⟩,⟨⟨⟨Z172,Z3968,Z172,Z172⟩,Z1187,(R u34 Z2131 34),Z3096⟩,⟨⟨(R u1 Z423 1),Z4062,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1399,Z2345,Z3491⟩,⟨⟨Z645,Z4139,Z645,Z645⟩,(R (R (R Z1657 u80 80) u95 95) u128 128),(R (R Z2642 u119 119) u123 123),Z3735⟩,⟨Z941,(R u34 Z1906 34),Z2872,Z3883⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3993,(R u65 Z232 65),(R u65 Z232 65)⟩,(R (R Z1234 u84 84) u86 86),(R u111 Z2209 111),(R Z3200 u61 61)⟩,⟨⟨Z498,Z4079,Z498,Z498⟩,Z1439,Z2379,Z3547⟩,⟨⟨Z707,Z4165,Z707,Z707⟩,(R u98 Z1735 98),Z2681,Z3786⟩,⟨Z1037,Z1958,Z2922,Z3912⟩⟩,⟨⟨⟨Z318,Z4026,Z318,Z318⟩,Z1280,Z2259,(R u63 Z3268 63)⟩,⟨⟨Z550,(R Z4103 u43 43),Z550,Z550⟩,Z1502,(R u16 Z2453 16),Z3595⟩,⟨(R u111 Z765 111),Z1795,(R (R Z2750 u119 119) u125 125),Z3823⟩,⟨(R u18 Z1081 18),Z2021,Z2968,(R Z3929 u43 43)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3955,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1155 u31 31),Z2093,(R u63 Z3031 63)⟩,⟨⟨Z391,Z4048,Z391,Z391⟩,Z1357,(R u111 Z2313 111),Z3341⟩,⟨⟨Z622,Z4125,Z622,Z622⟩,Z1617,Z2597,Z3668⟩,⟨(R u18 (R u1 Z836 1) 18),Z1868,(R u63 Z2811 63),Z3864⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),Z3972,(R (R Z190 u66 66) u84 84),(R (R Z190 u66 66) u84 84)⟩,Z1191,(R u98 Z2152 98),Z3117⟩,⟨⟨(R u65 Z440 65),Z4066,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1404,Z2364,Z3500⟩,⟨⟨Z651,Z4153,Z651,Z651⟩,(R u34 (R u1 Z1668 1) 34),Z2652,Z3741⟩,⟨Z963,(R u34 Z1917 34),Z2884,Z3895⟩⟩,⟨⟨⟨Z275,Z4007,Z275,Z275⟩,Z1251,Z2223,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z524,Z4083,Z524,Z524⟩,Z1455,(R u127 (R u111 Z2416 111) 127),Z3559⟩,⟨(R Z719 u80 80),Z1746,(R (R Z2699 u84 84) u114 114),Z3794⟩,⟨Z1044,(R Z1979 u47 47),(R Z2935 u61 61),Z3916⟩⟩,⟨⟨⟨Z329,Z4031,Z329,Z329⟩,(R u90 (R u82 Z1322 82) 90),Z2266,(R u63 Z3272 63)⟩,⟨⟨Z558,Z4108,Z558,Z558⟩,Z1510,(R u111 Z2466 111),Z3614⟩,⟨(R u16 Z780 16),(R u34 Z1801 34),Z2757,Z3830⟩,⟨(R u18 Z1094 18),Z2040,(R Z2991 u26 26),Z3934⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3939,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1133,Z2053,(R u90 Z2998 90)⟩,⟨⟨Z334,Z4036,Z334,Z334⟩,(R u90 (R u82 Z1331 82) 90),Z2271,Z3319⟩,⟨⟨Z606,Z4113,Z606,Z606⟩,Z1529,Z2512,Z3620⟩,⟨(R u16 Z785 16),(R u98 Z1828 98),Z2776,Z3837⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3960,(R u65 Z125 65),(R u65 Z125 65)⟩,(R (R Z1179 u95 95) u119 119),Z2109,Z3079⟩,⟨⟨(R Z401 u80 80),(R Z4054 u43 43),(R Z401 u80 80),(R Z401 u80 80)⟩,(R Z1367 u31 31),Z2332,Z3462⟩,⟨⟨Z631,Z4131,Z631,Z631⟩,(R u16 Z1625 16),Z2616,Z3686⟩,⟨Z922,Z1886,(R u63 Z2821 63),Z3875⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3978,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1203,(R u98 Z2163 98),(R Z3123 u128 128)⟩,⟨⟨(R u65 Z450 65),Z4071,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u90 Z1424 90),Z2370,Z3536⟩,⟨⟨Z667,Z4158,Z667,Z667⟩,(R u98 (R u65 Z1695 65) 98),Z2664,Z3762⟩,⟨(R u18 Z972 18),(R u98 Z1937 98),(R (R Z2907 u119 119) u128 128),Z3902⟩⟩,⟨⟨⟨Z303,Z4019,Z303,Z303⟩,(R u90 Z1264 90),Z2252,(R u63 Z3233 63)⟩,⟨⟨Z541,Z4093,Z541,Z541⟩,(R (R Z1473 u31 31) u61 61),(R u127 (R u111 Z2425 111) 127),Z3577⟩,⟨Z724,Z1778,(R Z2722 u61 61),Z3806⟩,⟨Z1065,Z2011,(R (R Z2959 u123 123) u125 125),Z3922⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3945,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1142,Z2057,(R u90 Z3007 90)⟩,⟨⟨Z343,Z4040,Z343,Z343⟩,Z1343,Z2283,Z3325⟩,⟨⟨(R Z613 u80 80),(R Z4118 u43 43),(R Z613 u80 80),(R Z613 u80 80)⟩,Z1536,(R (R Z2538 u81 81) u114 114),Z3637⟩,⟨(R u16 Z790 16),(R u98 Z1840 98),Z2782,Z3849⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3965,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1184,(R u34 Z2122 34),Z3092⟩,⟨⟨(R Z405 u80 80),Z4059,(R Z405 u80 80),(R Z405 u80 80)⟩,(R (R Z1392 u95 95) u123 123),Z2339,Z3467⟩,⟨⟨Z637,Z4136,Z637,Z637⟩,(R (R Z1654 u95 95) u128 128),Z2624,Z3704⟩,⟨Z935,Z1898,Z2859,Z3880⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3983,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1218,(R u111 Z2201 111),Z3195⟩,⟨⟨Z489,Z4076,Z489,Z489⟩,(R u90 Z1432 90),Z2376,Z3542⟩,⟨⟨Z702,Z4162,Z702,Z702⟩,(R u98 Z1730 98),Z2673,Z3771⟩,⟨Z1023,(R u98 Z1948 98),Z2912,(R Z3907 u43 43)⟩⟩,⟨⟨⟨Z314,(R Z4023 u43 43),Z314,Z314⟩,(R u90 Z1271 90),Z2256,(R u63 Z3265 63)⟩,⟨⟨Z546,Z4098,Z546,Z546⟩,(R (R Z1497 u95 95) u125 125),Z2435,Z3591⟩,⟨Z735,Z1789,Z2736,Z3813⟩,⟨(R (R Z1074 u81 81) u86 86),Z2017,(R (R Z2964 u123 123) u125 125),Z3926⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z3950 u43 43),(R u1 Z99 1),(R u1 Z99 1)⟩,(R Z1151 u31 31),Z2083,(R u63 Z3023 63)⟩,⟨⟨Z382,Z4045,Z382,Z382⟩,Z1350,(R (R Z2299 u47 47) u61 61),Z3335⟩,⟨⟨(R Z617 u80 80),(R Z4122 u43 43),(R Z617 u80 80),(R Z617 u80 80)⟩,(R u90 Z1545 90),(R u34 (R u18 Z2560 18) 34),Z3644⟩,⟨(R u16 Z796 16),Z1854,(R (R Z2804 u86 86) u114 114),Z3860⟩⟩,⟨⟨⟨Z174,Z3969,Z174,Z174⟩,Z1188,(R u98 Z2145 98),Z3111⟩,⟨⟨(R u1 Z424 1),Z4063,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1400,Z2361,Z3493⟩,⟨⟨Z646,Z4140,Z646,Z646⟩,(R (R Z1658 u80 80) u128 128),(R (R Z2645 u119 119) u123 123),Z3737⟩,⟨Z960,(R u34 Z1910 34),Z2880,Z3884⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z3995 u43 43),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1235,Z2211,(R Z3201 u61 61)⟩,⟨⟨Z512,Z4080,Z512,Z512⟩,Z1447,Z2380,Z3550⟩,⟨⟨Z715,Z4166,Z715,Z715⟩,(R u98 Z1736 98),Z2690,Z3787⟩,⟨Z1038,Z1959,Z2932,Z3913⟩⟩,⟨⟨⟨Z319,Z4028,Z319,Z319⟩,(R Z1287 u81 81),Z2261,(R u63 Z3269 63)⟩,⟨⟨Z554,Z4104,Z554,Z554⟩,Z1503,(R Z2456 u47 47),Z3596⟩,⟨(R (R Z771 u80 80) u95 95),Z1796,(R (R Z2752 u119 119) u125 125),Z3826⟩,⟨(R u18 Z1083 18),Z2025,Z2977,Z3930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3956,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1156,Z2094,(R u63 Z3036 63)⟩,⟨⟨Z392,Z4049,Z392,Z392⟩,Z1361,Z2320,Z3422⟩,⟨⟨Z624,Z4127,Z624,Z624⟩,(R u16 Z1618 16),Z2598,Z3670⟩,⟨(R u18 (R u1 Z838 1) 18),Z1872,(R u63 Z2814 63),Z3866⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u84 84),Z3973,(R (R Z191 u66 66) u84 84),(R (R Z191 u66 66) u84 84)⟩,Z1192,(R u98 Z2154 98),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨(R u65 Z443 65),Z4067,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1412,Z2365,Z3521⟩,⟨⟨Z652,Z4154,Z652,Z652⟩,(R u34 (R u1 Z1669 1) 34),Z2653,Z3756⟩,⟨(R (R Z964 u81 81) u84 84),(R u34 Z1922 34),Z2897,Z3896⟩⟩,⟨⟨⟨Z288,Z4009,Z288,Z288⟩,Z1254,Z2235,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z529,Z4084,Z529,Z529⟩,Z1464,(R u127 (R u111 Z2418 111) 127),Z3560⟩,⟨(R Z720 u80 80),Z1752,Z2700,Z3799⟩,⟨Z1046,(R Z1982 u47 47),(R Z2938 u61 61),Z3917⟩⟩,⟨⟨⟨Z330,Z4032,Z330,Z330⟩,(R u90 (R u82 Z1323 82) 90),Z2267,(R u63 Z3273 63)⟩,⟨⟨Z560,Z4109,Z560,Z560⟩,Z1515,(R (R Z2487 u80 80) u128 128),Z3615⟩,⟨(R u16 Z781 16),(R u34 Z1802 34),Z2761,Z3831⟩,⟨Z1100,Z2043,Z2992,Z3935⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3940,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1135,Z2054,(R u90 Z3001 90)⟩,⟨⟨Z335,Z4037,Z335,Z335⟩,(R u90 (R u82 Z1332 82) 90),Z2275,Z3321⟩,⟨⟨Z607,(R Z4114 u43 43),Z607,Z607⟩,Z1530,Z2513,Z3632⟩,⟨(R u16 Z786 16),(R u98 Z1836 98),Z2778,Z3841⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3961,(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R Z1180 u95 95) u119 119),Z2112,Z3085⟩,⟨⟨Z402,Z4055,Z402,Z402⟩,(R Z1388 u95 95),Z2333,Z3463⟩,⟨⟨Z632,Z4132,Z632,Z632⟩,(R Z1628 u31 31),Z2619,Z3688⟩,⟨Z924,Z1888,(R u63 Z2823 63),Z3877⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3979,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1208,Z2166,Z3177⟩,⟨⟨(R u65 Z452 65),Z4073,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1426,Z2371,Z3538⟩,⟨⟨Z668,Z4159,Z668,Z668⟩,(R u34 Z1719 34),Z2665,Z3763⟩,⟨(R u18 Z981 18),(R u98 Z1938 98),(R (R Z2909 u119 119) u128 128),Z3903⟩⟩,⟨⟨⟨Z308,Z4020,Z308,Z308⟩,(R u90 Z1265 90),Z2253,(R u63 Z3234 63)⟩,⟨⟨Z542,Z4094,Z542,Z542⟩,Z1478,(R u127 (R u111 Z2427 111) 127),Z3578⟩,⟨(R u16 Z725 16),Z1780,(R Z2724 u61 61),Z3808⟩,⟨Z1069,Z2013,(R (R Z2960 u123 123) u125 125),Z3923⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3946,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1145,Z2059,(R u90 Z3010 90)⟩,⟨⟨Z352,Z4041,Z352,Z352⟩,Z1344,Z2285,Z3327⟩,⟨⟨(R Z614 u80 80),(R Z4119 u43 43),(R Z614 u80 80),(R Z614 u80 80)⟩,(R u90 Z1538 90),(R (R Z2539 u81 81) u114 114),Z3639⟩,⟨(R u16 Z792 16),(R u98 Z1841 98),Z2787,Z3854⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3966,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1185,(R u34 Z2125 34),Z3093⟩,⟨⟨(R u1 Z417 1),Z4060,(R u1 Z417 1),(R u1 Z417 1)⟩,(R (R Z1393 u95 95) u123 123),Z2341,Z3488⟩,⟨⟨Z638,Z4137,Z638,Z638⟩,(R (R (R Z1655 u80 80) u95 95) u128 128),Z2636,Z3706⟩,⟨Z936,Z1900,Z2863,Z3881⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3985,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1228,(R u111 Z2203 111),(R Z3198 u61 61)⟩,⟨⟨(R u90 Z491 90),Z4077,(R u90 Z491 90),(R u90 Z491 90)⟩,(R u90 Z1433 90),Z2377,Z3543⟩,⟨⟨Z704,Z4163,Z704,Z704⟩,(R u98 Z1731 98),Z2678,Z3773⟩,⟨Z1025,(R u98 Z1949 98),Z2914,Z3908⟩⟩,⟨⟨⟨Z316,Z4024,Z316,Z316⟩,Z1274,Z2257,(R u63 Z3266 63)⟩,⟨⟨Z547,Z4100,Z547,Z547⟩,(R (R Z1499 u95 95) u125 125),(R u16 Z2448 16),Z3593⟩,⟨(R (R Z750 u31 31) u47 47),Z1792,(R (R Z2747 u119 119) u125 125),Z3816⟩,⟨(R Z1075 u81 81),Z2019,Z2965,Z3927⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3951,(R u1 Z101 1),(R u1 Z101 1)⟩,(R Z1153 u31 31),(R Z2086 u43 43),(R u63 Z3025 63)⟩,⟨⟨Z385,Z4046,Z385,Z385⟩,Z1355,(R (R Z2300 u47 47) u61 61),Z3337⟩,⟨⟨Z618,(R Z4123 u43 43),Z618,Z618⟩,(R Z1550 u86 86),(R u34 (R u18 Z2561 18) 34),Z3649⟩,⟨(R u16 Z797 16),Z1866,(R (R Z2805 u86 86) u114 114),Z3861⟩⟩,⟨⟨⟨Z176,(R Z3970 u43 43),Z176,Z176⟩,Z1189,(R u98 Z2148 98),Z3112⟩,⟨⟨(R u1 Z426 1),Z4064,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1401,Z2362,Z3495⟩,⟨⟨Z647,Z4143,Z647,Z647⟩,(R u34 (R u1 Z1663 1) 34),(R (R Z2646 u119 119) u123 123),Z3738⟩,⟨Z961,(R u34 Z1911 34),Z2881,Z3885⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3997,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1247,(R u111 Z2214 111),Z3220⟩,⟨⟨Z515,(R Z4081 u43 43),Z515,Z515⟩,Z1452,(R u127 (R u111 Z2411 111) 127),Z3551⟩,⟨⟨Z717,Z4167,Z717,Z717⟩,(R u98 Z1739 98),(R (R Z2696 u84 84) u114 114),Z3789⟩,⟨Z1039,Z1961,(R Z2933 u61 61),Z3914⟩⟩,⟨⟨⟨Z320,Z4029,Z320,Z320⟩,(R u90 (R u82 Z1316 82) 90),Z2262,(R u63 Z3270 63)⟩,⟨⟨Z555,Z4105,Z555,Z555⟩,Z1504,(R u111 Z2462 111),Z3602⟩,⟨(R u16 Z778 16),Z1799,Z2753,Z3827⟩,⟨(R u18 Z1087 18),Z2028,(R Z2989 u26 26),Z3931⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3957,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1161,Z2096,Z3071⟩,⟨⟨Z395,Z4050,Z395,Z395⟩,(R Z1363 u31 31),Z2329,Z3424⟩,⟨⟨Z626,Z4128,Z626,Z626⟩,(R u16 Z1620 16),Z2602,Z3680⟩,⟨(R u18 (R u1 Z840 1) 18),Z1874,(R u63 Z2815 63),Z3868⟩⟩,⟨⟨⟨Z194,Z3975,Z194,Z194⟩,Z1197,(R u98 Z2157 98),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R u65 Z446 65),(R Z4068 u43 43),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1413,Z2367,Z3524⟩,⟨⟨Z654,Z4155,Z654,Z654⟩,(R u98 (R u65 Z1689 65) 98),Z2655,Z3758⟩,⟨(R (R Z966 u81 81) u84 84),(R u34 Z1923 34),Z2898,Z3897⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u86 86),Z4013,(R (R Z296 u66 66) u86 86),(R (R Z296 u66 66) u86 86)⟩,(R Z1259 u26 26),Z2239,(R (R Z3226 u125 125) u128 128)⟩,⟨⟨(R Z534 u43 43),Z4085,(R Z534 u43 43),(R Z534 u43 43)⟩,(R (R Z1469 u31 31) u61 61),(R u127 (R u111 Z2420 111) 127),Z3572⟩,⟨(R Z721 u80 80),Z1765,Z2701,Z3800⟩,⟨Z1048,(R Z1983 u47 47),Z2946,Z3918⟩⟩,⟨⟨⟨Z331,Z4033,Z331,Z331⟩,(R u90 (R u82 Z1325 82) 90),Z2268,(R u63 Z3274 63)⟩,⟨⟨Z564,Z4110,Z564,Z564⟩,Z1516,Z2488,Z3616⟩,⟨(R u16 Z782 16),(R u34 Z1813 34),Z2762,Z3832⟩,⟨Z1129,Z2047,Z2994,Z3936⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
