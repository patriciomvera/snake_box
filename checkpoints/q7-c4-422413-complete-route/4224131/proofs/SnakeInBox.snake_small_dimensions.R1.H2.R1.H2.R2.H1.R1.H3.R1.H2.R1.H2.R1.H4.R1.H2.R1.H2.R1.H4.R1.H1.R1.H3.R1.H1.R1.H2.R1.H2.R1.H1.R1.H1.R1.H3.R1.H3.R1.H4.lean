import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2400952 : Store4 := (node (node (node (node (node (lf 90119) (lf 132504104607913) (lf 12765570287955625000986) (lf 3211625)) (node (lf 14161436819) (lf 136901614297269) (lf 136905372803273) (lf 117658213859356)) (node (lf 1286173) (lf 1679555) (lf 136905641238745) (lf 105565330604086)) (node (lf 100617059377319) (lf 50033618214931) (lf 3359023) (lf 933978))) (node (node (lf 4765048839) (lf 98968060313746) (lf 6376054863) (lf 3506547)) (node (lf 30238650343447) (lf 4094058539) (lf 13429734148748914294828) (lf 113260301500446)) (node (lf 1288081172555055126) (lf 118211393167559) (lf 16443613373) (lf 117660629778496)) (node (lf 11879653543) (lf 16443449557) (lf 3391803) (lf 933994))) (node (node (lf 10403045515) (lf 9002857885867424759956) (lf 860261) (lf 3441023)) (node (lf 100615985488019) (lf 11658630518499183001628) (lf 16175136944) (lf 1597475)) (node (lf 12953329821) (lf 58829979639883) (lf 3449251) (lf 15435874371)) (node (lf 783720904639398026) (lf 119311441748167) (lf 3260741) (lf 783720904639398026))) (node (node (lf 783713206178758790) (lf 1515577) (lf 1044962122311188646) (lf 10201374744)) (node (lf 1269787) (lf 106115557105825) (lf 16712114389) (lf 1335410)) (node (lf 1482921) (lf 1504253957890457670) (lf 3522845) (lf 131955220676686)) (node (lf 166029410254886) (lf 136903762043093) (lf 3539287) (lf 166029410254886)))) (node (node (node (lf 1204359) (lf 1080969475564880040) (lf 51133398294557) (lf 3391851)) (node (lf 29139004497941) (lf 136901614297257) (lf 9150634525732254580904) (lf 126454307012636)) (node (lf 103914386186389) (lf 1876169) (lf 136905574121688) (lf 117659958689846)) (node (lf 127005875364007) (lf 117661972979906) (lf 3506479) (lf 1876074))) (node (node (lf 11208417415) (lf 4094107701) (lf 1802456) (lf 3342709)) (node (lf 47832447000599) (lf 172627352502314) (lf 15906480301) (lf 15369224222)) (node (lf 87971601793174) (lf 127008023109831) (lf 25636634718) (lf 126456722931776)) (node (lf 15637815465) (lf 1761367) (lf 3522875) (lf 16643981426))) (node (node (lf 13624369291) (lf 31339772698647) (lf 1908965) (lf 3309953)) (node (lf 118208171532423) (lf 12953559213) (lf 64329148424243) (lf 14362001443)) (node (lf 352291) (lf 113813212455051) (lf 3383707) (lf 16107044931)) (node (lf 7315234859) (lf 118761685926086) (lf 3211591) (lf 7315234859))) (node (node (lf 1812127763) (lf 35737953558553) (lf 66528037642343) (lf 131951596797976)) (node (lf 50029725442059) (lf 106115489988768) (lf 2039929) (lf 11677491246)) (node (lf 1876149) (lf 13893189774) (lf 3473695) (lf 14362124374)) (node (lf 97318524510351) (lf 136903762043081) (lf 3490139) (lf 97318524510351)))) (node (node (node (lf 1335435) (lf 63225610018867) (lf 1810637) (lf 3342701)) (node (lf 954862087250813074) (lf 136901614280857) (lf 1630362445917470794) (lf 136349911810076)) (node (lf 8117414157133615939724) (lf 1026937276964864194) (lf 1121530463204868280) (lf 126456051843126)) (node (lf 8486285992611741450374) (lf 7852433491) (lf 3359031) (lf 1876082))) (node (node (lf 335897) (lf 12416622771) (lf 14765719712) (lf 3449251)) (node (lf 47832446984199) (lf 1548349) (lf 7584194665) (lf 10604134430)) (node (lf 88521357631641) (lf 8486466154191170060422) (lf 1729453183464243264) (lf 136352327729216)) (node (lf 25841543503883) (lf 48934106488855) (lf 3408193) (lf 25841543503883))) (node (node (lf 112161729912970) (lf 1396146124410372118) (lf 57731273252903) (lf 10939990040)) (node (lf 7895918115861830975622) (lf 1581121) (lf 1666395641519685682) (lf 1876131)) (node (lf 1400995) (lf 630859) (lf 3424531) (lf 16643981379)) (node (lf 12684992683) (lf 118761685827734) (lf 3293521) (lf 12684992683))) (node (node (lf 82814444134824463330082835) (lf 35737953542169) (lf 13282160193960349040680) (lf 10469269532)) (node (lf 6107160603) (lf 680003) (lf 66528305946681) (lf 11677679662)) (node (lf 56628003282983) (lf 925775) (lf 3195173) (lf 131955757547606)) (node (lf 96768768655502) (lf 136903762026649) (lf 3514795) (lf 96768768655502)))) (node (node (node (lf 873787397950750854) (lf 7717969971) (lf 14832738461) (lf 3482023)) (node (lf 17044108140563) (lf 136901614182553) (lf 1941613) (lf 100066161770526)) (node (lf 1288081172555055126) (lf 56630687883271) (lf 1941725) (lf 136351656640566)) (node (lf 3825541159) (lf 14564368595) (lf 3506487) (lf 131956831289446))) (node (node (lf 1197998185629564939) (lf 12416622741) (lf 106994141352965631956762658) (lf 3416479)) (node (lf 100615985504407) (lf 4094074909) (lf 132507057856689) (lf 12214255651)) (node (lf 10805829785) (lf 127557845983430) (lf 3293443) (lf 14362894422)) (node (lf 7181033515) (lf 12617996333166656897094) (lf 3547567) (lf 7181033515))) (node (node (lf 96217938911367) (lf 101167352135846) (lf 1612345298024710182) (lf 13087473688)) (node (lf 119307817394327) (lf 175930450911292) (lf 66528306159669) (lf 1335402)) (node (lf 1384611) (lf 15906611405) (lf 3424537) (lf 13825253454)) (node (lf 15906250925) (lf 48934106603545) (lf 3408215) (lf 15906250925))) (node (node (lf 12013723795) (lf 66524816023577) (lf 132506789404873) (lf 105563585773596)) (node (lf 87421711769747) (lf 1728707) (lf 13872528070710125199416) (lf 11677810734)) (node (lf 56628003266567) (lf 50033618231379) (lf 3326245) (lf 1876058)) (node (lf 106114751783081) (lf 136903761928345) (lf 3424615) (lf 106114751783081))))) (node (node (node (node (lf 155655) (lf 864788446912544936) (lf 12765570287955624935450) (lf 3228009)) (node (lf 7748434236364146507923) (lf 106115288719529) (lf 136905372803241) (lf 10469720092)) (node (lf 1279072873654468628) (lf 1745091) (lf 136905641238713) (lf 12214362166)) (node (lf 127005338443943) (lf 63228026183699) (lf 3408175) (lf 16643981402))) (node (node (lf 10134610055) (lf 1482805) (lf 6376054815) (lf 3178869)) (node (lf 47830836387863) (lf 4094058523) (lf 16175177933) (lf 117658348077086)) (node (lf 88521357615247) (lf 127007486189767) (lf 16443482301) (lf 12885639232)) (node (lf 12416524455) (lf 14564368533) (lf 3440955) (lf 16643981418))) (node (node (lf 11476787339) (lf 1499191) (lf 893029) (lf 3473791)) (node (lf 118208171532435) (lf 106115557138589) (lf 132506990739632) (lf 1597603)) (node (lf 12953329817) (lf 50033081278475) (lf 3482023) (lf 15436636262)) (node (lf 94569476931722) (lf 119311441748119) (lf 3293509) (lf 94569476931722))) (node (node (lf 927828394254614662) (lf 35737953558581) (lf 127558852591782) (lf 15369175064)) (node (lf 2080612379) (lf 106115288670369) (lf 16712114357) (lf 16643981347)) (node (lf 1876137) (lf 113813078204559) (lf 3359007) (lf 13825359950)) (node (lf 20267261994) (lf 14564384969) (lf 3391835) (lf 20267261994)))) (node (node (node (lf 1335431) (lf 1080969475564863656) (lf 51133398229021) (lf 3457387)) (node (lf 46731190542357) (lf 136901614297241) (lf 9150666052578913616040) (lf 10469851164)) (node (lf 121508719730837) (lf 1745101) (lf 136905574121656) (lf 12214550582)) (node (lf 127005338427527) (lf 963886882651390098) (lf 3522863) (lf 16107044965))) (node (node (lf 13355901063) (lf 7852204085) (lf 14765719712) (lf 3252619)) (node (lf 47832446984211) (lf 172627352502298) (lf 1080994217999302828) (lf 126454441230366)) (node (lf 87971601793166) (lf 118211393151111) (lf 8658034801) (lf 12885770304)) (node (lf 15637881001) (lf 48934106587207) (lf 3244349) (lf 15637881001))) (node (node (lf 13624500363) (lf 1396146674501828646) (lf 1941733) (lf 85772107743256)) (node (lf 118209782210711) (lf 12953559197) (lf 63228563054643) (lf 14362632278)) (node (lf 417827) (lf 112163810721930) (lf 3391755) (lf 16107724912)) (node (lf 7315365933) (lf 972895731106496662) (lf 3440975) (lf 7315365933))) (node (node (lf 3422740499) (lf 66524816023607) (lf 62129454243881) (lf 10201481240)) (node (lf 6107144219) (lf 106115221553312) (lf 70926621122665) (lf 13087653934)) (node (lf 1026919682631073954) (lf 13893157006) (lf 3490079) (lf 15369683030)) (node (lf 97318524477583) (lf 136903762043033) (lf 3539291) (lf 97318524477583)))) (node (node (node (lf 1597579) (lf 3557187603) (lf 14832738461) (lf 3285391)) (node (lf 954862087519248530) (lf 106115288604825) (lf 1630362445917470762) (lf 10603487262)) (node (lf 8117414157133615890572) (lf 1630279) (lf 2007277) (lf 12214681654)) (node (lf 8486322021408760414342) (lf 5704933397) (lf 3408183) (lf 16643981413))) (node (node (lf 1138699) (lf 12685058227) (lf 1859683) (lf 3539321)) (node (lf 87421443301523) (lf 4362575925) (lf 8657969261) (lf 136350046027806)) (node (lf 106113677910173) (lf 14564270279) (lf 3162371) (lf 13825065027)) (node (lf 58827026571307) (lf 52232641470487) (lf 3440961) (lf 58827026571307))) (node (node (lf 96217938911371) (lf 101717107859607) (lf 1612345848116297798) (lf 95667712540696)) (node (lf 7896026202252887867526) (lf 175926223011896) (lf 1666395090623021106) (lf 15435874339)) (node (lf 1466531) (lf 893005) (lf 3178773) (lf 16644595832)) (node (lf 15906218155) (lf 118211594469526) (lf 3162451) (lf 15906218155))) (node (node (lf 10134659219) (lf 66524816023605) (lf 13282196222757368004648) (lf 10940022812)) (node (lf 6107127827) (lf 811075) (lf 70926621024313) (lf 11677769774)) (node (lf 56628540153895) (lf 925773) (lf 3227941) (lf 14362230870)) (node (lf 96218677297294) (lf 16711885001) (lf 3162467) (lf 96218677297294)))) (node (node (node (lf 319495) (lf 7717937171) (lf 6376087639) (lf 3391859)) (node (lf 30238247673875) (lf 7084382990303170461848) (lf 62129722712141) (lf 105563719991326)) (node (lf 1288081172555055126) (lf 12027664488512300269574) (lf 1941693) (lf 12885450816)) (node (lf 7046766631) (lf 14832804051) (lf 3522871) (lf 15435972710))) (node (node (lf 9597722763) (lf 16443187381) (lf 125359560868002) (lf 3359103)) (node (lf 118208171548823) (lf 4094009373) (lf 16175169768) (lf 12215148598)) (node (lf 12953329823) (lf 1663051) (lf 3326211) (lf 737347)) (node (lf 58827026554891) (lf 12617996333166656897046) (lf 3178821) (lf 58827026554891))) (node (node (lf 113810124955783) (lf 101167352135830) (lf 128108608413863) (lf 113259898847256)) (node (lf 828750302635278484) (lf 175930450911288) (lf 66528305913909) (lf 16107044899)) (node (lf 1417379) (lf 1062970472097464460) (lf 3522841) (lf 15369617486)) (node (lf 15906349229) (lf 66526426882073) (lf 3424599) (lf 15906349229))) (node (node (lf 14161207443) (lf 66524279021593) (lf 132506789404841) (lf 10469531676)) (node (lf 87421711769739) (lf 1859779) (lf 13872528070710125068344) (lf 131953073193006)) (node (lf 56628540137479) (lf 63227757764691) (lf 3162407) (lf 15435874394)) (node (lf 132503030849705) (lf 9150562459341049888920) (lf 3457383) (lf 132503030849705))))) (node (node (node (node (lf 9518817198302440800262) (lf 1080961229026328744) (lf 12765570287405265141786) (lf 3342697)) (node (lf 15944596496403) (lf 106115288719513) (lf 136904835670185) (lf 10469810204)) (node (lf 1279072875734867994) (lf 1679561) (lf 136905641107641) (lf 13087719478)) (node (lf 127005875314855) (lf 102157552558725185994768402) (lf 3440943) (lf 15436914790))) (node (node (lf 11208351879) (lf 4094074931) (lf 6375989279) (lf 3277173)) (node (lf 30238247673863) (lf 4093992987) (lf 16175177901) (lf 10603937822)) (node (lf 88521357582479) (lf 113812943986823) (lf 134156258083004) (lf 12885729344)) (node (lf 15637749927) (lf 16443482325) (lf 3473723) (lf 16107061360))) (node (node (lf 13624270987) (lf 31339772796967) (lf 958565) (lf 3506559)) (node (lf 118209782145171) (lf 12953559221) (lf 64329148555347) (lf 13825064995)) (node (lf 864779649745649816) (lf 58829174300683) (lf 3514795) (lf 868419)) (node (lf 1417261) (lf 119311441649815) (lf 3342661) (lf 1417261))) (node (node (lf 927837190347636870) (lf 31339772813337) (lf 127008761233574) (lf 126454038577176)) (node (lf 50029859676187) (lf 106115490054320) (lf 16443416757) (lf 16644333688)) (node (lf 1482925) (lf 13893189830) (lf 3408159) (lf 136353267253326)) (node (lf 20267261990) (lf 16711885015) (lf 3440987) (lf 20267261990)))) (node (node (node (lf 1597575) (lf 1466419) (lf 1567303803253391388) (lf 3539307)) (node (lf 10182981059645553156114) (lf 106115288703129) (lf 59930565173291) (lf 131951865233436)) (node (lf 6936696433977169445004) (lf 1876173) (lf 136905573990584) (lf 12214640694)) (node (lf 127005875298439) (lf 116562394103954) (lf 3162419) (lf 16108003440))) (node (node (lf 13356032135) (lf 7852236853) (lf 1802400) (lf 3375481)) (node (lf 30238650327047) (lf 172627352436762) (lf 1974385) (lf 10604068894)) (node (lf 87971601760398) (lf 7896134315035445444742) (lf 8658034753) (lf 131954281152576)) (node (lf 1400875) (lf 48934106587159) (lf 3350935) (lf 1400875))) (node (node (lf 7453250302387237781643) (lf 1396146674501828630) (lf 2007269) (lf 86871619387416)) (node (lf 118209782145159) (lf 12685058205) (lf 1666395641519816786) (lf 737315)) (node (lf 811043) (lf 113263322349706) (lf 3457291) (lf 933955)) (node (lf 1351139265865949226) (lf 118761685926038) (lf 3457359) (lf 1351139265865949226))) (node (node (lf 5570224147) (lf 31339772715033) (lf 66527500754985) (lf 136349643374616)) (node (lf 2080595987) (lf 581699) (lf 70926621122617) (lf 113261375242286)) (node (lf 1368103) (lf 113813011087502) (lf 3522847) (lf 126458199326806)) (node (lf 96768768688294) (lf 16711885013) (lf 3244381) (lf 96768768688294)))) (node (node (node (lf 1335443) (lf 7717953587) (lf 1810589) (lf 3375473)) (node (lf 954862087519273109) (lf 136902151184553) (lf 1630362445917274154) (lf 10940039198)) (node (lf 1302559) (lf 56630687948871) (lf 2007261) (lf 131953610063926)) (node (lf 8486322024707295297670) (lf 7852466261) (lf 3424567) (lf 16644874360))) (node (node (lf 2885902347) (lf 16443154611) (lf 63229100089443) (lf 3187075)) (node (lf 100615582834835) (lf 4362575917) (lf 8657969257) (lf 11677319203)) (node (lf 10805829789) (lf 15638012103) (lf 3187075) (lf 13826023502)) (node (lf 7181017131) (lf 47834326425623) (lf 3473729) (lf 7181017131))) (node (node (lf 113810124955787) (lf 100617327796375) (lf 1612345848116297766) (lf 100065759117336)) (node (lf 7896026205551422750854) (lf 1441222253865304120) (lf 2007157) (lf 15436374118)) (node (lf 1859747) (lf 14832738507) (lf 3277077) (lf 117661569302606)) (node (lf 12685025453) (lf 1777753) (lf 3277139) (lf 12685025453))) (node (node (lf 10403094675) (lf 35737953443865) (lf 13282196226605860028456) (lf 95667980976156)) (node (lf 6107127819) (lf 1630403) (lf 66527500640313) (lf 15369355310)) (node (lf 30239724199943) (lf 184725470298188) (lf 3260709) (lf 136353804124246)) (node (lf 106114751783085) (lf 14564270233) (lf 3359079) (lf 106114751783085)))) (node (node (node (lf 581639) (lf 92487031301390908245950482) (lf 6376087631) (lf 3424627)) (node (lf 47830433718291) (lf 9150418326558640242840) (lf 62129722712109) (lf 10603749406)) (node (lf 157236471259162) (lf 12027736546106338197510) (lf 1810621) (lf 13087801408)) (node (lf 7046897705) (lf 16443416787) (lf 3211577) (lf 136354877866086))) (node (node (lf 10403029131) (lf 12685058197) (lf 1876069) (lf 3383707)) (node (lf 100615582834823) (lf 35738221977629) (lf 132506990739632) (lf 12885426211)) (node (lf 106113677893785) (lf 50033081294923) (lf 3350935) (lf 1597530)) (node (lf 7181000715) (lf 12617996333166656798742) (lf 3195205) (lf 7181000715))) (node (node (lf 113811198697607) (lf 101167352037526) (lf 127558852821190) (lf 117657945423896)) (node (lf 972878685320454294) (lf 1441222253865304120) (lf 13724904574675183108148) (lf 16107462768)) (node (lf 1482915) (lf 1695823) (lf 3162395) (lf 126457662455886)) (node (lf 8707709976289488486540) (lf 66526426865689) (lf 3473751) (lf 8707709976289488486540))) (node (node (lf 12013756563) (lf 94300641436780481642561560) (lf 136904835915977) (lf 13087506460)) (node (lf 85772310036618) (lf 1459221260487196738) (lf 13872496542763149099064) (lf 11677876270)) (node (lf 88858040197222780681601030) (lf 63228026200147) (lf 3211559) (lf 868442)) (node (lf 132504104607919) (lf 50033349713947) (lf 3506535) (lf 132504104607919))))) (node (node (node (node (lf 1138823) (lf 1080969475564880044) (lf 1810525) (lf 3359083)) (node (lf 46732801122323) (lf 136902151184567) (lf 8855486620552901755048) (lf 15369207836)) (node (lf 1279072875734867988) (lf 1745097) (lf 136904835801273) (lf 113261912113206)) (node (lf 100617059360903) (lf 118211795902611) (lf 3457327) (lf 868453))) (node (node (lf 13355835527) (lf 3557187605) (lf 14832836769) (lf 3309941)) (node (lf 47830433718279) (lf 3422904347) (lf 132507057627309) (lf 10604027934)) (node (lf 720663361889681550) (lf 127008023060679) (lf 1056863) (lf 15369502784)) (node (lf 12416589993) (lf 14832803989) (lf 3506491) (lf 136355548954736))) (node (node (lf 11476885643) (lf 31339772796951) (lf 1876195) (lf 3539327)) (node (lf 100615985488007) (lf 106115557073053) (lf 64329148555315) (lf 13825761358)) (node (lf 319523) (lf 58829979607051) (lf 3547567) (lf 1597546)) (node (lf 4094009387) (lf 118211661586583) (lf 3162439) (lf 4094009387))) (node (node (lf 1204243) (lf 35737953558569) (lf 1908841) (lf 10201415704)) (node (lf 50029725442067) (lf 106115490054304) (lf 1117027413064843444) (lf 105564793733166)) (node (lf 1876141) (lf 113813011087502) (lf 3440927) (lf 14362034262)) (node (lf 166029410254886) (lf 14564384921) (lf 3473755) (lf 166029410254886)))) (node (node (node (lf 1204363) (lf 3691421747) (lf 1810645) (lf 3244397)) (node (lf 99516339658901) (lf 136902151184565) (lf 58830516477995) (lf 10469916700)) (node (lf 8117414157133615939732) (lf 1876181) (lf 136904768684216) (lf 15369420854)) (node (lf 6715398561535624495238) (lf 6241820755) (lf 3391797) (lf 933989))) (node (node (lf 204807) (lf 93091568025198314593337364) (lf 1769632) (lf 3424633)) (node (lf 47832447049751) (lf 172626681348122) (lf 70926084186217) (lf 131951999451166)) (node (lf 87421510402190) (lf 8486430125394151096454) (lf 8657969217) (lf 12885835840)) (node (lf 3154485291) (lf 52232775721031) (lf 3375425) (lf 3154485291))) (node (node (lf 94568470126730) (lf 1396146674501730326) (lf 1892455) (lf 10200834072)) (node (lf 6715326495144419672198) (lf 12684992669) (lf 1666395641519816754) (lf 1335386)) (node (lf 1368227) (lf 1679437) (lf 3391763) (lf 1597554)) (node (lf 11879686315) (lf 972895731106496662) (lf 3490127) (lf 11879686315))) (node (node (lf 5570453523) (lf 66524279136281) (lf 66528037642281) (lf 86871887822876)) (node (lf 2080595979) (lf 614467) (lf 66528306077753) (lf 117659421818926)) (node (lf 30239724216359) (lf 647245) (lf 3178789) (lf 14362165334)) (node (lf 96768768688270) (lf 14564368537) (lf 3318163) (lf 96768768688270)))) (node (node (node (lf 1597587) (lf 3691405331) (lf 14832803997) (lf 3457393)) (node (lf 1237015) (lf 136902151184537) (lf 1630361895557480490) (lf 95668115193886)) (node (lf 157232243359766) (lf 47834057990151) (lf 2007229) (lf 12214747190)) (node (lf 1384489) (lf 102762974726248130400632852) (lf 3473719) (lf 15435907174))) (node (node (lf 5033517067) (lf 12685090997) (lf 106993846205060452603936802) (lf 3219847)) (node (lf 87421443301511) (lf 4362575901) (lf 1657395039200706664) (lf 11678277678)) (node (lf 106113677910169) (lf 15638143177) (lf 3195139) (lf 14362001475)) (node (lf 3154468875) (lf 52232641372183) (lf 3522881) (lf 3154468875))) (node (node (lf 113811198697611) (lf 828762948696850582) (lf 1612345848116068390) (lf 105563317338136)) (node (lf 10330573028832560988180) (lf 1441222253865304120) (lf 66528306159701) (lf 868387)) (node (lf 10773348927599370633250) (lf 15906480331) (lf 3293461) (lf 13825163342)) (node (lf 11879686285) (lf 66526426882133) (lf 3391829) (lf 11879686285))) (node (node (lf 10403111059) (lf 66524816023593) (lf 136905372803303) (lf 100066027552796)) (node (lf 85232590831888008332066826) (lf 1663171) (lf 13872528070710125199448) (lf 126455514972206)) (node (lf 56628540203047) (lf 1728595) (lf 3309861) (lf 827482)) (node (lf 132503030849709) (lf 16711884953) (lf 3408231) (lf 132503030849709)))) (node (node (node (lf 2617434119) (lf 100617462112403) (lf 6376087583) (lf 3473779)) (node (lf 17044108140551) (lf 9150449853405299277976) (lf 13429720636300764741676) (lf 13087522846)) (node (lf 157236471259158) (lf 12027736550504384708614) (lf 16443613405) (lf 113262583201856)) (node (lf 860201) (lf 14832836821) (lf 3359035) (lf 16107044970))) (node (node (lf 13624254603) (lf 16443220149) (lf 827491) (lf 3408255)) (node (lf 118209782161559) (lf 35738221912093) (lf 16175169712) (lf 12886237248)) (node (lf 10805813401) (lf 58829979623499) (lf 3416479) (lf 1876163)) (node (lf 96218878664843) (lf 12617996332616565440534) (lf 3227973) (lf 96218878664843))) (node (node (lf 113811198828687) (lf 100617260679318) (lf 127558852821158) (lf 10201284632)) (node (lf 972878685320454292) (lf 106115557171361) (lf 13724918087123332661300) (lf 933923)) (node (lf 1417385) (lf 5302214727) (lf 3391773) (lf 13825294414)) (node (lf 1433647) (lf 14564384981) (lf 3490135) (lf 1433647))) (node (node (lf 14161240211) (lf 106115288719541) (lf 136904835915945) (lf 113260167282716)) (node (lf 86871821664394) (lf 1646787) (lf 13872528070709319761976) (lf 136351119769646)) (node (lf 88859811084653856798556166) (lf 63228026216531) (lf 3391789) (lf 16107044954)) (node (lf 132504104607917) (lf 12765570287955625001034) (lf 3539303) (lf 132504104607917))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1eae17682f308a5 0x1eb60a3814d08a9 0x158a2fac63d0be9 0x18c42c245638c7a) (w 0xda23d8c5f90f5f 0x18f42d747b38086 0x16de2a385b68f6b 0x16cc317c6310c5d)) (q (w 0x1ee6011836a8f6f 0x13da3ddc63d0b01 0x3c43bd47bd88d2 0x152431d85288f7f) (w 0x1f0e31e862c8f83 0x18b23e2c63d0c75 0x1ef422987c78bea 0x18f42cf47c988d2))) (q (q (w 0x1f362a185fa8f97 0x1f1431647cf88b2 0x1f463de85290f8b 0x16422c0c7b50b01) (w 0xf1c1b247c38f86 0x1f5618983648fa7 0xd923ebc26104b5 0x69424547d98652)) (q (w 0xc441a480188fb7 0xdaa3eec3210656 0x1041b447df808a 0x1f8e2a3856c8fc3) (w 0x127c2b9862b0c1d 0x1f960bb81e0893f 0xdaa3f3c7bb0c29 0x191429447e9804a)))) (q (q (q (w 0x14a42a386468fd7 0x18642b4456d8ada 0xadc34647ed8b0e 0x1fc6189836a8fdf) (w 0x1fce16b82b70d05 0x96a3fac17703c9 0x5b412f47f7812e 0x1fee02f81f08ff3)) (q (w 0x78a3fec0f10239 0x200634b87ff8372 0x8742b786350b19 0x32c097421d82ae) (w 0x200e135824a8b1b 0x201619a845b0911 0x16ba403c34906c9 0xb5c15488098f96))) (q (q (w 0x203609d812c9017 0x117a407c1430859 0x1ca423b88118312 0x1cc439686e70e02) (w 0x20561fa842e9027 0x4aa40bc0bb0259 0x1b2c00c481980be 0x2076029881b8e72)) (q (w 0x14422e6c6190b99 0x1e5414b881f87ee 0xbaa410c449089a 0x17c42e748238402) (w 0x15062a085948b9f 0x169a412c41b0d49 0x18e42d048278a8a 0x17a2415c5651053))))) (q (q (q (q (w 0x1b3c00c4827904e 0x1afc00c46cf8e7a 0x14f42e2482d8e3a 0x14a2417c57905fa) (w 0x104421646418c82 0xfd41f783111063 0x103c1884833885e 0x1ab241bc411106b)) (q (w 0x86434c48398372 0x1bc402f87569077 0x10742108766907b 0x1dac39c8832907f) (w 0x150c2c348418836 0x16d4422c1e51087 0x1c2420d870a908f 0x1dac20d87789093))) (q (q (w 0xc4436880189097 0x213631e85908da3 0x16ba427c7b709f5 0x214e1278851909a) (w 0x93c42ac5450b31 0x18c42ed48578ad6 0xef442dc56710b3 0x217e2a0856690bb)) (q (w 0x1aee38286bb0031 0x161c430c6190c85 0x218e0f285878a52 0x219614280b901b5) (w 0x7942c5c5470b15 0x21a60fa82e890cf 0x9ac3ba486b8592 0x97a436c7210e12)))) (q (q (q (w 0x15142b5486f8312 0x167431b857090e3 0x17c0f7459d82ae 0x21d642e811890e7) (w 0x15ac0f285450b11 0x1dac365816a8a8b 0x21de2dd82fc8d97 0x14f60ab853d0af1)) (q (w 0x4a22bcc0530255 0x15441648798166 0x53c0a9825e90f7 0x21ee43d871e90fb) (w 0x21fe17a82f907a5 0x4ba16ec85305b9 0x7f4172488180be 0x127e24f81569107))) (q (q (w 0x178a442c8290b25 0x22262ec88878c72 0x1aca445c85f022d 0x10a2446c69b0a5a) (w 0x143c240888f906e 0x224e194836a9123 0x1dd244ac7e3022d 0x14bc39848978a5a)) (q (w 0x20dc21648998a56 0x22762e685689137 0x1a9244fc4a3097d 0x118a450c6b106fe) (w 0x1772451c18308f6 0x229e22b88a58f9a 0x7942cac7af0b29 0x6a40b547af849e)))))) (q (q (q (q (q (w 0x754286850f047e 0xb240ff82e89153 0x53c0a982589157 0x13a41fb88211152) (w 0xa140a182e705d6 0xe9c08580929153 0x114030410b847a 0xcc2456c36b06ca)) (q (w 0xd5418848af85ea 0x22c6216836505ee 0x42a42ec85d023d 0x37c06e842b00e6) (w 0x1d4084809280e7 0x1cc09483a3047a 0x50c17380b910ca 0x20943514073850a))) (q (q (w 0x108c20f87668127 0xd241b440938126 0x4260c481f281bb 0xdac1b483310096) (w 0xdfc3bd410b80ae 0x18ea412c79b047b 0x18ee29482d90f6a 0x1a3a3dac2b70d11)) (q (w 0xdfc3974865856e 0xbec23248b38e46 0x74c0f648b585ea 0x1e0a45bc1f7097e) (w 0x115a45cc6b3083e 0x1bac00c48bb88d2 0x21f400c46b78d6e 0x1b1c00c487d90fe)))) (q (q (q (w 0x10d435646c78e6a 0x47a45fc6b1117b 0xf32460c1e50fda 0x53c0c84387870e) (w 0x231611a82209187 0x231e0c081f903e1 0x232635580e30d11 0x15ac322c5f10c89)) (q (w 0x23362b6811e9197 0x233e224844d0a15 0x185a468c3370981 0x18f430346178a86) (w 0x57c0b2829c8c0f 0x15242d782da8c7b 0x1f9e3f384b691a7 0x168c30ec6310c39))) (q (q (w 0x235e29382da91ab 0x4a246cc32b06d5 0x69c10148db8262 0xbd417c83ca91bb) (w 0xbd417b83648797 0x1c2c0bb877a91bf 0x238e31c859291c3 0x62472c62d09fd)) (q (w 0xdaa064c0c90186 0x16bc16b48e78056 0x23ae40482aa91d3 0x165412548ed85ae) (w 0x16540f348ef83ce 0x8640dc88ee91e3 0x23ce31a853291df 0x23d60ab80050ade))))) (q (q (q (q (w 0x13ea0ddc1b30376 0x18e430d48f789ae 0x23ee0dc81e691f3 0x17da47ec4990975) (w 0x45a47fc61b0c72 0x160416c490190e2 0x14cc002490383c6 0xb41b545338a6a)) (q (w 0x15242d788d68a6b 0x73c0e149058b22 0x242631c8582920f 0x234c2c8490b8b42) (w 0x9a4135866c8b23 0x243640482ac91a7 0x93a487c1b90dfd 0x864157491182ee))) (q (q (w 0x151e2a385a89227 0xda22d4c097025d 0x150c2cb491580be 0x167c0d682ac8a87) (w 0xb6a2cbc54903e6 0x11a427f491784d6 0x5b40d681f29233 0x149c15b88ec9237)) (q (w 0x2216442824a91db 0x1a6a48ec21911d9 0x864269491f84d6 0x11c021812a9243) (w 0x24961d084e69247 0x214616b88510499 0x9bc050888b0499 0x23be0bb88ee924f)))) (q (q (q (w 0x182a30dc9090c35 0x24ae2d289298c32 0x7ba496c913092e 0x150c2fd492f8342) (w 0x24c610c82aa8a87 0x1822499c1b90929 0x164e2c989358c72 0x24ae156892b0925)) (q (w 0x12ea49bc28305c9 0x2424304493988f2 0x242624b81e30c13 0x114a2e9c6350ba5) (w 0x160c0f1493b88ce 0x4ec094453f8a7e 0x24fe1ed84fe927b 0x1cc248cc5271231))) (q (q (w 0xa4097494184de 0x106c391494380b6 0xf7c18849458e42 0x251e1e983cd0642) (w 0x1a6c4a4c41f0e45 0x252a4a6c12f1297 0x1074391494f8196 0xf4a4a9c71f12a3)) (q (w 0x1f4040894d06c6 0xf8c19083d092ab 0xe641cd842892af 0x255c4a3831112b3) (w 0x257611d852492b7 0x96c0d1829f046e 0x641f383e512aa 0xd541ab83490852))))))) (q (q (q (q (q (q (w 0x1afc393871d12b6 0x253e4a28953129e 0x1c7c4a7802d0fd1 0x941b387e992a2) (w 0xdc4396494f805a 0x253e4a7895292bf 0x7922fcc6310bf1 0xd6c23484990fce)) (q (w 0x694260804f0e5a 0x1b9c461815f0342 0x15402f8135084e 0x5b4293812f0252) (w 0x1c9c4a3894f0fd2 0xf4c19487290e3a 0xf9439889510e3e 0x1f9e4a280cb079a))) (q (q (w 0x258646181a304b5 0x1c7c43d805f00fa 0xca43f383690196 0x1c7c4a787e907a6) (w 0x1f9e4a280cb12a2 0x21ec38f87e906d1 0x25444a787e700fe 0x68c3ec819092c7)) (q (w 0x21ec02f808104b6 0x32c3f38963025e 0x253c3f489450d7e 0x10b20c8c9510e3e) (w 0x6444a547e7828a 0x1fa61cf83108323 0x1f6448a805b0329 0x107c38f869b06d2)))) (q (q (q (w 0x251435f8723083a 0x16c43d494b8322 0x12c0e1487b8e3e 0x6844a586bf03de) (w 0xca40ca819302be 0xb40c889450d7e 0xd8c4a9494f92a6 0x11724a5c94b129e)) (q (w 0x17c0c781a50876 0x107420f871f0d36 0x252c0c887270e46 0x254a4a7c71d0d7e) (w 0x6544a4869b00be 0x6460c886bf129e 0x1c8c20e836b0e3d 0x82a0c8c1911296))) (q (q (w 0x252c1b5419582ca 0x6464a98191004a 0x12224a4c1f30dcd 0x252e25d84bf0352) (w 0x106c03f83d30e41 0x253e024872301fa 0x1c0439784351259 0x1c84194872904be)) (q (w 0x1c8c07e841b00fa 0x124070833b0322 0x1c74395894f069a 0xf8c188492d8092) (w 0x6e44a4494f87be 0x1cac0c8892d035a 0x9bc12e8700925b 0xcac1e9494984c2))))) (q (q (q (q (w 0x258e09a842c92a3 0xd2c20f83550d36 0x24b4024871d0e46 0x25961f98310925b) (w 0x1ca2496c92d1299 0x10ec380846511de 0x25544a4825f0e5e 0x4e41f286570e62)) (q (w 0xd5445884290e56 0x1c9c38e83050616 0x1c841b181910d7e 0x1b9c1ae887b0836) (w 0x24b420f869b00be 0x238e47185e29163 0x106c39088b112b5 0x22c6393871d0e46))) (q (q (w 0x97a29fc53f0b41 0x57c14f45a1841a 0x22c64588952925b 0x24644a6c7c708a9) (w 0x1cb4316891892a7 0x6ac2cf84c10a92 0x83414f82af034e 0x1c0412f825d043e)) (q (w 0x1cac07581b911de 0x2454373887b0e5e 0x1f64394841f0d36 0x106c390841d0e3e) (w 0x1cc44a486791162 0xf941b481910cae 0x10a409a813907aa 0x1c7c20f869b085a)))) (q (q (q (w 0x1c8c20d8721083a 0x1c9c41b45499162 0x1c842a489570e3a 0x1c8c20e871f0836) (w 0x8240af82068a93 0x1ca421a872a840f 0x167e4a784288413 0x9bc12781b911e1)) (q (w 0x22c60bb8549012e 0x98422b8543049d 0x1cc4284850d08ce 0xe9437381771162) (w 0x12c3ee81f30e56 0x1c0404b819106d2 0x21ec05d86570196 0x152435f80c90186))) (q (q (w 0x1ca4189841f0d36 0x1c9c20e871f0652 0xdac39184290e3a 0x30c20e887b0e3e) (w 0x1524391841f0d36 0x253c1a483668323 0x1c7c3938191078a 0x21ec35f871d0192)) (q (w 0x107c34d80c3083a 0x121a064c5490e46 0x646284850d0356 0x25122a1c9290929) (w 0xbd41b240c98192 0x1afe42181e28a93 0x206a3eec05f06d9 0x97a43dc6cf0836)))))) (q (q (q (q (q (w 0x4a403e88b192c2 0x194400c48f18182 0xf9421746518cb2 0x1d6c20e8778928b) (w 0xbac11b82e89293 0x1447985ba92ab 0x21401785bb85fa 0x23d2479c0d70116)) (q (w 0x1e0a107c20f042e 0x6210bc765083a 0x1074363415982b2 0x1074383495b8d9e) (w 0x107432f49618e16 0x4ec21649678cb6 0x25ae1fd842e92d3 0x1d524b6c3050616))) (q (q (w 0x25be41f87570836 0x244a4b8c4670a15 0x1dc40649139216 0xdcc47949738256) (w 0x20be417815692eb 0x25de3b380eb0d01 0x25e63b6841b0ef5 0x25ee377841b0de1)) (q (w 0x25f632e841b0cbd 0x25fe3b8841b0efd 0x1bea4c0c3330659 0x2616376898386e2) (w 0x46a475c8eb05b1 0x96a4c3c4230146 0x18e42b24989843e 0x14a43e284fa9317)))) (q (q (q (w 0x2636443863e8f8b 0x9324c7c52907fe 0xdfc10c840111c6 0xcf41a185ba91c7) (w 0x20ae41582ac867b 0xf324c8c0e3130e 0x217c08f499387ca 0x213c16b4995849a)) (q (w 0xa9c269484f8a5a 0x11dc26042a7892e 0x2666078811a932f 0x16ea2f1c98b0bc5) (w 0xc424c5c38106f2 0xb6a4cdc3f507de 0xfb44b2499d84f2 0xd04072840292cb))) (q (q (w 0x182c30c85e6933f 0xd04305c49707fe 0x268e071811a9343 0x7ca4d2c32907a5) (w 0x94456492f925e 0x1243f049a786d6 0x14a4465811c8fc3 0x215642a85de9197)) (q (w 0x172c1b049a9849a 0x9322e5c5db0c62 0x26ae08d85db90be 0x26b61dd885b023d) (w 0x4824d7c0af10e9 0x117a090c5f10ad6 0xbf22b5c18508f6 0x68446145c58b8a))))) (q (q (q (q (w 0x14a432285de9363 0x18fe31f85288c8b 0x17ee29488610bf5 0x177a430c1431065) (w 0xe9421449b38be2 0x26de09c842e936b 0xabc4dcc5470c8d 0x16e42cd49bb8a52)) (q (w 0x14a412686470b37 0x26fe4ce86e6937b 0x27061e4802b0799 0x270e1b4802706c9) (w 0x10a24e2c14305cd 0x80417249c787aa 0x270419783c89393 0xd944e183309397))) (q (q (w 0x27361f281908663 0x230a4e7c3e50851 0x274612c825b0052 0x10a24e9c0af0235) (w 0x4ec34b435986b2 0x275e234845293ab 0x96a4ecc8590775 0x68c28749db80f6)) (q (w 0x117a4eec47f08be 0x16fc17e49df830a 0x117c016832c8b7f 0x1f6c23249e188ba) (w 0x11dc28447db88ba 0x27960d2848693c7 0x100a05ec0bd04b5 0x170c17e49e781e2)))) (q (q (q (w 0x27a609d842e8b87 0x114c22c819b08e9 0x17a62f885e88337 0x24ea4dcc9b90a51) (w 0x177c2f884bb0bfa 0x17c64dc82aa8bbf 0x10ba49dc2b105c9 0x263420049b987aa)) (q (w 0xe7c217498d8a52 0xca41e4439f885a 0x27b623b84ba93d7 0x14324f7c0e50239) (w 0x54c11049f1850e 0x63e0a7818e8443 0x139a1c5c2f90715 0x55421d44e7889a))) (q (q (w 0xcb617a832c8877 0x7021c6c2f90719 0x5440e141c182a2 0xe2617c83888387) (w 0x20120c9c14f0325 0xbd419748058892 0xd2e17b834a865f 0xd32255c44b0955)) (q (w 0x1124243434d85ee 0x122e224848a890f 0x2312244c4490911 0x113449248c582a6) (w 0x241e0a88906924b 0x1ef24c0c2f51301 0x110423847bd8a56 0x137622284dc88e3)))))))) (q (q (q (q (q (q (q (w 0x11ca18fc2ed063d 0x110423a44738882 0x137e22284de88eb 0x12820bec14702f9) (w 0xbc41c244a18886 0x5fe0a3817e870b 0xc6a18ec2ed0639 0x53421c431b85da)) (q (w 0x10de0a684368873 0x1f224ccc41f1331 0x52c10e47c98a56 0x42e009810a843b) (w 0x6ea4a3c87f128d 0xbbc19e41bb8292 0x262e178898a867b 0x12448c8cf1121))) (q (q (w 0x14ec00245398a72 0x1629b80048a77 0xe229bc54d0071 0x153c03840398a96) (w 0x1c62a880708a97 0x55a2a6c56f02ad 0x15cc0ab454f8ae2 0x15be2ba81568aa3)) (q (w 0x7320abc57702ad 0x163c11741cd8afe 0x15c62de82fc845f 0xe5a17ec5c105f9) (w 0x191c29443978bae 0x14a632185288ae7 0x157a298c6490a61 0x18e401c455f8c72)))) (q (q (q (w 0x152e31c854a8073 0x8ba0e6c6390399 0x18e41cb422f8c72 0x15663188558872f) (w 0x14da038c63100e1 0x16e42ad45378c32 0x15862dc85608ab7 0x171a2bac6350be5)) (q (w 0x18d42ae45778c6a 0x15ee31a857a8abb 0x153a002c6370009 0x18dc2b8454f8c6e) (w 0x15fe31586028ae3 0x16fa2a8c62b0aa1 0x184c2b7458f8c56 0xbf630982fc8adf))) (q (q (w 0x17422abc5ef0aad 0x17bc29c45b98bde 0x16f62f785c28a73 0x6229dc5ad0a75) (w 0x57400c414f829e 0x5560aa801882bb 0x620a8c1510031 0x56c00c415382a6)) (q (w 0x16b634a801882b7 0x622dfc6d50031 0x1b7400c45c18dc2 0x171e33980188b87) (w 0x622e8c6e50031 0x2c0b540198db2 0x46008816a8017 0x5aa00ac01502d5))))) (q (q (q (q (w 0xbcc21c416b8d86 0x10de17984368873 0x10da21cc43f0871 0x111c21d4437887e) (w 0x175e0d288048877 0x5aa0aac2fb02a9 0x1a7c2d6416b8e7e 0x16fe3a185be8b5b)) (q (w 0x170a2e0c74f0b81 0x19f42e345c38e96 0x17463a985d08b8f 0x274a00cc7470031) (w 0x1c08545ef8846 0x17ce20d88e28217 0x16f2301c8a508a5 0x90400a461387ae))) (q (q (w 0x4400581528c33 0x1a5c07889868c57 0x18c609f81350ca6 0x23b231ac41f1199) (w 0x10b231bc27901d6 0xadc16b4639880e 0x191e443863e8c87 0x2652324c341131d)) (q (w 0x104421446738142 0x15862b081048d2b 0x1b0e004807b1161 0x252a36ac7c10b5d) (w 0x227408e46d98946 0x19d407286dd86c2 0x222420246e18282 0x1cfe022834a8dcb)))) (q (q (q (w 0x100a402c36b06ca 0x16ea44ec0eb0c8e 0x267432948e3862e 0x263e0a0813f0dce) (w 0x23724cac07b0715 0x28c46649d383b2 0x27d636a82da93e7 0x13fa4fbc1210fd5)) (q (w 0x119c3dbc2db0f6e 0x6d410e49f98976 0x5400586b693f7 0x2407e46b78022) (w 0x19d4072898693fb 0x27fe0a181410ca6 0x27623ebc20d0fad 0x24ea4ecc56707b6))) (q (q (w 0x754101493b84c2 0x280e0d082589403 0xcf2502c2b105d1 0x16dc16b4a078706) (w 0x282e13082e69413 0xffc506c5e90bf9 0x283e1a0831508a6 0x1bd414782950d6d)) (q (w 0x1b5636a82d69423 0x3944c385e30801 0x4ec0a186970ca6 0x2856457836a9427) (w 0xd2c50bc045000e 0x20d250dc3311433 0x10a441ac6eb0dea 0x46642d8118943b)))))) (q (q (q (q (q (w 0x1a5a4d5c2191355 0x276250fc13b13fe 0x1a5c1bf89ff0146 0x27660a186530276) (w 0x10b24ffc20d0fed 0x28c4d64a21906a 0x14ec3024a2387b6 0x232a238c471144b)) (q (w 0x4fc34b867501ca 0x28c1dd4a278272 0x124449485dc9453 0xd0418a84350772) (w 0xadc36a4a2b86fe 0x158c2d7899c8dab 0x28be063812c945b 0x812518c0e30239))) (q (q (w 0x28ce17582e703aa 0x28b431886d50ce9 0x18c64ec86e704f2 0x1bbc3298a210de2) (w 0xc4450e83df07de 0x1bf437f86eb0dea 0x25ec1ef84288dab 0x20d437586f50622)) (q (w 0x274c25d46d58daa 0x1b541f68a1c906b 0x1b5637586f50622 0x1a5a361c0810d85) (w 0x1a5436a49d393de 0x27be30e85e48d2b 0x1ada50ec02707a5 0x2ec1e646b78dea)))) (q (q (q (w 0x105c20c83109443 0x106621984d2882f 0xf22516c53d0c21 0xe3251ac31306ee) (w 0x28de1e883c900f6 0x117251cc47908b9 0xcd425d4a3b864e 0x28fe18b8360947b)) (q (w 0x183a520c31307a1 0x14f4302457f8afe 0x119419a845e8c1f 0x2916057811e9487) (w 0xee2523c07d04b5 0xf8c2174a49862a 0xc1c1938a369497 0x29361f18428864f))) (q (q (w 0xcf2527c37709a1 0xeec1df83d7062e 0x39c34b8129012e 0x10041ff80e101ca) (w 0x190431f8859110e 0x1bfc35a86f306fe 0x39c52586ee81cf 0x20dc20a86750de2)) (q (w 0x1bd4375842d080e 0x16dc4df40e78dfa 0x289c1fd43d78ae6 0x194a4dfc6d50616) (w 0x274a1ebc3e707ae 0x263c33a83d70276 0x1fac2b988710b6e 0x1bfc3788695137e))))) (q (q (q (q (w 0x18c4329469581ce 0x1bc437f842907ea 0x1a5407386fd0dde 0x2272073c695149a) (w 0x105433a84070682 0x39e37c80e70de2 0x63a1fac28705c9 0x18c622f845d005a)) (q (w 0x97c12e82310441 0x2276063818d0d2b 0x26fe13083d50a19 0xc42513c4810621) (w 0x1172525c3e907c2 0x11f451d4a4d88fa 0x117419989e09477 0xfe41f8831093c3))) (q (q (w 0x138c140850a87e3 0x190430e84cc87f3 0x294e4ee86b694a3 0x11fc52ac2890a1d) (w 0x2966203842894af 0x1b56183830b0da9 0x294a52dc355139d 0x11dc4c14a53894a)) (q (w 0xc5451b86ee94bb 0x29740734a5f8626 0x138c52984ba94bb 0x10ec52e89830a12) (w 0x12824c1c0e70dd6 0x12c40e4819b0afe 0x114c248849706a6 0x190431f85f9126a)))) (q (q (q (w 0x260c37b843514be 0x1bcc37c83410daa 0x1bf437880e709d2 0x12c61be8a068393) (w 0x19142bfc37f1491 0x260e20485ba8c8b 0x4d433a80e981d2 0x28c07086970252)) (q (w 0xeec2028097013a 0x173c4d985e9147e 0x1be41a086490fd6 0xd3c377865306fe) (w 0xf544b283e507ee 0x1bac37e86f10392 0x1ad437486f30dea 0x28408d40e781ce))) (q (q (w 0x1ad619d87d48393 0x11723eac4d50a15 0xccc1984a078652 0x10d42294a4986ca) (w 0xcac3dc83d094a7 0xc1c27081908f73 0x297e1908a3694bb 0x15c42e44a61860e)) (q (w 0xb2416286b694c7 0x11b40b9845494cb 0x29a6012818e94cf 0x29ae2858467096d) (w 0x1fa2536c28705cd 0xcd41b24a6f86aa 0x29ce06283cc94e3 0xca43ec873f06d5))))))) (q (q (q (q (q (q (w 0x29d6024812a8e7f 0xc844024a7786da 0x7fc25f4a79860a 0x29f623e850894f7) (w 0x125a4d3c9a708c9 0xe641c64a7f837a 0xf4403d89ea9503 0x1dc4d24a838652)) (q (w 0x11f419c4a8580fe 0x117419b87da950f 0x2a2e4d986209513 0x2a3623f82990a1d) (w 0x63a526c3231499 0xc941b54a8f8342 0x2a4e1bf83ba9523 0x26b254ac37f0771))) (q (q (w 0x4a24d6c0a306fe 0x22241df4a978182 0x1ee44564a9987fe 0x209c1564a9b8642) (w 0x2a7615b863a904f 0x4d409d86750dce 0x1bbc32989ad0d2e 0x1bac37a8837085a)) (q (w 0xf541f983e507ee 0x4ec1eb83fa953f 0x20dc21686ff0272 0x274c37586f50daa) (w 0x20dc216898f0cea 0x1f8c2db86eb0dea 0xf5e54f86ff0ae6 0xc1436ac3331009)))) (q (q (q (w 0x39c37683d7131f 0x9621ebc6fd0de2 0x3ac20049d3841a 0xdfc3f585e9153f) (w 0x1bc453086ef1543 0x19d437e8837080e 0x1bd41eb8429082a 0x39e07386ed0dd6)) (q (w 0xb921ebca6505cd 0x146c508850b0972 0x1432532c513094a 0x138c2884aa389c6) (w 0x12941008a110d6e 0x142a552c4bb0982 0x80450886b709c6 0xdfc5094aa783fe))) (q (q (w 0x2a407585f29427 0x10b41f988369553 0x10d43014aab885e 0x1bdc37c83150afe) (w 0x1bf425d846708ee 0x25941f284a30dde 0x180e37a86eb07aa 0x129428f88dd0a21)) (q (w 0x12ec2608aa511bb 0x180c21488370902 0x1bb437886f50dd6 0x172400e831e8c07) (w 0x1b8420184090ae2 0x15941a0844f110e 0x128c08e86f91296 0x19d44a780e5069e))))) (q (q (q (q (w 0x4ec0a086ef0d2e 0x20dc37e842d13b2 0x1bcc37a86eb066e 0x1bfc29686e70dd2) (w 0x276437e431f81ce 0x39c29686e7085a 0x128c4a786ef0a32 0x1bd4375831f0976)) (q (w 0x267c37c431f8dfe 0x39408e8565110e 0x50420386970cea 0xc7c21784290276) (w 0x180c37f852d0dce 0x261407386ed0de2 0x180e2a382ac863f 0x7fc5088aa30d6d))) (q (q (w 0x2a945328483097e 0x1ba605485f28dc3 0x1bce0a08a130ce9 0x159c34b88591451) (w 0x149237cca1f0276 0x12ec0d485011402 0x1bec25184bf130b 0xdfc37c86e70a5e)) (q (w 0x1bbc32986fd085a 0x25941f283f7106e 0x39c37a86eb07e6 0x269a37cc3d50de2) (w 0x10ec4a589a78652 0x2764377894f0946 0x1bc437a86eb0dfa 0x14ac37d842d0276)))) (q (q (q (w 0x1bfc29686e7063e 0x263c41b80e70df2 0x1be618f86f50dd6 0x1bf453086f30ddd) (w 0xc7c37c842f0de2 0x1bac37a8837080e 0x1302379c6f90852 0x1bec24084bb11ba)) (q (w 0x20dc37986e70a5e 0x1be421486eb0dea 0x1ad41de46f381ce 0x159c44388590806) (w 0xf6c50f80a30aca 0x1a5c0728a9b0dde 0x1b9c0a1813b0ca6 0x19d437986ff0a5a))) (q (q (w 0x10a42038837082a 0x1be421786f101ce 0x39e18f86eb0dea 0x189a18fc47708b9) (w 0x140425d46758a72 0x5840b282048dd7 0x1be605c812c8de7 0x2376014807b029d)) (q (w 0x1c524ecc32b07a1 0x9e438c4a0186e2 0x284e15b82d89423 0x78a50fc05706d1) (w 0x105c2144a298b02 0x2a6e1a984a094cb 0x1c3c00a80110d75 0x940f58a8e954b)))))) (q (q (q (q (q (w 0x2ab60fe81ec951f 0xe2a552c00b1549 0x64c0f94aaf8732 0x241c0f94ab1925e) (w 0x70c0f64ab383e2 0x2176051885c956b 0x4aa55bc18308bd 0x17c1b54ab9826a)) (q (w 0x26561cc89949577 0x172e18a85cb0afd 0x1b961bf86e50afd 0x2af620288890771) (w 0xb9a552c70f1549 0x2b061618abf851a 0x1eda161c2c305cd 0x1f1c22b47b788d2))) (q (q (w 0x1f1e13c846909fe 0x7b2561c1a50325 0x162c0f14ac58306 0x39420f811c958f) (w 0x240648085a69593 0x13a565c16d03c9 0x23fc2664acd83ae 0xf2446e83d091ff)) (q (w 0x2b3e10c824c91bb 0x79a568c1f7097d 0x243416c4ad38b16 0x149c1348850921b) (w 0x24141264851856e 0x214c16d490584d2 0x2b5654083d090a7 0x54a4a8c32b12a2)))) (q (q (q (w 0x57c0e14ad780f2 0x11c5598ab10326 0x1f840974ad99562 0x2b763f080fc95b7) (w 0x2b7e0f980471565 0xb72429c26910a5 0xb7629382b704d2 0xf34570c333065d)) (q (w 0x71c47a4ae387a6 0x2b960c4825c838f 0x2b9e0a8814f03e5 0x1f7617a82f70fb9) (w 0xda4194804b1561 0x15453b4ae986d6 0x11940d2818e94ef 0x5d447a4aeb88ba))) (q (q (w 0x8a413382b5036e 0xb6c16c81e303ca 0x28ba576c5b70b16 0x10cc24b4a2f80b6) (w 0xb7605482dc8867 0xaa2442c8850555 0x78a485c1e31216 0x182424a49139226)) (q (w 0x30c094460983c6 0x2bc619b846295df 0x2baa579c32908c9 0x88412d4af58652) (w 0x1a5446181610346 0x5e40b888f495ef 0x2bee10c84d095f3 0xc6a57ec8cf0f29))))) (q (q (q (q (w 0x1342531c2ed14c6 0x8641254aff91f2 0x2c0e4238a129603 0x111c2248a070f09) (w 0xf061e0836a960b 0x23d22c0c58103c1 0x1e32583c2f3087e 0x2c26224844b0976)) (q (w 0x12ec51e833707a1 0xcdc19a83d09617 0x2c3e49a85f6961b 0x2b82588c1b91215) (w 0x2b861e983cd004e 0x2c4e57b80250d29 0x1192520c3d51481 0x206a58ac025004e))) (q (q (w 0x34a58bc0c70182 0x4ba58cc007001e 0x5b44e94b1b962e 0x9640638ad693a7) (w 0x11dc22f4b1d84ba 0x2c860b681e0963f 0x2c8e29380a910a5 0x4ec09c80c912fa)) (q (w 0xfdc2174b258126 0x2c8c419865e964f 0x2c9420d873d1096 0x2ca628e842c9647) (w 0x2c8c3918b2b85ce 0x20da591c41b164a 0x10b420d884b0e7a 0x2c941918af0964b)))) (q (q (q (w 0x2c8c0bb897902da 0x1e02578c42f12de 0x2a4482841b0432 0x4ec064813912fa) (w 0x322482caf10126 0x4d409d86831606 0x30412d807d0252 0x3f2578c0930a4e)) (q (w 0x250c0968b03826a 0x2bc4367805b0052 0x24143858b1d02da 0x106c39e896f0126) (w 0x31c060887a920b 0xc8c41b487b8126 0x2bc63ff877c9287 0x10b420886d5106d))) (q (q (w 0x25bc4258b23885e 0x2142592c41b0e7a 0x2cb63c088518432 0xd2a597c16d0b41) (w 0x1eec5784b3186aa 0x98429382db0b5e 0x24c09d80c9120a 0x1302482c41b164a)) (q (w 0x25c56d4835906a 0x1ddc3c183db12ea 0x154019873b0d9a 0x25f409a8683120a) (w 0xb6c2d985590272 0x32420d852704c2 0x2cce4b780930276 0x29c29d860508e5))))))))) (q (q (q (q (q (q (q (q (w 0x1b343bb8975013a 0x984019841b0e76 0x15c229dc19f09d2 0x67c239860106e6) (w 0x2ccc274853b07b2 0x241439d8777089e 0x4e44be81350d06 0x98416d85b30ab2)) (q (w 0x4ec064841b0a4e 0x12740e6419f8126 0xd9a0e6c2bf0366 0x25941f98349115e) (w 0x24c02a80071096 0xaf408342bf92de 0x16c42af853d0112 0x25d2083c52705b6))) (q (q (w 0x22c1ec83970766 0x135420381070b8a 0xdcc15f85090852 0x1cf439d86cd0eee) (w 0x156409c897d0066 0x24143be81cd0b66 0x32429382db0b62 0x24c09a86830276)) (q (w 0x11a423587830836 0x106c130819f12f2 0x24c09d883512fe 0xebc479410783be) (w 0x10d43be419f876e 0x13fc3c142bd88a6 0x20dc21483d512ca 0xdac1b483230692)))) (q (q (q (w 0x15439e884b0a4e 0x1e021cbc96f0126 0xe5c4bc82bd857a 0x25fc0838373033e) (w 0x1cec3668777106a 0x1a0c482803303be 0x17d409c897d026a 0x16cc2ac862f0b5e)) (q (w 0x106c293826105b6 0x41e049813b0192 0x12dc24d819f0579 0xdac19a8a16833f) (w 0x241402a844f06d2 0xaf6083896f0126 0x25e21d7c527127d 0x41c23382bd072e))) (q (q (w 0x98416d85b30c5e 0x32420d89050a4e 0xe5a083c0930276 0x149c0cf42bd88ce) (w 0x106c39d86cd0eee 0x120450a419f8066 0x1df40cf897f072f 0xebc3c182bd12f2)) (q (w 0x17d431785590c2e 0xb6c2d785b30b6a 0x241402a80070a4e 0x25f409a868312de) (w 0x4ec064841b0272 0x22ba0cfc4670126 0x77400842bd866a 0x121428f852309c6))))) (q (q (q (q (w 0xd24025803f0622 0x10a428683a506ce 0x24c02a884b057e 0x81c00382bd12de) (w 0x154003873d072e 0xfe049813b12de 0xc444b289b50a19 0xfc23e83690692)) (q (w 0x212c0cf82790f06 0x241402a81df0e7a 0x106c09c897d12de 0x41c049813b0192) (w 0x143c06e8964807f 0x15420d873d1096 0x41c4b78093120a 0xbc23840dd807e))) (q (q (w 0xc406b8975010a 0x1ddc22787e10b52 0xcc20d873b0d9a 0x2c1a083c3db00aa) (w 0x23f424a84910366 0x35c0448085005e 0xda43f0833b0b52 0x11a4236877d12fe)) (q (w 0xcc366810712f2 0x1a0c4b7890500aa 0x181c1ed803f026a 0x18bc1d785590b5e) (w 0x9e429382db0b66 0x32420d80dd0f06 0x24c09c897d0276 0xfe19988ae8067)))) (q (q (q (w 0x25bc049805514e9 0x24c482805506d2 0x1a0a019c03312de 0x32420d8135165a) (w 0x2c9409c897d0276 0x25c43d88490126 0x5b42cb85ae81bb 0x149c15b82dd05ae)) (q (w 0x32409a868304d2 0x2c9409c897d0276 0x20f406e812f01c2 0xcc4bd883f0836) (w 0x149c50941078126 0x4d409d86830192 0x67e049841b164a 0x62445783050695))) (q (q (w 0x1f2c15681ad03e6 0xadc004819f0b5e 0x384083870b01fa 0x4d434180dd025e) (w 0xda4592813b0192 0x20f44b7897b06d6 0x20fc20d80930066 0xf6c3e3897e81bb)) (q (w 0x143c28c8783147a 0x25e415e83330852 0x5b412981890216 0x12c09781f31632) (w 0xc4c06e80070092 0x20f4293836906d6 0x25bc019897b107e 0x25f409d80c90836)))))) (q (q (q (q (q (w 0xce0498b250272 0x12ea06ec435099d 0x2bc1dd41078902 0x1a84071867e833f) (w 0x776071868c8367 0x69c28542bf8d5e 0x4400585c085bb 0x7d400543678f22)) (q (w 0x7d4315439783f2 0x7440e143a583f2 0x5440f643af83da 0x53c0b580110016) (w 0xece0b580110016 0x2dc1dbc0590259 0x11c61b886c688db 0x1a821d9c0150765))) (q (q (w 0xe6c1c6453b86e2 0x2c00885ac8b2f 0x16a635480150d52 0x20b2300c53b0d5d) (w 0xdc438f47c7802a 0x2c00887c6906b 0xd0439147c78e4e 0x2126521832c907f)) (q (w 0x23f612f807d152d 0x241639483150e41 0x24fe0d381a303d9 0x1e9a1c5c39b0715) (w 0x1294568497586e2 0x25ee0c381f292f3 0x1924bfc1390259 0x285657089b58312)))) (q (q (q (w 0x64a53acb0d0911 0x7bc0f680590346 0x2b8605288f295a3 0x2c9621783e31135) (w 0x23d2577c0f915dd 0x32c43e48f5805e 0xa3c14a800a965b 0x2a0c2838a069667)) (q (w 0x2cde21a8710966b 0x19a259cc3710cb5 0xa40964b3b86e2 0x2cfe1b88756967b) (w 0xba25a0c3710eb5 0xa541754b4383d2 0xf344e080ce968b 0x2d1e1fb842a9383))) (q (q (w 0x2d26011802903e1 0x2d2e0fd81f70b51 0x142c286833713c9 0x7c402181c293cb) (w 0x69c0d1815f127e 0x2d3623484b6927f 0x14425a7c4770979 0x12ec260851f034e)) (q (w 0x20dc1f98b518906 0x2d4e21486a90d3e 0x4125aac4e30a11 0x223a082c5b10abe) (w 0x12045abc6a90d3e 0x2d4e5a985a916aa 0x149416682c50fcd 0x25941fb88370946))))) (q (q (q (q (w 0x14042d486a90d3e 0x1f9e5a984830902 0x1f9c5aac5190975 0x130428982dc96b3) (w 0xb763f385a90976 0x138c29282370a15 0x2d6c251896496b7 0x2d4c3f38b5905ba)) (q (w 0x178216ec6a90d3e 0xd0435247e78b16 0x2d661a0840296a7 0x122a47fc8ff08a5) (w 0x141c0d58b5b866e 0x28a651482d496bb 0x117a5afc1b90925 0xdc43574b6188fe))) (q (q (w 0x79c2c585ea96c7 0x22bc1aa880496cb 0xb3c2924b678662 0xa1c12c4b69882e) (w 0x10d43e7852896d7 0x2a661bf8a988f9f 0x17425b6c37f153d 0x143a5b7c65107b6)) (q (w 0xa0c1754b71850e 0x30447e4b7383f2 0x2dd628a842891fb 0x272a5bbc23504b1) (w 0xb924e5c3c9066a 0x7b25bcc1f50592 0x1e411040438086 0x14925bdc25d04b2)))) (q (q (q (w 0x2df6185840f0956 0x2ba251aca350809 0x10c0f84ae980ae 0x2dfe4cd842e8087) (w 0x7fc2d44b81860a 0xa3c2d44b838402 0x2a2c2694b85852a 0xda2545c37f1526)) (q (w 0x2e261828b878696 0x625c5c2971389 0x1e245998011002a 0x1b1a599c295051e) (w 0x2a925c6c14f0fba 0x10ba5c7c20103fe 0xf40284b91929e 0x37a01ec10f0226))) (q (q (w 0x10ea028c489066e 0xea401940df85f6 0x43e1e189948067 0x2c5a089c07f0b2d) (w 0x4f4560443b8196 0x29be17b8a6e932b 0x18aa4f3c41f13cd 0x108c0cf462b802a)) (q (w 0x2a4e20d8a92833f 0x4724cfc41d133d 0x107c3fe4ac1884a 0x15fe20e857e962f) (w 0x2c6a522c4231489 0x5345834b1b8b1a 0x2e4e2958b4c960f 0x227252ec30f14b9))))))) (q (q (q (q (q (q (w 0x1074322489d8012 0x2ba60038ae88c8b 0x2da24f2c8cf13c9 0x14ac3e84b6982ce) (w 0x268620e89a08fa3 0x288a51fc421147d 0x10743724a238846 0x2af620d8abc8dcb)) (q (w 0x2be24d6c41f1359 0x108c42e4af9828e 0x28560128a1490bb 0x27e2507c421141d) (w 0x14b44ce49f98a5a 0x18ae0b5862a933b 0x298254ac41b1529 0x107432443e987d2))) (q (q (w 0x2a9e0fe8aa68c93 0x2a622e5c4210b95 0x10845154a998836 0x1ede29787b69457) (w 0x1a5250ec0231439 0x102454f4b95830e 0x2e6621a8454972f 0x2b0a4fec00713f9)) (q (w 0xb92561c02d08b6 0xecc5cdc27f058a 0x10c0e981c2973b 0x9fc1724b9f83da) (w 0x262606089889743 0x2b8a5d1c3410b95 0x244614ba586ee 0x8cc5d3cb7b0442)))) (q (q (q (w 0x112422584bc9753 0x2eb619783d09757 0x9725d7cb9f097d 0x3e454b4bb18046) (w 0x2ed60c489e49767 0x2ede55d8b89115d 0x122a5dccbb504b9 0x1d72245c45f1486)) (q (w 0xdc43b24bbb86e2 0x3045238a96977b 0xbfc181896a977f 0x25ae05c81288607) (w 0x2dea239c60f08e5 0x16c548460f8342 0x2c740c3814e9523 0x3040638ae69783))) (q (q (w 0x17402b85ac9787 0x2f1e56b8258978b 0x445e4c01515cd 0x7d40fc816b072e) (w 0x4400a85be9797 0xe5e0fc81f5072e 0x2c00880150ba1 0x21242324bcd8f2a)) (q (w 0x291e0608a469093 0x17c5e08bc31102 0x10ec43f4bc38fba 0x10125e7c00d1036) (w 0x24544244bd18682 0x2f561a0849697a7 0x12fa5ebc3131575 0xe741e64bd9894a))))) (q (q (q (q (w 0x10c0118062873b 0x80449b4bdb83e2 0x2f761bf84cc926f 0x2dea5efc413129d) (w 0xf745314be1834a 0x2f961b8876297c7 0x540aa4be78f4a 0x2fa6223800b0022)) (q (w 0x53a5f5c1890915 0x5ac0088bed802a 0x2fc64b2842897df 0x2fce14a81f905c9) (w 0x121a5fac43513ad 0x15245244a7194e2 0x2926015825c8a93 0xf4c43f83330fd1))) (q (q (w 0xf6c54947e9879a 0x2ec60128bb097ef 0x283a5fcc8f9099d 0x31412d4bfb86fe) (w 0x2ffe0c4825897fb 0x300645f846908a9 0x1a82601c1f91589 0x50c1754c05862a)) (q (w 0x32c5724c078526 0x2acc0258bd29813 0x624424805f0212 0x10ba5e9c0df113a) (w 0x4941e84c0b826a 0xc841f1842f06d6 0x107c3268837181b 0x1964331865f12fa)))) (q (q (q (w 0x211c16a497d92ce 0x4400a8650908f 0x303e331800b0cc6 0x54008800b0031) (w 0x2c0a84c118f12 0x2c3634c13802a 0x30563ad80150022 0x5dc22a8b0f16bd)) (q (w 0x305e25c850a961f 0x306629284270a19 0x1ffa60dc58b0ffd 0x307e2d28c1d9086) (w 0x87c12c4c21855e 0x309607186829847 0x1514613c11d162e 0x2fee21a8bfa8a8b))) (q (q (w 0x182260ccc1905cd 0x305c60c46098372 0x9645c74c1785ca 0x30a623b86309833) (w 0x186e267861b03c1 0x30a42df843502ee 0x2fa460c82430432 0x1adc0dc816b029e)) (q (w 0x2c1b38c1103fe 0x138c31580150022 0x220c60b84d5089a 0x272617281ff1392) (w 0x115426784670fa9 0x10d40bb87cd0c3a 0xaa42df85a50b46 0x90c0ef81b91852)))))) (q (q (q (q (q (w 0x2ab435b45a38432 0x5441588c110b46 0x2c0a78be906ce 0x13a457e80150022) (w 0x272416282c902d6 0x168c12c8aa48b47 0x18ac00a800b029e 0x5ac2748afd0022)) (q (w 0x168e4e482c50592 0x1f56224844b0975 0x130a556c61d0acd 0x2724241850b0a42) (w 0x3092290c5a30402 0x20dc21545a381e2 0x142428f84289393 0xecc58786e0982f))) (q (q (w 0x119c1438aa50932 0x16fc21a85070972 0x5400585c108ee 0x1294608844b0022) (w 0x1b862908295051e 0x5dc5af85930495 0x1adc55381ec8b27 0x440058151029e)) (q (w 0x112c252801502d6 0x1b842908295051e 0x86421a8592954f 0x77c31885bf0b27) (w 0x30442e086e1154e 0x2fa400880150016 0x112c24c84a5154a 0xa54143828f04c2)))) (q (q (q (w 0x23bc59946e18a42 0x9842df8aa786ce 0xa3c14a8287154a 0x9845534b0f8a42) (w 0xa3c14a8287154a 0x2c3c00587850a42 0x2c3e2908295051e 0x2c3c0088aa70f09)) (q (w 0xa541438aa504c2 0x3042553c521051e 0x543c2879111de 0xa3c5528261154e) (w 0x30a42908287052a 0xa545f4828703be 0xeca553c521051e 0x1adc0fe8b0f9756))) (q (q (w 0x148414a828f154e 0x2bc050865c8a43 0x2a9e0dc87128d6f 0x14863708a7b0a41) (w 0x7ba370c2e30859 0x1c0128a7b8386 0x3ac078866e9667 0x107420f86a096bf)) (q (w 0x2c0442f81c89833 0x28c384485f96be 0x1302614c6b70caa 0x146c25e46e18dc2) (w 0x78c3f68b16897b 0x5400585be8fdb 0x30b63c28c2b8022 0x5dc0f085951601))))) (q (q (q (q (w 0x1b865aa86e08b2b 0x12f637084bd05c9 0x17e429484f308a9 0x2752617c5851086) (w 0x39c37883d7083e 0x9bc24c859287af 0x1ac4430864d0976 0x1a7c45c86ad0d32)) (q (w 0x18c429086ab0d52 0x8040fe83d701be 0x164e20f86e1097a 0xb9c4eac51b0975) (w 0x164c619c13b1863 0x13bc22a45938dc2 0x15042fc84cf1602 0x7842c1858511f2))) (q (q (w 0x6e410c843502ee 0x1e0438587830ef6 0xb141734c358efa 0x5dc61788fa986f) (w 0x5045af82ae985f 0x160c17388290276 0x2f3410c81e1058a 0x5dc21a8c2f121e)) (q (w 0xb9c0a18666985f 0x30443d182c504de 0xb9c1628c2a9873 0x1e7413786650286) (w 0x541b34c2b8f0a 0x50c17382c506cf 0x1e443d4826f0cd6 0x30ae61c8c2b185e)))) (q (q (q (w 0xb9c09d87ed0d31 0x1c4c5c781b9058a 0x1aac2ca86b0971f 0x30c409d81b90fda) (w 0x7fc0fe83d71856 0x148437084bd0402 0x199c33986ac8b2b 0x86417381430276)) (q (w 0x165460887a1058a 0x30d42c98b8f1856 0x37c290863107ae 0x7f40ff82010dc2) (w 0xe0c2a54593897a 0x152e04280990436 0x15940d781b715f2 0x107c56487ed0a8a))) (q (q (w 0x199c3568b5f0d16 0xb9c0a1813b0282 0x1e843cb8223058a 0x151660887870e8a) (w 0x15140dc8b5f1841 0x8040fe83d703fe 0x4ec0a086e1097a 0x27441068ba905ce)) (q (w 0x1b8425e820103fa 0xabc58b88388a8b 0x160c2c4882910e2 0x5b40a08b5f03ca) (w 0x7f41eb80df08be 0x30c437084bd0402 0x1b8461945958dc2 0x3441d186189073)))))))) (q (q (q (q (q (q (q (w 0x10a419983c507f6 0x12ec22585190a26 0x96c4ea82e70286 0x63441c8595041a) (w 0x14842a2845f08ba 0x12f410081ff01be 0x309415645458dc2 0x27422cac2b10596)) (q (w 0x1d5c1578a07041a 0x1a0c049842501c6 0x16541738141184e 0x160c2c4882910e2) (w 0x6e441c86a50ffe 0x37c1eb85450efa 0x12f40fe82010dc2 0x306c2b943d78b26))) (q (q (w 0x15165698572897b 0x5dc3ce459382ee 0x6e43f645958e32 0x1e84370c6b10c33) (w 0x1b7621286dc9073 0x93a4eac4150851 0x38c0e44ad3815e 0x4860908598971f)) (q (w 0x2bea35fc6bf0ad1 0x4e45934afb86fe 0x11342248508964f 0x306e0bb87969753) (w 0x30860f287ff0e26 0x3096297852d0f4d 0x24b2615c26b13e9 0x209c201492d82ca)))) (q (q (q (w 0x1c2461489aa904f 0x30be09d812a9357 0x4a2618c7e3162d 0x17c0964c338876) (w 0x3ec40d4c358172 0x3e443c4c398256 0x30f63ff86ee9877 0x115261fc11d0d45)) (q (w 0x24a424945fb8bf6 0x310e02b81ee9883 0x14ca622cb151091 0xfdc28640ef81de) (w 0x2d860c18b60988f 0x15ca624c0e30d01 0x4fc21646038c06 0x7ec0fb86ca9897))) (q (q (w 0x252c51e836a989b 0x3146614811a989f 0x2c5a629c563162d 0xaac62ac5a710e2) (w 0x17c262bc76701e2 0x1a8c3b3809301e2 0x38455c897698b3 0x3176070888098b7)) (q (w 0x49e05980f9024d 0x15ca62fc16d04a1 0xb1c3654c619862 0xb1c14986ca98c7) (w 0x4f44ca82e905d6 0x25b411c803c98cb 0x2d1463142398586 0x318e0a082e912aa))))) (q (q (q (q (w 0x26540fc81f50d95 0x30a408b499598ca 0x319e078876698cb 0x1302634c28f0a19) (w 0x38c4754c6b88f2 0xb3416786ca91d7 0x31be2f1899e98db 0x1dd2625c4151895)) (q (w 0x4fc4194c71968e 0x31d61c884de98e7 0x31de39c876b18e5 0x1b2a5a3c13f168d) (w 0x23ac3514c79894a 0xadc38487730432 0xfdc21448eb8e42 0x1a04475852d0eea))) (q (q (w 0x1dca475c72118ee 0x293a63bc7090432 0x26643b34a4f89aa 0x1dcc567859910e2) (w 0x23ac32e8c2904d2 0x23ae35187210e12 0x1a0262bcc570d45 0x1c8462b82b7082a)) (q (w 0x2072475cc7711d6 0x2076094812b0166 0x49e093846d1871 0x207402980f91035) (w 0x49e098846d024e 0x23aa4cec5af1339 0x25dc1554c3992c6 0x1c2462bc7730432)))) (q (q (q (w 0x31f609c88ea98f7 0x207407089310ee5 0x31f4475870908da 0xadc16c85af0f96) (w 0x20763908c390d02 0x31f440e852d18e1 0x1f2c62b481d8e42 0x1c2413482d30b5e)) (q (w 0x1a0415b881d0cba 0x12fa40ec7211872 0x105440e4c398a32 0x4ac03b8adc98af) (w 0x414509412b825a 0xadc40e840712ee 0x4163908c570d02 0x284e2d787cb1261))) (q (q (w 0x2b7641b848116a9 0x14b429787750ee2 0x1c8439c876b020a 0x50411c4105903a) (w 0x203c4d54239932a 0x50c32e480f8ee6 0x2076130826f05ce 0x1a040718093101d)) (q (w 0xb14351881d0472 0x1dd40fa81f90d96 0xa344e242398e12 0x26564d58772901f) (w 0x24c20a8977101e 0x1c24351881d0472 0x7e436582c50eea 0xd043aa423983ea)))))) (q (q (q (q (q (w 0x17a4096840300be 0x8644de87eb012e 0x1d9c09d87730ede 0x25bc02f812a938b) (w 0x101c20a8977138a 0x8e409d881d085a 0x1dc4365852b058a 0x1c240fe81f903ea)) (q (w 0x31e2095c775020a 0x24c4d54239927e 0x197413789c58ee6 0x1b2c3408c0701c6) (w 0x1c2416282c90596 0x1a8c0958775020a 0x1dd440e899498af 0x1a0407181430e12))) (q (q (w 0x4ac62b82e90282 0x25a404986a3020a 0x31c628e8c57820a 0x4ec0a189c50d45) (w 0x25dc63882e9103a 0x1c240958c57082a 0x2b02095c775020a 0x1f8c560456d8ada)) (q (w 0x17141be8b96903b 0x221c49882bb0a7a 0x2e3c13685651052 0x2d7c32e86811356) (w 0x2e2c0a086a30126 0x1d9c255834f0276 0xa3c29282e70ee6 0x1b2c11182c509c6)))) (q (q (q (w 0x1da439b81f903ea 0x26ae29087090d92 0x38c48082b118f5 0x301c6148c630d02) (w 0xb1416486cb0d46 0x2406082812b1356 0xb945c582611389 0x1a0435180e31202)) (q (w 0x41409589ab18c6 0x271616486ca9203 0x4ec4aa82e9168a 0x4ac08289ab1202) (w 0xa5424285109203 0xb1416485230d96 0x1dac39c883707e6 0x26ae2718c68890b))) (q (q (w 0x1dac39c883707e6 0x2de41308994972f 0x2fcc5c58b970d96 0x24c20a8977090a) (w 0x240409581050d46 0x7d414786ca932b 0x4ec5f982e905ce 0x4ac4808995090a)) (q (w 0x11d422a4105820a 0x3b607680ee8257 0x5bc10740ef8a9a 0x6de0d781b702ea) (w 0x11d60dc8c1f0559 0x10b42098965085d 0x206c02d896e8827 0x24f4406804101f2))))) (q (q (q (q (w 0x161e2c387f49203 0x134a4cac02300c9 0x10dc5cbc4cf18ea 0x153429e85750c52) (w 0x271616289c4886f 0x1f92423c52d108d 0x21b44234c1f8372 0x41437787750e42)) (q (w 0x211c0db8a28908f 0x14b436487690e6e 0x1bbc3ba872110da 0x202a423c709020a) (w 0x14b4423876f0372 0x1bbc3ba872110da 0x258c049480b820a 0x28a661486a2908f))) (q (q (w 0x9342168135027e 0x1dd420a852d0b22 0xadc3408c770e12 0x1646390886d1016) (w 0x1dac43089270cb9 0x1a8c63386a30e72 0x1dba405c7750e12 0x20a4157886d8372)) (q (w 0x1dbc2c187fe98af 0x10b420a897718ae 0x31dc377880b0276 0x2d1a2c8c1050b22) (w 0x4d4209480b882a 0x1dac15b8681168f 0x2e044e44c578e72 0xaa24e4c3f70272)))) (q (q (q (w 0xb4c2d787cb10da 0x315c38482190dde 0x9a44e4865c90db 0x1c84475877310da) (w 0x41438487390ed6 0x222c567486d8b22 0x31641588b8b1852 0x1a8c63387090432)) (q (w 0x21844388c649117 0x1ce43b589310b4e 0x23ae3518c670e12 0x6bc1288177086d) (w 0x244c47c85410372 0x86408b85650ace 0x2e2c32e8c2904da 0x222c47582b10452))) (q (q (w 0x1c2427486c90ed2 0x10c208bc6a318ce 0xfdc0a18b8b090a 0x24c42d3887118a2) (w 0x149c3518c670e12 0x1ffc21b4485822e 0x15a415d88f91086 0x50408d86810aca)) (q (w 0x5dc17386c90ed2 0x944130822904da 0x19746148121159e 0x149c24282b11716) (w 0x13a43518c67022e 0x10aa08bc7090432 0x4ec55541218a0a 0x21b43b98117090b))))))) (q (q (q (q (q (q (w 0x1bbc39c876b0b22 0xa243654105820a 0x129c51341178502 0xaa2253c4bf0982) (w 0x2d2456b45918372 0x62457282590086 0x222e21a84d290db 0x23ae1508a9b0925)) (q (w 0x12fa489c0431569 0x8e61408c4d0472 0x1432513c2b10a49 0xfe42718487066e) (w 0x277e0d589de9537 0x13e427f839509b9 0x128651684a0956b 0x10d431f8935092d))) (q (q (w 0x8cc11b8258945b 0x25bc09c8c3495af 0x258c3404b818126 0x4d40298c32986b) (w 0x414070897718b6 0x314662987669867 0x9e43408c4b0cb9 0x14b416c82db056e)) (q (w 0x1c843ba8c510b5e 0x1a04093865c98a3 0x14b416d8a9d04f2 0x314435187c10b5e) (w 0x49e3ba87210a5a 0x1dd429684bd0edd 0x49e09386ef0e42 0x313436584a50985)))) (q (q (q (w 0x10d422a846707f2 0x5b40c481810eda 0x97c029843a8987 0xaac0d6820d03e6) (w 0x1a8c62b8c33055a 0x1c843b984c3162e 0x17d43e58563020a 0x1dc461e87670ede)) (q (w 0x1c843b787c10a5e 0xb622b1c7bb024e 0x1c8463086a318ae 0x49c2b185af0ece) (w 0x5146368524987b 0x12fc25d81fb0a02 0xfdc20884a3085a 0x314639c876b12ca))) (q (q (w 0x1ce462882391121 0x12440da84a08473 0x17dc1a08935092e 0x2b5c08584c30eaa) (w 0x14044c485251782 0x128c25f84bb189a 0x22444b283f3069e 0x1da4130827104ea)) (q (w 0x19743b987210d92 0x1dc408282391392 0x315c169876b0e72 0x2f4c3b684350e42) (w 0x16bc3b787710472 0x4143b981270ac6 0x30f4297877115ba 0x49c39087390ed6))))) (q (q (q (q (w 0x315415642398ece 0x2dea138c1b901e2 0x120c101827582ca 0x78425f84bb02da) (w 0x98415685a51086 0x1a8c4b182d312ee 0x1bbc0dc876704e2 0x1c8429787710ede)) (q (w 0x45c4484271820a 0x1dac25184a512ca 0x41c41b41178e72 0x1ce43b582710987) (w 0x1c842978771022e 0x1fb43514117820a 0x6e461e811718ae 0x1c843b382390dde))) (q (q (w 0x49c2b185af0ede 0x49e1a08932822f 0x313a11cc18116f5 0x24c4b78bd300be) (w 0x1152138c1050ed6 0x1f2c2fa82ad1236 0x258a2b1c2d70b5e 0xadc34086c9882a)) (q (w 0x11a421a85628fdb 0xab40d681090eda 0x1fb416b85af0f96 0x30cc02f865d04f2) (w 0x1dbc049896f1702 0x1dcc3ba85270e42 0x45c1388771020a 0x6e4293890284e3)))) (q (q (q (w 0x210609c88408ac7 0x24c3f685630edd 0x9c437781170e42 0x24544c78a1884e3) (w 0x14645e984a30852 0x4245a6876c8fdb 0x1f2c30b82ad035a 0x41416b85af0b6a)) (q (w 0xb5c15b8c3485af 0x149c28c87ed0ee2 0x9e408282710932 0x1c843b388410cba) (w 0x24c02f8c330eea 0x24aa16bc11712de 0xadc476884f098e 0x10a4340897707aa))) (q (q (w 0xadc2b144c7908e 0x6e426384150d02 0x197413c84990ede 0x1bbc3b380931082) (w 0x45c390877305ae 0x1162138c2710eea 0x1db40b6843517ae 0xab40d6810903e6)) (q (w 0x16bc02f87cb0bea 0x1dbc2b182d90dde 0x315c5a389770ee6 0x1ce43b5809312de) (w 0x9c408b85270e42 0x120c38a4117820a 0x99c16d4271954a 0x2bc2ed85ee85af)))))) (q (q (q (q (q (w 0x158e02b892e898f 0x118a2dac8cd0d35 0x148c28645db88fe 0x340c788b48a47) (w 0x234c5088654831f 0x234c4a086568ddf 0x30a4054864c8ed7 0x4460947ed8752)) (q (w 0x684318484782d6 0x23b61898a94909f 0xd9a481c8711591 0x53c12c43678f22) (w 0x24be4af871e9257 0x2b22499c3410db9 0x3c44fb494198de 0x1d5c075867e9393))) (q (q (w 0x2d1e0c28b7a9423 0x2d36222844109ed 0x5b45c0c26104b9 0x143a5e0c1e505b6) (w 0x2bc3854bd788ee 0xbd422e4c138ece 0x2407f4c3385f6 0x54c49540ff800e)) (q (w 0x243e48787a29257 0x1b7617682ef0db9 0x18ea615c52d1855 0x1afc08e4c358a5e) (w 0x313610c85f0987b 0x12c620184b10801 0x16fa627c31508b1 0x171a628c013002e)))) (q (q (q (w 0x314e008800b002a 0x4400580150b85 0x8641bf84d298ab 0x1b3439d882e98af) (w 0x1d244174c598eee 0x1ab262dc6db0f16 0x7545ec4c619002 0x3d607a853898c7)) (q (w 0x3d229cc4a313d9 0x167413e40f381e6 0x134c46a82ae81eb 0x16761ea88ec84fb) (w 0x2e6246ac1cf108d 0x15fc3cb48ed82ee 0x14843d14c658ebe 0x1ff43564c678f3e))) (q (q (w 0xb241628bcc8ffb 0x31b60dc879e98d3 0x2b0255fc2c5157d 0x1ff43be4c6f81c6) (w 0x31c61a385368ffb 0x1b3a63ac1ff05c9 0x31de00a80110016 0x2f6262ac78d18a9)) (q (w 0xc543cc41ff83fe 0x31de3bc8c7698f3 0x268a63dc2811545 0xa0c4114c7d8146) (w 0x320656b8b7a98ff 0x43408883a70121 0x43657e862a8123 0x2a4c088c85b1331))))) (q (q (q (q (w 0x320e22d84c0874f 0x1302431c16d10c5 0xc9c3ed4c8594ea 0x113c1948b051512) (w 0x2d1e0b08b46990f 0x2d1a644c44908b9 0xca41e84c8b8506 0x31d61648c74991b)) (q (w 0x440b5800b17d9 0x2392647cb7b17db 0x12e41eb48e58f82 0x324e23488e49923) (w 0x9644e881a105c9 0x24941ce84e6992b 0x12fc1ab8804873b 0x2002273c3290fb2))) (q (q (w 0x1354292480183be 0xac1e28980992f 0x32660ec82049303 0x2a4a61fcc49187d) (w 0x38c4654c499366 0x1fac4388c269937 0x1bcc11f83f4993b 0x328630782ea993f)) (q (w 0x1a0a5d3cba713a1 0x117a651c9a31332 0x314a652c1850352 0x12f46084c538d0e) (w 0x70649181c0994f 0x248e495818d1639 0x21f256dc05515b5 0x2a160208065150a)))) (q (q (q (w 0x2c7600488c311f9 0x4b2654c04101f9 0x2a160658129150a 0x32c58e8b130259) (w 0x2f1602f8bc49957 0x2f3a3f6c2430fd9 0x1e141cb4bcf8026 0x11ce2208472872f)) (q (w 0x26ba0dbc14b036d 0x110c25044238846 0x83e0a5820e8943 0x15b2253c167094d) (w 0x5c5e7456d884a 0x25ce09d8972935f 0x2a2a5acc41d16b1 0x1074258441b8836))) (q (q (w 0x217e080885e8963 0xbb43a68a950e6d 0x28740138ad48e6f 0x28765c9877e804f) (w 0x2e820e9c1d3108d 0x1e8a423c2c50de6 0x9fc61b4a8b8ffe 0x1fa608987e895ab)) (q (w 0x29d40b0828317c1 0x3ac3454a7587ae 0x2c4c1418bbe9743 0x2f3e065812d1956) (w 0x47407189f30c95 0x301660286aa93e7 0x1fac4d98a930d49 0xcfc4c14c378d62)))))))))) (q (q (q (q (w 0x2d7c2028a9f068e 0x27405386a506fe 0x1ab43f585e9186e 0x19bc353869d0d26) (w 0x50c32683db0282 0x4ec35886a30d66 0x21c44f98c3e9307 0x4ec0a081430fd6)) (q (w 0x2ce433449839306 0x211c4318b7a93e7 0x260c143852103be 0x248e5df892290c7) (w 0x260e217839f07f5 0x1a3a59cc04100c9 0x2efe35887811592 0x30de3518b170ecd))) (q (q (w 0x1d5c3aa8b6d0cfd 0x2a4c18a877a987f 0x2ce449e4cab877a 0x26e46554b39901a) (w 0x1ffc632877c995b 0x2b546504c659372 0x6e46084ca190c6 0x314c63b80eb0c06)) (q (w 0xac416482cb1942 0x32864318ad505ce 0x29da589cb131019 0x30fa53bc42f0666) (w 0x29dc41b4c3f995a 0x31c61f830302b6 0x101c58e8b13012e 0x216431f8887082a)))) (q (q (q (w 0x77c10281670c82 0x218c14182e9085a 0x1d52589cca1050a 0x1dbc41b8b5914ee) (w 0x1ce43b3843b12ee 0x122c47e86951626 0x221c20a84071596 0x59c29488430c7e)) (q (w 0x10b40ef820501be 0x3284431828305d2 0x20dc36a842e92ef 0x21644b68c650606) (w 0x30dc29488430c82 0x122a181c7eb10e2 0x37c4bb83031596 0x8140b385291086))) (q (q (w 0xba4142842d03be 0xc0e4318ca10506 0x210c18187ff0f41 0x5242dd43038a52) (w 0x29c301840b006e 0x1cdc54f8405013a 0xf6c1bf8bf701d6 0x18fc443864110b2)) (q (w 0x1f1422084d718ee 0x303c62983db11ca 0xb2c63489c506ce 0xa1418182b10592) (w 0x2b5465082610506 0x3790c6 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14499438098204019736582),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,80273610948714),(19,968356393055805575),(25,778327),(27,614090802930801252990123229231),(28,1878041729362509835),(30,66498447197157976790245524),(31,1035947225669755014),(33,96768768655499),(40,614088687900872197106937569428),(56,127242468005662085500534803),(57,106115154305177),(72,465519862336850895076083253388),(73,14362591327),(94,828762948696744071),(100,12885680192),(110,13651113095330943262770),(111,227),(115,11677712430),(116,16617236436732647192282259395556032518),(118,14351864145615215878150),(119,2028404384168011861222356397809670),(121,14942272563556993163270),(122,2434136759790973803798492227059736),(127,10604470407),(130,14362787926),(131,136905372827849),(132,1040432130981970062),(133,7896138818633998917771),(134,6789212565475876470904),(135,14564352151),(136,188572351324182),(137,14832787611),(139,14362869846),(140,1544786351315173398),(144,1121531012155121824),(147,13355929156955451023407),(149,891425031574052344718489354278),(167,873790146729820294),(168,873792345753075846),(169,873796743799586950),(170,124804368777350),(171,14905419600110310195234),(172,873791246241448070),(173,873793445264703622),(174,873797843311214726),(181,107214464712872),(190,10846928735012546469894),(191,10847144907794660253702),(199,1040438728521531560),(200,75264635363109006095352008),(201,1035927981128999046),(202,1080969475833340072),(205,891425031574052344718624047174),(207,12617969311018801094687),(217,927828395126538267),(219,30225580708309479234822183),(221,2170465435547780508135207559380998),(224,783720904639381663),(225,11544125578),(227,16616688737389691836617105506075492358),(228,10551960978765486702617),(230,126034686140906647232815133),(233,1067478468093370536),(238,1080949679992332315),(255,16174817453),(259,131954281685166),(260,1035933475129811008),(263,247607957162471252242194317318),(267,136353267253343),(270,282280554095039643588122443794),(272,12081062034),(279,126034796609696959604080660),(284,828762948831142057),(286,1035891143059628115),(312,75264229273503114548084790),(314,101167352094886),(318,4243192534800011706394),(339,916185041101089603360561643547),(350,1049465171377447046),(351,1080950782457413659),(353,869295895300276381),(363,1441222253865263145),(366,1121528809910419486),(382,1805998431794724930),(397,1468220762757849094),(398,1468229558850871302),(399,1121528813870399686),(403,127008090284233),(406,963883583378350214),(407,1035941177416278150),(408,8486466158039662133442),(414,247615514018881117781284241414),(421,13691871370),(422,13826089098),(428,15906570445),(435,98967590600818),(450,12470404365078758055954),(451,972895731307430035),(452,14363033811),(453,121510397894802),(454,14228807826),(459,8486371567602402451558),(462,1117027412192166038),(463,1745056),(466,564559297937638673671957897362),(467,4243161012903637934102),(471,851277098341679242),(473,8412526042313250930856),(475,788217906391597191),(480,977399330801049742),(485,118761685803158),(491,16175136961),(500,136903627759817),(504,9187505488733100589209),(506,1121502422705299632),(508,136904768413877),(521,1121521664561250461),(523,1026942224498704541),(524,1666456664415027250),(525,34760233285634986286137366),(529,3247018808627060531226),(537,1630427866859126826),(539,503637843795665278203456558679590902759458),(540,194621209362531),(541,824246153117778006),(566,788217906391621767),(568,927821796849270897),(569,36271648864090106494255138),(570,58827899002906),(578,1121521664561520799),(579,1080992019110232232),(580,1117020816129196200),(581,9150666051479267508390),(591,269902968788123804504984715298),(592,33853944681719847509622818),(595,9187564032778806100141),(597,131957301805228),(600,7017998479299053705295266750611462),(606,70375925596207),(609,9187564045975227703490),(611,3209985700644520189978),(622,1675403390463148084),(623,1675405039931916340),(627,1085494518219399344),(656,16712081601),(657,1121517817747185848),(660,28455207006),(664,1819525176011653184),(665,14351864145614343323654),(666,113810661818503),(667,1914070526381473803),(668,136905372786893),(669,113260301787166),(670,15089887040847405711394),(671,21139677226),(672,3449143),(673,1914089222441615402),(674,576512432504389670),(675,3547451),(676,1035947225669820618),(677,1032476752738768118802892922899),(678,14315123789751604543522),(679,14499591230488700059682),(680,14647165183078376472610),(683,3318037),(684,3449113),(685,3547417),(686,3186971),(687,3416349),(688,1950109220213071898),(689,932341341543014539),(693,1085494518957400233),(694,70374046031898),(695,14794739135668052885538),(696,1769969634775760962),(697,28992077918),(698,3187043),(699,3187015),(700,788217906391629963),(701,3186983),(703,103367400792108542938767439),(704,176474770718758),(707,576517383460937775),(709,3547439),(710,968374535870169230),(711,1787984033285242946),(712,1414189110893363247),(713,4722830405312002252842),(714,9150620988537844391975),(715,14832787602),(717,3547447),(718,12618550336945597931607),(719,1026941675749605570),(720,100616455241779),(721,10469236763),(724,810742502202261534),(726,711649014735487006),(730,7084261363420645294102),(731,3547457),(732,3318097),(734,1824012830304206914),(735,1035908187906162790),(736,80273610948722),(737,1080944184179867760),(738,1837523629186318402),(739,702641815480746012),(741,34760417753075723381891146),(742,3481935),(743,3514703),(744,1116972981198831736),(745,3187027),(747,136355079839911),(749,1121523314097201318),(751,12655551931824233791558),(753,2842911),(756,3514715),(759,1288077325875011610),(760,576512433376870426),(761,284754017687187865070553219094),(762,3383655),(764,3449191),(765,4722834913862318014502),(768,131955221053470),(769,576512433376804890),(771,3383659),(772,59380809154607),(773,264948790558054204299589271594),(775,828762948831158441),(777,122408203798455938494070850),(779,3481969),(780,58829979377695),(781,35063091961341453690814502),(782,3449203),(789,1026919683100868776),(791,3449209),(792,8560329705972183711912),(794,70374851338262),(795,36573511334579840923967513),(796,1310813),(797,70375052943420),(798,1116994424628682904),(799,27918336094),(800,28186771550),(801,1441222253865271325),(802,38689869442725882091987023),(803,23287824478),(804,4722848418613416312911),(808,684627416971264024),(825,3468240117676453912601),(826,13761568335255637671942),(842,100616455241874),(858,13892149319),(859,963853886832238615),(861,819735405792378934),(863,19260629034),(865,1035943925054292115),(867,927821796849270862),(868,1302685),(869,963869287847886934),(871,80273610948698),(872,64080595611984007657504902),(874,119310904819913),(876,9150670554529273585864),(878,43435205845018),(880,711631420468715567),(882,284757342233196325944452268058),(884,284754017687187865070553219097),(885,1121531013564825817),(887,1116992773347090489),(889,131953543487662),(892,824246703410585742),(927,127008023109836),(949,1116998270905163831),(981,196819561537603),(982,196819561537571),(983,252231818856939542),(984,2941231),(985,113813010866315),(986,1035913683047817277),(987,4464621029226359300152),(988,118761685901447),(989,3383599),(990,13872496542763753201752),(991,126450682552347),(992,27717009502),(993,3088695),(994,4722911482202540408888),(995,864790096045736000),(996,36574286196931022469922886),(997,3383611),(998,3481959),(999,38689869460746878073749542),(1000,4464634545523806421080),(1001,968389932254576791),(1002,1974501),(1003,100615380738099),(1004,127008023109834),(1005,74962256293719262832951494),(1006,113812541137055),(1007,113813078196363),(1008,13892804747),(1009,3547423),(1010,1360143716006092842),(1011,2810159),(1012,8412710711340395880598),(1013,28723642462),(1014,711652309847171095),(1015,1080949679992610877),(1016,13892698183),(1017,11806618839090767339576),(1018,166033168457775),(1019,101167352135703),(1020,100617260548135),(1021,932341891634348191),(1022,157240766840926),(1023,20267753519),(1024,1360173956065517598),(1025,11437526296992653131814),(1026,13893206214),(1027,113813212414091),(1028,2629947),(1029,16711393433),(1030,106113543618702),(1031,106115490029721),(1032,1044962122311065775),(1033,559606930624056423382736355374),(1034,13490192537),(1035,968361891486441614),(1036,932341340871843994),(1037,963850593868234838),(1038,238049569267738),(1039,1121530463204606105),(1040,125907034644600),(1041,1085473625417785504),(1042,126450683011155),(1043,28413151371721600210911258),(1044,3416379),(1045,157783945461786),(1046,864771402066083904),(1047,247613398103490327562007412770),(1048,1679520),(1049,125357345996953),(1050,113262583488576),(1051,125359158264002),(1052,86869069750319),(1053,819742001317961758),(1054,716150961873731630),(1055,864749957629435968),(1056,963857741700128859),(1057,3481903),(1058,28521652262),(1059,1080970025723404462),(1060,8523413693231168536710),(1061,15369683039),(1062,3383607),(1063,70126220951324129169359015),(1064,34760122488058807882817558),(1065,4722659247084544401430),(1066,2810167),(1067,1292563883072208918),(1068,3449175),(1069,2810143),(1070,396364600662286361),(1071,26254585626616740946279722996971315225),(1072,125357346267289),(1073,64684652616842363819245615),(1074,85769557909565),(1075,29058523174),(1076,869298093920985248),(1077,106114617548960),(1078,8523269561548874842287),(1079,1040432131183337622),(1080,3514655),(1081,932341891634380959),(1082,28413003779752411055472662),(1083,1747451636638908482),(1084,720663361889706131),(1085,963870935705796703),(1086,7932924192900087103622),(1087,14430003350),(1088,932341340804694166),(1089,1085473625686343855),(1090,2213861520664204460058),(1091,3416411),(1092,2842967),(1093,13651108587333000773682),(1094,1116998271308406814),(1095,125358822719682),(1096,1121528812863504568),(1097,127008023109774),(1098,238046348001302),(1099,1117010363989803073),(1100,136352327802993),(1101,125357748928672),(1102,127005875232903),(1103,16174915760),(1104,86867257745438),(1105,1085494517078286505),(1106,2941271),(1107,1544791853705510950),(1108,136902151168153),(1109,132504104575136),(1110,932353986195079302),(1111,1035945575462789254),(1112,8486326530506415587462),(1113,105558955417664),(1114,15503745190),(1115,132502896615590),(1116,136350046027871),(1117,13208413754460270542886),(1118,711631969956159518),(1119,86868331618334),(1120,423364206046470166),(1121,1035923583082487942),(1122,16443138194),(1123,869295345141883022),(1124,1035914786183626779),(1125,70375052664858),(1126,70375052664854),(1127,16711983288),(1128,132505715417264),(1129,1116976274834137143),(1130,1026919682966642856),(1131,175928236318776),(1132,118211392684167),(1133,716158662750707862),(1134,7969961822627082592394),(1135,1695939),(1136,1035927975893524519),(1137,16617114724944771795730637837180223498),(1138,4722911475605470642232),(1139,113809588076679),(1140,1855553419583389752),(1141,901329760518984575618105368620),(1142,108203104088588605979025455),(1143,4243233078741932892207),(1144,69519986919886462005698694),(1145,381132868086438622484051445136945460723722),(1146,2028404384168011861222355995082762),(1147,113643749955256794804297784),(1148,3416435),(1149,166033436827686),(1150,824250002012627091),(1151,35063091988392191936053318),(1152,64684652508753775215501398),(1153,235851351318557),(1154,8486466149785069477952),(1155,11879669898),(1156,481939041164845098),(1157,32988704661546),(1158,576496490458202138),(1159,136351119769643),(1160,11437445227251558113302),(1161,96768768704678),(1162,113813010899103),(1163,1441222257623441463),(1164,113643491664804369251631160),(1165,96216797241383),(1166,34760122488059359383494682),(1167,7084261359569871495198),(1168,1666395090623021111),(1169,69822624248208381634142346),(1170,136355885293748),(1171,4464359791307088150553),(1172,3481963),(1173,7158165463545855164550),(1174,1116998273120706712),(1175,131955221332032),(1176,1414193508939915290),(1177,3948013102775341932570),(1178,3416427),(1179,1085473625686335657),(1180,132506990731465),(1181,106114683740217),(1182,106113543651478),(1183,12416573609),(1184,3948017612972643049501),(1185,8523422704278781354178),(1186,16711868576),(1187,8412683686994054316182),(1188,15369617503),(1189,9150670557827942875336),(1190,1697914241036337190),(1191,1026940026482163906),(1192,968387729405657223),(1193,2454451367926602397904283508342822),(1194,106115020226720),(1195,118211393167510),(1196,1745107),(1197,927821796849270879),(1198,1062970470956474549),(1199,131954280882240),(1200,113261912252470),(1201,14765252765),(1202,1121521666105114818),(1203,113259898986520),(1204,14765531295),(1205,824246703410593945),(1206,1117010369090683032),(1207,14362984543),(1208,136905573728361),(1209,106113543594126),(1210,136355548954703),(1212,16174669997),(1213,824254950485901447),(1214,121506236194840),(1215,87421443293326),(1216,119310837670039),(1217,1117010368755138712),(1218,616566986052605272326367748270),(1219,1288077324264357913),(1220,828762948898119827),(1221,247615514129579597171806781446),(1222,4722789871818260496410),(1223,14564319433),(1224,3210003707894929006617),(1225,136903627784342),(1226,927837190884548746),(1227,136905372786864),(1228,157236269932566),(1229,1026940025743884441),(1230,226507516026905),(1231,104576031414278396255133725),(1232,32342381650910976496230442),(1233,1288081172555079702),(1234,1040449725517127830),(1235,8523413693780991525022),(1236,1544765462205054998),(1237,136903694753973),(1238,4243161012903637934105),(1239,107214665932886),(1240,1035925232752582790),(1241,3514711),(1242,69823066965553753801965702),(1243,14496817305),(1244,1310809),(1245,576512432705716250),(1246,4722789852024635015190),(1247,136905572950073),(1248,65289927304997658451706002),(1249,13893189767),(1250,963876435814318166),(1251,1802329),(1252,576512435457089558),(1253,70428415467721786926940354),(1254,75264635363109006095343816),(1255,16711909591),(1256,8486331036855090659496),(1257,101167351095335),(1258,1769629),(1259,13208413754460270772294),(1260,972895730904776839),(1261,950360688727310483),(1262,1121523315976634537),(1263,1040455771153162409),(1264,70126220951343373106135234),(1265,1121530463808970968),(1266,9187577558973266985127),(1267,1558296054712582175),(1268,14497095839),(1269,1040450275608510671),(1270,136905372827879),(1271,3039579),(1272,1121530462130938039),(1273,131955221004312),(1274,70375052943416),(1275,576512431430516758),(1276,8892393559566422908984),(1277,2312459644209835472649726114201618),(1278,10470252679),(1279,101167351095319),(1280,131953609793590),(1281,828762948696940713),(1282,106114684551229),(1283,1044962122311327951),(1284,1950129011758170168),(1285,106115489857593),(1286,2941275),(1287,2170475350252355925755882562535503),(1288,113260167282715),(1289,1445718706331508762),(1290,532377693099126095157727977610),(1291,8486466158039729242251),(1292,8486466158039796375752),(1293,8486466158039796351170),(1294,13577884568688500990042),(1295,113813010899083),(1296,972895731106177177),(1297,544983389170819097),(1298,13318846477486608433158),(1299,134156258082877),(1300,7896026205551489368087),(1301,284758853980834210783664201807),(1302,38689869460746878073782314),(1303,932345738918355079),(1304,157236471259165),(1305,8855306451275415355552),(1306,856719797112265680298453819418),(1307,118761685942470),(1308,1085494518957547718),(1309,1121523315976626377),(1310,132506990485703),(1311,1504250109599760391),(1312,118207567044679),(1313,127008761258150),(1314,157236001693727),(1315,828762947421692051),(1316,896317493198766215),(1317,9187505488733838868674),(1318,1121523315976560841),(1319,1666466566462398514),(1320,4722888963654916227154),(1321,13208386729564038815814),(1322,1121523865061089449),(1323,1121523315305275561),(1324,1769565),(1325,136903627743435),(1326,1121528264047395029),(1327,972895731240788169),(1328,118761685901513),(1329,30226318708691662163992582),(1330,1026939475719635101),(1331,13208413748962376736809),(1332,819750800968704143),(1333,111230362982074064168689772),(1334,1121502422705299616),(1335,1026942225639629000),(1336,8855486620551492485288),(1337,972895731106373779),(1338,74962293182696661584371862),(1340,14430101705),(1341,792729753228525706),(1342,1121530463137759433),(1343,1630361895557480459),(1344,14564352146),(1345,1040450275608486035),(1346,69823399006950930005614726),(1347,1121523315305423046),(1348,74962256293719262833090758),(1349,166042899775535),(1350,1121523315305160857),(1351,100067437764751),(1352,113812943659143),(1353,12618090910408166268950),(1354,12618090910408166268998),(1355,824246703410593939),(1356,34760011924705551143452694),(1357,75264487744095128357609640),(1358,70375052943389),(1359,12765570287955625000989),(1360,38689869402194035402792989),(1361,136903694680245),(1362,819754099772031030),(1363,100059182391339),(1364,284754017687187865070553243673),(1365,136904500068512),(1366,3039519),(1367,119311374639250),(1368,8486322025257252274310),(1369,96218408665226),(1370,931043344366741608341088698420),(1371,1044962122311000233),(1372,87421711761550),(1373,113812742463647),(1374,27506309415048039130251290),(1375,106115020095641),(1376,157235464626202),(1377,128106460790951),(1378,1040428282691272873),(1379,29058523178),(1380,157236269932573),(1381,20268245039),(1382,97317249196170),(1383,1396179110161997846),(1384,69520060742900351029821599),(1385,11437373169657520111647),(1386,106115154485408),(1387,103916131229862),(1388,8486322025256245641350),(1389,113810125013131),(1390,1121528813669032130),(1391,96218408771726),(1392,3122240455364105195389350213347628507411333127),(1393,8486470663288824971398),(1394,1040432681274695830),(1395,7158124910807975280774),(1396,968387731553378443),(1397,8523413684433464967302),(1398,8782600301256811104267208514355218),(1399,968361891486474387),(1400,20267614255),(1401,1040455773166624934),(1402,69823804979453883109982342),(1403,8486326528305781686406),(1404,2089335797133173826439968242941962),(1405,13651113095329869389879),(1406,15369437304),(1407,1878064824006098994),(1408,1396179110161997862),(1409,725166961584128138),(1410,125908511481958),(1411,29922832695026112912244742),(1412,1876080),(1413,1085497266998419606),(1414,128107534688406),(1415,8892141388229699272872),(1416,58827899027503),(1418,127008760782983),(1419,19193880607),(1420,963870386017198219),(1421,6752224487990373728342),(1423,1121528813870399654),(1424,166037463359530),(1425,125358218690720),(1426,125358755561632),(1427,16711409817),(1428,1548448),(1429,12953518240),(1430,7932924197847889428614),(1431,100615380688935),(1432,14832722058),(1433,792729753228730503),(1434,75264155684704447117074579),(1435,8486321992267675230262),(1436,7600927848764600926342),(1437,131951596527640),(1438,752189109372567687),(1439,13825351770),(1440,15369617521),(1441,7121289985400576934031),(1442,1121502421899878560),(1443,127005942538409),(1444,96768768532615),(1445,8892141388779454971934),(1446,1693423836756484184),(1447,1121528814205984944),(1448,1121528813199229097),(1449,711627570298839070),(1450,16175136989),(1451,118760678866974),(1452,12765628834750780792858),(1453,1117024664621359272),(1454,131957033476281),(1455,86871888322587),(1456,1121523315976298665),(1457,131951999180830),(1458,190768421879846),(1459,69521389052605890301542534),(1460,9003074067446503940253),(1461,1121502422369714342),(1462,104576326571191325424279581),(1463,74959009283906837427200087),(1464,1121523865061171383),(1465,869295345141883040),(1466,2007256),(1467,1103483076057931942),(1468,106115221545133),(1469,101167352152230),(1470,1099010264769462444),(1471,1026932878246936729),(1472,100616455241785),(1473,8892199937224012447774),(1474,9187347845151808798750),(1475,113813144846474),(1476,113812943519882),(1477,136902151209113),(1478,52896666536813259746492494),(1479,10551960978765486727193),(1480,1026938926232256672),(1481,1657391190910009447),(1482,824254949143756935),(1483,112443752355270242096021554),(1484,13208386729564038815782),(1485,106115154485424),(1486,68915892985501815422681256),(1487,130303940485286),(1488,85769021251611),(1489,34760565381073157921366095),(1490,8486470661086043488339),(1491,8486331036855224877224),(1492,16711983320),(1493,16175112368),(1494,69521204589668203077222534),(1495,132502963740838),(1496,101167351849095),(1497,824246703410618515),(1498,75264635363083714307678375),(1499,569517103240364572985693126790),(1500,75264635363083714307678358),(1501,126457662546022),(1502,136353267253361),(1503,157240767250546),(1504,96725208226832058317021231),(1505,7637780809464249835658),(1506,932341339932188702),(1507,58639691477378641496719494),(1508,4624869764775942602002249773301894),(1509,8412584591307564245134),(1510,1116991675178483832),(1511,69521167597088217727500447),(1512,104576031423285595711594522),(1513,1040449173949112479),(1514,13355924648408021327914),(1515,1121528813870317752),(1516,16174678189),(1517,7600851288121161269399),(1518,13651113095330339184727),(1519,8412710712440646025373),(1520,1049439880529477801),(1521,2454419176951481875081331552231430),(1522,13825359985),(1523,16107815026),(1524,124806650757288),(1525,74962256293718160435437736),(1526,1026919682631073959),(1527,8412526040113757872262),(1528,1121521666306441410),(1529,1121502422705234089),(1530,108203325485551235583762502),(1531,103367622207080622914215958),(1532,1878064824006230066),(1533,284758551638698843234070356047),(1534,968375087236792467),(1535,1040432681274720431),(1536,108204690571634287585837086),(1537,1040437628540108969),(1538,8486430102296889712670),(1539,106114684625049),(1540,8523364137141049614495),(1541,14496817309),(1542,118211393167519),(1543,810742502202212376),(1544,98967590600810),(1545,963870381855465495),(1546,927840490828922958),(1547,136905104359640),(1548,113260301639771),(1549,1035886192102858791),(1550,28522143791),(1551,1360145918250639407),(1552,166041692323887),(1553,828762948898177171),(1554,136355549028417),(1555,157240632524831),(1556,963870386016215063),(1557,66526762246199),(1558,1035926881885814886),(1559,106113543651470),(1560,29058883615),(1561,15571148995),(1562,62128715735100),(1564,16175046832),(1565,720663362091032723),(1566,423364206314905626),(1568,1914089222441812010),(1569,932341891634380939),(1570,8523413693231168536719),(1571,136905573728409),(1572,15827824379233628250134),(1573,1286297),(1574,4722884448507866308634),(1575,13208332681419566997542),(1576,126456924520550),(1577,810742502202245148),(1578,1080962878159519856),(1579,13651108582384393183287),(1580,3320792277421350289448),(1581,72539681625894415052931112),(1582,932341340804661275),(1583,1396207697397170198),(1584,166037934030878),(1585,16174784685),(1587,106110926061674),(1588,1116998823144915064),(1589,132506654941360),(1590,131948911910955),(1591,157235464626205),(1592,15680214397843845365771),(1593,125357345972377),(1594,132504104665261),(1595,98967590600794),(1596,8855473044873370263623),(1597,136903694672053),(1598,10551960996357672771609),(1599,1085473625350676640),(1600,103916198355110),(1601,1085494517145403559),(1602,74962293182696660443398294),(1603,9150666051479267893455),(1604,127008962789574),(1605,127006546518185),(1606,1040450275608486038),(1607,8412544060560386654376),(1608,132507057529009),(1609,38690090848697360352739384),(1610,69520355917831526730317998),(1611,129757137567861),(1612,1080994214576505000),(1613,70375052664861),(1614,85770497671199),(1615,75264672256576809529155758),(1617,1288115261643415574),(1618,1040455771018895529),(1619,6641602578038913744943),(1620,85772310036623),(1621,846820504349002472911067013142)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2400952,get4 s2400952 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2400952 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x105463b8aa118a5 0x22ac1b3842d080e 0x31fc3658ad518fe 0x218c56a80371156) (w 0x2dec0d08bec806f 0x233c53682eb0592 0x218c56a8037050e 0x10bc36a8982806f)) (q (w 0xf6c333430392da 0x3ac3bd45bb8ede 0x39408c46d58d12 0x10d41d889d68233) (w 0x192c326866b1346 0x31f4346473787b6 0x21b2431c6690d5e 0x1aca436c189116a))) (q (q (w 0x2554587496d98fa 0x25de63f80e703fa 0x19943448c7d0d55 0x218c3b8476d8eda) (w 0x19b44b6869090c7 0xb1c43447758eea 0xebe02183ae858f 0x2eba0d2c1a51225)) (q (w 0x8453148698312 0xdc43af496d88aa 0x1abc60086aa94ef 0x2c4e0d08a329543) (w 0x1bcc5bd81a1174d 0x8e60b082388de7 0x29da58ec0e30ad9 0x22745424baf8ffe)))) (q (q (q (w 0x300630c877e950b 0x1aca161c27f0585 0x1ab261bc6911936 0xa0c11c4c3f8ffe) (w 0x1dec50e878298cb 0x1bce17186f2943b 0x10b420a8c2718c1 0x1fac2b988710b16)) (q (w 0x39c01b86f3179e 0x16a45188c528de7 0x10a2518c7eb10e2 0x309c4004c9b881e) (w 0x162c09d81410ffa 0x39c3f5857310e2 0xb241418a309003 0x2b545e782eb0596))) (q (q (w 0xdc379880105d2 0x280c4e846f381ce 0x97404b8ca293a3 0x28c620a842c9407) (w 0x5b421a84690bf5 0xd9c6088c55179a 0x2b54175839716f6 0x1bcc5bc8c650276)) (q (w 0x30b41ed8c92872f 0x303c3658c55179a 0xa14141813b10d6 0x1bcc1cb826104fe) (w 0x328c45083ba872f 0x2a822fdc9b310e2 0x25c051825d02da 0x127441745fb8bf6))))) (q (q (q (q (w 0x17ec3b9876f09ae 0x11a43d687ab04f6 0x8ac438876d10c6 0x2db432f45fb86a6) (w 0x17ec32e864b0cd6 0x2e4c24c8525080e 0x218c3b685e905c2 0x13540a188710282)) (q (w 0x314c63e8c0e8bf7 0x1eae16289c50b52 0x18bc3de85fb1925 0x2e4c22186410bf2) (w 0x2de411c87ab05ca 0x1db4294861710c6 0x1fac43881430282 0x275c04f8a628bf7))) (q (q (w 0x10d44d1837107ba 0x1dcc35186810cba 0xd4c2fd85bb0e6e 0x1dd43b68b930886) (w 0x1bcc0a0814310c6 0x17e43f58871072e 0x27e29486170c82 0x218c3ba8c930ed9)) (q (w 0x1cdc61386a287bb 0x1dd43b683dd0b76 0x984142814110c6 0x190443885f9013e) (w 0x1aba04fc3970fd6 0x2fda142c2bf023a 0x7e417541198232 0x101c5b68c76872f)))) (q (q (q (w 0xb9c165842d18a6 0x324c3f582610bd2 0x2b545b986cb06ce 0x2f3461689b910d6) (w 0x2b544358b7318aa 0x116204fc6f3013e 0xddc18984d3165e 0x18aa1eec3cd07a2)) (q (w 0x12a429245bb96f2 0x2e622fdc2c90953 0x2dec608836702da 0x22fc0b68a028e6f) (w 0x1db623484531176 0x14941898427146d 0x2df45c984990eda 0x13545bc8737058a))) (q (q (w 0x21c42fc861704c2 0x19042948c930fa2 0x50409d84690fd6 0x255c447476d98ca) (w 0x232a3bac78510fe 0x4ec3b686ab1192 0x30dc379809f0282 0x1a923b6c1410276)) (q (w 0x7ca3d5cb5f0b46 0x16b45e2836d0096 0x275c06680c50626 0x2a8445f83dd02da) (w 0x18fc47c8c9d0d62 0x275a417c6410bf2 0x1a845af8341146a 0x218e35686a5117e)))))) (q (q (q (q (q (w 0xe3445d80810ff1 0xf341e889590626 0x20bc4318ca3012e 0x190443885e90bf2) (w 0xf540a0813b0fd6 0x1fe6379809f0eda 0x15b404b87750eb9 0x15b635588c913ee)) (q (w 0x17e41eec09707b9 0x18fc32089f711f2 0x1acc348843501c6 0x15b43fc87a90f46) (w 0xf540a0813b013e 0x3142cb456d8eda 0xf541e883c90856 0x9844eb88e50626))) (q (q (w 0x30441b38737086a 0x2f3432085f908d2 0x2b544358b73185a 0x27e379809f0ada) (w 0xa1609d81410509 0xa1456a886b18a9 0x2dcc62a428598ca 0x21c4142456d90d6)) (q (w 0x27e379809f0fd6 0x162c09d811f18c1 0x1fac2b9809710e2 0x27c073803714ea) (w 0x2b544558ca6850b 0x27c073828518fe 0x2e6c63283b2850b 0xa140fe89791756)))) (q (q (q (w 0x12f4073409f813e 0x1ab458e868a850b 0x321c142c2850ebe 0x4ec0a0809f01be) (w 0x1e7a25ec0e7006e 0x2a1401b459794ee 0xa12379c09f01ce 0x37c64386f31462)) (q (w 0x27c25e80e7006e 0x37c6328bea806f 0x226a01bc09f006e 0x200456a88ab02d6) (w 0xf5c23c84491916 0xeca142c09f006e 0x7f45cd847997b2 0xf5c6458449050a))) (q (q (w 0x10a01bc09f006e 0x9e43db409f8302 0x97c0408694850b 0x1bce3ee8ae6897b) (w 0x1d5a2c0c58105b1 0x2f4438f47379392 0x22023b6c72b0e46 0xc543b147758182)) (q (w 0xc1c1cc8bac8f6f 0x53426947f9871a 0x12c3d9414b8296 0x20061bf888a8f67) (w 0x1ca439787cf0e55 0xef43db879a905f 0x3c57b47b79526 0x1fe63fc8ae290c7))))) (q (q (q (q (w 0xc42445c27705b5 0x7ec04f489b8db2 0x22863ff8666813f 0x252a464cb170b59) (w 0xd94182830d06ae 0xc2c44d48cb900a 0x8d4119852492b3 0x6040f649c58442)) (q (w 0x2044ed49c983f6 0x2416482871e93b7 0x1a82501c2cd0a49 0x2f5251ac6ad16b2) (w 0x243c0f14a63886a 0x17aa53ac58b0dfe 0x29de5ac881d903a 0x21ec02d880d022d))) (q (q (w 0xcc003809312de 0x3fc09a812c950b 0x3fe004800701fa 0x97c3e5820d0b21) (w 0x160416c816d0b5e 0x1d5a2c0c1b90a4e 0x109660c86a5084a 0x28c23e5c2b70b01)) (q (w 0x1745594aa18282 0x245ca4b1d830e 0x2db606f8464965f 0x18bc2298be309fd) (w 0xdcc2d785b30bea 0x9e4293846911ae 0x1dec20f86aa86e7 0x1aa420f877896e7)))) (q (q (q (w 0x33407f858c96fb 0x10743ae40ff950a 0x244a84b958ef6 0x9e004802692a3) (w 0x2eb63bf841d0ec1 0x254401380ff0849 0x1bca07fca85019a 0x1f8461746f380be)) (q (w 0x21ec4a8c055022e 0x21ee019896f0126 0x15402f88f101f9 0x4ec406893d1202) (w 0x24c4b7887b022e 0x1b3a43dc03301fe 0x1aba480c5ad083e 0x1a5a542c77f083e))) (q (q (w 0x193234bc6f1083e 0x1f4a5e7c65f083e 0x1a423e9c3c70fbe 0x1ab23efc7a30f96) (w 0x1ac25e8c77d083e 0x223a5f1c781083e 0xbd41e44c1987ca 0x9844a94c3785f2)) (q (w 0x20425e825b02da 0xf54234810f071a 0x314480410f87be 0x24c07f880707a6) (w 0x6e434b4807884a 0x14940d682e103de 0xcec1ab8363092e 0x8e42dd4953884a))))))) (q (q (q (q (q (q (w 0x96c43e821f00c2 0x16ec02b88628b77 0x9e4064895306d2 0x24d4316891904c2) (w 0x275c26a85f70bea 0x201c18983c50f92 0x109407f894f085a 0xf9c5e783d516fa)) (q (w 0x2f8c5e88435021e 0x2402087c09316e6 0x43c2ddc013002e 0x20dc542842901fe) (w 0x2df453c80ff0b76 0x22e2087c093084a 0x29e42dd810f1832 0x3fc049842516fa))) (q (q (w 0x97c05c829e821f 0x5640a781531256 0x2544087415982ba 0x17c47845f78066) (w 0x1f2607f813b101a 0x10ec07f881b022e 0x10ee08780330bee 0x17de14287cb0ccd)) (q (w 0x17dc41e86370ca5 0x17dc142864a8bef 0x18de3ef86fe8bef 0x1e5c3da85810ded) (w 0x1a343e586fa8b03 0x18dc2c085f70f3e 0x3fc458820d06ba 0xf54087843b0196)))) (q (q (q (w 0x1b0c09c8135079a 0x3242c68775152e 0x43c21d80cb0f92 0x24b41058a7a8b03) (w 0x97c1f3805f0302 0x1f452383cd1162 0x21f43e4858100fe 0x43c21d80cb01fe)) (q (w 0xf945d4888e80fb 0x43c4d7807d0b03 0x1f621d8a790066 0x1634024891515ed) (w 0x32c03e800f00aa 0x12608780ff0876 0x11a422b8a411231 0x16cc31785af0bea))) (q (q (w 0x10ee28a850880fb 0xf4419783350852 0x235c03e821707ca 0x5b40648b9512de) (w 0x1fc12f8261127a 0x2b8c3fc808113b6 0x1244b78bad0196 0x226a024c0ff021e)) (q (w 0x1f61f283df07c6 0x3141e487d31201 0x1f444789570642 0x16ec5be80930092) (w 0x1f4447410f81fe 0x32c4ab832f8faa 0x21ec08783a9135e 0x17de212810f8092))))) (q (q (q (q (w 0x273c4a483df1135 0xf8c1d485f7135e 0x43c43d80490852 0x20dc28c8b0a8c6f) (w 0x32c4d789490c6e 0xea408780490bee 0x3224544404990f6 0xcc09d8116821f)) (q (w 0x1d9c42083028bef 0x18de01980930bee 0x1544918287022d 0x18dc1f98a6f06d2) (w 0x212c2fb842f085a 0x12404980330e72 0x55457945f792de 0x18de1948a8311ba))) (q (q (w 0xf4c101892d13b5 0x53c4d380c10276 0x2bcc2b5818909ce 0x29bc06f87db085a) (w 0x18dc1f283e707c6 0xca41b582f7008a 0x113c07f8b050fb2 0x1bc22b5c5f70092)) (q (w 0x5b40f286ed083a 0x13fc233881108be 0x16bc2d987bb0c5e 0x235c06f80490a4e) (w 0x4ec4b380c904f2 0x10a421683d507ce 0x17dc4e78217084a 0x26d412f46ed8ad6)))) (q (q (q (w 0xe342c6800f0102 0x109c1e681130736 0x1094065804901fe 0x12637685f70ad6) (w 0x10443e8a1511f9 0x124094812d0226 0x15ac21280cb01fe 0x27e2020c6ed0bee)) (q (w 0x2d7457240498946 0x3fe4ef8b468103 0x44e04b8261159d 0x12fa2b5c1430191) (w 0x224c39f8357151e 0x1c2a2fbc7d915e6 0x107e0208699083e 0x9bc135856b179d))) (q (q (w 0x17dc643456b883e 0xbd446545f781be 0x88c2a746ed80fa 0x7d40fc85c9002a) (w 0x7b416d80c90636 0x2404221849d035a 0xd2402e8491092e 0x20141b2836b0676)) (q (w 0x5dc0bd83130d2e 0x11544eb8a6702da 0x16dc2fa86070f5a 0x246423486330c5a) (w 0x2dcc21a86ed150a 0x10b41ea856b0bee 0xcc02085270852 0xd745f18b7d0126)))))) (q (q (q (q (q (w 0x22e45e8841f084a 0xc6e00685ba80bb 0x17604989cf00b9 0xc4220fc7ed1451) (w 0xf941f187950ea6 0x16ee1918a868ad7 0x20da2e4c321106d 0x29e402e8b7d0636)) (q (w 0x153202ec4250126 0xadc23a40938062 0x1e9448e868c8637 0x17409d80c9026a) (w 0x4c00b895a884b 0x1240644697801a 0x12602e842d0276 0x117c0b68b0117c9))) (q (q (w 0x2e542d7884d01be 0x18bc27f84671232 0x1245d688d70b66 0x3244a48697129e) (w 0x1dac10b852707aa 0x4ec1f3804112c2 0x2b82024c05d085a 0x10743be46ed8002)) (q (w 0x252434b8836883b 0x10743af40498092 0x1bc64f4805c883b 0x17402089b70ddd) (w 0x223a3e4c6f10192 0x25bc02489490d2e 0x1f2e1ed865a8093 0x1a343bf80eb0849)))) (q (q (q (w 0x10b409a80410e2a 0x7340ab442580ba 0x11bc47b84d90b7a 0x1d04369879b0dee) (w 0x24645a684ff0d12 0x16c42d9862f09f6 0x22020e6c52705b6 0x2aec19583c515b2)) (q (w 0xcae02e804100be 0x73433382850f2d 0x84423581ba839b 0x78412584550136) (w 0x1654376843510a6 0x1ea433686910f3a 0x1b8c3a887930f46 0x21342fa85590e32))) (q (q (w 0x16cc0e686ff0f76 0x109419582db0b5e 0xd3c064832f0dde 0x253c09a813b0bee) (w 0x223c21683d507ce 0x1740208527106e 0x214a0ddc04911be 0x3241b9817b014a)) (q (w 0x149c09c813b0cc6 0x104387843d00ba 0x5dc4a684fe814b 0xcac4be86f504de) (w 0x10bc21683d507ce 0x1e3421a8469014a 0x1e4439f832f0f0a 0xc343ca870f0f12))))) (q (q (q (q (w 0xd7402085270376 0x12602488df0752 0x412052c0070695 0x1240ddc0410066) (w 0x73605488508093 0x16bc2fa8a5317c9 0x28f45d688d708d2 0x28dc20e8b950626)) (q (w 0xf8c1838519064e 0x85c3e4842912de 0x25bc1f186f10192 0x12402e8c0d0092) (w 0x1260198041020a 0x19fa108c3710f31 0x1d8a10bc6810842 0x35a125c7730842))) (q (q (w 0x108438340898112 0x1972183c0410e12 0x412195c65b0842 0xa6c467432f939e) (w 0x10ea1b9c16902c6 0x20dc20eca37066a 0x252434b896f081e 0x2782210c049084e)) (q (w 0x734082442588ee 0xcac12583070082 0x12421089cf042e 0x4ec0648139026a) (w 0xfa444740c980ba 0xdcc21380c911be 0x12402e81390276 0x10401981050082)))) (q (q (q (w 0xcc4e781ba8067 0xf940dd40338092 0xce0248033085e 0x10aa020c1390855) (w 0x1d2c18840498276 0x1dac380405d8f1a 0x6ee01988cc8193 0x1c8a0e6c8431841)) (q (w 0x3c4200421781e2 0x26642f1824b8066 0xcae01987ea860f 0x164a1b9c0330c8d) (w 0x120c52a44218066 0x11be0a1842e887b 0x64227dc1d10381 0x50420941919752))) (q (q (w 0xe5e14983968a4f 0x164e38f852d0ec9 0x16563c1852d0e45 0x16c644c8c250e59) (w 0xcc06489bd0e01 0x58c22486308b67 0xadc4744447888e 0xcc42b811a8bc7)) (q (w 0x1d9429587608beb 0x1e8c295879e8bef 0x1e0c295877e8c8f 0x1acc29586ae8d2f) (w 0x1e7429587988de3 0x1bde5af82aa8deb 0x1cb237fc3e3106d 0xcc31d47098fde)))))))) (q (q (q (q (q (q (q (w 0x176e0c185da8c77 0x30aa09ec13d0539 0x5dc38a473f8066 0x250439547418f32) (w 0xcc4c6476b8cf2 0x1eee5a986ac8f0b 0x47a08dc0330235 0xcc1dc411f8066)) (q (w 0x476019811c8773 0x1002201c0330805 0xcc1ff44018066 0xef601983bc87ff) (w 0xeea1dfc033077d 0xcc20243bb8066 0xd860198360880b 0x268a3e4c0331181))) (q (q (w 0xcc4de47d38066 0x1f0601987c08fb7 0x15ca3e2c0330f89 0xcc32045738066) (w 0x18fe019863e8c83 0x26ea294c0330a51 0xcc4fb47df8066 0x39e01980e68fd7)) (q (w 0x2a7a305c0330c15 0xcc3e747ed8066 0x1fbe0198a508f9f 0x1f42403c0331539) (w 0xcc0e447d18066 0x21060198c268393 0x209a2f8c0330be1 0xcc5c748278066)))) (q (q (q (w 0x2146019885e9097 0x1512429c0331459 0xcc2c345458066 0x16d601985b48b0f) (w 0x19ca301c0330c05 0xcc61a46738066 0x217e0198c4c90af 0x30f23fec0330ff9)) (q (w 0xcc64948638066 0x22660198c9c90f7 0x328a458c0331955 0xcc4bb48b98066) (w 0x233601988e49183 0x27d201bc033006d 0xcc41748d78066 0x1db6019876c905f))) (q (q (w 0x4623dbc0330f6d 0xcc39b41198066 0xce01988748e6f 0xcaa43ac02312f5) (w 0x1e4456e48dd9206 0xd5c50c48e58e9e 0x1f22474c4bf0662 0x22542f548f182ee)) (q (w 0x1e443a78836912b 0x2f0c56181f291ef 0x80c55d805f11fb 0x241c1b382cd028a) (w 0x285c290852503aa 0x120c28085070a92 0x128c25d84bf13da 0x10b44e7896507ee))))) (q (q (q (q (w 0x1d3c3c888f70852 0x41c2408c169203 0x10a2480c90107e6 0x223a472c3f311ca) (w 0xca481c7910e9e 0x6644fd40338146 0xaac156845704d2 0x16dc2a387cd05a6)) (q (w 0x1c5a22bc5e10bba 0x25c05485dd84b6 0x2af41c084570f6e 0xb34119868f01d6) (w 0xac40ea83670446 0x1e6c1a08525062a 0x119c24185010a0e 0x12fc4f687810f42))) (q (q (w 0xfdc251866b0976 0x1dcc48183d512ca 0x1cbc4728837139e 0x1e3c3a787910a42) (w 0xef21c0c9010ec6 0x107c34c44579366 0x26a41dd441f9852 0x229e45383b891cb)) (q (w 0xc7e18f82f50849 0x2922212c5cd06c1 0x1c5984901805a 0x179a48ccb670662) (w 0x216c1df4425884a 0x216e05488e48bcf 0x7c2012c0250325 0x24760c9804300c6)))) (q (q (q (w 0x106a291c5230851 0x8c0134949917e 0x253611d829a804f 0x10a24a8c3710f49) (w 0x2ddc286495396ba 0xac19649578502 0xa242ed83f315ca 0x87c5fe432d94ae)) (q (w 0xe1e06283868bb7 0x121a4adc0cd13b1 0x38c08e4961961a 0x25be0d3823892cf) (w 0x34235fc6bf023d 0x71a4bbc007001e 0x1a401a801f0332 0x47c08e81e503c6))) (q (q (w 0xd611487e30b16 0x265a0e3c4e113c5 0x2b8a4bdc9ed03b2 0x2e9a4bec0090d86) (w 0x674239498d8a0e 0xb6c01a82d888e7 0x162c5e040358b6e 0x3e42e049a38b6e)) (q (w 0x2cc2e049a78252 0x2dc401b40b3816e 0x17060db81e4816f 0x47a4d4c1b90fbd) (w 0x189c26e49af8146 0x189e09b812889bb 0x119243ac87501a1 0xc4c48289b58312)))))) (q (q (q (q (q (w 0x26ee1bf8784920b 0x131a2f3c5e70235 0x1a6a4dec21901c6 0xdfc20249d9935a) (w 0x27a616e86b293bf 0x20761bf881d0809 0x27d620281bd1315 0x21724fbc435141d)) (q (w 0x2f224fdc3650626 0x39a507c0110016 0x14541ad4a1595d2 0x29e441b4a298692) (w 0x30dc21487d5145b 0x2ea45168428948f 0x170c297882c945b 0x1ee41b58365008a))) (q (q (w 0x17241e483d100f6 0x291c2d88ba90852 0x271412d45c9986e 0x29261f285c8948f) (w 0x1492528c1eb16d9 0x80c0b28c63124a 0x12ec23d8a510407 0xca444984a3097e)) (q (w 0x237c44d88370622 0x16c41ef83e30faa 0x232a2e4c5c91492 0x237c41b8a3d1272) (w 0x29262d884290faa 0x294e397852d0f51 0x292621485191491 0x73c52ac7b30385)))) (q (q (q (w 0x12041a58330839f 0x130446f87b30946 0x1cba52bc997097e 0x292253dc7a50a5e) (w 0xdfc3914a838a12 0xdfc3bf4a858e42 0x2a16542852f0ee2 0x66c1df801f1449)) (q (w 0xd1c3e689b308b2 0x1334305861f0c42 0x1dfc3cf8799086a 0x1dc436d87490f16) (w 0x187c2578c408337 0x1ca421a84cd11fe 0x2a140cd852f0e56 0x19c53d8a8309aa))) (q (q (w 0xc4c4e182bd02a2 0x237c3d988050696 0x104420381ad09d2 0x29240e78a570852) (w 0x250c402419b8b92 0x66c5d481cf91be 0x66e52484290822 0x1dfc34682b7104d)) (q (w 0x3ac34644af8a5e 0x12be29784af0efe 0x130425184811435 0x182e46f84bf132e) (w 0x12e428189190a49 0x182c46f848108ee 0x1f5456e84288a07 0x2924413c8df0c43))))) (q (q (q (q (w 0x10a428a850c91ff 0x14bc3e349199492 0x5dc3d7494398aa 0x1e6455d87af81ce) (w 0x2a4284847d066a 0xa0433481450e2a 0x10bc52484e30522 0x17243b8891904c2)) (q (w 0x14bc207841100ba 0x265e47f8429082a 0x1784073859b1221 0x2a1419d83bf122a) (w 0x29ec54c87991223 0xce405483130646 0x6ac38a8669028a 0x265c62a82890532))) (q (q (w 0x14bc3b8877f00ba 0x101c2178a490b92 0x10a420a8411081e 0x265e48c826111fe) (w 0x29ec54c89110e51 0xce405483130646 0xa640d581450cae 0x1054203842f1492)) (q (w 0x1724390891904c2 0x1c9c38e88370e46 0x1eba14cc8ff0852 0x9840cd872915a2) (w 0x2a453e87011232 0x138c14881450cae 0x1c0414c89430416 0x246420a842f1492)))) (q (q (q (w 0x1c7441b85c90e42 0x23fc21489970e4e 0xa0414487c68337 0x246452489970336) (w 0x142419a88048337 0x145421484110533 0x66c0b3871d106e 0x29220cdca490852)) (q (w 0x66c297805d0532 0x23fc214840f0822 0x16c20cdc4290a2a 0x14b4395429987e6) (w 0x14b43e343398f46 0x263c0cd47af979a 0x1744296882c91ff 0x216e1bf885a9223))) (q (q (w 0xd6c09f8acd097d 0x20dc18883fb0946 0x6e410682ae9233 0x19e4073808301d6) (w 0x48c02f81250a8e 0x2a5434d85e1026a 0x265e32b872f10ba 0x1acc2f0805f14e9)) (q (w 0x19b43d4885d152a 0xe8c1f789970a5a 0xf5400789190732 0xd9418985950336) (w 0x237c41b842d06d2 0x172408b87d511fe 0x186444643998672 0x244402b805501ce))))))) (q (q (q (q (q (q (w 0x270c1b483390732 0x14e418843998b2a 0xe641f688df0662 0x17240cd88ff0faa) (w 0x1c9c38e83108733 0x2a5202ec05d0a5e 0x1cac53d87ff0fce 0x217434d891501ce)) (q (w 0x1c8c32b83650626 0xf542e4852f0e42 0xe642d8819b07ee 0x1e7c075831a8747) (w 0x4d448a868d01ce 0xd94189885d0d5e 0x1cb43b8877f0cd2 0xc341808aab0746))) (q (q (w 0x16c41f683f700ba 0x66c1ea85c90732 0x12cc248430d91fe 0xc6e21a861f1252) (w 0x151c33c80eb0559 0x125c34d860d026a 0x149415881b90c32 0x10d418d84cd09aa)) (q (w 0x10b41ab8a7b06fe 0xbdc19d872d12ca 0x29bc39185c90e42 0x23fc0cd830d0e4e) (w 0x128c4c2860a8637 0x28641ccc19b0b92 0x29bc39485c90636 0x23fc0cd830d0e4e)))) (q (q (q (w 0x256450c431b83be 0xc6c306c5b10747 0xc3417b88ff0b92 0xac62e431b8e4e) (w 0x2aec189803f157a 0xdfc4ec861f87aa 0xf541fb865714f6 0x1c8c2e487210676)) (q (w 0xc6c073819b061a 0x140450147e78e56 0x187c25d87c7028a 0xdfc25181f703f6) (w 0xfdc4b2842d11d2 0x1c8417b833b0702 0xc3453787230b92 0xc6c07388ff0336))) (q (q (w 0x18343f387270e56 0xbdc47f85c90e4e 0x1e541d1431b861a 0xbdc47f85c90b62) (w 0xe8e18d852d061a 0x51416689ad181d 0xf541bf861f05ba 0x7dc0fd81170676)) (q (w 0xe8c0cd830d0c16 0x23f455d460d8b92 0x31dc1668145107a 0x141c48385250c1a) (w 0x7dc0fd81df0a02 0xe0430583990976 0x172450b83f706ba 0xd5c55588ff14de))))) (q (q (q (q (w 0xbdc1d1819b12ca 0x31b44844399861a 0x1aba305c79f01ce 0x10d4305861f135a) (w 0x19a43cf8a7b06fe 0xe643b8877f0f32 0xc3419d83d50b92 0x66c1fb831b0a5e)) (q (w 0xc6c2978b090746 0x1a4429686788637 0x3ac078888d026a 0x45c1bf8abd0733) (w 0xdac1cf831314a6 0xfb41a58595008a 0x66c1ea85c90616 0x12fa1d1c30d0676))) (q (q (w 0x16c425d847b0406 0xdac0f584648407 0xdfc1cc8abd0626 0x80c08b80df14a6) (w 0x20cc5378357097e 0x16541fd87d51336 0x66c1ea85c90b62 0xc3417b833b11fe)) (q (w 0x2baa305c3a30636 0x82c0a288731312 0x37c0b282cd0386 0x1df42c88ba08c1b) (w 0x160c41485910556 0x39c041820d03ca 0x2544398123024a 0x74416781d5028a)))) (q (q (q (w 0x1494158860d002a 0x2d7423f816d029e 0x2c5422e84650a02 0xe2406f83f706c6) (w 0xd241ab85c90746 0xbdc0cd89650a72 0x20e305831b061a 0x256346852f0cf1)) (q (w 0x48e1bf80eb1579 0x746391852f0efd 0xe26357852f0d35 0x2af404a80f112c6) (w 0xc4c0e8837f0246 0x14e453d808306d6 0xcec0cd83d512ca 0x182c18d830d05ee))) (q (q (w 0x20e21685c9022e 0x58c0b387d51285 0x172041c08302d2 0x20c53784110faa) (w 0x66c47f830d0746 0x19a429786568107 0x1c8429787708337 0xc6e44b8720861b)) (q (w 0x292c01f80a50a91 0x177a052c8df100a 0xc54515857f0932 0x86430d43a3886a) (w 0x259419c45c982ee 0x25942c945df8e8e 0x294a305c0830e6a 0x1d0c4b2460d8702)))))) (q (q (q (q (q (w 0x186e394852d0f3a 0x3400980171221 0x1f9e23b8c328c3f 0x21ce32b80a90e01) (w 0x14b433680a90e31 0xe64202489790e6 0xd041cf85d9110e 0x18341bf85df0c16)) (q (w 0xc3c2ca83df0636 0x1012474c3ed0616 0x39c1cc81b916ca 0xc4c232816d0312) (w 0x2a4c54a861b112e 0x37c1bf88e90afe 0x177c2ca83410c1a 0xfbc1cf860b0636))) (q (q (w 0xc3c18583df07da 0x77c101430f87aa 0x149411d8b768407 0x10321cfc18915ae) (w 0xf9c2f681450202 0xdf41bf81170b1e 0x29dc36e8887080a 0xd0408a8ac10aca)) (q (w 0x32637780c886fb 0xadc498880905a5 0x14b4348871907df 0x11941898360881b) (w 0x22142d2816d0b9a 0x12822c7c2191262 0xd042c781cb0062 0x103435e86570e02)))) (q (q (q (w 0x223409a81390192 0x164c256844306fa 0xc441a783390106 0x1f5430f830f1272) (w 0x6a40fb87af0446 0x169621684bf0976 0x26c0de8031160d 0x1bb456782af0922)) (q (w 0x156c2cd85470c0e 0x135427e86330c5a 0x163c15882bb0a4a 0x86444681350cf2) (w 0x1cc432b870106fa 0xf5439286bd0e36 0xce404185930682 0xdf4446455b8192))) (q (q (w 0x14b4206879312c6 0x20c2c980c90ab6 0xc441a784670672 0x1f5430f830f1272) (w 0x6a40fb87af0446 0x169421684bf0976 0xc6c40e888c86fb 0xe7c1be83e70272)) (q (w 0x80c07381f70f5e 0xd0425f84bb0352 0xce404185930b2a 0xcdc4f04203885a) (w 0x80a1bec311129e 0x1044251842d0732 0x187c187808306fa 0xc6a101c5950faa))))) (q (q (q (q (w 0xc141f1861b0746 0x37c2ca82031136 0xc3c1ea87d50672 0x187c04185930c1a) (w 0x58c0b387ae8407 0x14b4380430f82d2 0x2e8c628437d8e32 0x3439c87e70e7a)) (q (w 0xf5430589650bbe 0xe7e10183e50c1a 0x1994388826905a5 0x1fdc3db440d8e52) (w 0x17942db8859081a 0x8cc36a84050bd6 0x1e5c4128341059a 0x20c3ae8c2d0ef6))) (q (q (w 0x24c4389440d8562 0x3ac0b6854715ae 0x15fc34588a70bc2 0xc5415883a306fe) (w 0x25c12d870a8ab7 0x26cc16983bd04d2 0x114c2ff85fd0b6e 0x1df4391865f086a)) (q (w 0xb3415883150ab6 0x22943db42cd8466 0x96c0b6809708aa 0x2392119c23315ae) (w 0x2a413482d38432 0xdfc21a82330e0e 0x1c7c3ab875f0cb6 0x31da119c083059a)))) (q (q (q (w 0x8cc60a8c110746 0x141c2928c63081a 0x12ec23381a90a02 0xc7c20884a3097e) (w 0x1f5408b80df073e 0x183410183e507ee 0x1ca2101c3d50106 0x29ea119c79d0a5a)) (q (w 0xf9418683d5135a 0x80c2d883f70336 0x6e4257895e859b 0xb341c48341026a) (w 0x174208842d0406 0x80c14c85b107da 0x2b942838810859b 0x1c0218fc7990e2a))) (q (q (w 0x2a418f852f120a 0x2a54549857f012e 0xdfc1ff85e510b2 0xf540418a7b01be) (w 0xfdc0cd83e5061a 0xb3407382030b62 0x3ac04a42cd8682 0x80c4cc8389026a)) (q (w 0xfb402e8411085a 0xe7e10182990b62 0x10121d1c52f0f31 0x17643f18887073e) (w 0xdfc1ea83bb0bc2 0xf94186834114f6 0x1ca21cfc2030b62 0x2044f043a38746))))))))) (q (q (q (q (q (q (q (q (w 0xc7c1d1852f10e6 0xe7c04b80a90b96 0xf540418a7b01be 0xfdc0cd83e5061a) (w 0x16c41f6805d0602 0x2061a082030532 0x101218fc20312bd 0x258c443809501d2)) (q (w 0x10441a781e30b06 0x16c41f6829900ba 0x1d243c58c6d0406 0xe2418f852f0db6) (w 0x66c04e80a70146 0x39c166834107ee 0xf94186837f0102 0x39a02ec2030b62))) (q (q (w 0x162c0f180810372 0xdfc02e83bb0bc2 0x16c41f2830d07aa 0x29ec04080e70406) (w 0x17610181d10406 0x20c38f852f0ec1 0x174297879e8103 0x20202ec2030102)) (q (w 0x17602e820312be 0x10941ff40958852 0x29ec542879f0682 0x14bc04a81d1080e) (w 0x2a1c1d1409d92be 0x17404e8313062a 0x1d2c04a88370b62 0xc344af852f0f1a)))) (q (q (q (w 0x25441b840f083a 0x257c297874b0f1a 0x2d6204ec05d0b62 0x30dc39c40a794b2) (w 0x66e2e7836081d3 0x1422053c5e9014d 0x2dd40e8c9e31396 0x1662101c05d0106)) (q (w 0xce40648acf014e 0x25c065820306fa 0x3a408b8a21079a 0xdfc1bb809d00ba) (w 0x1741cc842e814f 0x17461b82028533 0xdfc0538299022e 0x2743068377013a))) (q (q (w 0x165402e8620814f 0x29c39e809d014e 0x80e28c8428814f 0x174284805d16e9) (w 0x114c50684048533 0x1cf407584350682 0x3a42e383150e8e 0x3400980170e86)) (q (w 0x11242338c0b111e 0xe0414c84770902 0xa6602e809d014e 0x28dc23389f70635) (w 0x24e451e84bb0466 0x101c2078519106e 0x174187861f014e 0x183414c85950672))))) (q (q (q (q (w 0x29e02e8429013a 0x2234203876b0e45 0x10bc09f8429014e 0x29dc19c423380ba) (w 0x254203859501ca 0x4fc119852d0d22 0x17421780a7111a 0x29c20a81448467)) (q (w 0x10a4119805d085e 0x37c4ee423380ba 0x8cc5a880948533 0x8ca166c05d013a) (w 0xc3604e84a5020e 0x5c34f89410b8d 0x105441b800d0026 0x59c053805d0852))) (q (q (w 0xc3602e8a59061a 0xc343a384c30465 0x10a404e8167094a 0x41c188430d80ba) (w 0x104420787470f12 0x1204284430f8852 0x112c28f87470622 0x10a42078411061e)) (q (w 0x101c0788a76861f 0x29c16e830f0852 0x17404e8233061a 0xc3e52c8a76861b) (w 0x120428882910289 0x138c2148415106e 0x1de421780a70466 0x17404e830d0e7a)))) (q (q (q (w 0x12943bc84c2814f 0x1cf416680a718ee 0x10a4186809d0466 0x2b7404a405d80ba) (w 0x20c2c9875b0e6a 0x305202ec05d0102 0x278c271829912f6 0x128c52686d08103)) (q (w 0x2fa400a80110016 0x138c040897b13da 0x11dc6198299089a 0x12ea040c9e3038e) (w 0x98446b4083982e 0xc44270850d012b 0x17425284a30f8e 0x20c24184810faa))) (q (q (w 0x133c12282da813b 0x16bc2fc861d08aa 0x24ac13887c10c82 0x119c02e850d09aa) (w 0x641b384350f8e 0x120c00880150016 0x30b404a84ad0faa 0x20c241805d0f8e)) (q (w 0xa6c1cd8a208033 0xc44270850d0a4a 0xda450b83490b1a 0x25202ac0550fc2) (w 0x28a4188409580ba 0x25428640a789c2 0x56c25f81d7014e 0x20c240809d0032)))))) (q (q (q (q (q (w 0xc4c45640958faa 0x10d432085f908a6 0x25439587290e5e 0x1f5402e815b00aa) (w 0x20c241848108ce 0x12fc00c8c6303ee 0x29cc2814055813a 0x12fc4d88b7b0d86)) (q (w 0x1740e68528812b 0x15404a80a781ce 0x6463181f70106 0x29a02ac09d097e) (w 0x27400c84bf03ee 0x318c28189d0812b 0x88425f87b903ee 0x6402a8009012a))) (q (q (w 0x140a00cc083013a 0x138c2868237145a 0xefa00cc0830032 0x20400c405586fe) (w 0x31c34a401991be 0x32c1e640838012 0x2561bb837f0eaa 0x2da433f87c10bc5)) (q (w 0x1424286848104c2 0x31ec60a84a50e6a 0x1874320409d887a 0xf7439b40a7899e) (w 0x2541bf86a10eaa 0x19043f785f90c3a 0x1d8c3af8757086a 0x1c7c02e809d09aa)))) (q (q (q (w 0x25604080190eba 0x13541bb81d10ea9 0x187426784d318ae 0x1d8c10c84350c82) (w 0x1d7439a875f0eae 0x20400c80950e0e 0x9e432d408180ba 0x27646b8722812b)) (q (w 0x4720e3c0350ae5 0x18fa0e6c32b10e2 0x10c03141d195fe 0xb0a110c8c70302) (w 0x26bc32542338282 0x3940e442378286 0x9c650485728393 0xa6e168805d05b5))) (q (q (w 0x14a2161c11d0d45 0x253428742cd8a86 0x24a429442db8a12 0x7bc01281ec861b) (w 0x7be09c8832804b 0x20da0cac1610329 0x914095431b98d6 0x9161a082cc8257)) (q (w 0x107a166c8670ae5 0xa34441431f8276 0xce6459876c851b 0xdfc1bec3410809) (w 0x1a8435286ad0d62 0x2b3c2788afa8713 0x17ac2cd80af033e 0xdfc2f2861d10b2))))) (q (q (q (q (w 0xe6e07188628733 0x19da1cfca3d106d 0x4ec0a0869918de 0xd561aa83648747) (w 0xf7602e87f30e45 0xba417381a711a9 0x1036075840287db 0xb4415b805d0c75)) (q (w 0x109622b832a883b 0xccc5374457862a 0xda41b5842d085e 0x1e343a586fe8907) (w 0x130e1898032895f 0x100a278c3190a65 0x776203877f03ba 0x140e3c6874b1555))) (q (q (w 0x12be21684af085d 0x268422e84350f31 0xc0c63680df0ec2 0x266c20386fb0f3e) (w 0x20dc19b83330822 0x10bc3c6874b085a 0x1dfc3b887a506fe 0x1e92288cad50ada)) (q (w 0x1e9c13780eb0be6 0x144433487150152 0x1dfc28184111336 0x10bc51884070d1a) (w 0x1d2c2578771085a 0x19ca257c05d0f1a 0x31c2281c26f0432 0x22c62d88f3036a)))) (q (q (q (w 0x253c01880d7069e 0x1e2c36d874907aa 0x1d82288c78d0e96 0xc3c207883714be) (w 0x1dfc3c6874b0852 0xf5404485108a87 0x133c4e984548113 0x22413084ed09e6)) (q (w 0x46421a87710a86 0x17e415f877f0f3e 0x159c2b488f90ab2 0x140c38a811f0aca) (w 0x1abc34687a70f4a 0x24942548c548113 0x13b616f827f0506 0x5b426784eb08a9))) (q (q (w 0x13b412d825d041a 0x109c4a788f90bf2 0x10d42a185650ace 0x1dc415f879f1082) (w 0x1c5404480970146 0x1abc3c6874b0a06 0x50c3d287a70cd2 0x22602e813b0282)) (q (w 0x43c3b083131265 0x37c3bf8543190e 0x43e35782bf0f3e 0x1dc405181190efd) (w 0x1e940448799021e 0x504346813b0d5e 0x1e9c02e81430cd2 0xe3c0814089895e))))))) (q (q (q (q (q (q (w 0xd3c5f8408b8116 0xeea081c78d0e96 0x40c2de83d90116 0x7744e787710146) (w 0xb443c587490a62 0x50c33481410d1a 0x221c2af808909d2 0x4742b388590aca)) (q (w 0x174257813b0d5e 0x12bc0a0813b057e 0x4ec15f408b80ba 0x40e02e84af0282) (w 0xb441ba85b90a61 0xd4404484e900ba 0xbc4c5410f8116 0x1dc43c586db03bb))) (q (q (w 0x1dc405185e70efe 0xbc25843758d5e 0x273c203877f0f4a 0x1b6c087835f06ea) (w 0x2240a186690f16 0x1594443808b06a2 0x4ec3578103023a 0x1dfa017c05d095e)) (q (w 0xbc045810f0686 0x22e1f985ba805f 0x2172081cb150211 0x3342e1410f87b6) (w 0x17431f4343818a 0x2de42718c5486bf 0xbc01b8287176a 0xc3424b43758302)))) (q (q (q (w 0x1ac42118716861b 0x17446b869a871f 0x19bc4f3868287b3 0x1c5c52286b0895f) (w 0x13ae60e85288963 0x2b3a276c2190fbd 0xf6c05483bd10aa 0x140e618857289e7)) (q (w 0x99c15a80ef0239 0x18ec3f180ad04c6 0x1742b981bb11ae 0x2e4c3d440ad85a2) (w 0x1446050863481df 0xb9c0d3823b06cd 0x28408f454385d2 0xa0c13f8c768ab7))) (q (q (w 0xf9462380d08abf 0x15fe31d869a8adb 0x29a2c7c1f70c55 0x20043aa40a7886a) (w 0x1d5c3b1875f0eba 0x15618a80548b27 0x1e0406ec0dd0ef9 0x169602e832a8b2b)) (q (w 0x1346268837f0b29 0x1a6a2b6c56d0a19 0x2fe41af4595823e 0xd7e35886ab117e) (w 0x1cd22d8c0a30375 0x186407345b991be 0x172e3f3874a8b77 0x4b22efc0a90779))))) (q (q (q (q (w 0x4b602f881900ee 0xdaa2f1c9650a1d 0xf1401f45e5807e 0x8d45bc810c8bcf) (w 0x97412d8bb90302 0x17b601b828709d2 0x17ce01b828716f1 0x29b40dd813b0d41)) (q (w 0x6045da8c15047e 0x17b404b8037050e 0x2db4243423f8be6 0x260428583370be7) (w 0x7e41d28957046a 0x1e439a8287119e 0xb921d2c03716d6 0xa1c11f83a51902))) (q (q (w 0x244a11fc5ed006e 0x2ed20c0c3b30302 0xa1c1728c810a2e 0x1ecc0a843a5806e) (w 0x17f60f9836b0056 0x17f4015805f01a1 0x121c45a846515e6 0x255c1fc80d9066e)) (q (w 0x32045bd807914da 0x37c01b828716d6 0x7ac2718bca8bff 0xa1c46785ff176a) (w 0x8fc1d281f9006e 0xbdc1b6423f8bda 0x116c1b542f785ea 0xdc143850b06db)))) (q (q (q (w 0x10943e486a2874b 0xdac44983130276 0x17b604b80e707aa 0x17b405bc36d016d) (w 0x6845f781d514da 0xdc14388cf13a2 0xdb612a802902da 0x2dc175816d0bd9)) (q (w 0x2de1b68037050e 0x2dc2f6c51713c9 0xdc143836d05ca 0xdc64f83a4816f) (w 0xa405b81611186 0xa1c2f68c94816f 0x1f644bb425584aa 0x49403080451152))) (q (q (w 0xa414381851466 0xa601b80b704aa 0x23142b68bb111cd 0x2dac03c82870276) (w 0x29b205bc029006e 0xa1c01480b71902 0x26bc3404029806e 0x29b205bc66f0c96)) (q (w 0x39a12ac1410596 0xa412e816d059a 0xbaa014c037050e 0x6e43af436d9626) (w 0x4ec35081b310c6 0xa41d2c1410367 0x3202014c23f01ce 0xa1c0148a6d06da)))))) (q (q (q (q (q (w 0x2f32014c037047e 0xb9211fcc550a56 0xa0c0d081850bda 0x616141816116f6) (w 0x218a0d0c2831655 0x38c63280e7121e 0x50409d86910d66 0x2caa0d0c52b0342)) (q (w 0xafc431436d8276 0x15b617382cb057f 0x1bc42b68141057d 0x191c07381b906da) (w 0xa0c0c281a118ca 0x186434b41858052 0x124a0d0c0e70c8e 0x115215fc4350966))) (q (q (w 0x7d40f6816d096a 0xdb629587a9086a 0x88c018854b11e9 0x6f41b681b5179a) (w 0x24d42fc82bf035a 0x1e4c58b85650ace 0x1ea407887510dc6 0xae437b42bf8a56)) (q (w 0xdb647c8829172e 0x218433682bf0d21 0x191c29587950ea6 0x37c5f586f50d2e) (w 0x17ea15fc1a11542 0x251c00a839d0dfe 0x1a543b8827f079a 0x25c051825d097a)))) (q (q (q (w 0x1e343a588610cd2 0x14941a1839c8967 0xb240fa8b9f0086 0xd5c50f439d82ca) (w 0x9744e283430956 0x315413f85db04b2 0x1dc453c8837073a 0x1f4c2b3885917ee)) (q (w 0x1e9443086690966 0x1e343d3874b06ea 0x1a5c55082bf0d1a 0x1bfc18141a18342) (w 0xafe2178833085a 0xd0e09d878d0e96 0x14ac3ca8753057d 0x684378813b0686))) (q (q (w 0xa60c280290bee 0x2bcc02f81e910e9 0x36461184870bfa 0x2a8c5dc8bb5066e) (w 0x2b5427183f91736 0x36606f8287108e 0x14042928a6f06c9 0x6845ba89f08343)) (q (w 0x211c5bd88cf08b6 0x68606f8a4d050e 0xabc16184cb0771 0x2d7c07186a48587) (w 0x2dc0dc84970586 0x216443887fd177e 0x162419d8829126a 0x7941ad85830b0a))))) (q (q (q (q (w 0xf5445482550276 0x145427083130622 0x2dc4503845d1866 0x32640eb81a10a16) (w 0x29345f782c907ea 0x2e9c06f816d031a 0x211c07388cf16f6 0x6ca0c6c2871466)) (q (w 0x39c519818d04aa 0x6360148287030a 0x2ed419b89810be5 0x138c1fc8aa31772) (w 0x6861438b79182a 0x62445a80d916f5 0x2a6c64740d9850e 0x6345bc81a101b2))) (q (q (w 0xa414388cf030a 0x3441e288ac8053 0x2de4b380b681b3 0xf5a0c2cb1500c1) (w 0x22b20c6c16117c2 0x2cc41b1842d0276 0x10b409281848343 0xcd441b848904be)) (q (w 0x2fbc5c381a106ca 0x128c315800b0022 0x148426084bf094a 0xa0c13f87d501be) (w 0x2c17182be8017 0x2c8a005c7d50a42 0x33406c41858faa 0x8d41fd825b0bb6)))) (q (q (q (w 0x12e429283a1124a 0x36629082e107ae 0xb940d0c51b097d 0x218441b842901b2) (w 0x61409d800b0faa 0x1a941ed89fa81b3 0x6ce3c187670cbe 0x8d635186190edd)) (q (w 0x162c3f1884118c1 0x2d7c2f5840084ab 0x39c11a837f04aa 0x1140d98839046b) (w 0x279c3be41b381ce 0x95430485eb0d5a 0x54c0d983690676 0x6ce07380d104ae))) (q (q (w 0x6cc00780611711 0xc8426084991362 0xcd451e8323064a 0x263c2148407100a) (w 0x61409d80d9060a 0x16e43ea88610016 0x2e01485211542 0x18600583a501cd)) (q (w 0x31fc4558ad51829 0x2e005802900c2 0x1863f589ff0be1 0xecc4638bb10441) (w 0xbac09d8b791736 0xa400581fd1756 0x9fc141847881b3 0x2c0fe8bab01b2)))))))) (q (q (q (q (q (q (w 0x62446540d98052 0xa1c26088b70bae 0x2eac13f82830766 0x2de45ce41b383fa) (w 0x2eac0b081808443 0x12fc0ed822103fa 0x2eac06c81b31106 0x2e014800b03fa)) (q (w 0x96c0b680970f91 0x2004391402984b2 0x1cac39487210e5e 0x1ca4053872e81b3) (w 0x4ba053c05d0e56 0x292c00c405b80b6 0x112c0e941b386ba 0x76e1ef856a83a7))) (q (q (w 0x222a040c5210101 0x1f544a542218a5a 0x95e46f833084ab 0x283a12fcc371395) (w 0x9bc279428382d6 0xb0e02f8bb6857f 0x462191c11510a1 0x1742d941198146)) (q (w 0xb4402e82d8864b 0xd0e01585e68663 0x20ba1b1c52b10f5 0xa0454d437580ba) (w 0xe86062897c873b 0x39a1d2c1fd01cd 0x247c34c445b91e2 0x11e60a0842a88bb)))) (q (q (q (w 0x7f45cd8bd90301 0x259c071882a8967 0x13861b88088896b 0x9ec27e44f38016) (w 0x182415d86330942 0x13540dc8475158e 0x2e0c29280e70446 0x128c25f82e103fa)) (q (w 0x1a7c3548311069e 0x12b40a1864d0d26 0x1ab41a084670d66 0x19bc35280eb0016) (w 0xf5c19b83d50282 0x23ec073427b8276 0x11940b6818908eb 0x17ac35583130b16))) (q (q (w 0x1a8c1c486e50246 0xd741ea827b07be 0x1ab41a086b101be 0x19bc35280eb0016) (w 0x2f52091c13b0282 0x10a213dc4050996 0x28dc11a41238246 0x7f428c8a3d0d62)) (q (w 0x109c20386a50282 0x103c354869f106e 0x48c61c81230276 0x48e09d800b16c6) (w 0xf7e20584090b79 0x102c4c581bd0071 0x1e3c1a08a77147e 0x2c3d087730dbe))))) (q (q (q (q (w 0x15a42e6856501ca 0x288c33340399592 0xe420283410ede 0x3945648565110e) (w 0x50c34787810016 0x16ea01cc1230282 0x48c25f87a103fa 0x14642cf44098f02)) (q (w 0xe420484a30e9e 0xe629580890f22 0x31dc6298119181d 0x8d457841198d96) (w 0x39c05b85691086 0xcdc27283fa816f 0x2dc20384290a4a 0x30dc1cf8a36816f))) (q (q (w 0xa44e28427081e 0x4ec0a180b70bb6 0x112401c81230282 0xf5c17284b901ce) (w 0xf5c2248c75191e 0x128c1ad4029926e 0x253c61c834d009e 0x5ac0088b5f061e)) (q (w 0xd742af81191822 0x50409d81430016 0x9fc1eb84490246 0xa41718bd905c6) (w 0x112425989370072 0x6345f6401187ae 0xb1416482df16f6 0x2241eb84490022)))) (q (q (q (w 0xf7c53b40118a56 0x12b429887a301ca 0x1e4c348878309e6 0x2c16880110ea2) (w 0x2a008c1230282 0x28c32f402986e2 0x4600880368073 0x18e45ac404f9156)) (q (w 0x2263ff8583110e 0x31dc62980eb1822 0x13c4608c7f15aa 0x2a05bc00b0022) (w 0x8cc63b88c10112 0x13c0088c7f016e 0xb2c01d80908233 0x30bc49e802300ca))) (q (q (w 0x3c42d480731766 0xd74608811901c2 0x31dc46081df0016 0x4463f80b70466) (w 0x14ac3464011809e 0x138401b403b8d22 0x183a008c00b0022 0xde0b08011050e)) (q (w 0x2bf40868bed04b1 0x13e008828709d2 0x445cd828716f5 0xa6014802e80cb) (w 0xbe008828704e9 0x2a8c1ce898116d9 0x974005835d02c2 0x192005c011050e)))))) (q (q (q (q (q (w 0x4414383f50bda 0x13c5bc8ba680cb 0x441438037073a 0xa4166406580ca) (w 0x812039c16d01ce 0xbe01b8073005e 0x2de40c4800b009d 0x441438037005e)) (q (w 0x322c027400b80ca 0x2c1fa8b9b0592 0x42005c01100ca 0x2092005c00b0a42) (w 0x460e888f909a2 0xbe32f80a10e15 0x2b1201bc26f0f89 0x2102027cab70352))) (q (q (w 0x18a032c5a31056 0x19da031c009001e 0x2843f5407381ca 0x2de4d185728123) (w 0x1c8a086c45d0d65 0x1a6c08cc05d0a06 0x5ae0fd858e8247 0x2a520c6c3150771)) (q (w 0x221c42c84050d6a 0x8ce1bf85650ace 0x41211acc790ec1 0x199208bc1170016) (w 0x6341dd87110152 0x193413c86b284eb 0x1a8c4a486a484ff 0xf541fb83e5083e)))) (q (q (q (w 0x1ac4413883b0d56 0x57c4c684ba850f 0x6416e84a502ca 0x12fc0fb800b06ba) (w 0xa1e14382dd094a 0xa1c166c97b05b9 0xc3e3758524850f 0x203a1a6c5191479)) (q (w 0x484292435b858a 0xd661ac84aa8243 0x19ba1cfc05d0a05 0xee602e869b100e) (w 0x1cac38989170f45 0x174403871c87bf 0x19f428a850d05c6 0x10440b38311082a))) (q (q (w 0x10bc23e8429081e 0x121c5fd80808623 0x1d3c3a380e90e86 0xfd623382ff0e7a) (w 0x10264dd88051421 0x6e4183883b04f9 0x7d4073841f16be 0x174014813b0286)) (q (w 0x9f61bf83a90812 0x9f421a88050eb9 0x104420a8407085e 0x2fec108427d8852) (w 0xcd4240846704fa 0x101c18883f5106e 0x8460b3842902be 0x17ac09d87e30ff9))))) (w 0x3ac4dd840100ba 0xdfc108868b085e 0x8462148407082a 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,14499438098204019736582),(5,1581239),(8,126039002773623529552928818),(10,1026919682631073939),(12,9187564034978701901902),(18,8486322025807343861928),(19,14429577351),(20,131954348843137),(23,819738701105192983),(25,3247018808625449877529),(26,1072094763337013074250831249439),(27,4722911482202137485337),(28,684596627222290455),(29,1117024659453255708),(30,66498447197157976790245524),(31,1035947225669755014),(32,120960775872665),(33,96768768655499),(36,120960776151199),(39,1040455770481967273),(40,614088687900872197106937569428),(42,103367400792108542871592982),(45,932332544376094855),(46,1572993),(48,6789226048229694758938),(49,113260302065807),(50,85765933842463),(56,127242468005662085500534803),(57,6715317454403549782043),(62,8892366596801189044418),(64,136905372663886),(65,100616455315591),(68,5903440038780266209306),(69,136904701501641),(72,576490990953775129),(73,14315123789751604494361),(74,7600743172037384085561),(78,105561706938424),(79,1085468127255666827),(82,9187514501980541804748),(83,1035933475196633138),(86,3689646088055135944735),(89,716156463526002802),(91,824241203771351087),(94,828762948696744071),(100,1116998272919207993),(108,13651626560119993008178),(110,13651113095330674720818),(111,227),(115,1425454),(116,14497112150),(118,14351864145615215878150),(119,13577920593637564842087),(121,14942272563556993163270),(122,2434136759790973803798492227059736),(127,127008761110697),(129,8523413676186657964167),(130,14362787926),(131,136905372827849),(132,1040432130981970062),(133,7896138818633998917771),(134,9150449851754554531870),(135,544983388365512729),(136,188572351324182),(137,1396217599444803639),(139,1753174),(140,12885426207),(141,157232243359766),(142,19193389082),(143,19193389078),(144,9187541519178313179296),(145,12886196288),(147,13355929156955451023407),(149,59822521210098784730594229708680224808),(150,932341340871843987),(158,614076596982460083579682824349),(165,203417369329699),(167,873790146729820294),(168,873792345753075846),(169,873796743799586950),(170,124804368777350),(171,14905419600110310195234),(172,614076899472173896322188918918),(173,873793445264703622),(174,873797843311214726),(181,8892357563211104788655),(190,10846928735012546469894),(191,10847144907794660253702),(192,8412539555311223431340),(194,132505044271264),(198,12618036865563303231567),(199,1040438728521531560),(200,9187577558973267247304),(201,1035927981128999046),(202,131954281717937),(205,235850546364486),(207,12617969311018801094687),(208,16174784688),(210,1049435481946030249),(217,616566985757434843652125376704),(219,30225580708309479234822183),(221,8590188566),(224,783720904639381663),(225,11544125578),(227,38689315873756188189671455),(228,10551947467966604615705),(230,8590188570),(231,1040456873080905932),(232,576524531696025650),(233,130304208887976),(237,119311441690744),(238,247615514129579597171806904330),(247,125357345988761),(255,16174817453),(257,1941720),(259,131954281685166),(260,1035933475129811008),(263,247607957162471252242194317318),(264,616564567462902601141235441751),(267,105557411487771),(270,282280554095039643588122443794),(272,175929981149225),(279,126034796609696959604080660),(281,86748065027360149872500762),(282,8855473096552094556231),(283,86445317270823745630756892),(284,101167352111273),(286,1035891143059628115),(287,9150666023438097121409),(290,4722852930459380867114),(293,1558296054712647711),(298,1117025214578606280),(299,1035945575932575944),(303,8597218685024632193230),(312,70373106745400),(314,846820506821127387566534443087),(317,60154584807748857885839356254906302490),(319,9150296712868308394014),(321,8412526041763293757582),(322,4464621029226359300121),(323,1121528812259229726),(326,8892199941622327533721),(332,136904701575337),(333,21475369016),(339,916185041101089603360561643547),(350,1049465171377447046),(351,4464630027628312977433),(353,69521130766646066038259846),(355,869290946961080477),(358,1121528813869842462),(361,34759864332735812970405910),(363,1441222253865263145),(365,75264192533143952200892568),(366,1121528809910419486),(379,13893132430),(382,1805998431794724930),(385,1117010369224900760),(390,576519582752784426),(391,9187564045974690799804),(392,9187528014428624003245),(397,8892371100401084678320),(398,1468229558850871302),(399,7896075758342134497303),(401,284753714164316751168299835417),(402,74960485185570012660121622),(403,127008090284233),(405,3506304),(406,75264155630656302175609001),(407,136903963099222),(408,21475369020),(412,12766074746089203302426),(414,247615514018881117781284241414),(417,126458401448087),(421,13691871370),(422,132505983852743),(426,121509928083654),(428,131957301903532),(429,12953493657),(431,8486367051904052510750),(432,183623744045126),(433,544997684231733304),(435,98967590600818),(438,69293554727897503245390334330145226781),(441,2842752),(442,1035933472109625382),(446,12765628834200420999194),(448,16712081522),(450,12470404365078758055954),(451,972895731307700371),(452,12766074727397505351706),(453,121510397894802),(454,14228807826),(455,55011954477051661538344986),(459,869290946692645017),(460,104878779481598909382844447),(461,25841342079005),(462,9187559539074045223080),(463,12885647391),(464,8486470661088258408595),(465,10552406904956309332022),(466,132504104607790),(467,4243161012903637934102),(471,103915661418662),(473,8412526042313250930856),(475,788217906391597191),(476,105563720744990),(477,1540279456911474710),(478,1540279456911376406),(479,1540278906820018198),(480,977399330801049742),(485,118761685803158),(491,16175136961),(492,105563719925790),(494,1441257444344545336),(495,11807033205447032045674),(500,136903627759817),(502,8412584595705812050080),(503,4243043901718992756762),(504,9187505488733100589209),(506,75264229489695689415131228),(508,136904768413877),(511,1558296054712647754),(512,1558296054712647706),(513,1558296054712582170),(514,1558295504352788506),(518,1558296054712582173),(521,1121521664561250461),(523,1026942224498704541),(524,1666456664415027250),(525,34760233285634986286137366),(526,532509),(527,963870386419859479),(528,576517380843626538),(529,3247018808627060531226),(530,576509136654090262),(537,1630427866859126826),(539,503637843795665278203456558679590902759458),(540,194621209362531),(541,136904768725208),(542,1121528812863414441),(547,127008962429102),(555,4722830402015615115286),(557,783682963702538262),(558,7084369466306188484638),(566,788217906391621767),(567,14497095833),(568,927821796849270897),(569,36271648864092855810228258),(570,166037933613094),(572,120960776151197),(577,125358218412174),(578,1121521664561520799),(579,1080992019110232232),(580,1117020816129196200),(581,9150666051479267508390),(591,269902968788123804504984715298),(592,33853944681719847509622818),(595,9187564032778806100141),(596,1098999269116313773),(597,131957301805228),(599,12765858553516215844892),(600,1288129559590223959),(602,32988167659549),(606,116010759012502),(609,7342200505934446542873),(611,3209985700644520189978),(622,1819518578539003956),(623,1675405039931916340),(627,1085494518219399344),(629,8590811183),(630,576523977913352218),(632,963148483613934191257938182154),(637,851275998561566879),(641,8590680095),(648,576510783773728793),(656,16712081601),(657,136903694721208),(659,1121521664561520797),(660,3473536),(665,14351864145614343323654),(666,113810661818503),(667,1914070526381473803),(668,136905372786893),(669,113260301787166),(670,15089887040847405711394),(671,21139677226),(672,3449143),(673,9039773894211399843954),(674,70371898638374),(675,3547451),(676,1035947225669820618),(678,14315123789751604543522),(679,14499591230488700059682),(680,14647165183078376472610),(683,3318037),(684,3449113),(685,157233854013465),(686,3186971),(688,1950109220213071898),(689,932341341543014539),(695,14794739135668052885538),(696,1769969634775760962),(697,3539072),(698,3187043),(699,3187015),(700,788217906391629963),(701,3186983),(703,864777998464155678),(704,136903627702466),(707,70375656841263),(709,3547439),(710,968374535870169230),(712,1414189110893363247),(713,13651626560120932646962),(714,1288135057147953174),(715,16107815018),(717,3547447),(718,12618550336945597931607),(720,100616455241779),(721,10469236763),(722,3506368),(724,810742502202261534),(726,711649014735487006),(728,70374582902809),(730,864777998464188438),(731,3547457),(732,1597518),(734,1824012830304206914),(735,1035908187906162790),(736,91277589026987059999793195),(737,1080944184179867760),(738,1837523629186318402),(739,702641815480746012),(740,35063091983885840643645482),(741,136904701403248),(742,3481935),(743,3514703),(744,1116972981198831736),(745,3187027),(749,968375087236817043),(750,828760198038306870),(751,12617969311017995788313),(753,9187523509178924023992),(754,8486479672687170011270),(756,3514715),(759,1288077325875011610),(760,70372771119130),(762,2066283055127776673814),(763,1117024662808698958),(764,3449191),(768,131955221053470),(769,70372771053594),(777,122408203798455938494070850),(779,3481969),(782,3449203),(787,869282149592932502),(791,3449209),(792,8560329705972183711912),(794,70374851338262),(795,69823436044572409723961478),(796,1310813),(797,8590467132),(798,1116994424628682904),(799,3408000),(800,3440768),(801,1441222253865271325),(802,38689869442725882091987023),(803,136355549028458),(804,4722848418613416312911),(808,684627416971264024),(825,252231819058208793),(826,13761568335255637671942),(842,100616455241874),(843,136355549028442),(859,963853886832238615),(861,819735405792378934),(863,25841342078998),(867,927821796849270862),(868,1302685),(871,80273610948698),(874,126454307012635),(876,9150670554529273585864),(880,711631420468715567),(884,284754017687187865070553219097),(887,1116992773347090489),(888,1117024659587473438),(889,7637740263871517638790),(890,1117024664419311718),(891,11585266932798737317938),(892,824246703410585742),(895,1026942225639727298),(900,1080969474155085885),(927,8120705079),(928,8855473083357954695207),(950,12766074746088867758106),(954,7637776301465502171283),(962,576511335945879578),(981,10604478491),(982,196819561537571),(984,2941231),(985,13892935819),(986,1035913683047817277),(987,103371644007116257754800150),(988,118761685901447),(989,86866720808990),(990,13872496542763753201752),(991,126450682552347),(992,3383424),(993,3088695),(995,864790096045736000),(996,25841073643542),(997,7600743172038122463310),(998,3481959),(999,4722884455657577693222),(1000,544999334170386520),(1001,157232243384342),(1002,1974501),(1003,100615380738099),(1004,127008023109834),(1005,576491542320398358),(1006,113812541137055),(1007,70372099964954),(1008,13892804747),(1009,3547423),(1010,1360143716006092842),(1011,136905372786883),(1012,8412710711340395880598),(1013,70370824765462),(1014,1558296054712647709),(1015,576524531696156754),(1016,13892698183),(1018,166033168457775),(1020,8486470661086043586694),(1021,932341891634348191),(1023,20267753519),(1024,111829881547431942942285874),(1025,11437526296992653131814),(1026,13893206214),(1027,8590467101),(1029,16711393433),(1030,106113543618702),(1031,106115490029721),(1032,1044962122311065775),(1033,559606930624056423382736355374),(1034,13490192537),(1035,968361891486441614),(1036,932341340871843994),(1037,963850593868234838),(1039,1121530463204606105),(1040,125907034644600),(1041,1085473625417785504),(1044,3416379),(1046,864771402066083904),(1048,1679520),(1049,125357345996953),(1050,113262583488576),(1051,125359158264002),(1054,716150961873731630),(1055,864749957629435968),(1056,19194413087),(1057,3481903),(1058,28521652262),(1060,8523413693231168536710),(1061,1288059732078338073),(1062,3383607),(1063,70126220951324129169359015),(1065,4722884455657577725994),(1067,7583834172),(1068,3449175),(1069,284753715345052496971002429465),(1070,396364600662286361),(1071,576523978249003034),(1072,125357346267289),(1073,25841342079002),(1074,85769557909565),(1076,1085494516071661743),(1077,106114617548960),(1078,1040432681274704047),(1079,1040432131183337622),(1080,3514655),(1081,7084369463005371957271),(1083,1747451636638908482),(1084,720663361889706131),(1086,7932924192900087103622),(1087,14430003350),(1088,932341340804694166),(1089,1085473625686343855),(1091,3416411),(1092,2842967),(1095,125358822719682),(1096,1121528812863504568),(1097,127008023109774),(1098,190767348006934),(1100,10470031391),(1102,127005875232903),(1103,16174915760),(1104,166036456726552),(1105,1085494517078286505),(1109,132504104575136),(1111,1035945575462789254),(1112,103371643597287042329468950),(1114,15503745190),(1116,157240632008726),(1117,13208413754460270542886),(1118,711631969956159518),(1122,16443138194),(1124,10552249259176599011419),(1125,1117025214175764678),(1126,576527279736946744),(1127,16711983288),(1128,132505715417264),(1129,1116976274834137143),(1130,1026919682966642856),(1131,8590467128),(1132,118211392684167),(1133,716158662750707862),(1134,70374851338269),(1136,1035927975893524519),(1137,16617114724944771795730637837180223498),(1139,113809588076679),(1141,901329760518984575618105368620),(1142,108203104088588605979025455),(1143,4243233078741932892207),(1147,14832697458),(1148,3416435),(1149,166033436827686),(1152,109413756493959),(1153,14497153138),(1157,32988704661546),(1158,576496490458202138),(1159,136351119769643),(1161,96768768704678),(1162,113813010899103),(1165,96216797241383),(1166,569514684466392652439331520646),(1168,1666395090623021111),(1169,69822624248208381634142346),(1170,136355885293748),(1171,4464359791307088150553),(1172,3481963),(1173,7158165463545855164550),(1174,1116998273120706712),(1175,131955221332032),(1176,1414193508939915290),(1178,3416427),(1181,106114683740217),(1182,106113543651478),(1183,12416573609),(1186,16711868576),(1191,1026940026482163906),(1192,16107061327),(1193,131957033500857),(1194,106115020226720),(1195,1121515066753458342),(1197,972895730905047175),(1198,1062970470956474549),(1200,8855486620552029077654),(1201,14765252765),(1202,1121521666105114818),(1203,19193389085),(1204,14765531295),(1205,824246703410593945),(1206,59485062437019639940397353020015870023),(1207,100617193644201),(1208,136905573728361),(1209,106113543594126),(1210,136355548954703),(1212,16174669997),(1213,136905372786861),(1215,87421443293326),(1217,1117010368755138712),(1219,1288077324264357913),(1223,14564319433),(1224,3210003707894929006617),(1225,136903627784342),(1226,927837190884548746),(1228,157236269932566),(1229,1026940025743884441),(1230,226507516026905),(1231,104576031414278396255133725),(1233,15975704609036243050543),(1234,1040449725517127830),(1235,48362899556348220757033074),(1236,576519579531337754),(1237,136903694753973),(1238,4243161012903637934105),(1239,157236001497113),(1241,3514711),(1242,1040455772025577647),(1243,14496817305),(1244,1310809),(1245,4722884447410435317786),(1246,4243142980910794924061),(1247,136905572950073),(1248,65289927304997658451706002),(1249,13893189767),(1251,1802329),(1252,1085468127255675049),(1254,75264635363109006095343816),(1255,16711909591),(1258,1769629),(1259,13208413754460270772294),(1261,116010826260627),(1263,12765664862997775466522),(1265,1121530463808970968),(1268,1085462078800461854),(1269,1040450275608510671),(1271,3039579),(1273,131955221004312),(1274,470968576271488748432368341717157832507398),(1276,8892393559566422908984),(1278,10470252679),(1280,131953609793590),(1282,106114684551229),(1283,1044962122311327951),(1285,106115489857593),(1289,1445718706331508762),(1290,968387731553083438),(1294,13577920662914649129050),(1297,544983389170819097),(1299,134156258082877),(1302,1121515068901155010),(1303,932345738918355079),(1306,104579684166843116713918490),(1307,118761685942470),(1308,1085494518957547718),(1309,1121523315976626377),(1310,132506990485703),(1312,118207567044679),(1313,127008761258150),(1314,157236001693727),(1315,8707854095876281778322),(1317,9187505488733838868674),(1319,1666466566462398514),(1320,1040440377453437071),(1322,13892944043),(1325,136903627743435),(1326,1121528264047395029),(1328,118761685901513),(1329,109412029908202684592807978),(1330,1026939475719635101),(1331,13208413748962376736809),(1332,819750800968704143),(1333,111230362982074064168689772),(1335,1026942225639629000),(1336,8855486620551492485288),(1339,3948017612972643049498),(1343,1630361895557480459),(1344,14564352146),(1349,166042899775535),(1350,1121523315305160857),(1351,100067437764751),(1352,113812943659143),(1353,12618090910408166268950),(1354,12618090910408166268998),(1360,1581213),(1361,136903694680245),(1362,819754099772031030),(1363,100059182391339),(1364,284754017687187865070553243673),(1365,136904500068512),(1366,3039519),(1367,119311374639250),(1368,8486322025257252274310),(1369,96218408665226),(1370,931043344366741608341088698420),(1372,87421711761550),(1373,113812742463647),(1375,106115020095641),(1376,157235464626202),(1378,1040428282691272873),(1379,29058523178),(1381,20268245039),(1383,1396179110161997846),(1384,69520060742900351029821599),(1385,11437373169657520111647),(1387,103916131229862),(1389,113810125013131),(1391,96218408771726),(1393,8486470663288824971398),(1394,1040432681274695830),(1395,7158124910807975280774),(1397,8523413684433464967302),(1398,8782600301256811104267208514355218),(1399,968361891486474387),(1401,1040455773166624934),(1402,69823804979453883109982342),(1404,2089335797133173826439968242941962),(1405,13651113095329869389879),(1408,1396179110161997862),(1409,725166961584128138),(1411,29922832695026112912244742),(1415,8892141388229699272872),(1416,58827899027503),(1419,19193880607),(1420,963870386017198219),(1421,6752224487990373728342),(1422,932345739924816007),(1423,1121528813870399654),(1424,166037463359530),(1426,125358755561632),(1427,16711409817),(1428,1548448),(1430,7932924197847889428614),(1431,100617059221639),(1432,14832722058),(1433,792729753228730503),(1434,75264155684704447117074579),(1435,8486321992267675230262),(1436,7600927848764600926342),(1437,131951596527640),(1438,752189109372567687),(1439,13825351770),(1440,15369617521),(1441,7121289985400576934031),(1442,1121502421899878560),(1444,96768768532615),(1445,8892141388779454971934),(1447,1121528814205984944),(1450,16175136989),(1451,118760678866974),(1452,12765628834750780792858),(1453,1117024664621359272),(1455,86871888322587),(1456,1121523315976298665),(1457,131951999180830),(1463,74959009283906837427200087),(1466,2007256),(1468,106115221545133),(1469,101167352152230),(1471,1026932878246936729),(1472,100616455241785),(1474,9187347845151808798750),(1476,113812943519882),(1477,136902151209113),(1478,52896666536813259746492494),(1480,1026938926232256672),(1481,1657391190910009447),(1483,112443752355270242096021554),(1484,13208386729564038815782),(1487,130303940485286),(1490,8486470661086043488339),(1492,16711983320),(1495,166040081145903),(1497,824246703410618515),(1498,75264635363083714307678375),(1501,126457662546022),(1502,136353267253361),(1503,157240767250546),(1505,7637780809464249835658),(1506,932341339932188702),(1507,58639691477378641496719494),(1510,1116991675178483832),(1513,1040449173949112479),(1514,13355924648408021327914),(1515,1121528813870317752),(1516,16174678189),(1517,7600851288121161269399),(1518,13651113095330339184727),(1519,8412710712440646025373),(1522,13825359985),(1523,16107815026),(1524,124806650757288),(1525,74962256293718160435437736),(1526,1026919682631073959),(1529,1121502422705234089),(1530,108203325485551235583762502),(1535,1040432681274720431),(1536,1080925490401107999),(1537,1040437628540108969),(1538,8486430102296889712670),(1539,106114684625049),(1540,8523364137141049614495),(1541,14496817309),(1543,810742502202212376),(1544,98967590600810),(1545,963870381855465495),(1546,927840490828922958),(1549,1035886192102858791),(1551,1360145918250639407),(1553,828762948898177171),(1558,1035926881885814886),(1559,106113543651470),(1563,14497276099),(1564,16175046832),(1565,720663362091032723),(1567,166036859379742),(1568,1914089222441812010),(1569,932341891634380939),(1570,8523413693231168536719),(1571,136905573728409),(1572,15827824379233628250134),(1573,1286297),(1575,13208332681419566997542),(1577,810742502202245148),(1579,13651108582384393183287),(1580,3320792277421350289448),(1583,1396207697397170198),(1587,106110926061674),(1588,1116998823144915064),(1593,125357345972377),(1594,132504104665261),(1595,98967590600794),(1597,136903694672053),(1601,1085494517145403559),(1602,74962293182696660443398294),(1603,9150666051479267893455),(1606,1040450275608486038),(1608,132507057529009),(1611,129757137567861),(1612,1080994214576505000),(1613,1769685),(1618,1040455771018895529),(1620,85772310036623)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2400952 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7d43858c1308b5 0x9f6352805d0052 0x114c18a88050ead 0x119c13e85290f9a) (w 0x2aec59f427d8752 0x9f4217813b040e 0x12043bf83350822 0x57c20383f5106e)) (q (w 0xc443bd843502ce 0x81e21482110efa 0x10444a888050ec5 0xcd424082070852) (w 0x101c18883f5106e 0x81e0b3842902be 0xcd41038a37022d 0x57c18883f5106e))) (q (q (w 0x10a4207840702ce 0x1c145548658840f 0x26f435242118e7a 0x17404e427d8e16) (w 0x10a4103843a813b 0xc1e15b868a840f 0x20da188c31517e9 0xfd620a86870cfa)) (q (w 0x1c7a204c8950801 0xce2207c67f056e 0x200219cc05d06e6 0x1a94356838913de) (w 0x24ec49843738d62 0x15042b28829159e 0xd3c17e43898ace 0x197c134872285fb)))) (q (q (q (w 0x19ac322866488b7 0x17401a44b38cbe 0x1cb436d878b0e92 0x132e02e857e806b) (w 0x1242039c0730239 0x1cac1a085291252 0x1e62268c05d0e46 0x1e943bf879f1002)) (q (w 0x1744d144e18ee2 0xc443bd44e58016 0x13ce3c1877d0ece 0x193228acb5b085d) (w 0x2052296c6b307b6 0x6c40f145318286 0x15ec299856f02fe 0x89c04685530aaa))) (q (q (w 0x35c018824f0726 0x210c18a831700de 0x19cc51185590a82 0x8dc2b3856910ba) (w 0x28433886850cf6 0x9bc1ed813b0cde 0x154a018c00b0cee 0x89c046831d0aee)) (q (w 0x1bc2ac80d70726 0xf6c08f8a230ace 0x19dc13786728363 0x155c26484dc846f) (w 0x89c228808d09fa 0x150406b824f0726 0x159c037862f0ab2 0x28411b811f1446))))) (q (q (q (q (w 0x9bc1ed813b0cde 0x6c2037c00b0cee 0x9bc0508673003a 0x19dc09d866f00de) (w 0xf6c42e80310016 0xb0200ec13b0cde 0x6642a885ab015a 0x2b3c1288229036a)) (q (w 0x20a42a086f7055e 0x19ec45c85650ace 0x168c34186710d0a 0x1a3c10c868b0cde) (w 0xdac02286368063 0x114a022c7b90fb2 0x2c33c406f92da 0x23613782790cee))) (q (q (w 0xdfc54988890fd9 0x3ac15b860281af 0x89e05484568363 0x8ca046c08d0c95) (w 0x8ce051899901e2 0x8de1a883530921 0x6760ce819908a9 0x2ac2160cb370e25)) (q (w 0xc5e02f81f30a6a 0x180a18ec41712c5 0x92a1a8c5f1036e 0x1012125c37f0732) (w 0x174275439381e2 0x2c22ac72b0733 0x137458e80e689bb 0x16a26ec00b105a)))) (q (q (q (w 0x17446b4535818e 0x2f743b4454b8016 0x111421f87770f1e 0x46008863e8aa3) (w 0x1aac35288010d59 0x155601188e68aa7 0x155e005805d016d 0x2f22acc9b30775)) (q (w 0xa2c62388c50516 0xf541d340bd8012 0x2ea43bc87910146 0x291a1d3c6630d52) (w 0xfcc4b28a6f06ae 0x12ba2afc00d0012 0x157c2148407082a 0x98415b89c30676))) (q (q (w 0x16942f4854b0c76 0x45c1d3800b00ba 0x2f4003800909ba 0xf944ad40bd8aaa) (w 0x28bc5818534874f 0xe9c0048007017a 0xe9e0038b1c817b 0x122a05fc0bf15c9)) (q (w 0x2c92257c45f0356 0xb4a26ec67d0d0e 0xfd421642d386fe 0x14c602e81430a62) (w 0x221c345834107fd 0x10b42ec867f080e 0x2a400e8a93030a 0x14c4347864b06fe)))))) (q (q (q (q (q (w 0xf5400586770cfa 0x1a0c02e85210d22 0x19bc0508030803b 0x13741f3813b0c96) (w 0x2c33b801d0d02 0x2aac01d401d80ba 0xc633e8687003a 0xffe1a080eb13bd)) (q (w 0x174226ec65f0cd6 0x189a298c0fb01f2 0x2fa458f40bb8176 0x29a446c453597da) (w 0x224a2a5caf315ea 0x2274424455f80be 0x4d45d9456b8312 0x15de09c896a8adb))) (q (q (w 0xbac174893f18d1 0x25d22bfc90f0276 0x38440c876503fa 0x1acc487813b0afe) (w 0x17431d87308aff 0x1afa2bfc2a50afe 0x19cc38b458f8142 0x2aac3d4459f8016)) (q (w 0x16ae3a787910a56 0x210c2d9c1b703c5 0x167c05085690bea 0x9bc3588bbf16be) (w 0x614335813b0282 0x1e443c7874d10c2 0x1e0400587170e9e 0x12822cfc3810f52)))) (q (q (q (w 0xaec09381e702de 0x24d4421840b0572 0x15942b48a7700ca 0x19607581b9162e) (w 0x194358813b0111 0x1c5c36f868f01d6 0x1d8c3c084ad0016 0x1bf43d08aa10b3e)) (q (w 0x16ac09d86e08113 0x1bf404487a50f42 0xac450540898f02 0x6dc1a887db024f) (w 0x15cc2c581e303ca 0x1bf427587a083cb 0x17041cd40898112 0xd464b385691086))) (q (q (w 0x22437e83990f41 0x2ce05989a68113 0x9321a9c353093d 0x166c05087eb0546) (w 0x3ec2bc43998ae6 0x4c423680b301f7 0xb6439740b38112 0x127e0dd86b08817)) (q (w 0x93a250c08900be 0x7f4205457984de 0x167e1ed85de8817 0xd9a2ddc2910481) (w 0xb7e16f808916f2 0x222048c0910d61 0x4c401e440b8816 0x46c12086b10a3e))))) (q (q (q (q (w 0x874335806b011e 0xfe43d4822104f2 0x984106878f0e2e 0x138c04785ba807b) (w 0x9ac13487a90cd6 0x12e4251803c80d7 0x7ec0fb836700d6 0x83404481fd0e5e)) (q (w 0x138c09f8050807b 0x2245ff808f0482 0x120420b852480a3 0x19ac13c87a909c6) (w 0x9843a7879100a2 0x12ec028c06b0e2e 0xad443288d7007a 0x7dc0fd872f06ce))) (q (q (w 0xcac438808903fa 0x83415885730b6e 0x584028403d844a 0x25c12385dc80a3) (w 0x1d8a035c261041a 0x914358808f922a 0x235c03587810236 0x12643d084950676)) (q (w 0xcac4388089097e 0x1f7c01e85291252 0x113c21c421d8c06 0x2e7c2498b330326) (w 0x1e840448499094a 0x2ad43118575097e 0x190431783d708ce 0x1ea400585291252)))) (q (q (q (w 0x220c49f82610a42 0xf410e872f0112 0x180c3ef82b1044a 0x6960af81a4807b) (w 0x2842fa816d1225 0x4ec33582610d62 0xb144aa828d1106 0x1c5c04481fd06ce)) (q (w 0x50c31e421d8016 0x69410e8b7910d6 0x2c29081fd07ae 0xf6044803d00ba) (w 0x1f7c46b806b0fd5 0x82a035c72f00ba 0xc74358421d807a 0x1494492806b07e6))) (q (q (w 0x243443284150852 0x1cbc02e874f0f22 0x8740ec81d502ca 0x9a4059866a83ab) (w 0x8e403587170d62 0x69c486886511ae 0x22402e872f03aa 0x273c019877283ab)) (q (w 0x14ac1b287a90626 0xd5c1b885110ec6 0xd6425586b107aa 0x10b429287810276) (w 0x1e94162800b0e2e 0xd9c1ad866b007a 0x75404481f903ea 0x1ac41cc86028067))))))) (q (q (q (q (q (q (w 0x1ea409d852b04de 0x2c38b84e30a86 0x19ac01e87a5058a 0x7e40fa836706b6) (w 0x14420ecc1d50112 0x2a8c35887a90a56 0x1c5c17184270276 0xd9c1ad866b0016)) (q (w 0x87604481f903ea 0x100c5ac833b011d 0xcac28885e90d62 0xb9c14787a90a56) (w 0xcc3c08407043a 0x1c5c1ad866b03b2 0x7d41b382c50016 0x1e840ea808903f2))) (q (q (w 0x242019c03d0f4a 0x1c5c01982e90276 0xac4301408f8016 0x1ac358408f811e) (w 0x1cbc30188650d92 0x2184047866a80d7 0x1ae3a7879100d6 0x83c29b83470f01)) (q (w 0x93c0bd81730f42 0xac415d82e504c2 0x20a42a082ad055e 0x212c2b285670ad2) (w 0x1a3c358866b0142 0x1c5c0a0813b0286 0x1ac02e80290b56 0xf43d2878f0e9a)))) (q (q (q (w 0x235a014c79b0066 0x8c4437406b8a5e 0xda40258b88811f 0x2fc3354091915e) (w 0x22413582790e2e 0xf945eb40bf84c2 0x235c13080bf0f52 0x2240fe805d0e5e)) (q (w 0x281c5f240bf8ee6 0xca4528836a82e7 0x1dcc04480bf17ce 0x1dcc06f8172817f) (w 0xf945ad41738f4a 0x1d3c193888e83ab 0x2fc0d281d50f22 0x5ce3b981730112))) (q (q (w 0x1d3c05f831b0851 0x253a0eac1730f22 0x1e440b981d5113e 0x2fe05f87730e9e) (w 0x2b4c04b812f0d61 0x2240b681eb049e 0x21b4130806a82e7 0x15cc3f184b10112)) (q (w 0x454168805d017e 0xb4402e863480d7 0x1f6a0eac0bf015e 0x1743f582710546) (w 0x7543c041d985a2 0x754434871683ab 0x1ae044806b0f4a 0x1f8c08a84b1017d))))) (q (q (q (q (w 0x756168805d0ae6 0x9a43d48b270cd5 0x2cc432420f84d6 0x93c13880a90cd6) (w 0x2fc0b685730b36 0x1ac410782d100ba 0x17c42440b380d6 0x22405981f100b2)) (q (w 0x1ac406f80bf0752 0x1fec2b540b380d6 0x1ac405987170312 0x2fc1d4808900d6) (w 0xebc174406b81be 0x224035872f0276 0x60c43583668167 0x22409d89550166))) (q (q (w 0xb7a059c06b0e5e 0x87617582e5058a 0x2b4c2cc88710961 0x5b40c1821d04c2) (w 0x2fc05986b10112 0x1ac397800b0e2e 0x90616381c2844b 0x7b4035872f0282)) (q (w 0x91604482250086 0x290c22f883712a5 0x1e4410e80e3007a 0x1ac39780df0e9e) (w 0x7b40d680b30d62 0x9143478089044a 0xc4c45187a4807b 0xf6c0dd83bd0a56)))) (q (q (q (w 0x2d8460387a90cd6 0x1c5c35880af01be 0x224258856710b2 0x2fc035872f0016) (w 0x16f201ec03d0166 0x67c1a7815706f2 0x259442c81b50f02 0x2a8c2b3803307aa)) (q (w 0x1a3c3d487d301c6 0x19ac0a0826f04da 0x2bc162880f05ce 0x1e443c7874d0dbe) (w 0x2c38b80bf0e9e 0x7d41b382230f42 0x984044803d03f2 0x1d8c02f848280d7))) (q (q (w 0x1e943c8813b06e2 0x2ce044803d03fa 0x1ae059806b0d61 0x38c23283d50985) (w 0x6ec29587a91546 0x7d41b380df03d6 0x2240fe87a503f2 0x2c38b80bf015e)) (q (w 0x504347803d05c6 0x17d20cfc1430cd6 0x22407180331236 0x2fc057806b007a) (w 0x504347800b0e2e 0x5cc2304033833e 0x1fac189859b01c2 0xf6c29584250ae6)))))) (q (q (q (q (q (w 0x19ac14787a90a2a 0xcc162880f05ce 0x1c5c06f80bf015e 0x7e40fa83670016) (w 0xf404481fd0f4a 0x2cc358403380d6 0x1f8440c40338066 0x83c38b856b1246)) (q (w 0xea4044874f04c2 0xcc39780df017e 0xcc397805d11ae 0x4d4432863a80d7) (w 0xcc397805d00d6 0x219409f80d080d7 0x1194572890100f2 0xea4044818904b2))) (q (q (w 0x18ec03580df017e 0x17439788d704c2 0xcc39781d50066 0x260a03cc06b0d62) (w 0x2aac24540b3963e 0xea43a787910166 0xf46528079017e 0x22406f81891486)) (q (w 0x1e43a787911066 0x1cbc03586b103aa 0xfdc33540338066 0x235c39f82690f52) (w 0x10a401ec2d100ba 0x694244406b91ee 0x7f426080330702 0x1ae044806b0e5e)))) (q (q (q (w 0xcec443831913e9 0x95c2b2838f0052 0xd3c3c088b90b46 0xf944b2877317ce) (w 0x2840dd852b0f52 0x50c0a086b10cd6 0x1e443c786df0276 0x90c019879b0e9e)) (q (w 0xf5403587a50f42 0xa647b842d1206 0x240c014803d0e5d 0x19ac62588648053) (w 0xf631d88d704d2 0x1d8a035c14316fd 0xccc3b98abb044e 0x4ec2178b9107aa))) (q (q (w 0x1a3c3c081c90d62 0xcc3cd8089082a 0x1d3c182806b0cd6 0x107c24f40798f22) (w 0x10a421683e30276 0xf4397806b0486 0x1e443a78029060a 0x1f8c01e872f00f2)) (q (w 0x1dca01ec0290ae6 0xcfc1b2832103ba 0x100c3b1833b068e 0x15942048887133e) (w 0x1ac405081c901ca 0x1e63c786df0276 0x14ac3d281fd11a1 0x1e442178aab0f52))))) (q (q (q (q (w 0x2ce02e80890e9e 0xccc3b988050f6d 0x10a442c83d507c6 0x1e40e484070ace) (w 0x50434787a10066 0x19ac09d86b10142 0x1e443a7830500d6 0xf402e80b30f02)) (q (w 0x87c46240298052 0x219420a80510a4a 0x102c46b83670562 0x12fc25d81fb03ee) (w 0x2243e085af0e5e 0xa438b800b00ba 0x10a44a7803e807b 0x128c28c8805074e))) (q (q (w 0x266c4ce866a80a3 0x2c397874f0f22 0xf203cc0290e2e 0xcc3a7879100a2) (w 0xf601487170112 0x266c3d482850cd5 0x1e6c3a7879112ca 0x1c5c005872f0066)) (q (w 0x3ba028c3d50052 0x1441ab854907ca 0x185424c85190852 0x1e6c01e87a50f82) (w 0x1c5c005805d0066 0x18435840b38052 0x312c0f782b116be 0x13543c0866b0a4a)))) (q (q (q (w 0xd8c3de826104f2 0x1cbc3a787910f52 0xcc3cd87c10c5a 0xf54059800b00ba) (w 0x1c5c01e87a50852 0x28c25040618052 0x19ac161836b0d62 0xfdc3b9810b115e)) (q (w 0xc1403089cf017a 0x2c02e842900a2 0x1e9401487170112 0x10ea030c033007a) (w 0x2f41f48805057a 0x6c424784028113 0x201418989d701d6 0xcac2f4872f0f42))) (q (q (w 0x1743cd86410bf2 0x1e0434784070016 0x1e9402880890f52 0x20dc2088415007a) (w 0x1c5c03087910e9e 0x158201ec0330052 0x15cc397886501d6 0xa438b800b00ba)) (q (w 0xf45f340518d1e 0x128c12a403d895a 0x1e02044c30500c3 0x10a4203841500a2) (w 0x102c2808a2680a3 0x259425184bf0976 0x1f042d7874f0f22 0xa438b800b00ba)))))))) (q (q (q (q (q (q (q (w 0x28e01e87a500a2 0x1f043d4808900f1 0xa438b800b00ba 0xf43d280510066) (w 0x2aac21380a28053 0x1d3c3c880510052 0x62425f84ae8053 0x2c373886d01be)) (q (w 0x1c7c41f83608067 0x1b9c4da83130e56 0x26bc390403d8016 0xf402f8af30d36) (w 0x15cc29487e30b9a 0x174019828b0cae 0x1b9c43680df0312 0x6240f48b9f0016))) (q (q (w 0x1652019c00b0dce 0x21242b9858d0fc6 0x12c34a809706d2 0x2acc003800f008e) (w 0x37c0c4805d0066 0x24b2019c00b0dce 0x2c0e1815b016a 0x17402985b4807b)) (q (w 0x1b9c01980970212 0x43c34d40518016 0x2d406087210cae 0x1f1c028815d018a) (w 0x1c74398848b03ee 0x6240f689b50626 0xcc06f8103009e 0x16d2027c00b0dce)))) (q (q (q (w 0x25c005805d0182 0x20b402b883480a3 0x13c274881300a2 0x37c081844f0486) (w 0x2c37380330212 0x1a6c2d88720809f 0xdc438f805f15e6 0x1cb4257828b0cae)) (q (w 0x2b94437823102d6 0xcc08481ed009e 0x624393805d01be 0x19e2019c00b0dce) (w 0x1f34037404f81d6 0x11a43e8852909ae 0xf541d486610a56 0x198c32c894f069e))) (q (q (w 0x14601483e50cda 0x19a2037c6630db1 0xa421a806f00a2 0x253c1f283e30cca) (w 0x14633386630cb2 0x39c02e80b70cad 0x2a3c0f580c50016 0x321c579865109ce)) (q (w 0xd241f280df004e 0x196c02887d91126 0x9e3318659129e 0x192c32680650ca5) (w 0x12fc0a0813b03fa 0xdc433484a3085a 0x253c327800b0caa 0x20dc32f80270cce))))) (q (q (q (q (w 0x1461f186630cb2 0x13dc032c2b1192d 0x128c25d846705b2 0x1f042db862d1676) (w 0x19b44a783d50ae6 0x196441b802707ca 0x195c02e83e30cc6 0xd3451b402780a2)) (q (w 0x198c0138429106e 0x47c32640518cb2 0x1f8c31f805d0276 0x142037c5eb110e) (w 0x192a028c0271936 0x195c01382b713aa 0x1f042d7865705b2 0x1054215407980ba))) (q (q (w 0x17406482708147 0x2d61c689c08167 0x20da05bc05113e5 0x9c21480b714c2) (w 0x193205bc6630cb2 0x2fe3648141073e 0x18fc02e800b063d 0x192c26e888700de)) (q (w 0x19744c1865f017e 0x1be32d80b70cce 0x195a062c3d70cd1 0x192c062805d100e) (w 0x10b205fc65f017e 0xcdc33480bf16aa 0x14e4259406f80de 0x1bc290896500ba)))) (q (q (q (w 0x2dc32e86590cc6 0x1be1ea86690cb6 0x2fe33480a90e29 0xdfc32f83db0f05) (w 0xe6a062c3bd077e 0x39c33b87130372 0x13a421b802881df 0x46c2b288f902ee)) (q (w 0x6bc0b7854d01da 0x1e1c0db81750292 0x39c55381b90e8a 0x319a076c05d0016) (w 0x249a081c05d09d2 0x50409d86ad16be 0x43e02e800b0e26 0x2c9408280a905a5))) (q (q (w 0x1d1c087842f07aa 0x1c4c10c826f0f12 0xa43be805d0016 0x43c4308666821f) (w 0x77c02e8103121e 0x3b2081c7890e8e 0xd443e4867304ca 0x199c34586ad0142)) (q (w 0x77c0a181410276 0x1d143c3800b0e26 0x17408184ad0c8e 0x40c25686471556) (w 0x3b60dc87470f12 0x24f46178b191329 0x1dc06941038016 0x2c08189fd1672)))))) (q (q (q (q (q (w 0x1c54295871880ef 0x23b2081c05d0016 0x43e4b887e50f62 0x4fe20884a30a49) (w 0xe8a0aec0a1016d 0x218a0b5c05d0016 0x20120b7c5a301da 0x5ce2088837069a)) (q (w 0x4ec0cfc58f0d41 0x196c0058707085e 0x16e4208805d00d6 0x1dc1cd86a0835f) (w 0x5cc33f81af0dfe 0x3b40ef805d00d6 0x1f5420a84110b72 0x17422483d680d7))) (q (q (w 0x5ce1eb805c80ef 0x50c09d819f0cb5 0x3b40058707085a 0x152a0cfc06b00ba) (w 0x2c03e847b01be 0x1f6214805d00ee 0x1a6435982bf0c99 0x3142f087e3023e)) (q (w 0x2c40280290626 0xfec185805d0a42 0xcdc03e8105083e 0x61443084290276) (w 0x1ac03b8173033e 0x14840ef800b0b72 0x4f4455406b80ba 0x2c0b2815f18ea)))) (q (q (q (w 0xe2408d40778a42 0x17428d82e480fb 0x130425f81ab027b 0x122419a88ca82e7) (w 0xb940a1829c833f 0x6be02e800b05d2 0xba20dbc05d0a42 0x1a620eac05d0276)) (q (w 0x107c13e89ad05a6 0x77602e800b020a 0x1bc0ee818f129d 0xf5419b801d0912) (w 0xba413081410852 0xf5c28c813d101e 0x77c00581b703aa 0xd7402e8521095a))) (q (q (w 0x128c225802900d6 0x28d209ec05d1922 0x21040dbc6a516be 0x160c2c4888710e2) (w 0x1ac1ae80ed03c6 0x20da107c415080e 0x10bc19b8255031e 0x1484005820f0276)) (q (w 0x1740ef87d507ae 0x9bc27e418f827a 0x21c40b588410d66 0x78c2c285890c5e) (w 0x50409d83d500de 0x10b421484d50286 0xf5c233818f0a4a 0x148425680ed027a))))) (q (q (q (q (w 0x1ae035835d00ba 0x17425a89690b51 0xb24162851d18a6 0x3b403582b10596) (w 0x8040d0406b80ba 0xf5a037c05d00d6 0x17410082e50356 0x3ba035c06f00d6)) (q (w 0x1be0ef805d0016 0x19bc5c5855b0c95 0x174005803b0cee 0x4f6076853e81df) (w 0x43a0b5c0eb0d2d 0x23bc2e4826109aa 0x213c22f410f886a 0xb9c2138524831f))) (q (q (w 0x81410385070a02 0x2c0c7847f1932 0x844082418f80ba 0x10541f2803112ca) (w 0x59c10384070822 0x69c64c82050242 0x174005826105c6 0x43c4b386aa8063)) (q (w 0xb9c09d814101de 0x78c2c488710062 0x37c01480ed031e 0x1745c581df00d6) (w 0x141c0b78b5681df 0x77c005863108fa 0x48606f805d052a 0x5be076810f0d55)))) (q (q (q (w 0x169c05b88711095 0x38c26382af020a 0x1a2205bc05d0016 0x4840b780b7021e) (w 0xa5c13080ed0432 0xba40a081d505ca 0x2de014805d01de 0x754077c03105cd)) (q (w 0x77c2c786ad0276 0x2e2c333806b01da 0x2de05b802900ba 0x2c20a80730e15) (w 0x404037407380ba 0xfdc07782e880df 0x1bc33b814108f2 0x162443880730052))) (q (q (w 0x1ac07681df03c6 0x1ce05b805d0016 0x2e2c17380310051 0x1cc34c813b03aa) (w 0x77c02e800b016e 0x121434c403180d6 0x1c3c382867700de 0x17401882cb0016)) (q (w 0x1ce28b850a80df 0x3b401482191215 0xc6018806f0562 0x5a40b18167047d) (w 0x4f40b582ae80df 0xa410c80ed0076 0x2a8403580310206 0xb1411f403180ba))))))) (q (q (q (q (q (q (w 0x30ba035c05d0592 0x212a05bc97301fa 0x10fc35384cf155a 0x1c2076c219088a) (w 0x26410d80850706 0x854155407181c6 0x14ac33440858572 0xfdc23740998cda)) (q (w 0xb9449f81ae81df 0x43e02e803101ce 0x1bc401d83230d2d 0x142090c1030132) (w 0x1462fa86b70142 0x1c1432a894f03b9 0x17400585a300a2 0x107c624405187aa))) (q (q (w 0x2c044a78599020a 0x14434c869f0d4a 0x4fc21483d5003a 0x2e7c014816d0242) (w 0x43c0b4823b0a4a 0xb9413081d50016 0x39c17481410286 0x7661c805d0062)) (q (w 0x150412682190051 0xec34b81c90ace 0x28417282610282 0x17417481430132) (w 0x75400e86f10206 0xd0448a85f6803b 0x14601880e70676 0x2a409487e90209)))) (q (q (q (w 0x17ac2cd8acf012e 0xec07580510806 0x10b42038411082a 0x2c09d82e704c2) (w 0xd6c04c806f0206 0x191c0fa81f9047e 0x740fe86970052 0x14602e803101ce)) (q (w 0xec314843506d9 0x122c0a0853d0dea 0x9bc0b682e70f26 0x5240da82610332) (w 0x15041578acf04a2 0x26642b285671052 0x14437880a101e2 0xa406f86970432))) (q (q (w 0x88c1ad80990c8e 0x7e40fa8103047e 0xc4073801d03fa 0x6c583401d80ba) (w 0x1c429e862906da 0x21408a84e901da 0x6f40a489310576 0x3942b28829055e)) (q (w 0x15041288acf0332 0x86408088b90ace 0x6c33080f48037 0x94415d81490332) (w 0x24c41578085159e 0x15942b388290a82 0x13a402e82d11172 0x6e10c810101ca))))) (q (q (q (q (w 0x412028c15d0d6d 0x1be1ea83e51526 0x2e2c028801b0051 0x11e200dc05d003a) (w 0x2fcc4d58c53082a 0x17401880e7003a 0x266088806e80e3 0x2c028801b00e2)) (q (w 0x745c5802903ea 0x6e02e803101ce 0x41450082330e0d 0x2a944d583d507ca) (w 0x7d45f9800b0caa 0x745c585210052 0x1c602e803101ce 0x6c60880991355))) (q (q (w 0x2c5c5807100a2 0xc407381f517e6 0x6e00e805d0052 0xa5c02883891331) (w 0x741728b5f0052 0x17400d82e90282 0x29c42844071822a 0x104421381cf1662)) (q (w 0x2fcc0df81d30a4a 0x39c02e801d0a42 0x271c0ee40998062 0x22c0ad8837166a) (w 0x7b462180250316 0x37c01482610132 0x1954382870f022a 0xa3c5528677052e)))) (q (q (q (w 0x28043838bf305ca 0x148400d82e90282 0x1c402e800b003a 0x2dd2038c03101ce) (w 0x6c17280710a0a 0x212a00dc05d003a 0xbc32f85a30712 0x174005870b0d06)) (q (w 0x150462f846480e3 0x22e421185670626 0x50408284870b46 0x142c1ea83e507e6) (w 0xa3c27189ab05ce 0xbc06f852117e6 0x2c38580290432 0x39c00e8b8b0036))) (q (q (w 0x1c2050c05d0062 0x31dc43581f50282 0x2fcc5c580290142 0x17401880e7003a) (w 0x2d4082401b8036 0x1aac48e83730012 0x17401880e70016 0x6c23e8b5680e3)) (q (w 0xc4073886b0276 0x745ba850900ba 0x297404c80708143 0x2fcc5ba80a1004a) (w 0x59400e8b8b0a42 0xa410c81f502ce 0x6c3d5800b0d32 0x39c43581410276)))))) (q (q (q (q (q (w 0x12a2012c05d0062 0x944b28505084e 0x21ac5bc813b0d3e 0xc4073805d02ce) (w 0x277a012c01b003a 0x151c44382af091e 0x2a4c20d85e10bb2 0x1a94082841f0432)) (q (w 0xa41ea83e50f56 0x16a417389ab0282 0x2c5c286ad0d32 0x745c5801b17e6) (w 0x9402e803101ce 0x101c06b83f48037 0x41421680a918ee 0x2a941ea83e507e6))) (q (q (w 0xa3c0148c0f085e 0x9400d813b05ce 0x39c5f9800b1716 0x6e02e801d0062) (w 0x17400d82e11651 0x98442d8104803b 0x233c63b83d507ca 0x208433182191752)) (q (w 0x39c00583b30052 0x6c16282c90062 0x96274801d00ba 0xa5400d81a500e5) (w 0xc4073801d004a 0x2ccc0a7402580ba 0x39c52a81ed0ac6 0x17400d82c90062)))) (q (q (q (w 0x39c587806a80e3 0x6c16282c90062 0x940b9806b80ba 0x38c03e4073803a) (w 0x1cc01d86f100a2 0x301c00d82cb0276 0x7402e802500d6 0x24fc175403b8052)) (q (w 0x39c012806b0076 0x7600e805d0062 0x2a940fc81a507ad 0x2c00d82c50592) (w 0x9601880e700ba 0xa5408283e50a45 0xb2455280250206 0x6c005801d058a))) (q (q (w 0x13c422c403b80ba 0xb04042816d0a9a 0x1c401481ed00ce 0x17e438883710e0e) (w 0x15942b38ac51052 0x261c0d681bd036a 0x38c01d86551322 0x40c5a2813b0d32)) (q (w 0x7e460380250e2a 0x1c4c5528677032e 0x1ae4381870d0e0a 0xc4073800b003a) (w 0xb1416582c90562 0x6ec00dc05d0036 0x9600d863a803b 0x73a018c10d07b1))))) (q (q (q (q (w 0x6c46e403b8822 0x1ae00d81cc80bb 0xb52038c3d50775 0x6c27f40738036) (w 0x21600d84f880fb 0x1f6a04cc01b096d 0x6c3e040a18036 0x35e00d8572816b)) (q (w 0x18fa072c01b0c81 0x6c19540ed8036 0x40600d852881eb 0x1912081c01b0c91) (w 0x6c3e7410f8036 0x48600d87ee8223 0x214a09ec01b0be1 0x6c2a2413f8036))) (q (q (w 0x57600d858682b7 0xb5a0b5c01b0c05 0x6c42f416f8036 0x63e00d889882e7) (w 0x235a0cbc01b1199 0x6c21041a18036 0x6be00d87848357 0x2bb20ddc01b1375)) (q (w 0x6c32141c98036 0x73e00d84ec839b 0xc320e9c01b08ad 0x6c53541d58036) (w 0x7d600d87ea83bb 0x742100c01b0849 0x6c0d841d18036 0x81600d82708363)))) (q (q (q (w 0xda107c01b1351 0x6c28140378036 0x87600d83de8423 0x420e3c01b038d) (w 0x6c0f240118036 0x6e00d84ea83cb 0x73a10fc8fb0ef9 0xd0413d4225835a)) (q (w 0x8c609d8944844f 0x2b3a119c88701d9 0x68211fc5af109a 0x10d462042458dde) (w 0x12e422f42658202 0xf4408b426d973e 0x1a2c088868884e3 0x164411681d084f7))) (q (q (w 0x9f606b8547042a 0x122c22f81a905c9 0x37c2c888e10562 0x86406b85470efa) (w 0xa160b680290e16 0x244c0fc835b18ed 0x1c8c14280e716f2 0x9bc135816d0cbe)) (q (w 0x864050825104c2 0x1e0c06b859b0e16 0xf2408b41f98052 0x9dc03e83d50756) (w 0x134c26b837718b2 0x964111820d01ba 0x10d4005872316f6 0x966189877d0052))))))))) (q (q (q (q (q (q (q (q (w 0x96404ec2610139 0x126c4eb8b9902da 0x287421a8469093a 0x37c4b78beb0ef6) (w 0x1f3430b877f0efa 0x18bc07688f90202 0x2c014878301ca 0x10c01e81ec84b3)) (q (w 0x2f1a01ecb4904a6 0x11a45cc816d0086 0x2d2401e886d0ef6 0x1dfc3be873d04b2) (w 0xa43c181010f9a 0x39a01ec09703f2 0x162c3be803d0ffe 0x16840fc403d81ae))) (q (q (w 0x45c1d583b109a6 0x275c1ea831307a2 0x12bc3bd843506c6 0x1f343bf877d01be) (w 0x1e0c07688f90202 0x7b6130803d0052 0x1dec12cc4691731 0x1c2c10f80e717d6)) (q (w 0x7b40b681a31602 0x1dfc3be80df04c2 0x1f3406b859b0b16 0x68e01487830202) (w 0x5b40c4821f01cd 0x60c1ad8bec83db 0x197c47d80e716f2 0x2c04401826f0e46)))) (q (q (q (w 0x1dec0f6870b0432 0x1df43bc816d04b2 0x35c2cd858b0efe 0xa43c181010f9a) (w 0x244c07341838346 0x57c0d488fb051b 0x9643bd848b08be 0x162c3bf877d01be)) (q (w 0x1e0c08087cd01ae 0x9c2147c0290306 0x134c1ea83ad0626 0xa421a836313ae) (w 0x1c8c03481c884e3 0x6940738285041e 0x1dec245845f0352 0x864147824904e2))) (q (q (w 0x60c12e870b03f2 0x1f3447c803d0346 0x1e0c06b810101da 0x1b3439d802901be) (w 0xf63bf877d0eee 0x4be09783711079 0x1a943d58c4b005d 0x25c12180e1025e)) (q (w 0x19d426f412f8efe 0x134c1c8822d00da 0x5cc24681bd099e 0x6c04c812f039e) (w 0x5b400f845f08ce 0x1cec06f8b01049a 0x13a43bf877d0d9a 0x35c2cd8219007a))))) (q (q (q (q (w 0x3b447c81010c2e 0x1b433a412f8052 0x2620c1c4d3172e 0x174c1c241a388e6) (w 0x1b40e4c6230162 0x134c5cb81830722 0x8a40d1848d099e 0x73c0b981bd036a)) (q (w 0x23e408086170432 0xe440e441f981da 0x133c2698b970306 0x1c8a0c1c1a3091a) (w 0x88c1318c7716f2 0x6d40c141a384c2 0x40430b8219037a 0x7e403480ed11f2))) (q (q (w 0x149423e883680d3 0x2de463b84e30a16 0x37c5b0873d0ef2 0x2b446d86a48307) (w 0x1c8c22d82b70d06 0x7263bb86cd0e76 0x60c24c851303b9 0x1a415482b10392)) (q (w 0x1b3439d81f901c2 0x151c10c84e90efa 0x113c080861701ae 0x2d840d1809704c2) (w 0x92423a802901be 0x1a606b858b0efa 0xadc05680f7039d 0xaa415881830e46)))) (q (q (q (w 0x2e5c0018001091a 0x15742bd862902fe 0x126424e854d0a7a 0x6c07381a30132) (w 0x66422f846708fe 0x984034825102da 0x1cec06f844f025e 0x1dfc3be87770d9a)) (q (w 0x166c10c803d09d2 0x40430b80d70a8e 0x601480ed11f2 0x121c07381a90349) (w 0x1434233833711da 0x1f3401e877d0a16 0x1dec06e84d50202 0x3b447c82190002))) (q (q (w 0xed408b40038052 0x25c233896108a6 0x292c17e85d480d3 0x197a07bc117070a) (w 0x142407b80a907ee 0x1b4073893f00d2 0x984580824d11c2 0x134c26a83910006)) (q (w 0x43bd843501ba 0x3b42cd87cd11f2 0x90c10c80d70202 0x1ddc39d87790052) (w 0x601e877d0e7a 0x142c001c2610535 0x2c39180dd09aa 0xdec2de40698052)))))) (q (q (q (q (q (w 0x178c1f2834f022e 0x8e463b81c502ae 0x5b4090821f01ce 0x143c2858b7b09aa) (w 0x1a410a829b04c2 0x1de4233846b07f2 0x1cf43bb86cd0e76 0x2c391803d0efe)) (q (w 0x1df421a80010e16 0x35c2c580b50b5e 0x1a601480ed11f2 0x2dea06ec1610739) (w 0x2e640b680dd0006 0x4042d787cd00d2 0x1df4014844f016a 0x1c2c0058723007a))) (q (q (w 0x2c04e40038002 0x402034c0010e16 0x438581ed1086 0x45a04ec0030ef6) (w 0x255c1ea83c50402 0x9745bd8313012e 0x1dec034809d08ca 0xf4000870b0006)) (q (w 0x26cc07a400181be 0x1a613081a08007 0x2763808219014d 0x6ea07bc219041d) (w 0x1c3c37f412181d6 0xf9c059412f8e0a 0x19dc15b82d107ca 0x4be097842c8167)))) (q (q (q (w 0x4bc09d89670d31 0x1c0433b80f510e2 0x107433b40b38166 0x21844b4841e825f) (w 0x4bc3808121080e 0x1c2c07a89b31526 0x19dc1ea87050e1e 0x1c2a059c0b3020a)) (q (w 0x2a4a0b0c6990422 0x258c0b040038006 0x2ce05984150166 0x5820bfc2450e01) (w 0x2cc21741618d92 0x66605989d48307 0x5ca0d1c57f0551 0xfd429241a581c2))) (q (q (w 0x105418784288353 0x14920ddc2cf094a 0x12940b28925082a 0x2e320e2c1bb059e) (w 0x92c1bf869f0206 0x1d4c07488b515d6 0x4c00b873d0e8e 0x726121800d05ea)) (q (w 0x105a0eeca3d1471 0x7140b384070392 0x12940dd80df03ba 0x7240e284288393) (w 0x72660f879c838b 0x72439f8c1f0e51 0x35c2db858b043a 0x1dc0e2897901ce))))) (q (q (q (q (w 0x1de01481bb0486 0x39a0ddcac701ad 0xadc10241c58036 0x7320e4c71f0cfe) (w 0x3ac1f741dd9426 0x7b63be868b0e56 0x310a0e2c1f70389 0x7145ec41f9837e)) (q (w 0x3ac15b8172838b 0x1dc3be868b0e56 0x1de0e2802903fe 0x1894302812b172d) (w 0x98c133856f0a7a 0x13e02787228257 0x2d2c6118ad712b9 0x2f140c4826d097e))) (q (q (w 0x27e20e2c05f01be 0x7f434d845d138e 0x1dc4f484bf00be 0x20120ffc05f0d32) (w 0x128c1368a8f1906 0x7160e281ff01be 0x7ca0ffc2b5086d 0x6820c5c0590316)) (q (w 0x8ec29a420184f2 0x7ec0fb8bd713c6 0x8b614c82da843f 0x6a2039c26b00e5) (w 0x113418482b1056e 0x58c3e380250896 0x2cba0d4c16702d2 0x6ac61640cd819a)))) (q (q (q (w 0x6a40058446848b 0x149402e83f48493 0x3c401481730562 0xc240b485a90ef2) (w 0x112c0b3844d02c6 0x1760d4800b0e1e 0x25c0b98127159d 0x17c40c880d01c2)) (q (w 0x166c014813b0e1e 0x6a4005805d01ae 0x9240dc824480bb 0x5a43c4805d01ce) (w 0x2c387816702c6 0x1f543c68b410352 0x1074639866e80bb 0x1ec17c802301a2))) (q (q (w 0x8e02e800b0d36 0x39442c87f1077d 0x8c04b83770d46 0x6bc20a87aa8047) (w 0xddc21486a5080e 0x72011c0230786 0x8e01180d1812e 0x8c03d855501a9)) (q (w 0xddc45e892081ab 0x1aac01480e50c3a 0xbe402280230d32 0x34406a83c70786) (w 0x4e4557842e8047 0xdaa022c07b01a6 0xf0c1e3842f024a 0x155402240d18046))))))) (q (q (q (q (q (q (w 0x10a2022c02301a2 0x114065807b0716 0x32c03d8aaf0046 0x3ea011c023008a) (w 0x6e40d540458262 0x346149882280f7 0x20da069c05d1065 0x1744a740d580ba)) (q (w 0x58e02e89cc824f 0x520b3c05d12c9 0x174555401580ba 0x6a602e83f082d3) (w 0x21820d7c05d14c9 0x1741d9424580ba 0x92e02e84128493 0xa0a138c05d17bd))) (q (q (w 0x174052428380ba 0xa1602e8c72814b 0x7ba147c05d0a4d 0x1741f641ef80ba) (w 0xa5602e88d48527 0x6ca0c0c05d0301 0x17429a41b380ba 0xa7602e8b24852f)) (q (w 0x87a01dc05d0075 0x2a42bc405d80ba 0xbac49f8248843f 0x2bc00e424992aa) (w 0x119c23186aa8557 0x65c0b6831308a2 0x1934137821f0b3e 0x3d44d980d70b36)))) (q (q (q (w 0xab627486a30a5a 0xbbc07381b903a9 0x8c64641d585e6 0x66c07a402393d6) (w 0xae617782ed0337 0xaf617882ef0725 0x8a12aca3d04a9 0x2ae433d42bf87ca)) (q (w 0x101434e80e101d6 0xb1617882ef057a 0x1d1201dc03b0851 0x17c34e41d583aa) (w 0x8cc0ea82bd058a 0x75639d82b90e66 0x28400184d5137d 0xce4390400383a2))) (q (q (w 0x8ce560875c83a3 0x134c1898377079d 0x11a403e42b988a6 0xb1619e8360857b) (w 0x51c0a68c4f0da5 0xb260ea88e2858f 0x812165cc2316f5 0x1e7a167c72d0e12)) (q (w 0x9a40d042d18036 0x8fc0e642d38e5a 0x34e00b80d2847f 0x1e9a16ac01703dd) (w 0x9a411f42d78496 0x26cc0388430847f 0x2b3c3748599080e 0x101c024407186fe))))) (q (q (q (q (w 0x26cc2f4806f0802 0x1e9c15889310b4e 0x1c4130826f05ce 0x3ac11f872d0276) (w 0x772024c37f0e2a 0x1a34384826901d6 0x1be09d81350e5a 0x1062038c2690535)) (q (w 0x7764d28af506ee 0x9bc3d3806f02d1 0x39c0ee87411602 0xb5433480170012) (w 0x23e406b859b0432 0x1be3bf871501da 0x157c07082251561 0x1c54037888100be))) (q (q (w 0x98416740098012 0x3c3ba8bc301f2 0x1cb2037c0090016 0x1bc073800b0aae) (w 0x4f2004c0290012 0x1c2407581cd0fae 0x1cb405a85af0d1a 0x1394073406f8016)) (q (w 0x35c03780f91102 0x776005872d0efe 0xa2112c2690399 0x1dc434680bf0092) (w 0x19a40ee877f0012 0x4cc169400985aa 0x2407c81290093 0xb5433481dd0e2a)))) (q (q (q (w 0x1c603886688013 0x1e2c12685b3049d 0x35c2cd858b0e2a 0xa3c3d340f983aa) (w 0x4b407380f904de 0x1cb433480170266 0x1c5405a85af00e2 0xb5400480970182)) (q (w 0x4b40f280e681f3 0x3e434680eb0276 0xb543c580710e5a 0x1c5405a85af012e) (w 0x7543bf80090182 0x15d421c8bd48013 0xdbc1648877037a 0xeec0e983790f3e))) (q (q (w 0x1e2c36d8a93077a 0x24a407a89b30ec2 0x1c60ea877f0202 0x2fc03883db05ad) (w 0x19c00b8aef0ee2 0x90c00482d50cd2 0x12616a86690092 0x126024856d0e29)) (q (w 0x124060806f0efd 0xf34418812680df 0x1cb449e813b00fe 0x30c05a85af044a) (w 0x1a3416a8669002e 0x30603787150092 0x1cb409d89b900e1 0x2fc05a85af044a)))))) (q (q (q (q (q (w 0x19a403380c10ee2 0x124346800905aa 0x87a004c06f0e2a 0x71c073404982ee) (w 0x8443bf406783aa 0x9c4216406f8d5e 0x7543094071885e 0x3060ea85c4817f)) (q (w 0x14ca061c1d50ae1 0x75400240f983aa 0x49e0ea8af8800b 0x2b2079c1d501e5) (w 0x7540e340ad83aa 0x5de29081b28267 0x83a0acc00b02b1 0x1f8c06b41b38436))) (q (q (w 0xcc415281e2838f 0x16dc2c5811d03ab 0x7762d280d710e2 0x1320afc15f0325) (w 0x22ea026c1bf03ae 0x15620c9c3631482 0xdc05080f50992 0x40201bc26f0152)) (q (w 0xd1453f41bf908a 0x21c109822e83af 0x153c159827309b6 0x5f42be80050186) (w 0x4f412381f4800b 0x30e0dc872a810f 0x4f63b2826f0cb5 0x11920f1cb3d0de5)))) (q (q (q (w 0x7964da80e71642 0x21fc61b83e7019d 0x6b40dd40cf9036 0x2bc067420f81ce) (w 0x2aca067c1150486 0x66a0afc1c302be 0x21c4464419b862a 0x6c42e386c901ea)) (q (w 0x28140b541b1905a 0x171c05b80eb03d2 0x83c36781b10276 0xac45a140b7835a) (w 0x86407082a9185e 0x3ae09d81ad039e 0x6c409d8241016d 0x2de0d6820f0d9e))) (q (q (w 0x16b407880cf0235 0x6c400586bb016e 0x54436780f510e2 0x86438a40b7835a) (w 0x46e00b80b6819f 0xaba047c08f15c9 0x9bc0cb4151844e 0xea40ed80e882d7)) (q (w 0x13ec14940e98602 0xf4454083d2832f 0x76e55980e68363 0x7c40f981a70529) (w 0x30629e80c0834f 0x162c05a85af03a9 0xf041e941d581ae 0x1dc60841e987a2))))) (q (q (q (q (w 0x3440058713157e 0x7dc07340d1826e 0x7de1a0819a826f 0x2faa0d2c2b10349) (w 0x1f0c580420f81fe 0x138203ec46700fa 0x33e07688f9019e 0x35c07383710069)) (q (w 0x79e0a381e6806b 0x69c57242138292 0x73210dc189011e 0x194042421f84f2) (w 0x197c2338279040a 0xa1420a881104da 0x1ac0c485a301be 0x19605a862d0e7a))) (q (q (w 0x2841ee8285005d 0x1cf4385821904d6 0xbe06b85b70e46 0x1ddc366806500cd) (w 0x1e0c0148723005e 0x18c34a402f8422 0xd5440240638436 0xd5c1ea89f880cb)) (q (w 0x1941b288050852 0x11940b688fa80cb 0xf540b6807c80cf 0x8e0118af3140e) (w 0x1f622084430131 0xbe01782110079 0x39a01ec18900c5 0x754035406383ba)))) (q (q (q (w 0x26610780e6810b 0x92050c199025d 0x26d40734199881e 0x4240258ab283ab) (w 0x83e0da82a88097 0x624112c2cb1255 0xadc04381cc844f 0x21e05a85af01c6)) (q (w 0x7614280510039 0x64a071cb2f01cd 0x12f44ed816d04c2 0x64e0668ae30ff2) (w 0x2e5a117c73f0e21 0x14f4308862911d6 0x39430e82b3056a 0x2e5c151811c847f))) (q (q (w 0xacc15a853d0c52 0x39430e80f510e2 0x9060ce8025023b 0x3942fc86e30f26) (w 0x1e743d181a1086a 0xa143324247805e 0xa14420424d8d12 0x9b63a1824c849f)) (q (w 0x5f427a801f03a5 0x10d418a811108a6 0x10a401f88ca83a7 0x15f40e9865b074e) (w 0x19542a78415022e 0x1984327864b00f2 0x9b407285f90cce 0x19f412741d383be)))))))) (q (q (q (q (q (q (w 0x3d443881d31896 0x9e413b8063005e 0xad415982b704d6 0x18e01282470342) (w 0x9dc5c981cb06a5 0x1f420e9c1a104e6 0x126c29280bf09aa 0x45c0ab84150932)) (q (w 0x193c332808d1726 0x199c33480790cc2 0x15f4099817c817f 0x9642a789d70042) (w 0x1a2c3388685086a 0x3942fc87090f6a 0x2fc625827704d6 0x2d430a827904ee))) (q (q (w 0xad415982b70562 0x18c12380250342 0xf9c08b4021805e 0x86010811880c7) (w 0xa205fc1d310ad 0x2bc0ec40218042 0x5f61d380e68233 0x176a0e9c0df1021)) (q (w 0xa2411c41d98502 0x91e12f85088473 0xa445a784a51549 0xa645eb805d05b6) (w 0x1a2a02ec4770166 0x71c560424f8372 0x9c63e58764838f 0x3052139c3971859)))) (q (q (q (w 0x9c415e4277872e 0x1d843ae8765027a 0x1440578062827b 0x2c00e816080a3) (w 0x3c439e401d831e 0x1441e5811680c7 0x21c40fa85ef012e 0x1c14057c06301ea)) (q (w 0x2b7a00ec00b003a 0x206402f812d03c6 0x4a408982e6825b 0x3dc2c880e10562) (w 0x6ac35541138432 0x69409441ab8372 0x944130809705ce 0x4b2094c2191602))) (q (q (w 0x11e40c8317008e 0x85413e83fd055d 0x6ca0d2c0d70a8e 0x6940ab812701e6) (w 0x99424b849d068e 0x24d435c870d0582 0x1c440bc817101da 0x65c0b281c0824f)) (q (w 0x2c405582c482cb 0x15418a810f072a 0x7f412440ab95f6 0xbaa0b8c0e70163) (w 0x5e600581fd15a2 0x9ca0cbcabf04ed 0x1ec07341a5957e 0x2ec65488168367))))) (q (q (q (q (w 0x2e642778b008177 0x133c0fe891302da 0x6ac45e821901ce 0x17e406b859b0d56) (w 0x1dc4f480e50c3a 0x25ec14b41ab803a 0x19341ea816a8383 0x11a434f8245085e)) (q (w 0xae20b5c01d0d56 0x22f410c8acf012e 0x18742fc80d70b36 0x14b408b802901ca) (w 0x1934137836307aa 0x1acc234816b0286 0x5ae00e86af0d56 0x4a20d2c86b0349))) (q (q (w 0x151c2cd81131836 0x11c0f1c0e701ae 0xa4005816b0276 0x4ec06980ba808f) (w 0x30441888bcc8177 0x6944358397032e 0x2ec08b80cf03c6 0x3942fc835b1542)) (q (w 0x5ac09d80470016 0x5ac09d829c8177 0x65e5ac879681a7 0xd04203840d07e9) (w 0x1cf439a8747085a 0x1a2a0d2c13b05fe 0x28c20381210206 0xdfc13a83d50856)))) (q (q (q (w 0x45c067813d09e6 0x4ec05d81a501a6 0x3d42f489b302d6 0x3942fc80b50c5a) (w 0x65a023c0470016 0xa2051c77b0daa 0x29845ab4047808e 0x4ec0b440bb87ca)) (q (w 0xa445e8c56819f 0x1aac35280bb022e 0x14ec00e80e50c3a 0x2ee067801d0d5e) (w 0x1d1c10c8801022d 0x2ec3a1873d01d2 0x13a4072861d0052 0xdc439a4047808e))) (q (q (w 0x740d586ac819f 0x199a069c0470052 0x1ec06887a30092 0x2c407380d70b36) (w 0x18e4051404980ee 0x17a4024875d1542 0xa740c2811701ea 0x12602380d30276)) (q (w 0x4ec0bc81b30e8d 0x5c34f8743016e 0x74024800d0026 0x11e0238521008e) (w 0x1acc122829d0559 0x37c6434049803a 0x50c29d86b3055a 0x7402386af0092)))))) (q (w 0x4ec07581648147 0x2de0c380e68163 0x39a02cc05901cd 0x7ec07340d383e2) (w 0x4860f980e681d7 0x9ec18901cd 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1966170),(1,616528899539132577154924429334),(2,38091735754146744161209276615637868403844043587590),(4,131952066846832),(5,1581239),(8,1035891693687857202),(10,98967590600851),(12,9187564034978701901902),(13,876591),(14,1581087),(16,16644571167),(17,571996610391686176897910636599),(18,532540),(19,119311441264664),(20,114),(23,136354945564703),(24,1116998272919257118),(25,127005874454574),(26,1080969475362775071),(27,4464630028179209642009),(28,684596627222290455),(29,15503917263),(30,8523323604194110455958),(31,1035947225669755014),(32,120960775872665),(33,96768768655499),(34,788217356501590155),(35,15436619831),(36,9150458865001258270775),(37,8523310093395228409998),(38,61057284826165919385501835),(39,105563585773595),(40,119300702855191),(42,103367400792108542871592982),(44,87420772081710),(45,932332544376094855),(46,616566985868011711557111013430),(48,1117025214175748296),(49,13086482459),(50,8892262997510641426488),(51,11142873876292594130991),(52,1515585),(53,253978),(55,16107421808),(56,118210520416413),(57,1441218405574606903),(59,16174653495),(60,118210386133016),(61,58830784749615),(62,24696987749),(64,136905372663886),(65,100616455315591),(66,4362461215),(67,35737819144221),(68,136355616964813),(69,136904701501641),(70,702645112874147868),(71,1040432131384664214),(72,69521130766659260983132294),(73,14315123789751604494361),(74,7600743172037384085561),(76,9150666051479267631150),(78,8486367065098192576576),(79,1085468127255666827),(80,100063276179510),(81,9150666031136087719991),(82,1121522765616767180),(83,1035933475196633138),(85,503674734314418296041584229579295973367842),(86,450395700556218399),(87,13086679071),(88,11585424567036596346935),(89,119309226369078),(90,413),(91,100616522227758),(93,9187559539074783518775),(94,136903090692231),(95,911160443089524823708710477858),(96,30226244885672274507923490),(97,105557411618859),(98,103372307846721725492936726),(100,1116998272919207993),(102,118209782341767),(103,13826023537),(104,1085473623739932778),(105,96768164479022),(106,14832697538),(107,432),(108,13651626560119993008178),(110,1121528264047124661),(111,227),(113,100615381377070),(114,420),(115,1425454),(116,14430003320),(117,132503030800430),(118,416),(119,16711688345),(121,1824007879146037254),(122,428),(123,517972784711065626),(124,1751918947952836614),(125,788217906391654539),(127,127008761110697),(128,424),(129,481935743771099215),(130,14362787926),(131,136905372827849),(132,1040432130981970062),(133,7896138818633998917771),(134,9150449851754554531870),(135,4243215057748501389391),(136,517972787932479526),(137,6369444196707555919534888948523055),(139,1753174),(140,391848905467682847),(141,107213860454534),(142,2434173908873997433308586961027103),(143,19193389078),(144,93469629595694),(145,12886196288),(147,38218996562124561088056276913681154087),(148,93698872184009572198309926),(149,33801217360022313011377338762068873468206637219874),(150,932341340871843978),(151,100066027642934),(153,450395700019347487),(155,132503030833198),(158,127005875298350),(159,517972787932512298),(165,203417369329699),(167,873790146729820294),(168,7343089025934010249439671780458522),(169,873796743799586950),(170,124804368777350),(171,14905419600110310195234),(172,74960558977053760920043654),(173,3154460710),(174,6912663599),(175,69519950030907960386994310),(176,12215099446),(177,9187577558973267239112),(179,136903761952962),(180,16711696544),(183,175926222970921),(184,1085473624612405294),(185,63225945579546),(187,9187564034428946186434),(188,72846267003346260929544351),(190,113811735502894),(191,1116998272919207990),(192,824257699667894444),(193,100066296487990),(194,132505044271264),(197,1040427732599824519),(198,12618036865563303231567),(199,1277983),(200,9187577558973267247304),(201,59487618297960308521363088808440897639),(202,131954281717937),(204,927847086824210497),(205,56630687948874),(206,1612345298024603689),(207,9150670556178675261608),(208,532536),(209,94909826965273894141018139),(211,833264898855452814),(212,1121515617918664857),(215,118760679162013),(216,118210788769938),(219,12766074727402136371230),(221,385066),(223,385062),(224,1121528813870022824),(225,11544125578),(226,72846304018449190809100318),(227,5301854234),(228,927847086824210488),(230,175926222979101),(231,63225609928730),(232,963883582840373274),(233,127558852468911),(234,1040455772025577518),(235,1630361895557521419),(236,1121514516997644435),(237,91268995694638),(238,105557478727711),(242,11142873876292594753578),(243,166029410254883),(244,968387732626915470),(246,7084252349075370213431),(247,13020422297),(251,481941791085092943),(252,932341891634405515),(255,4125801216374089959042716608368098586472546338),(256,8120705049),(257,1941720),(258,4362567736),(259,136903694622893),(260,1035933475129811008),(263,1414189110893363245),(264,745503),(265,20267261987),(267,105557411487771),(269,1040432130981806222),(270,1441288233086795882),(271,1441218405574352921),(272,175929981149225),(274,7158165463547197341830),(275,69822624248208382640603270),(278,75264192600711141422186648),(279,1035927977974349889),(280,136903627645087),(281,10552573551332701757466),(282,8855473096552094556231),(283,199018786078797),(284,136901480013993),(286,1035891143059628115),(287,492748808054210104164257477497189914968098),(288,59485386985284766078178982789093015583),(290,13020700825),(291,75264635318065312367788238),(293,136902218088605),(294,1035934573768441880),(295,85765061435420),(298,1117025214578606279),(299,1035945575932575944),(300,108203325485551235583762470),(303,8597218685024632193230),(306,517973337956999210),(310,126450682527768),(317,8486204898674880069660),(319,9150296712868308394014),(321,810744151738220686),(322,13020405913),(323,1121528812259229726),(326,96768567328814),(331,9187564043223227007144),(333,21475369016),(334,14429995168),(339,916185041101089603360561643547),(341,5838921759),(342,7895918115859816964126),(351,136904701567183),(353,69521130766646066038259846),(355,1612415116274950179),(357,101167352037523),(358,1121528813869842462),(360,16107044911),(366,1121528809910419486),(379,13893132430),(385,1117010369224900760),(387,85769021038653),(395,8486434619096563007647),(402,74960485185570012660121622),(406,75264155630656302175609001),(407,136903963099222),(408,21475369020),(417,126458401448087),(421,13691871370),(431,8486367051904052510750),(442,1035933472109625382),(446,12765628834200420999194),(451,972895731307700371),(464,8486470661088258408595),(466,132504104607790),(475,788217906391597191),(476,105563720744990),(492,105563719925790),(500,136903627759817),(508,136904768413877),(511,104576326629737570555781149),(526,532509),(527,963870386419859479),(537,1630427866859126826),(539,503637843795665278203456558679590902759458),(542,1121528812863414441),(554,12885426223),(557,864774697379110967),(566,788217906391621767),(568,927821796849270897),(581,9150666051479267508390),(595,9187564032778806100141),(606,116010759012502),(613,105563719958558),(616,864750508660351040),(626,1950159254032228399),(656,16712081601),(664,9150301219222755262584),(668,136905372786893),(675,3547451),(680,24832032869),(681,111834124528259073936080926),(682,13892771975),(694,100615985537171),(695,14794739135668052885538),(699,100615985512601),(704,136903627702466),(709,3547439),(713,13651626560120932646962),(715,16107815018),(717,3547447),(718,12618550336945597931607),(731,3547457),(732,1597518),(735,1035908187906162790),(737,1080944184179867760),(741,136904701403248),(743,3514703),(744,1116972981198831736),(754,8486479672687170011270),(756,3514715),(759,1288077325875011610),(764,3449191),(768,131955221053470),(779,3481969),(782,3449203),(842,100616455241874),(867,927821796849270862),(868,1302685),(871,80273610948698),(874,126454307012635),(892,824246703410585742),(927,8120705079),(950,12766074746088867758106),(981,10604478491),(982,196819561537571),(985,13892935819),(986,1035913683047817277),(989,86866720808990),(991,126450682552347),(995,864790096045736000),(998,3481959),(1004,127008023109834),(1006,113812541137055),(1008,13892804747),(1009,3547423),(1011,136905372786883),(1018,166033168457775),(1020,8486470661086043586694),(1023,20267753519),(1024,111829881547431942942285874),(1026,13893206214),(1029,16711393433),(1032,1044962122311065775),(1039,1121530463204606105),(1050,113262583488576),(1057,3481903),(1060,8523413693231168536710),(1067,7583834172),(1077,106114617548960),(1079,1040432131183337622),(1081,7084369463005371957271),(1084,720663361889706131),(1086,7932924192900087103622),(1088,932341340804694166),(1096,1121528812863504568),(1103,16174915760),(1104,166036456726552),(1111,1035945575462789254),(1112,103371643597287042329468950),(1114,15503745190),(1116,157240632008726),(1125,1117025214175764678),(1129,1116976274834137143),(1172,3481963),(1175,131955221332032),(1178,3416427),(1183,12416573609),(1212,16174669997),(1215,87421443293326),(1223,14564319433),(1225,136903627784342),(1230,226507516026905),(1241,3514711),(1243,14496817305),(1249,13893189767),(1252,1085468127255675049),(1255,16711909591),(1259,13208413754460270772294),(1261,116010826260627),(1263,12765664862997775466522),(1265,1121530463808970968),(1268,1085462078800461854),(1273,131955221004312),(1278,10470252679),(1290,968387731553083438),(1302,1121515068901155010),(1309,1121523315976626377),(1313,127008761258150),(1314,157236001693727),(1319,1666466566462398514),(1325,136903627743435),(1329,109412029908202684592807978),(1331,13208413748962376736809),(1349,166042899775535),(1350,1121523315305160857),(1352,113812943659143),(1354,12618090910408166268998),(1363,100059182391339),(1368,8486322025257252274310),(1373,113812742463647),(1381,20268245039),(1383,1396179110161997846),(1389,113810125013131),(1391,96218408771726),(1393,8486470663288824971398),(1395,7158124910807975280774),(1401,1040455773166624934),(1405,13651113095329869389879),(1408,1396179110161997862),(1416,58827899027503),(1419,19193880607),(1421,6752224487990373728342),(1423,1121528813870399654),(1427,16711409817),(1430,7932924197847889428614),(1457,131951999180830),(1463,74959009283906837427200087),(1469,101167352152230),(1472,100616455241785),(1481,1657391190910009447),(1483,112443752355270242096021554),(1490,8486470661086043488339),(1495,166040081145903),(1497,824246703410618515),(1498,75264635363083714307678375),(1501,126457662546022),(1502,136353267253361),(1506,932341339932188702),(1513,1040449173949112479),(1515,1121528813870317752),(1517,7600851288121161269399),(1536,1080925490401107999),(1537,1040437628540108969),(1538,8486430102296889712670),(1540,8523364137141049614495),(1541,14496817309),(1565,720663362091032723),(1567,166036859379742),(1570,8523413693231168536719),(1571,136905573728409),(1597,136903694672053),(1602,74962293182696660443398294),(1603,9150666051479267893455)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2400952 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x39a029c05301cd 0x15c073416583d6 0x17e02f80e680af 0x39a085c10b01cd) (w 0x2aec073416b9562 0x62657380e6830f 0x39a0cbc7dd01cd 0x25e407341a588da)) (q (w 0x10e02180e68357 0x39a0d9cbc501cd 0x42407341e39102 0x7ae5da80e68213) (w 0x39a0f8c2c301cd 0x204407341f397a6 0x7ee60480e683eb 0x39a0fec93f01cd))) (q (q (w 0x21ac07342159392 0x27e04f80e68493 0xe82138c32d01cd 0xa0c073427383be) (w 0x9de43780e684eb 0x39a0c0c18101cd 0x3ec073427d862e 0x11602280e681f7)) (q (w 0x39a0e2c1c501cd 0x62c07341f983f2 0xa0656f80e68317 0xd2026c04d01cd) (w 0x69c073403583be 0x77e60180e6834f 0x39a0afc15f01cd 0x23c0734283876e)))) (q (q (q (w 0x74e0e980e6811f 0x39a01ec03d01cd 0x64c07342398472 0x5e60bc80e68327) (w 0x39a025c04b01cd 0x86c073428997b6 0x89e11380e68437 0x39a096c12d01cd)) (q (w 0x17407340cd819a 0x34009811a80bb 0xe1bf800281cf 0x46e15f8105083e) (w 0x1acc13780230559 0x193406f82190236 0x1a7c00582450052 0x8e023801d0d4a))) (q (q (w 0x5a40c28c870605 0x8c06f813b03de 0x44c3a3411b808e 0x166c2a3811b032e) (w 0x8c09d802901ae 0xde01b86668047 0x8c350801d16c5 0x77c245411b803a)) (q (w 0x165a023c0df008e 0x2c40b680470226 0x151c2cd80230252 0xa4051813b01ae) (w 0x5b41d2828c8147 0x1eac0148b0101ee 0x5040a1864d04de 0x166c35686b30092))))) (q (q (q (q (w 0x28c03b801d01ae 0x1e8c06880368093 0x10bc08283d50226 0x4ec0b88029053a) (w 0x166c05180770092 0xde00580d70a8e 0x5b41248171008d 0x4ec01481290226)) (q (w 0xdc073869f0e8e 0x7406b85470b36 0x199c0548002806f 0x62c42440478efa) (w 0x2c40b680470226 0x166c2a382190252 0x37c11880d7020a 0x46c09d80ef0052))) (q (q (w 0xdc00580230176 0x1d2a023c0370a42 0x8e0238023019e 0x1f9c3a1807b02f1) (w 0x1a7c3a3813b0046 0x7401b804701ce 0x4ec00581828047 0x7401186990052)) (q (w 0x1074348400b8016 0xa144398104803b 0x8e38e813500e2 0x97a01bc49904a9) (w 0x11e287850d149e 0xad43fa86d3086d 0x5bc0d082290432 0x162c05a85af10ae)))) (q (q (q (w 0x126072861d01ae 0x28e222843f099d 0x1932054c11907b1 0xadc522866f1016) (w 0x1f8c0548269004a 0xf9402340a981ae 0x2ee3fa87288163 0x16a067c1350495)) (q (w 0x48a02dc55513fa 0x30ec2df40d18016 0x1742073c131034a 0x1140d2853110f2) (w 0x98c0ff40ef8262 0x44e0d0885702de 0x2f5c5468291052d 0x24ba08cc7e70352))) (q (q (w 0x85c2f7411b8016 0x35c3f1800b0d36 0x3c41f5845a8253 0x135403582050322) (w 0x13a421a84cf023a 0x39430e82190146 0x1ae05a85af02de 0xac0488a1502bd)) (q (w 0xdac0e780e103c6 0x90c02f827d035a 0x246117879c8057 0x1ab401080a9065d) (w 0x2a601582430016 0x932070c0ad0d59 0x6843558269010e 0x2bc34f40f18e86)))))) (q (q (q (q (q (w 0x10d405686aa815f 0x187410c80a3029a 0xfa40b1411d81ca 0x133c40084d5020a) (w 0x1cac10480210263 0x2c394869b0e46 0x4ee072861d0486 0x2a404384150d15)) (q (w 0x864015813b0d5a 0x2c0108030810f 0xfa403540318486 0x1a9412182ab020a) (w 0x10d401881310d9a 0xac09d80f1010e 0x39430e82430016 0xf94123402b8432))) (q (q (w 0x299c26c80c080d7 0xddc1c8806b0e62 0x134c26a849d0936 0x82404e84d101b2) (w 0x1ca4396871f0e56 0x28c2fc82430d7a 0x21e072861d0432 0x2b204ec6d701c1)) (q (w 0x4142c98553058e 0x86405185f90486 0xc403580e50c3a 0x134c267837709aa) (w 0x864051809d023a 0xac04380e50c3a 0x2c10e40318016 0x27605a85af0486)))) (q (q (q (w 0x11c605826103d9 0x412023c00b07ca 0x1df404e80470156 0x90c36b875f0f2e) (w 0x28c07a89b30b9e 0x11e072861d0432 0x15bc312873f172d 0x2d42d7816f0146)) (q (w 0x864072861d086a 0x1b1204ec2b50566 0x2a60a486cd14c6 0x16bc03981a302e5) (w 0x86406b8547016a 0x244054809d00e7 0x24607689350486 0x98422d8467103d))) (q (q (w 0x200418a81a108a6 0x135403581050b26 0x10d426984cf06ee 0x39430e85f90486) (w 0x101c081406b8432 0x4141fb8041047a 0x98413480b10cca 0x1ac0d0875d0ef6)) (q (w 0x187412180470122 0xac043821901ca 0xae01881150016 0x86405180490f3d) (w 0x39401580bb0c3a 0x1cfc00580d70b16 0x35c2c5802b0176 0x3cc00040318016))))) (q (q (q (q (w 0x5bc0f0815702ea 0x2c440f382b3056a 0x2ec01881b901ee 0x16bc00582190146) (w 0x187406b858b016a 0xc92015c02b01ca 0x321c0f7810510e6 0x13c0e840318e3a)) (q (w 0x1a6c018892e8083 0xac06f8243005e 0xa018c00b0432 0x28ec2c0400390e6) (w 0xa024c71d008f 0x291434d8001164e 0x90c0188049020a 0x1f8c10c802b01be))) (q (q (w 0x1a42001c00b01ae 0x234c08682b701de 0x90c005802f00e6 0x1932017c1a104d6) (w 0x41401d8a4507ee 0x11a018c243057e 0x2914300404781be 0x2bc0188047020a)) (q (w 0x9a406b87e30486 0xac00181a1005e 0xdac2ce803a8063 0x11e15f805f020a) (w 0x27ca024cb2700f1 0x41457d84d5188e 0xc400080470092 0x6841308269005e)))) (q (q (q (w 0x3d407289b30c3a 0xc01582430016 0x11e00584548063 0x16bc121801b0439) (w 0x44c3cf4049816a 0x86405180b50b5e 0x162c10980e50c3a 0x12427487ff01ae)) (q (w 0xc06b858b089e 0xa4018802b0016 0xae38e81ee8007 0xc609a80fb0259) (w 0x12602f828103c5 0xaec0de80f90125 0x88c0278173039e 0x19e414680eb0f8e))) (q (q (w 0x8c00f809b02da 0x35c2cd83251602 0x1cac39286bd00ee 0x195c12180c90432) (w 0xc010869b0056 0x1cac00d80290016 0x8e39f801f8016 0x1e7421a812b0341)) (q (w 0xad439f87a30dc6 0x2c01084ad00e6 0x187405185f9003e 0xbc001821901ca) (w 0x1e8a00fc029003e 0x8c00f802b8036 0x3e43118b96803f 0x1c7c3e381d70446))))))) (q (q (q (q (q (q (w 0x1b4146804901d6 0x2b3c0b6817b012e 0x166c27480771602 0x1af4076893501ae) (w 0x864269800b0e56 0x7c00180e50c3a 0x8fc107812a8047 0x17e406b8547086a)) (q (w 0x86405180ed126a 0xbe13380e50c3a 0x1a22022c04501cd 0xbc3328045083a) (w 0xc00f84e9095a 0x1ca2017c1a104d2 0xf32035c72b00f6 0x27a4082837700a2))) (q (q (w 0x824011812909a6 0x1dc121800b0e52 0x39430e84e90006 0x166c56780970432) (w 0x8e0d0801f01ae 0x2c011829b00d5 0xaa2011c0b50b5e 0x15bc0da82650396)) (q (w 0x8ac5cb819d0c4a 0x1cac05387290412 0x17e406b85470d7a 0x146072861d0146) (w 0xc1a035c3e51121 0x9a43338025050a 0x4441da825080db 0xbc0a3814b0da6)))) (q (q (q (w 0x41415582dd00da 0xc03b824300d6 0x39430e80d70b36 0x864011805104c2) (w 0x1b6005801f09d2 0x1b043a3802f015d 0x864011805100da 0xbe005801f09d2)) (q (w 0x1e5c13682b71621 0x144134802f02ba 0x13a400582190046 0x8b2011c029003e) (w 0x11dc29c81670232 0x90c00580230b96 0x7c0018077095a 0x7e09b84a68007))) (q (q (w 0x76a011c313030d 0x4f4084802f8f66 0x1b60af816a80a3 0x3d42f482a713bd) (w 0x3b449a80e50c3a 0xc4c1ba407386fe 0x32c02481e902da 0x60203bc05f0016)) (q (w 0xbc090407983f2 0x584097402f80be 0x1ee001800b0e02 0xadc13f82850cdd) (w 0x1a6c34f84cb07b2 0x1e2043c00b0042 0x1e60b3834b040e 0x1e41828a5b115d))))) (q (q (q (q (w 0x37413a836b06d2 0x1e611c82f702fa 0x13a407483e51459 0xb2c26a81ea8123) (w 0x6cc21a8261099a 0x187435686ab07b2 0x45c1bf80e50422 0x1e400580010122)) (q (w 0x9ea000c07b010e 0x7a40b68313083a 0xc406580770092 0xc6000807b00be) (w 0x78c04b80230189 0xc408b81f10fc2 0x26cc0be819703de 0x402f807901ea))) (q (q (w 0xe2000c02900f6 0x262011c11f162e 0x514217403181be 0x89c1458507035e) (w 0x37c02881f500ae 0x5f409e88b50016 0x4043808b00f6 0x403d813d005e)) (q (w 0xc05980808003 0xd74014800b0042 0x16c036402f8002 0x17c13e81610f66) (w 0xbe001802f0d32 0xbc00180b30075 0xdc248402f8052 0xde1b4836b0676)))) (q (q (q (w 0x99415084ef06bd 0x114c24c83310536 0x232c0cf83130976 0x1acc0d581c3042a) (w 0x17e405a85af0d36 0x24d401b805701ca 0x1ab4355843501da 0x2c0108001005e)) (q (w 0xe60be85e4806f 0x9d41a481d910f9 0xdac00f83690686 0x401c817707c2) (w 0x29400c403982fa 0xdc1ae80010016 0x59428382248093 0x124251889f0976))) (q (q (w 0x8e40be803900ae 0x40058019005e 0x1cf200cc35d006e 0x6600c869f0422) (w 0x67c1a182030975 0x2241a5809f15b6 0xbc0008369030e 0x20201bc01900be)) (q (w 0x65c01b82390072 0x41ae801900be 0x71200cc029005e 0x290c45a800101aa) (w 0xbc0058021027a 0x4f406f81db0032 0x290c0858019005e 0x6409e80df15e6)))))) (q (q (q (q (q (w 0x37c58f4037805e 0x6409e8001006e 0x6c3894001805e 0xbe00d86ac8033) (w 0x1e1c3cf80bf0f2d 0x162c10980b50c2a 0x2c061403781ae 0x11e02380008073)) (q (w 0x11c00d80370f45 0xbc00040378002 0x1260058021005f 0x26dc46583e7007d) (w 0x162c54582011142 0x11c024803701ae 0xd2c4e140518002 0xdc0248a9100c2))) (q (q (w 0x10ca01bc051000e 0xca43ec80670676 0xc4c03340518372 0x6fa02bc0df152a) (w 0x3fc000848b02da 0x16e03d803701be 0x1c8c01d83d500ad 0x162c49a8051022e)) (q (w 0x3d406b80ed1366 0xdc000800b0e56 0x9c13c806480a3 0x2a5432f40278652) (w 0x3d405a89b3133a 0xfec18588050626 0xf544c78027022e 0x16e402881ef0076)))) (q (q (q (w 0xdc024835d00b6 0x9e000802b0052 0x6600080030031 0xae02380850001) (w 0x162c03e82130265 0x34405a80d70c2a 0x30043cf40378002 0xbe01780370002)) (q (w 0xbc013802b050d 0xcec08382568057 0xbe132813f0932 0x1c2a01bcacb16f5) (w 0x2a9c389815b024e 0xee00080030e2a 0x3740d08261006d 0x406b858b0076))) (q (q (w 0xde0148047004e 0xc005812f0e01 0xe4048802e8077 0x400587290e56) (w 0x494272402f804e 0x614048803f06d6 0x2f400080d70102 0xac1ae85b9005e)) (q (w 0xa401b80270032 0xadc12781ba805f 0x11c0678037804a 0x9e01380010056) (w 0xbd43a381b903c9 0x37c06b858b004e 0x601780010032 0x32c34a813d0ff1))))) (q (q (q (q (w 0x54a00cc001019a 0x86c13b805900a6 0xc0508700804f 0x4300402b8016) (w 0x20d2017c00b0042 0x1cc201fc0010016 0x400587290326 0x1fe44ed82610342)) (q (w 0xac06680cb15c6 0x408087cd005e 0xd1c18c8004808f 0x1cc4eb82370396) (w 0x10d412c8b93004a 0xc3af87570442 0x24a430b80ed0002 0x11a43d680d70b6e))) (q (q (w 0x2ef41b881010f9a 0x11433240058002 0x68401282790f6a 0x154401f80050f3a) (w 0x39430e8047022e 0x1642e14005805e 0x96004804301a6 0x2c3968b810341)) (q (w 0x53c029897e8087 0xf6c0218669016e 0x45c02a810f012e 0x3d44d9877f0032) (w 0x243b087990f4e 0xac01780050e96 0x107434540058002 0x273c1ba8111082a)))) (q (q (q (w 0xf4425e831302da 0x1ec1f2800b1326 0x22e40db402b800a 0x25c4e78407082a) (w 0x3d43f185e90056 0x2eec002800101ae 0x408d402b8002 0x68421a8240805f)) (q (w 0x1f3436287590ebe 0x5b45bd40458202 0x301408880dd04c2 0x400586ad07b2) (w 0x41b88044808f 0x2c091804709d2 0x14015811700f6 0x1aac3df8232800b))) (q (q (w 0x406b87e3000a 0x31c071400580de 0x15b407d84708057 0x2c0cc4045826a) (w 0x114023c3710002 0x403d803f0056 0x1543bf402b800a 0x4440b68043012e)) (q (w 0x45c4d982350f3e 0x1d843cc801901ea 0x1401587150012 0x1601480010006) (w 0x564015c0c70505 0xfe09a856d01f6 0x1434d80350e3d 0x30fa01ac0010016)))))))) (q (q (q (q (q (w 0x14005803503ba 0x1a5201ac1011086 0x9cc0d887f9005a 0xd2016c0010196) (w 0xbc16880470d92 0x1ec0188005800a 0x6841308b7a805f 0x2c01e8289032a)) (q (w 0x1ec019813d0002 0x5546224031800a 0x15b407d80190312 0x4f40418001026a) (w 0x1ec0188033008e 0x1341054035800a 0x9c402982810096 0x9c06380cb0b86))) (q (q (w 0x4f401a8009004a 0x2c017803100f6 0x2eba004c0050002 0x2400081011086) (w 0x1d1a004c00905a2 0x1c1400dc1d50036 0x1400482fb05ea 0x9fc0d040058006)) (q (w 0x2c010869b050a 0x2600580210772 0x1c04010c28b1121 0xfdc00280030016) (w 0x84001812e804b 0x941fb8005050a 0x10544e740218012 0x8a012c009031e)))) (q (q (q (w 0x45c01080d70fc6 0x1a40354021804a 0x84005869b000a 0x1eec0cd40238012) (w 0x8c08b86ab0d42 0x172011c0210002 0x11dc001800b03a6 0x10f40e04025800a)) (q (w 0x11dc1fc853902ce 0x8c1668004804f 0x482004c0210012 0x1c05b80590386) (w 0x1a2c10f8666800f 0xc005817e8043 0x8e00180b3136e 0x1b1c2df8b6f021d))) (q (q (w 0xac07d81170d9e 0x4d414280711766 0x2e92015c0090002 0x1c0e8876d0196) (w 0x4005804f0356 0x98406d402f800a 0x14c07e80750342 0x2e409c85770df2)) (q (w 0x59464240318012 0x12f403f8b1b03fa 0x64571800f13b6 0x2400083a90196) (w 0x2540e4400f800a 0x43a01ac0010016 0x1ed4325868307b6 0x2d42d78205039a))))) (q (q (q (q (w 0xffc32f403d806a 0x45c01e8279011a 0x840d58007001e 0xbc01880350b5e) (w 0x1405a80f50bd2 0x1e00480230056 0x32c0fd808f053d 0xc40e981f308f6)) (q (w 0x2c0038033007e 0x1e0048023000a 0x1c398803f0039 0x1e00480230016) (w 0x1caa007c6c90011 0x1c8c027803902a2 0xdc000800b0e3e 0x151c49485e9001e))) (q (q (w 0x1c06b810101ea 0x3e00f8014800f 0x5600380cf0011 0x278c11d8a8d0381) (w 0x1400180b317ae 0x7641c3800e803b 0x8e4002801907ca 0x1c00480150076)) (q (w 0x2c0cc871e801f 0x10200cc0150002 0x63200fc0010016 0xf5422c8011098a) (w 0x96c448816d041a 0xc540d0826104ba 0x4043e680f51366 0x8f41be87968023)))) (q (q (q (w 0x7c008877b0daa 0x45c00a803b000a 0x1c00c80f50bd2 0x4940d34011801e) (w 0x31ec448842f04a6 0x4404b88b107aa 0xec07a89b30032 0x1c0028009002a)) (q (w 0x1c012800f022e 0x4600a803a801f 0x240168037003d 0x2600a800f0022) (w 0x2c059801d0459 0x2e00284770006 0x2400580270009 0x71a002c029000e))) (q (q (w 0x4002873500c6 0x1cf40fb8746800f 0x1c34f8b2d022e 0x3400b80030e0a) (w 0x1439a87430026 0xbd4382801b0002 0x1800505f6 0x0)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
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
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3124 := (m.sepC 60 (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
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
  intro h6 h7 h8 h16 h24 h29 h31 h55 h59 h95 h112 h125 h126 h128 h136
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := negOk (f:=f) (i:=136) (fun eq => h136 ((endpointIff z 7 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u4 := (R (R (R (R u8 (R (R Z374 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u40 := (R (R (R (R u8 (R (R Z377 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u18 := Z883
  have u82 := Z884
  have u93 := (R u29 Z1447 29)
  have u34 := Z1712
  have u98 := Z1713
  have u36 := (R u40 (R u34 (R u4 Z1812 4) 34) 40)
  have u104 := (R u40 Z2011 40)
  have u48 := (R u112 Z2435 112)
  have u61 := (R u125 Z3124 125)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u68 := (R u4 Z141 4)
  have u121 := (R u127 (R u126 (R u125 Z3151 125) 126) 127)
  have u117 := (R u127 (R u126 (R u125 Z3152 125) 126) 127)
  have u109 := (R u127 (R u126 (R u125 Z3153 125) 126) 127)
  have good : Claims4 f s2400952 := ⟨⟨⟨⟨⟨(R u1 Z8 1),Z1226,(R Z2299 u61 61),Z3794⟩,⟨(R u65 Z452 65),Z1424,Z2690,Z3950⟩,⟨Z671,(R u98 Z1731 98),Z3111,Z4035⟩,⟨Z948,Z2077,Z3536,(R (R Z4130 u109 109) u121 121)⟩⟩,⟨⟨(R u1 Z104 1),(R (R Z1286 u93 93) u121 121),(R u63 Z2399 63),Z3840⟩,⟨Z518,(R u29 Z1452 29),(R Z2779 u62 62),Z3969⟩,⟨(R (R Z750 u7 7) u31 31),Z1777,(R u126 Z3221 126),Z4068⟩,⟨(R u82 Z997 82),(R u98 Z2157 98),Z3591,(R (R Z4159 u117 117) u121 121)⟩⟩,⟨⟨(R u65 Z231 65),Z1337,(R u34 (R u18 Z2557 18) 34),Z3883⟩,⟨Z550,(R Z1526 u62 62),(R (R (R Z2910 u104 104) u119 119) u128 128),Z3990⟩,⟨(R u112 Z819 112),Z1866,Z3333,Z4091⟩,⟨(R Z1070 u93 93),Z2198,Z3637,(R Z1070 u93 93)⟩⟩,⟨⟨(R Z347 u72 72),Z1394,(R Z2643 u119 119),Z3932⟩,⟨Z618,Z1646,(R u126 Z3003 126),(R Z4012 u121 121)⟩,⟨(R u82 Z907 82),(R (R Z1984 u7 7) u55 55),Z3458,Z4110⟩,⟨(R (R (R Z1151 u24 24) u31 31) u55 55),Z2252,Z3724,(R (R (R Z1151 u24 24) u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z1233 u72 72),Z2336,Z3803⟩,⟨Z471,Z1429,Z2697,Z3955⟩,⟨Z703,(R u98 Z1737 98),(R (R Z3118 u123 123) u128 128),Z4039⟩,⟨Z961,(R (R Z2111 u109 109) u121 121),Z3542,(R Z4144 u117 117)⟩⟩,⟨⟨(R u65 Z128 65),(R u18 Z1299 18),(R (R u112 (R (R Z2482 u104 104) u111 111) 112) u128 128),Z3849⟩,⟨Z522,(R (R (R u29 Z1469 29) u31 31) u61 61),(R u126 Z2799 126),Z3974⟩,⟨(R (R Z773 u95 95) u111 111),Z1789,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4073⟩,⟨(R u82 Z1009 82),Z2170,Z3596,(R Z4165 u121 121)⟩⟩,⟨⟨(R u65 Z238 65),Z1349,(R u98 (R u82 Z2583 82) 98),Z3891⟩,⟨Z556,(R u126 Z1541 126),Z2922,Z3995⟩,⟨(R u18 (R u1 Z836 1) 18),Z1882,Z3341,Z4095⟩,⟨(R u18 Z1083 18),(R (R Z2217 u111 111) u123 123),Z3644,(R u18 Z1083 18)⟩⟩,⟨⟨(R u1 Z417 1),Z1400,Z2652,Z3936⟩,⟨Z627,(R (R Z1656 u95 95) u128 128),Z3071,Z4020⟩,⟨(R u82 Z914 82),(R (R (R Z2008 u104 104) u111 111) u119 119),Z3464,Z4116⟩,⟨Z1158,Z2257,Z3739,Z1158⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1239,(R u126 (R u112 Z2369 112) 126),Z3817⟩,⟨(R Z509 u66 66),Z1436,(R (R Z2721 u55 55) u61 61),Z3959⟩,⟨Z721,(R u98 (R Z1745 u66 66) 98),(R Z3123 u128 128),Z4044⟩,⟨Z966,(R u34 Z2125 34),Z3572,(R Z4148 u121 121)⟩⟩,⟨⟨(R u8 (R u4 Z158 4) 8),(R u82 Z1316 82),(R (R u112 (R Z2487 u104 104) 112) u128 128),Z3861⟩,⟨Z532,Z1500,(R u40 Z2871 40),(R Z3978 u121 121)⟩,⟨Z804,Z1796,(R (R Z3290 u48 48) u62 62),Z4077⟩,⟨Z1026,Z2179,Z3615,Z1026⟩⟩,⟨⟨(R (R Z296 u66 66) u72 72),(R (R Z1367 u31 31) u59 59),Z2604,Z3921⟩,⟨Z560,Z1606,(R (R Z2935 u59 59) u61 61),Z4004⟩,⟨(R u82 (R u65 Z862 65) 82),(R u40 (R u34 Z1906 34) 40),Z3405,Z4099⟩,⟨(R u82 Z1107 82),(R (R Z2221 u111 111) u123 123),Z3694,(R u82 Z1107 82)⟩⟩,⟨⟨Z429,Z1406,(R Z2670 u36 36),Z3941⟩,⟨(R u29 Z634 29),(R u34 (R u1 Z1668 1) 34),Z3087,(R Z4024 u109 109)⟩,⟨Z924,(R u40 (R u8 Z2021 8) 40),Z3489,Z4120⟩,⟨(R (R Z1180 u95 95) u119 119),Z2265,Z3763,(R (R Z1180 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u29 Z1248 29),(R u126 Z2375 126),Z3830⟩,⟨Z513,Z1440,Z2753,Z3964⟩,⟨(R (R Z746 u7 7) u16 16),Z1766,(R u126 (R u125 Z3211 125) 126),Z4048⟩,⟨(R u18 Z972 18),(R u98 Z2145 98),Z3578,Z4154⟩⟩,⟨⟨(R (R Z218 u6 6) u7 7),(R u82 Z1328 82),Z2512,Z3875⟩,⟨Z544,(R u29 Z1506 29),Z2898,Z3983⟩,⟨(R u112 Z810 112),(R (R Z1850 u68 68) u104 104),Z3325,Z4082⟩,⟨(R u29 Z1038 29),(R Z2191 u59 59),Z3620,(R u29 Z1038 29)⟩⟩,⟨⟨Z343,(R (R Z1389 u95 95) u123 123),(R (R Z2620 u55 55) u59 59),Z3927⟩,⟨Z598,(R (R (R Z1630 u16 16) u24 24) u31 31),Z2969,(R Z4008 u117 117)⟩,⟨(R u82 Z901 82),(R u98 Z1948 98),Z3434,Z4106⟩,⟨(R u82 Z1115 82),Z2227,Z3718,(R u82 Z1115 82)⟩⟩,⟨⟨(R u65 Z446 65),Z1413,Z2679,Z3946⟩,⟨Z645,(R u98 (R u65 Z1694 65) 98),(R Z3093 u59 59),(R Z4029 u117 117)⟩,⟨Z936,Z2065,Z3496,(R Z4126 u109 109)⟩,⟨Z1213,Z2269,Z3787,Z1213⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z1229 u72 72),(R Z2300 u61 61),Z3795⟩,⟨Z455,Z1425,Z2691,(R Z3951 u109 109)⟩,⟨(R (R Z693 u6 6) u16 16),(R u98 Z1732 98),Z3112,Z4036⟩,⟨Z950,Z2083,Z3538,(R Z4131 u109 109)⟩⟩,⟨⟨(R u65 Z125 65),Z1288,(R u63 Z2401 63),Z3842⟩,⟨Z519,(R u29 Z1453 29),(R u126 Z2793 126),Z3970⟩,⟨Z752,Z1778,(R u126 Z3222 126),(R Z4069 u109 109)⟩,⟨(R u82 Z998 82),(R u98 Z2158 98),Z3593,(R Z4160 u117 117)⟩⟩,⟨⟨(R u65 Z232 65),Z1341,(R u34 (R u18 Z2560 18) 34),Z3884⟩,⟨Z551,Z1538,(R (R Z2911 u104 104) u128 128),Z3992⟩,⟨(R u112 Z822 112),Z1867,Z3335,Z4092⟩,⟨(R (R Z1074 u93 93) u117 117),Z2200,Z3639,(R (R Z1074 u93 93) u117 117)⟩⟩,⟨⟨(R Z348 u72 72),Z1395,(R (R Z2645 u119 119) u123 123),Z3933⟩,⟨(R u29 Z621 29),Z1649,(R u126 Z3004 126),Z4013⟩,⟨(R u82 Z909 82),Z1997,Z3460,(R Z4111 u121 121)⟩,⟨(R (R (R (R Z1153 u7 7) u24 24) u31 31) u55 55),(R u112 Z2254 112),Z3735,(R (R (R (R Z1153 u7 7) u24 24) u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z1234 u72 72),Z2338,Z3806⟩,⟨Z472,Z1430,Z2699,(R Z3956 u117 117)⟩,⟨Z716,(R u98 Z1739 98),(R (R Z3119 u123 123) u128 128),(R Z4040 u109 109)⟩,⟨Z962,(R Z2112 u109 109),Z3543,Z4145⟩⟩,⟨⟨(R u65 Z129 65),(R u18 Z1303 18),(R (R u112 (R Z2484 u111 111) 112) u128 128),Z3854⟩,⟨Z528,(R (R (R u29 Z1470 29) u31 31) u61 61),(R Z2802 u117 117),Z3975⟩,⟨(R (R Z774 u95 95) u111 111),Z1790,(R u63 Z3269 63),(R Z4074 u117 117)⟩,⟨(R u82 Z1011 82),Z2172,Z3601,(R u82 Z1011 82)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1363 u31 31) u59 59),(R u98 (R u82 Z2586 82) 98),Z3918⟩,⟨Z557,(R u126 Z1542 126),Z2932,Z3996⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z1903 u109 109) u117 117),Z3363,Z4096⟩,⟨(R u18 Z1094 18),(R Z2218 u111 111),Z3683,(R u18 Z1094 18)⟩⟩,⟨⟨(R u1 Z420 1),Z1401,Z2654,(R Z3937 u121 121)⟩,⟨(R u29 Z628 29),(R (R Z1657 u95 95) u128 128),Z3082,Z4021⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R (R Z2009 u104 104) u111 111) u119 119),Z3465,Z4117⟩,⟨Z1161,Z2259,Z3741,Z1161⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u29 Z1241 29),(R u112 Z2370 112),Z3823⟩,⟨(R Z510 u66 66),Z1437,(R (R Z2722 u55 55) u61 61),Z3961⟩,⟨Z723,Z1746,(R u126 (R u125 Z3208 125) 126),(R Z4045 u117 117)⟩,⟨Z967,(R u34 Z2126 34),Z3574,Z4149⟩⟩,⟨⟨Z194,(R u82 Z1319 82),Z2488,Z3864⟩,⟨Z539,(R u29 Z1501 29),(R u40 Z2873 40),Z3979⟩,⟨Z806,(R u98 Z1827 98),Z3317,Z4079⟩,⟨Z1027,Z2183,Z3616,Z1027⟩⟩,⟨⟨Z340,Z1375,(R (R Z2615 u55 55) u59 59),Z3922⟩,⟨Z562,(R (R (R Z1627 u16 16) u24 24) u31 31),(R (R Z2938 u59 59) u61 61),Z4005⟩,⟨(R u82 (R u65 Z864 65) 82),(R u40 (R u34 Z1917 34) 40),Z3412,Z4100⟩,⟨(R u82 Z1109 82),(R (R Z2222 u111 111) u123 123),Z3697,(R u82 Z1109 82)⟩⟩,⟨⟨(R u65 Z434 65),Z1407,(R Z2671 u36 36),Z3942⟩,⟨(R u29 Z637 29),(R u34 (R u1 Z1669 1) 34),Z3089,Z4026⟩,⟨Z926,(R u40 (R u8 Z2027 8) 40),Z3491,(R Z4121 u121 121)⟩,⟨(R (R Z1181 u95 95) u119 119),(R u112 Z2266 112),Z3765,(R (R Z1181 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R u29 Z1254 29),(R u63 Z2394 63),Z3835⟩,⟨Z515,Z1441,Z2756,Z3966⟩,⟨(R (R Z747 u16 16) u31 31),(R Z1768 u36 36),(R u126 (R u125 Z3212 125) 126),Z4065⟩,⟨(R u18 Z974 18),(R u98 Z2148 98),Z3579,(R Z4155 u121 121)⟩⟩,⟨⟨(R u65 Z221 65),(R u82 Z1329 82),(R (R Z2539 u117 117) u121 121),Z3880⟩,⟨Z545,(R u29 Z1508 29),(R (R (R Z2906 u104 104) u119 119) u128 128),Z3984⟩,⟨(R u112 Z813 112),Z1852,Z3327,(R Z4083 u109 109)⟩,⟨Z1039,(R Z2193 u59 59),Z3632,Z1039⟩⟩,⟨⟨Z344,(R (R Z1390 u95 95) u123 123),Z2630,Z3928⟩,⟨(R Z612 u68 68),(R (R (R Z1631 u16 16) u24 24) u31 31),Z2981,Z4009⟩,⟨(R u82 Z902 82),(R Z1955 u104 104),Z3439,Z4107⟩,⟨(R u82 Z1120 82),Z2233,Z3719,(R u82 Z1120 82)⟩⟩,⟨⟨(R u65 Z447 65),Z1414,Z2680,Z3947⟩,⟨Z646,(R u98 (R u65 Z1695 65) 98),(R Z3094 u59 59),Z4030⟩,⟨Z937,Z2067,Z3498,(R Z4127 u109 109)⟩,⟨Z1215,Z2273,Z3789,Z1215⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z1231 u72 72),(R Z2302 u61 61),Z3800⟩,⟨Z460,Z1426,Z2693,Z3953⟩,⟨(R (R Z695 u6 6) u16 16),(R u98 Z1735 98),Z3113,Z4037⟩,⟨Z952,Z2086,Z3539,Z4142⟩⟩,⟨⟨(R u65 Z126 65),(R u18 Z1293 18),(R u63 Z2402 63),Z3847⟩,⟨Z520,(R u29 Z1455 29),(R u126 Z2794 126),(R Z3971 u109 109)⟩,⟨Z755,Z1779,(R (R u126 Z3229 126) u128 128),Z4071⟩,⟨(R u82 Z1000 82),(R u98 Z2160 98),Z3594,(R Z4162 u121 121)⟩⟩,⟨⟨(R u65 Z233 65),Z1343,(R u34 (R u18 Z2561 18) 34),Z3885⟩,⟨Z554,(R u126 Z1539 126),Z2920,Z3993⟩,⟨(R Z824 u72 72),Z1868,Z3337,(R Z4093 u117 117)⟩,⟨Z1076,Z2205,Z3641,Z1076⟩⟩,⟨⟨(R Z349 u72 72),Z1397,(R (R Z2646 u119 119) u123 123),Z3934⟩,⟨Z622,(R (R Z1654 u95 95) u128 128),(R u126 Z3010 126),Z4014⟩,⟨(R u82 Z910 82),(R (R (R Z2005 u104 104) u111 111) u119 119),Z3462,Z4112⟩,⟨(R (R (R (R Z1154 u7 7) u24 24) u31 31) u55 55),(R u112 Z2255 112),Z3737,(R (R (R (R Z1154 u7 7) u24 24) u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1235,(R (R Z2355 u48 48) u62 62),Z3809⟩,⟨(R Z484 u2 2),Z1432,Z2707,Z3957⟩,⟨Z718,(R u98 Z1740 98),(R (R Z3120 u123 123) u128 128),Z4042⟩,⟨Z963,(R (R Z2115 u109 109) u121 121),Z3553,Z4146⟩⟩,⟨⟨(R u65 Z130 65),(R u18 Z1306 18),(R (R u112 (R (R Z2485 u104 104) u111 111) 112) u128 128),Z3858⟩,⟨Z529,(R (R (R u29 Z1471 29) u31 31) u61 61),Z2859,(R Z3976 u117 117)⟩,⟨(R (R Z775 u95 95) u111 111),Z1794,(R u63 Z3271 63),Z4075⟩,⟨Z1023,Z2174,Z3613,Z1023⟩⟩,⟨⟨Z244,(R (R Z1364 u31 31) u59 59),(R u98 (R u82 Z2587 82) 98),Z3919⟩,⟨Z558,(R u126 Z1545 126),(R (R Z2933 u59 59) u61 61),(R Z3997 u109 109)⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z1904 u109 109) u117 117),Z3366,(R Z4097 u121 121)⟩,⟨(R (R Z1100 u6 6) u24 24),(R (R Z2219 u111 111) u123 123),Z3684,(R (R Z1100 u6 6) u24 24)⟩⟩,⟨⟨(R u1 Z421 1),Z1402,Z2656,Z3938⟩,⟨(R u29 Z630 29),(R u34 (R u1 Z1663 1) 34),Z3084,Z4022⟩,⟨Z917,(R (R Z2010 u111 111) u119 119),Z3467,Z4118⟩,⟨(R (R Z1177 u95 95) u119 119),(R u112 Z2261 112),Z3745,(R (R Z1177 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u29 Z1242 29),(R u126 (R u112 Z2371 112) 126),Z3826⟩,⟨(R Z511 u66 66),Z1438,(R (R Z2724 u55 55) u61 61),Z3962⟩,⟨Z724,Z1763,(R u126 (R u125 Z3209 125) 126),Z4046⟩,⟨Z969,(R u34 Z2131 34),Z3575,Z4150⟩⟩,⟨⟨(R u1 Z211 1),(R u82 Z1323 82),Z2499,Z3866⟩,⟨Z541,(R u29 Z1502 29),(R u40 Z2876 40),Z3981⟩,⟨(R u112 Z807 112),(R u98 Z1828 98),Z3318,Z4080⟩,⟨(R u29 Z1032 29),Z2185,Z3617,(R u29 Z1032 29)⟩⟩,⟨⟨Z341,Z1381,(R (R Z2616 u55 55) u59 59),Z3923⟩,⟨Z564,(R (R Z1628 u24 24) u31 31),Z2965,Z4006⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1936 98),Z3417,Z4103⟩,⟨(R u82 Z1113 82),Z2223,Z3703,(R u82 Z1113 82)⟩⟩,⟨⟨(R u65 Z437 65),Z1411,(R Z2673 u36 36),Z3943⟩,⟨(R u29 Z638 29),(R u98 (R u65 Z1689 65) 98),Z3091,Z4027⟩,⟨Z934,(R (R u40 (R Z2032 u36 36) 40) u48 48),Z3493,Z4122⟩,⟨Z1210,(R u112 Z2267 112),Z3784,Z1210⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z1259,(R u63 Z2396 63),Z3837⟩,⟨Z516,Z1444,Z2757,Z3967⟩,⟨(R (R (R Z748 u7 7) u16 16) u31 31),(R Z1769 u36 36),(R u126 (R u125 Z3213 125) 126),Z4066⟩,⟨(R u18 Z985 18),(R u98 Z2151 98),Z3582,Z4156⟩⟩,⟨⟨(R u65 Z225 65),(R u82 Z1331 82),Z2541,Z3881⟩,⟨Z546,Z1512,(R (R Z2907 u119 119) u128 128),Z3987⟩,⟨Z815,Z1854,Z3328,(R Z4084 u109 109)⟩,⟨(R u29 Z1043 29),(R Z2195 u59 59),Z3633,(R u29 Z1043 29)⟩⟩,⟨⟨Z345,(R (R Z1392 u95 95) u123 123),(R (R Z2641 u119 119) u123 123),Z3929⟩,⟨(R Z616 u68 68),(R (R Z1632 u16 16) u24 24),(R Z2990 u62 62),Z4010⟩,⟨(R u82 Z903 82),Z1958,Z3441,Z4108⟩,⟨Z1126,Z2239,Z3721,Z1126⟩⟩,⟨⟨(R u65 Z449 65),Z1420,Z2681,Z3948⟩,⟨(R (R Z669 u93 93) u109 109),(R (R u34 (R Z1729 u2 2) 34) u36 36),(R Z3095 u59 59),(R Z4031 u121 121)⟩,⟨Z938,Z2070,Z3500,(R (R Z4128 u109 109) u117 117)⟩,⟨Z1217,Z2294,Z3791,Z1217⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z1232 u72 72),Z2329,Z3801⟩,⟨Z469,Z1427,Z2696,Z3954⟩,⟨(R (R Z697 u6 6) u16 16),(R u98 Z1736 98),Z3117,Z4038⟩,⟨Z960,Z2094,Z3540,(R Z4143 u117 117)⟩⟩,⟨⟨(R u65 Z127 65),(R u18 Z1296 18),(R u112 Z2474 112),Z3848⟩,⟨Z521,(R u29 Z1464 29),Z2795,Z3973⟩,⟨(R Z771 u95 95),Z1780,(R u63 Z3235 63),Z4072⟩,⟨(R u82 Z1007 82),(R u98 Z2161 98),Z3595,Z4163⟩⟩,⟨⟨(R u65 Z237 65),Z1344,(R u98 (R u82 Z2577 82) 98),Z3886⟩,⟨Z555,Z1540,Z2921,Z3994⟩,⟨(R u18 (R u1 Z833 1) 18),Z1872,Z3339,(R Z4094 u117 117)⟩,⟨(R u18 Z1081 18),Z2211,Z3642,(R u18 Z1081 18)⟩⟩,⟨⟨Z406,Z1399,Z2647,(R Z3935 u117 117)⟩,⟨Z625,(R (R Z1655 u95 95) u128 128),(R Z3015 u121 121),Z4019⟩,⟨(R u82 Z912 82),(R (R Z2006 u104 104) u111 111),Z3463,(R Z4114 u109 109)⟩,⟨(R (R (R Z1155 u7 7) u31 31) u55 55),(R u112 Z2256 112),Z3738,(R (R (R Z1155 u7 7) u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u29 Z1236 29),(R u126 (R u112 Z2367 112) 126),Z3813⟩,⟨Z497,Z1433,Z2719,(R Z3958 u121 121)⟩,⟨Z720,(R u98 Z1742 98),(R (R Z3122 u123 123) u128 128),Z4043⟩,⟨Z964,(R u34 Z2122 34),Z3564,(R Z4147 u121 121)⟩⟩,⟨⟨(R u8 (R u4 Z146 4) 8),Z1311,(R (R u112 (R (R Z2486 u104 104) u111 111) 112) u128 128),Z3860⟩,⟨Z531,(R (R (R u29 Z1473 29) u31 31) u61 61),Z2870,Z3977⟩,⟨(R (R Z776 u95 95) u111 111),Z1795,(R u63 Z3273 63),(R Z4076 u121 121)⟩,⟨(R u29 Z1025 29),Z2175,Z3614,(R u29 Z1025 29)⟩⟩,⟨⟨(R (R Z294 u66 66) u72 72),(R (R Z1366 u31 31) u59 59),Z2594,Z3920⟩,⟨Z559,(R u126 Z1546 126),(R (R Z2934 u59 59) u61 61),(R Z3998 u109 109)⟩,⟨(R u82 (R u65 Z859 65) 82),Z1905,Z3403,(R Z4098 u121 121)⟩,⟨(R u82 Z1103 82),(R Z2220 u123 123),Z3686,(R u82 Z1103 82)⟩⟩,⟨⟨(R u1 Z426 1),Z1404,Z2665,Z3940⟩,⟨(R u29 Z632 29),(R u34 (R u1 Z1666 1) 34),Z3086,Z4023⟩,⟨Z922,(R u40 (R u8 Z2015 8) 40),Z3488,(R Z4119 u117 117)⟩,⟨(R (R Z1179 u95 95) u119 119),(R u112 Z2262 112),Z3756,(R (R Z1179 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u29 Z1247 29),(R u126 Z2374 126),Z3829⟩,⟨Z512,Z1439,(R (R Z2726 u55 55) u61 61),Z3963⟩,⟨(R (R (R Z745 u7 7) u16 16) u31 31),Z1764,(R u126 (R u125 Z3210 125) 126),(R Z4047 u121 121)⟩,⟨Z970,Z2140,Z3577,(R Z4153 u117 117)⟩⟩,⟨⟨(R u1 Z213 1),(R u82 Z1325 82),Z2511,Z3868⟩,⟨Z543,(R u29 Z1503 29),(R (R Z2881 u24 24) u55 55),Z3982⟩,⟨Z809,(R u98 Z1839 98),Z3319,Z4081⟩,⟨(R u29 Z1037 29),Z2188,Z3619,(R u29 Z1037 29)⟩⟩,⟨⟨Z342,(R Z1388 u95 95),(R (R Z2619 u55 55) u59 59),Z3925⟩,⟨(R Z588 u16 16),(R (R Z1629 u16 16) u31 31),Z2968,(R Z4007 u117 117)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1937 98),Z3418,(R Z4104 u109 109)⟩,⟨(R u82 Z1114 82),Z2226,Z3708,(R u82 Z1114 82)⟩⟩,⟨⟨(R u65 Z443 65),Z1412,Z2678,Z3944⟩,⟨Z640,(R u98 (R u65 Z1692 65) 98),(R Z3092 u59 59),Z4028⟩,⟨Z935,Z2064,Z3495,(R Z4125 u109 109)⟩,⟨Z1212,(R u112 Z2268 112),Z3786,Z1212⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1264,(R u63 Z2398 63),Z3839⟩,⟨Z517,Z1446,(R Z2778 u62 62),Z3968⟩,⟨(R (R (R Z749 u7 7) u16 16) u31 31),(R Z1770 u36 36),(R u126 Z3220 126),Z4067⟩,⟨(R u18 (R u4 Z986 4) 18),(R u98 Z2154 98),Z3589,(R Z4158 u117 117)⟩⟩,⟨⟨(R u65 Z227 65),(R u82 Z1332 82),(R u34 (R u18 Z2551 18) 34),Z3882⟩,⟨Z548,Z1514,(R (R (R Z2909 u104 104) u119 119) u128 128),Z3988⟩,⟨(R u112 Z816 112),Z1860,Z3331,Z4090⟩,⟨Z1052,(R Z2196 u59 59),Z3635,Z1052⟩⟩,⟨⟨Z346,(R (R Z1393 u95 95) u123 123),(R (R Z2642 u119 119) u123 123),(R Z3930 u109 109)⟩,⟨(R Z617 u68 68),Z1644,(R Z2991 u62 62),(R Z4011 u121 121)⟩,⟨(R u82 Z906 82),(R u40 Z1959 40),Z3452,(R Z4109 u117 117)⟩,⟨Z1129,(R u112 Z2250 112),Z3722,Z1129⟩⟩,⟨⟨(R u65 Z450 65),Z1421,Z2682,Z3949⟩,⟨(R (R Z670 u93 93) u109 109),(R u98 Z1730 98),(R Z3096 u59 59),Z4032⟩,⟨Z940,Z2076,Z3528,(R Z4129 u109 109)⟩,⟨Z1223,(R Z2297 u61 61),Z3792,Z1223⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
