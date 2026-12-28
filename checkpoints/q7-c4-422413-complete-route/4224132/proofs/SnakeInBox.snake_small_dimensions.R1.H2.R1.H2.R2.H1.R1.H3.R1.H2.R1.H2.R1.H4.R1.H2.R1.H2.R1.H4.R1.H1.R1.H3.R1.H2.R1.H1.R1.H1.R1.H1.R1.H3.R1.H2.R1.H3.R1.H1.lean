import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s2568132 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 14362001443) (lf 90119) (lf 90119)) (lf 127005338427527) (lf 7047094345) (lf 16443662517)) (node (node (lf 43432789811215) (lf 14362001486) (lf 43432789811215) (lf 43432789811215)) (lf 35737416622097) (lf 63228026183699) (lf 3522847)) (node (lf 84023517546404981246148614) (lf 12416639143) (lf 977398781112287384) (lf 3342675)) (node (lf 846764701413228684) (lf 12685107381) (lf 1908841) (lf 9664225296))) (node (node (node (lf 4764917767) (lf 11677581358) (lf 4764917767) (lf 4764917767)) (lf 11879653513) (lf 50033081294923) (lf 136905574121656)) (node (node (lf 114908697059465) (lf 15369715802) (lf 114908697059465) (lf 114908697059465)) (lf 132504104607889) (lf 1089990970819895442) (lf 3211569)) (node (lf 101715094462601) (lf 94300641436780481642561560) (lf 6241869909) (lf 3539297)) (node (lf 2214846489) (lf 1532079) (lf 9150666052578913616040) (lf 10201186328))) (node (node (node (lf 110511187435657) (lf 15369420854) (lf 110511187435657) (lf 110511187435657)) (lf 6862972516324592599178) (lf 15906513101) (lf 3162371)) (node (lf 10403094675) (lf 133602945163411) (lf 48934106587159) (lf 3277117)) (node (lf 32437539397651) (lf 1531963) (lf 6241853521) (lf 3391859)) (node (lf 319523) (lf 106115557171377) (lf 132507057856721) (lf 119857237147676))) (node (node (node (lf 13624369291) (lf 12885450816) (lf 13624369291) (lf 13624369291)) (lf 26941189349391) (lf 5436448785) (lf 3244303)) (node (lf 954862087519248530) (lf 16443154611) (lf 8120901719) (lf 3342663)) (node (lf 120409073868947) (lf 12550824107) (lf 1876195) (lf 3359103)) (node (lf 1482925) (lf 47834058006599) (lf 134706483716275) (lf 827422)))) (node (node (node (node (lf 1335431) (lf 1876131) (lf 1335431) (lf 1335431)) (lf 1384489) (lf 14027399367) (lf 16443416757)) (node (node (lf 43433863536651) (lf 15435874382) (lf 43433863536651) (lf 43433863536651)) (lf 97318524526737) (lf 133605092925651) (lf 3260709)) (node (lf 118207768879239) (lf 1515577) (lf 51133398278171) (lf 3539287)) (node (lf 18144022454287) (lf 106115557138589) (lf 13282196222757233557544) (lf 9664503824))) (node (node (node (lf 10134610055) (lf 15369355310) (lf 10134610055) (lf 10134610055)) (lf 8560118009301034123400) (lf 14698520779) (lf 16443613373)) (node (node (lf 7674638247921714299016) (lf 136354072559706) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1466419) (lf 7852433491) (lf 3408183)) (node (lf 119309428007061) (lf 101717107875993) (lf 6241755165) (lf 3342691)) (node (lf 2214830105) (lf 35738222010417) (lf 15839543498) (lf 16107372568))) (node (node (node (lf 1138699) (lf 136351656640566) (lf 1138699) (lf 1138699)) (lf 4094042157) (lf 44535523139655) (lf 3260675)) (node (lf 12013723795) (lf 8929043885775664726162) (lf 12617996333166656798742) (lf 3473729)) (node (lf 32437673615371) (lf 32439015923739) (lf 12987084340327049003088) (lf 3539315)) (node (lf 1368227) (lf 614467) (lf 132506990739632) (lf 133051376877596))) (node (node (node (lf 95117487743115) (lf 12885729344) (lf 95117487743115) (lf 95117487743115)) (lf 1360113478899417102) (lf 132505178546321) (lf 3211543)) (node (lf 30238650343447) (lf 16443220149) (lf 5973385241) (lf 3342667)) (node (lf 981886983818403978) (lf 1548349) (lf 1892455) (lf 3473791)) (node (lf 1368103) (lf 98531217785703672605851654) (lf 134156727894194) (lf 16241279006)))) (node (node (node (node (lf 89070240874630) (lf 16241279011) (lf 89070240874630) (lf 89070240874630)) (lf 3825606697) (lf 14564335817) (lf 13872528070710125199416)) (node (node (lf 43433863667727) (lf 119861129461846) (lf 43433863667727) (lf 43433863667727)) (lf 132503030849705) (lf 133604958691475) (lf 3260711)) (node (lf 819738705199775878) (lf 35737953558553) (lf 12765570287955625000986) (lf 3490139)) (node (lf 10551960966121102983182) (lf 12953559197) (lf 136904835915977) (lf 133050571571216))) (node (node (node (lf 13355901063) (lf 136351119769646) (lf 13355901063) (lf 13355901063)) (lf 10994466657705893576714) (lf 119860459298954) (lf 1933500)) (node (node (lf 1204243) (lf 16242221170) (lf 1204243) (lf 1204243)) (lf 32439284424723) (lf 14564368595) (lf 3522871)) (node (lf 7969822186296669536392) (lf 136902151184565) (lf 778319) (lf 3506535)) (node (lf 4362346521) (lf 11806492703664571351072) (lf 1974509) (lf 10469269532))) (node (node (node (lf 2885902347) (lf 117660227125306) (lf 2885902347) (lf 2885902347)) (lf 12685025453) (lf 12322848423588720623686) (lf 3350935)) (node (lf 14161436819) (lf 3825639475) (lf 118761685926086) (lf 3178821)) (node (lf 50031738707979) (lf 1414163272302936090) (lf 1859683) (lf 3252619)) (node (lf 434217) (lf 11953940565911115726914) (lf 1990771) (lf 11677319198))) (node (node (node (lf 112710479126669) (lf 133053792796736) (lf 112710479126669) (lf 112710479126669)) (lf 11879702695) (lf 131955422724240) (lf 3522841)) (node (lf 47830836371475) (lf 31339772796967) (lf 136903762043093) (lf 3539279)) (node (lf 85837127663781805736230924) (lf 33539064504349) (lf 1612345298024710182) (lf 85771570872336)) (node (lf 56628540203047) (lf 127007083520135) (lf 66528306159701) (lf 12214255651)))) (node (node (node (node (lf 1543626759) (lf 100067235512366) (lf 1543626759) (lf 1543626759)) (lf 12416524455) (lf 14564270217) (lf 136905641238745)) (node (node (lf 1187857) (lf 16107880534) (lf 1187857) (lf 1187857)) (lf 132503030833297) (lf 133605361344659) (lf 3359023)) (node (lf 84628054252200188107210760) (lf 35737953542169) (lf 14698561738) (lf 3375457)) (node (lf 18144022470681) (lf 1581243) (lf 132506789159081) (lf 95667712540696))) (node (node (node (lf 110510650499207) (lf 12214452278) (lf 110510650499207) (lf 110510650499207)) (lf 12550774955) (lf 6241787981) (lf 25636634718)) (node (node (lf 5570224147) (lf 136354877866086) (lf 5570224147) (lf 5570224147)) (lf 133602945179827) (lf 14564368533) (lf 3440955)) (node (lf 17044376608787) (lf 136902151184537) (lf 6376087583) (lf 3342697)) (node (lf 106113677893777) (lf 12953559217) (lf 1941677) (lf 102265050841116))) (node (node (node (lf 10403045515) (lf 126456320278586) (lf 10403045515) (lf 10403045515)) (lf 15906218125) (lf 1712209) (lf 3547567)) (node (lf 117108257235091) (lf 7852204085) (lf 118211594469526) (lf 3293509)) (node (lf 120407060603027) (lf 12685107355) (lf 1089997568963535010) (lf 3539321)) (node (lf 1482915) (lf 1745101) (lf 1666395641519816754) (lf 548894))) (node (node (node (lf 918828892453707914) (lf 15435874371) (lf 918828892453707914) (lf 918828892453707914)) (lf 1450033) (lf 63228026200147) (lf 3408159)) (node (lf 47832447049751) (lf 1396146674501828630) (lf 136903762043033) (lf 3342673)) (node (lf 103914386137229) (lf 11658617006051033448476) (lf 127558852821190) (lf 95667175669776)) (node (lf 127005338443943) (lf 5436416071) (lf 16712114419) (lf 12885426211))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 14362632278) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 127005875298439) (lf 5436416009) (lf 16712114389)) (node (node (lf 43433863553039) (lf 14630469710) (lf 43433863553039) (lf 43433863553039)) (lf 35737416605713) (lf 102157552558725185994768402) (lf 3178789)) (node (lf 100615582834835) (lf 12416639127) (lf 1117012018828214424) (lf 3359063)) (node (lf 846763051944411276) (lf 103916399599773) (lf 66527500755017) (lf 9664315408))) (node (node (node (lf 9597689991) (lf 117659421818926) (lf 9597689991) (lf 9597689991)) (lf 15637815465) (lf 50033081278475) (lf 136905573990584)) (node (node (lf 97316510998665) (lf 126458467762266) (lf 97316510998665) (lf 97316510998665)) (lf 7084346957107568115856) (lf 1744981) (lf 3277107)) (node (lf 119307280507017) (lf 101717107974297) (lf 6241869901) (lf 3162467)) (node (lf 35736342749201) (lf 1499311) (lf 15906660555) (lf 117657945423896))) (node (node (node (lf 110512261177481) (lf 126456051843126) (lf 110512261177481) (lf 110512261177481)) (lf 1417261) (lf 14027432077) (lf 3187075)) (node (lf 12013707411) (lf 133603213598867) (lf 48934106488855) (lf 3350935)) (node (lf 50031738724379) (lf 33539064487979) (lf 6241853473) (lf 3424627)) (node (lf 352291) (lf 106115288670369) (lf 132507057856689) (lf 10469810204))) (node (node (node (lf 13624500363) (lf 12885540928) (lf 13624500363) (lf 13624500363)) (lf 26941189316623) (lf 5436416017) (lf 3375377)) (node (lf 1237015) (lf 12685090997) (lf 5973401625) (lf 3424585)) (node (lf 120409073868939) (lf 12550824091) (lf 1908965) (lf 3383707)) (node (lf 1876141) (lf 56630687899719) (lf 134706483585203) (lf 1875998)))) (node (node (node (node (lf 1204363) (lf 15435874339) (lf 1204363) (lf 1204363)) (lf 3288670247) (lf 14564270279) (lf 9150688575524852891828)) (node (node (lf 25840603750407) (lf 1966158) (lf 25840603750407) (lf 25840603750407)) (lf 132503030849709) (lf 118211795902611) (lf 3309861)) (node (lf 118209782161559) (lf 35737953558581) (lf 51133398212635) (lf 3359067)) (node (lf 18144022421519) (lf 12953559221) (lf 136905372803303) (lf 15369109520))) (node (node (node (lf 11208351879) (lf 126455514972206) (lf 11208351879) (lf 11208351879)) (lf 1400875) (lf 120410282221707) (lf 1999084)) (node (node (lf 7674638256168252850316) (lf 1966181) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 32439284441139) (lf 6241853525) (lf 3424567)) (node (lf 6789122479188201341064) (lf 136901614297257) (lf 12839352759550854397980) (lf 3359079)) (node (lf 2214830097) (lf 35738222010401) (lf 15839543466) (lf 133051108442136))) (node (node (node (lf 1812062219) (lf 105565599039546) (lf 1812062219) (lf 1812062219)) (lf 11879686315) (lf 44535523139599) (lf 3285391)) (node (lf 14161207443) (lf 8929061900174174208146) (lf 12617996332616565440534) (lf 3506497)) (node (lf 50029859659787) (lf 11584825526706189451290) (lf 12987084340327049003040) (lf 3277173)) (node (lf 1400995) (lf 680003) (lf 132506990543024) (lf 136349911810076))) (node (node (node (lf 95118293049483) (lf 15369502784) (lf 95118293049483) (lf 95118293049483)) (lf 1360113478899384334) (lf 131955422757064) (lf 3277079)) (node (lf 47830836387863) (lf 16443154581) (lf 8120901705) (lf 3359055)) (node (lf 981886983751221386) (lf 35738222026805) (lf 1612345848116297798) (lf 3506559)) (node (lf 30239724216359) (lf 98531217821732469624815622) (lf 134156727763122) (lf 16643981342)))) (node (node (node (node (lf 1105927) (lf 16241680498) (lf 1105927) (lf 1105927)) (lf 7046832169) (lf 15638077641) (lf 13872528070710125068344)) (node (node (lf 81605370723237347941498886) (lf 14362124374) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 132503030849681) (lf 133605361377491) (lf 3309863)) (node (lf 963870385950048390) (lf 66524816023607) (lf 12765570287955624935450) (lf 3244381)) (node (lf 10551960966121102950414) (lf 12685058205) (lf 136904835915945) (lf 136349106503696))) (node (node (node (lf 13356032135) (lf 102266795671606) (lf 13356032135) (lf 13356032135)) (lf 10994520700901422022666) (lf 1679437) (lf 16376496316)) (node (node (lf 1812111379) (lf 16643981413) (lf 1812111379) (lf 1812111379)) (lf 63225878470707) (lf 16443416787) (lf 3178809)) (node (lf 7969822190145161576584) (lf 136901614280857) (lf 778271) (lf 3539303)) (node (lf 4362346513) (lf 11806492703664571285536) (lf 16175177933) (lf 10940022812))) (node (node (node (lf 5033385995) (lf 119859250413626) (lf 5033385995) (lf 5033385995)) (lf 11879686285) (lf 12322848423588720623630) (lf 3449251)) (node (lf 7748434236364146507923) (lf 4094074931) (lf 972895731106496662) (lf 3195205)) (node (lf 85232590831888008332066826) (lf 1414162721943142426) (lf 13060754226330580041762) (lf 3375481)) (node (lf 10773348927599370633250) (lf 1679561) (lf 64329148555347) (lf 12214255646))) (node (node (node (lf 112711552868493) (lf 136352327729216) (lf 112711552868493) (lf 112711552868493)) (lf 11879702671) (lf 1728595) (lf 3244315)) (node (lf 47832446984211) (lf 31339772796951) (lf 119311441764505) (lf 3178833)) (node (lf 86322065875085) (lf 33539064438813) (lf 128108608643271) (lf 9663922192)) (node (lf 88858040197222780681601030) (lf 127008023044231) (lf 66528306159669) (lf 12215148598)))) (node (node (node (node (lf 2617368583) (lf 102266258800686) (lf 2617368583) (lf 2617368583)) (lf 11342766217) (lf 15638012041) (lf 136905641238713)) (node (node (lf 82209907429036952849072136) (lf 133055269191766) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 106114751733905) (lf 1089990970954121427) (lf 3440943)) (node (lf 84122774184073) (lf 66524816023605) (lf 14698561690) (lf 3440993)) (node (lf 35736342749213) (lf 1581239) (lf 136904835670185) (lf 100065759117336))) (node (node (node (lf 92919001325703) (lf 117659958689846) (lf 92919001325703) (lf 92919001325703)) (lf 11611234443) (lf 14027432139) (lf 1056889)) (node (node (lf 3422773267) (lf 16242311282) (lf 3422773267) (lf 3422773267)) (lf 102816485367955) (lf 16443416725) (lf 3506491)) (node (lf 17044376608779) (lf 136901614182553) (lf 6376054863) (lf 3285391)) (node (lf 106113677861009) (lf 12953559201) (lf 16175177933) (lf 105563585773596))) (node (node (node (lf 11476787339) (lf 16107651130) (lf 11476787339) (lf 11476787339)) (lf 8707709976289488486540) (lf 5436465229) (lf 3383707)) (node (lf 99516339658901) (lf 7852236853) (lf 1777753) (lf 3342661)) (node (lf 102814874558603) (lf 103916399648939) (lf 827491) (lf 3187075)) (node (lf 1417385) (lf 1876181) (lf 1666395641519685682) (lf 639006))) (node (node (node (lf 1171471) (lf 1966147) (lf 1171471) (lf 1171471)) (lf 35737416622125) (lf 63228026216531) (lf 3440927)) (node (lf 47832446984199) (lf 1396146674501730326) (lf 136903762026649) (lf 3162451)) (node (lf 6936696433977169445004) (lf 11658630518499183001628) (lf 127558852821158) (lf 100065222246416)) (node (lf 100616656707719) (lf 5973286983) (lf 136905641320661) (lf 12886237248))))) (node (node (node (node (node (lf 1138823) (lf 14630469667) (lf 1138823) (lf 1138823)) (lf 6715398561535624495238) (lf 5973286921) (lf 16712114357)) (node (node (lf 25840603750411) (lf 827470) (lf 25840603750411) (lf 25840603750411)) (lf 35737416572945) (lf 102158438020455122562727954) (lf 3195173)) (node (lf 118207768879251) (lf 12282290327) (lf 1794139) (lf 3424599)) (node (lf 846764701413179532) (lf 12685107373) (lf 66527500754985) (lf 117657408552976))) (node (node (node (lf 10134560903) (lf 119858445107246) (lf 10134560903) (lf 10134560903)) (lf 15637881001) (lf 12175202411205714526218) (lf 136904768684216)) (node (node (lf 6493974569610265067656) (lf 16107913306) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 8855301943827497320616) (lf 5973385299) (lf 3309875)) (node (lf 101715094446217) (lf 136901614297269) (lf 6241869853) (lf 3260771)) (node (lf 2214846481) (lf 105565600006318) (lf 15906660523) (lf 119856968712216))) (node (node (node (lf 900812294115631238) (lf 16107618358) (lf 900812294115631238) (lf 900812294115631238)) (lf 3288703019) (lf 15906480269) (lf 3195139)) (node (lf 14161191059) (lf 6863008549520194945170) (lf 12617996333166656897094) (lf 3375425)) (node (lf 32437673615379) (lf 33539064487963) (lf 6241787937) (lf 3473779)) (node (lf 417827) (lf 869298094524989600) (lf 132507057660081) (lf 15369207836))) (node (node (node (lf 9887797121270329483274) (lf 117660629778496) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 25841409253391) (lf 12396576851988690042896) (lf 3457297)) (node (lf 17044108140563) (lf 12416622741) (lf 66526426882073) (lf 3244363)) (node (lf 837755303000948874) (lf 12550758555) (lf 1941733) (lf 3408255)) (node (lf 1876149) (lf 56630687948871) (lf 133605898215603) (lf 15435874334)))) (node (node (node (node (lf 1335435) (lf 1966115) (lf 1335435) (lf 1335435)) (lf 3825541159) (lf 15638012103) (lf 2039929)) (node (node (lf 43432789794823) (lf 16241279054) (lf 43432789794823) (lf 43432789794823)) (lf 106114751783081) (lf 133605361361107) (lf 3326245)) (node (lf 118209782145171) (lf 66524279136309) (lf 50033349713947) (lf 3391835)) (node (lf 17044242358287) (lf 106115557073053) (lf 132506789404873) (lf 126453501706256))) (node (node (node (lf 13355835527) (lf 16107552814) (lf 13355835527) (lf 13355835527)) (lf 32438747504683) (lf 13758980235) (lf 16376496316)) (node (node (lf 7674638256168252850312) (lf 1966309) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 63225610018867) (lf 7852499029) (lf 3473719)) (node (lf 7969714099905612644488) (lf 136901614297241) (lf 778331) (lf 3424615)) (node (lf 4362346525) (lf 35738221944865) (lf 15839346858) (lf 136349643374616))) (node (node (node (lf 2885804043) (lf 12482797626) (lf 2885804043) (lf 2885804043)) (lf 12684992683) (lf 44535523106831) (lf 3293443)) (node (lf 12013756563) (lf 8929061901273685835922) (lf 119311441748167) (lf 3522881)) (node (lf 50031738740763) (lf 1414163272303001642) (lf 12987084340327048937504) (lf 3309941)) (node (lf 1466531) (lf 811075) (lf 132506722107568) (lf 286750))) (node (node (node (lf 112710479093899) (lf 126456722931776) (lf 112710479093899) (lf 112710479093899)) (lf 1360112928808026126) (lf 114912656949392) (lf 3293463)) (node (lf 47832447000599) (lf 9002857885867424759956) (lf 5973286937) (lf 3457359)) (node (lf 1286173) (lf 35738222026797) (lf 1612345848116297766) (lf 3539327)) (node (lf 56628540153895) (lf 127008023060679) (lf 133605831098546) (lf 11677319203)))) (node (node (node (node (lf 1006706695) (lf 16643981347) (lf 1006706695) (lf 1006706695)) (lf 7046897705) (lf 14027399305) (lf 13872528070709319761976)) (node (node (lf 96216999387271) (lf 15369683030) (lf 96216999387271) (lf 96216999387271)) (lf 106114751766673) (lf 120410953375891) (lf 3244331)) (node (lf 1253401) (lf 66524279136297) (lf 12765570287405265141786) (lf 3342685)) (node (lf 10551960965571011592206) (lf 12684992669) (lf 136905372803273) (lf 85772107743256))) (node (node (node (lf 9740205152083657170950) (lf 105565330604086) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 11745468587) (lf 5436448843) (lf 16376496316)) (node (node (lf 1812127763) (lf 16644874360) (lf 1812127763) (lf 1812127763)) (lf 92487031301390908245950482) (lf 14295916693) (lf 3359035)) (node (lf 7969822190145161560200) (lf 106115288604825) (lf 6376087639) (lf 3178857)) (node (lf 88521223381137) (lf 11806492703664302850080) (lf 16175177901) (lf 95667980976156))) (node (node (node (lf 10403029131) (lf 12483076154) (lf 10403029131) (lf 10403029131)) (lf 15906250925) (lf 12322848423588720590862) (lf 3482023)) (node (lf 46732801187861) (lf 7852171315) (lf 118761685926038) (lf 3227973)) (node (lf 85232590957988797898440714) (lf 12685107379) (lf 13060808269526108487714) (lf 3424633)) (node (lf 1384611) (lf 1745097) (lf 64329148424243) (lf 12482723870))) (node (node (node (lf 112711552966797) (lf 639043) (lf 112711552966797) (lf 112711552966797)) (lf 11745452175) (lf 50033618231379) (lf 3490077)) (node (lf 30238650327047) (lf 31339772698647) (lf 136903762043081) (lf 3211601)) (node (lf 103914386186389) (lf 35738221977629) (lf 128108608643239) (lf 9663963152)) (node (lf 88859811084653856798556166) (lf 117661167575174) (lf 13724904574675183108148) (lf 12482723875)))) (node (node (node (node (lf 4764852231) (lf 105564793733166) (lf 4764852231) (lf 4764852231)) (lf 15637749927) (lf 8560262142083443769480) (lf 136905641107641)) (node (node (lf 97316511015053) (lf 136353804124246) (lf 97316511015053) (lf 97316511015053)) (lf 132504104607913) (lf 981902380739747986) (lf 3457327)) (node (lf 101715094462613) (lf 66524816023593) (lf 14698496154) (lf 3490145)) (node (lf 2214846493) (lf 1581231) (lf 8855486620552901755048) (lf 102264782405656))) (node (node (node (lf 110511187370119) (lf 119858981978166) (lf 110511187370119) (lf 110511187370119)) (lf 11745452171) (lf 15906480331) (lf 8658034753)) (node (node (lf 5570256915) (lf 16644964472) (lf 5570256915) (lf 5570256915)) (lf 133603213615283) (lf 1098997070630109332) (lf 3522875)) (node (lf 32437673631771) (lf 7084382990303170461848) (lf 6376054815) (lf 3482023)) (node (lf 105563922071704) (lf 12953526449) (lf 16175177901) (lf 10469621788))) (node (node (node (lf 13624270987) (lf 133053390143546) (lf 13624270987) (lf 13624270987)) (lf 1433647) (lf 5436465225) (lf 3326217)) (node (lf 117108525703317) (lf 12416622771) (lf 5973401685) (lf 3162439)) (node (lf 120407060603019) (lf 103916399648923) (lf 860261) (lf 3219847)) (node (lf 1482921) (lf 125358554317000) (lf 1666395090623021106) (lf 14362001438))) (node (node (node (lf 17043571204107) (lf 16241279043) (lf 17043571204107) (lf 17043571204107)) (lf 26941189365777) (lf 50033618214931) (lf 3473695)) (node (lf 84022336846697872777953286) (lf 1396146124410372118) (lf 136903761928345) (lf 3277139)) (node (lf 720662262378037388) (lf 12953559227) (lf 127558852591782) (lf 102264245534736)) (node (lf 127005875314855) (lf 7047028807) (lf 136905641320629) (lf 639011))))) (node (node (node (node (node (lf 1204359) (lf 14631067738) (lf 1204359) (lf 1204359)) (lf 8486285992611741450374) (lf 99135754527527676485877768) (lf 136905641074869)) (node (node (lf 43432789794827) (lf 1876046) (lf 43432789794827) (lf 43432789794827)) (lf 11215841098488869093392) (lf 120410953392339) (lf 3227941)) (node (lf 100615582834823) (lf 828762948696850582) (lf 51133398278219) (lf 3490135)) (node (lf 18144022454295) (lf 12685107357) (lf 13282128667113555558440) (lf 119856431841296))) (node (node (node (lf 13355786375) (lf 11677769774) (lf 13355786375) (lf 13355786375)) (lf 15637749897) (lf 12175256454401242972170) (lf 1121530463204868280)) (node (node (lf 7674566190327676371080) (lf 133055537627226) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 8855234388183685070992) (lf 6241820755) (lf 3359031)) (node (lf 119307280490633) (lf 106115288719513) (lf 6241820701) (lf 3309923)) (node (lf 4362346527) (lf 1581121) (lf 15906463915) (lf 126454038577176))) (node (node (node (lf 900812294652502150) (lf 133053121708086) (lf 900812294652502150) (lf 900812294652502150)) (lf 4094009387) (lf 1062963875027697804) (lf 3227907)) (node (lf 10403111059) (lf 8929061901273753084066) (lf 12617996333166656897046) (lf 3440961)) (node (lf 50029859659795) (lf 33539064422427) (lf 5973352481) (lf 3506547)) (node (lf 811043) (lf 581699) (lf 132506990739664) (lf 16107405340))) (node (node (node (lf 86321394720907) (lf 119859653066816) (lf 86321394720907) (lf 86321394720907)) (lf 1360113478899417126) (lf 132505178579089) (lf 3162391)) (node (lf 17044108140551) (lf 16443187381) (lf 8120901717) (lf 3293515)) (node (lf 981886983818403986) (lf 846779546229620890) (lf 2007269) (lf 3441023)) (node (lf 1026919682631073954) (lf 47834057990151) (lf 134156727894226) (lf 1966110)))) (node (node (node (node (lf 1335443) (lf 1966243) (lf 1335443) (lf 1335443)) (lf 2751782921) (lf 13490512009) (lf 13872528070710125199448)) (node (node (lf 43433863536647) (lf 16643981390) (lf 43433863536647) (lf 43433863536647)) (lf 97318524493969) (lf 120410819158163) (lf 3211559)) (node (lf 118209782145159) (lf 35737953558569) (lf 12765570287955625001034) (lf 3440987)) (node (lf 10551960966121102983190) (lf 12953559213) (lf 132506789404841) (lf 16107307024))) (node (node (node (lf 11208417415) (lf 133052584837166) (lf 11208417415) (lf 11208417415)) (lf 32438747488267) (lf 14698504331) (lf 1999036)) (node (node (lf 7674638256168252833928) (lf 16241279077) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 63225878454323) (lf 6241820693) (lf 3506487)) (node (lf 7969822190145161576596) (lf 106115288703129) (lf 778327) (lf 3457383)) (node (lf 2214797329) (lf 11806492703664571351088) (lf 15168258218) (lf 10469228572))) (node (node (node (lf 5033287691) (lf 12482887738) (lf 5033287691) (lf 5033287691)) (lf 15906218155) (lf 43435743043599) (lf 3326211)) (node (lf 14161240211) (lf 1482805) (lf 118211661586583) (lf 3547567)) (node (lf 50031738707987) (lf 1414163272303001626) (lf 12987084340326780502048) (lf 3342709)) (node (lf 1859747) (lf 696393) (lf 1085497268139327664) (lf 1335326))) (node (node (node (lf 95118293082253) (lf 16107700288) (lf 95118293082253) (lf 95118293082253)) (lf 11879702699) (lf 131955422757008) (lf 3424537)) (node (lf 30238650327059) (lf 1499191) (lf 8120901657) (lf 3490127)) (node (lf 51131384569877) (lf 35738222026781) (lf 1612345848116068390) (lf 83572547584016)) (node (lf 30239724199943) (lf 118210990497927) (lf 2007157) (lf 11678277678)))) (node (node (node (node (lf 4764803079) (lf 16644333688) (lf 4764803079) (lf 4764803079)) (lf 11879653543) (lf 15638143177) (lf 113643749955257345633878072)) (node (node (lf 95667109314694) (lf 126458199326806) (lf 95667109314694) (lf 95667109314694)) (lf 132504104607917) (lf 133605092909203) (lf 3309867)) (node (lf 84628054252200188107210772) (lf 66524279136281) (lf 120410684874907) (lf 3318163)) (node (lf 1318945) (lf 7084401006900703232156) (lf 136905372803241) (lf 10200793112))) (node (node (node (lf 84122371432583) (lf 12214362166) (lf 84122371432583) (lf 84122371432583)) (lf 102815948431499) (lf 6241755211) (lf 1056863)) (node (node (lf 3422740499) (lf 16108011622) (lf 3422740499) (lf 3422740499)) (lf 92487031319405306755432466) (lf 16443449557) (lf 3391803)) (node (lf 1269787) (lf 136902151184553) (lf 6376087631) (lf 3211625)) (node (lf 106113677893785) (lf 12953559225) (lf 1941709) (lf 100066027552796))) (node (node (node (lf 13624254603) (lf 15369453626) (lf 13624254603) (lf 13624254603)) (lf 15906349229) (lf 12322848423038629232654) (lf 3514795)) (node (lf 86321931657363) (lf 4094107701) (lf 118761685827734) (lf 3260741)) (node (lf 102814874558611) (lf 12685107371) (lf 16309346531) (lf 3449251)) (node (lf 1417379) (lf 1876169) (lf 1666395641519816786) (lf 12885426206))) (node (node (node (lf 918828891648401546) (lf 14362001475) (lf 918828891648401546) (lf 918828891648401546)) (lf 792729753094504590) (lf 63227757764691) (lf 3359007)) (node (lf 47830836371463) (lf 1396146674501828646) (lf 119311441666201) (lf 3244369)) (node (lf 103914386186381) (lf 35738221912093) (lf 128108608413863) (lf 10939924496)) (node (lf 88859811120682653817520134) (lf 126457260597382) (lf 13724918087123332661300) (lf 12483584058)))) (node (node (node (node (lf 2617434119) (lf 11677491246) (lf 2617434119) (lf 2617434119)) (lf 12416589993) (lf 1663051) (lf 136905574121688)) (node (node (lf 114908697059469) (lf 14630559834) (lf 114908697059469) (lf 114908697059469)) (lf 132503030800529) (lf 1089988771796639890) (lf 3522863)) (node (lf 119307280507029) (lf 66524816023577) (lf 120410617757850) (lf 3514795)) (node (lf 35736342749209) (lf 1532087) (lf 9150634525732254580904) (lf 105563317338136))) (node (node (node (lf 92919001391241) (lf 12214640694) (lf 92919001391241) (lf 92919001391241)) (lf 12550758539) (lf 13758980237) (lf 1056833)) (node (node (lf 10134659219) (lf 136355683172466) (lf 10134659219) (lf 10134659219)) (lf 133602810945683) (lf 1761367) (lf 3178813)) (node (lf 50029859676187) (lf 9150449853405433594024) (lf 6375989279) (lf 3359091)) (node (lf 105563922071696) (lf 12953460897) (lf 132507057627309) (lf 117658213859356))) (node (node (node (lf 11476885643) (lf 136351925076026) (lf 11476885643) (lf 11476885643)) (lf 26941189349415) (lf 5436465169) (lf 3178765)) (node (lf 954862087250813074) (lf 12685058227) (lf 5973401673) (lf 3211591)) (node (lf 120409073885339) (lf 103916399583387) (lf 958565) (lf 3416479)) (node (lf 1876137) (lf 1630279) (lf 134706483716307) (lf 14630469662))) (node (node (node (lf 25840603766799) (lf 16643981379) (lf 25840603766799) (lf 25840603766799)) (lf 35737416622121) (lf 63227757748243) (lf 3490079)) (node (lf 84023517438318590189256710) (lf 12416639155) (lf 1117012018962530504) (lf 3293523)) (node (lf 846764701413228692) (lf 103916399665309) (lf 127008761233574) (lf 105562780467216)) (node (lf 127004935774343) (lf 5973352521) (lf 16443662549) (lf 1335374))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xf72460c53108a1 0x1d8c39548c38822 0x19de3b186768e57 0x231e0c788c58d8a) (w 0x1b1234dc7570d35 0x13bc3d448c98ec6 0x5340c748cb917a 0x1b3632c86cc919b)) (q (w 0x1d5c33d48cf876a 0x195c36548d18e5a 0x1d52469c67f076a 0x235e36388d58eae) (w 0x15e246cc3b50c22 0x13dc1ee48db8aae 0x237e3b1869891bb 0x1d563aa87570e35))) (q (q (w 0x23860d385330a9d 0x18e2471c6770e31 0x1d8232dc65b0ec2 0x18e438c88e58ec6) (w 0x1ad2474c54f11cf 0x6cc2a746b58ec6 0x1cbe32a872e91d7 0x1a62472c8e50ea5)) (q (w 0x8742d046999192 0x230e21d88c291db 0x16a2477c6590d01 0x14943e348f18bbe) (w 0x1dac31c48f3914a 0x18e432c876c91eb 0x1cf433e46818d02 0xdbc3e348f78d3a)))) (q (q (q (w 0x23ee08484d691f3 0x23f6296852f1121 0x69c47fc14d0321 0x73416180109203) (w 0x241618982f69207 0x241e204841109ad 0x64a484c40907ed 0xb12485c1a101d2)) (q (w 0x93c316490d85ba 0x1ad4362490f849a 0x244e2d885c69223 0x17aa48ac4f90c49) (w 0x23140c949178bf2 0xe1c42549198766 0xe743e8491b8722 0x247e4018010923b))) (q (q (w 0x1c72490c3290255 0x249636589238e3e 0x1f5a376c73d0dd9 0x18fc3cf49278c7e) (w 0x1bbe38f86ee9253 0x1c2a329c6530d55 0x24ae38c870b8ec6 0x212a35bc75f0d6d)) (q (w 0x18fc433492d8c7e 0x201e4038010925f 0x423fdc7fb0021 0x1d9c31c47f78fee) (w 0x237627988dc8ecf 0xeca498c49309a1 0x195434e4933924a 0x5a400581668cab))))) (q (q (q (q (w 0x1f6c29e888082cf 0x202400841698a62 0x1d8c353480987ba 0xbec32b86ae8d4f) (w 0x159c31549358cfe 0x1d5c38249378aca 0x132449cc67b0e0b 0x1c0e3b187029277)) (q (w 0x44a49ec6530cf5 0x1fcc008493f818e 0x1a7439e87688fe7 0x2506135869d8c72) (w 0x227234fc6590d3d 0x250e432883b0626 0x251641d84e11091 0x188a4a3c6570cfd))) (q (q (w 0x1c742a6494989f2 0x192c35146578cae 0x79a325c689056e 0xf4238ec8951006) (w 0x194434648038da2 0x17e4311465183a6 0xd3c35b86a88d1b 0x17e42f4494b85fa)) (q (w 0x253e2ab85aa929b 0x1c64375c7630dd5 0x254e3af870c92a3 0x19f24aac5f90c3d) (w 0x16ec2e549578dda 0x18fc31d887292b3 0x257631d884892b7 0x64a34dc69b0d55)))) (q (q (q (w 0x14fc3e846ab9276 0x23243b0495f9042 0x64a3b0c6390766 0x1fbc00848c991a6) (w 0x1ffe3ff801091a7 0x64a4b0c63b1171 0x17324b1c26b11ee 0x122c26a49659212)) (q (w 0x724103496789e6 0x85c10e85cc840f 0x1724209859e92d3 0x1c7c3b5496b8b96) (w 0x64a33fc67f0ed7 0x18ec45e496d8d02 0x158c2b3862092df 0x104420b85cc92e3))) (q (q (w 0x208c270883092e7 0x93412b85ac92eb 0x25e614083b492ef 0x1cfa3a1c7570e85) (w 0x121c269473f8ec6 0xa8e10f82a28ec7 0x25ee41e81f11145 0x25f63a0875f0d51)) (q (w 0x18524bfc2250839 0x24441a749818ea6 0x1a6c13649838762 0x26163ad86408d37) (w 0x261e0e980030d06 0x184a4c4c5810c21 0x1d7c3a0498b89de 0x17644be82f88e83)))))) (q (q (q (q (q (w 0x263620c804492fb 0x1a6613486990765 0x190632186410005 0x1eb2321c3690761) (w 0x20724c7c3110626 0x1af24c8c8190626 0x14c43ed46598cb2 0xc5c4c549938a66)) (q (w 0x26560f885709317 0x15660e785610ab1 0x265e02f80610b5d 0x17242e5841308d9) (w 0x266e18983b49333 0x18aa4cec5b10b55 0xdbc4c1499f8bde 0xda431746378c6e))) (q (q (w 0x18aa4d0c5ef1307 0xc4c3eb49a38b62 0x269e15985dc934b 0x134a4d4c4b70c15) (w 0x18ba269c8dd020a 0xba431549ab8bde 0xacc1a749ad8c62 0x26c6259849e935f)) (q (w 0x171a4d9c29b0149 0x1d6c37d49b58b1a 0x26de2c0856a8df7 0x1e3a4dcc6030c5d) (w 0xc5c43949bb8502 0x1cb63ab872c937b 0x171c2e582230b3d 0x26fe25b83dc8b3f)))) (q (q (q (w 0xe5a4e0c40b07b9 0x139430949c385be 0x188c112859c89cb 0x10bc28f49c58c3e) (w 0xc4c286d0938f 0xac44c346d187a2 0xe340bd49858556 0x75400849c980d6)) (q (w 0x272e2a885e883ab 0x18aa4e6c2790b9d 0x10c1ee49cf896e 0x24cc2a5404383be) (w 0x274e24984d493a3 0x23ea4eac4290a39 0x123428d48fb91ba 0x187c112862293af))) (q (q (w 0x136420584d493b3 0x192e32581d293b7 0x63c4eec8e30a95 0x1d7e3af867893bf) (w 0x239631c88e50c25 0x1b42473c8e70a95 0x15f24f0c4210846 0x179a4f1c4130812)) (q (w 0x95c31549e58aae 0xbe449e819293cf 0x16042f7860e93d3 0x27b62bc85e713d7) (w 0x17324f7c29d0b91 0x1d7c38649f18b16 0x11f423a86d08e1b 0x1d7e2c085cc88eb))))) (q (q (q (q (w 0xc7c1da861504f2 0x238e471854e93e7 0x10c24fac13d031d 0x152a4fbc3dd090e) (w 0x19fc0c8492b9256 0x1ba233fc0910c72 0xc212864f0d86 0x27e62db85a8884b)) (q (w 0x25462a7895108a1 0x20724fdc93d05f1 0x16c441649fd8542 0x238e471818e93ff) (w 0x24ee07c893b031d 0x1e62500c45d0a9d 0x1dac3834a038342 0x2816264876b8c72))) (q (q (w 0x18e2503c6811199 0xe1c3da47658eca 0x4ba505c5251413 0xf42506c79901c6) (w 0x283e22d86db8db6 0x4aa508c12f0f31 0x17fc2f34a13806e 0x285e0858798942b)) (q (w 0x2812383c71f0e0d 0x19643b64a0581f2 0x286e31c83531433 0x1f4250ec3f709a1) (w 0x1b3c3584a1f833a 0x18e417c876d0d63 0x134401884d49443 0x28960d888e69447)))) (q (q (q (w 0x2872513c6b105f9 0xcac3124a1d9446 0x28ae2db83dc9453 0x63a3b4c7690c71) (w 0x1c5c3a64a2d81f2 0x28be1e885f50db2 0x164c2bd82190c49 0x164c0fe857a9463)) (q (w 0x17f415c85e89467 0x1b5636a83d0946b 0x15e42bd803307e9 0x15e4476857e946f) (w 0x28e62c5861e91db 0x18aa51dc14d0fa1 0x280c3e84a3d8bf2 0x1fbc00881051407))) (q (q (w 0x29064ff8a3c947f 0x2094521c4290a31 0x291e0d98778948b 0x144a524c21d0b39) (w 0x42c2814a4b829a 0xf42526c4d109b2 0x1d5430746d98db2 0x1af451d83508eab)) (q (w 0x206c31c876d0d9e 0x8ac1ab863b06d2 0x10ec2d6895f0c62 0x27fc51e88310b3e) (w 0x1af6416882907ba 0x53409f8a091035 0xf7435e8a449477 0xecc40e46bd9052))))))) (q (q (q (q (q (q (w 0x20741508778948b 0x188a527c1a7034a 0x1c7c3884a5189f6 0x294e0b1851e8e23) (w 0xbe250cca190c71 0x17fc35e4a5581f2 0x295e06e84bc8d7b 0x18aa50cca19069d)) (q (w 0x1af635e8a5993fe 0x16ac2d480630861 0x264418f8a1694b7 0x9341204991903a) (w 0x18c318835b86b6 0x253c2ab85ed0b52 0x1af63f789ff0d7a 0x6423f7c58b0b8d))) (q (q (w 0xd4440d4a178102 0xb2e0e682ca94bb 0x182a102c1c90409 0x734164460b8ace) (w 0x9060e582408593 0xb1a166c1cd0599 0x73416242c7839a 0x16762b1859c858b)) (q (w 0x24322d0c5630b41 0x159c4d4490d839a 0xd6e0e6835a9353 0x161a118c1c30461) (w 0x157c2fa45878aba 0x238631f88e08beb 0x109a1f5c3c707d5 0x70c11944278792)))) (q (q (q (w 0x16262ae85888467 0xada2fbc55f0bed 0x71415a42b7838a 0x7ce0e081f2856b) (w 0x120a242c3cb0909 0x7040fb44838796 0x7d60e081f483ef 0x154a1f4c3c707d1)) (q (w 0x71c2aa4553838e 0x242e299890a8aab 0x262a4b3c10512cd 0x14e4466498b8c76) (w 0x24062998900919b 0x2782212c3c90849 0x18fc4e849e18792 0x2546298895093a3))) (q (q (w 0x238a23ac3cb08e9 0x193400148e38a66 0x193e32780028c9b 0xa322c6450005) (w 0x192400146478c8e 0x192634181d28007 0x74a341c68503a5 0x1a240e946858d0e)) (q (w 0x74e34581d28d0f 0xf42344c6d307a1 0x1b8c20343d18dae 0x18e63b68638880f) (w 0x101a337c7570cdd 0x1cf433244078eae 0x19d638f86748ccb 0x1c8a338c6cf0ce1))))) (q (q (q (q (w 0x1d6c36e468b8eb6 0x199e3ad86668d9f 0x1a0a322c75d0c89 0x1d7434446838eba) (w 0x191e3a886468d13 0x1b52342c7510d09 0x1cec39246d38ea2 0x1a4639d86908dab)) (q (w 0x1a1a001c73b0005 0x1cec1e846878e76 0x19b638b866c87a3 0x1bfa36bc7170dcd) (w 0x1c5c32646dd8e2e 0x1b6638b86d88c9b 0x193a32ec6c30cb9 0x724008464f8d86))) (q (q (w 0x7660ec80108393 0x420e7c1cf0021 0x73400841cb8396 0x75e0eb8010839b) (w 0x42361c7cf0021 0x203c00846e39026 0x1bfe3d980108dcf 0x4238bc8170021)) (q (w 0x240f340118eee 0x3600681e68013 0x154a007c00f03cd 0xf342aa41e7879a) (w 0x79e2ad81e68aa7 0x28b22a9c55b0aa5 0x14f450245558a7a 0x3400481cc8e3f)))) (q (q (q (w 0x1c961b783b08e47 0xeca39dc65b0d89 0x1934352473d8d9a 0x1d4609f85548d4b) (w 0x17b23abc5bb0b3d 0x6423adc5e90966 0x193a3aec45712ae 0x1db60c980f701e2)) (q (w 0x12723bbc5fb1471 0x1cec1da47b381a2 0xed446b86148f9f 0x172c2e382790b02) (w 0x204e3278700901f 0x34007800911a5 0x255e23985ea902f 0x146a4e5c2a91395))) (q (q (w 0x28b609b8a0588e6 0x297e47a8947031d 0x144c530c48113c1 0xec2531c5370a22) (w 0x1cec1d84a658d9a 0x29a646283b094cf 0x2842535c3870c5d 0x20741848991063e)) (q (w 0x29b607184d69423 0x29be2a885ef0bad 0x161a538c5b114b5 0x234a539c6830e6e) (w 0x29d626a8a23018e 0x146c063806111a5 0x29de26a8a230a32 0x1b841f44a79890e)))))) (q (q (q (q (q (w 0x4dc28e4a7b8c9e 0x29fe301862a94fb 0x2a06239841f0a31 0x13521afc35f0481) (w 0xba43184a8388e6 0x2a1e174860a950b 0x6140c080c101bd 0x2a2601684d881bf)) (q (w 0x235430785810b8d 0x18c2387c50f0e1e 0x2962543c62b150e 0x296641483dd0bfe) (w 0x18aa545c6df07d5 0x28ec3e84a8d8b6e 0x119c52383b29477 0x291e2e485c704f2))) (q (q (w 0x282c1ca82410b55 0x18ac31887b50bbe 0x10ec3874a8f8a4a 0x177c315470f883e) (w 0x1c3a548c6bd13fe 0x296c2d4842d151e 0x27fc35e84731522 0x1c3e41788251062)) (q (w 0x1c3c548c5ef1345 0x1de449188ea8e1f 0x171c52384670d96 0x205e414881691d7) (w 0x163c2e3845911d5 0xe441ca881d102e 0x18ac318860106d2 0x23ae29287b50b76)))) (q (q (q (w 0x2a3c2ef842d0b51 0x1c3c4164a478c56 0x282e50586308e1f 0xc2418f8a0d098d) (w 0x20743b388e50e0a 0x18c43da84bb0722 0x14943158a87133e 0x20c423d85b10ba2)) (q (w 0x143c2248548941b 0x1c144a98923098a 0x28343b3876511ea 0x2084411847b105a) (w 0x2a3e00e83ea941b 0x12ec47283911421 0x18ac543899f0c62 0x14943da88310ba2))) (q (q (w 0x2836506882d0b62 0x1f42549c2150b0d 0x16c42e58a4f949e 0x239c491854908b2) (w 0x18b254ac82d11ea 0x283454a4a3b9476 0x2072387c8250e1e 0xda41c88a110762)) (q (w 0x18ac54386310976 0x283629287b51062 0x174431c86cd13fe 0x18c254bc9750a86) (w 0x1ed440e8a998722 0x2a760ce81a71537 0xbac3164a9f8fa2 0xecc1da83691422))))) (q (q (q (q (w 0xa8414c8817103a 0x172c3bc8279053e 0x28462a6845908be 0x208441685b1153e) (w 0x23d449186390d9a 0x20c44ba8825152e 0x248c54f854c952f 0x107c2874a9f91ea)) (q (w 0x1af42ab84730b52 0x248c2a38a108a1f 0x18e447a8a9f0d9a 0x25d4416882113fe) (w 0x291c35e45479062 0x27fc4178a590d7b 0x17fc2448a569423 0xf742dd86bc948f))) (q (q (w 0x2a5c50885468d7b 0x2a1a2a3c8250e1e 0x18b2387c62b096e 0x6b42f787b50726) (w 0x160440b881d0c1e 0x171c14f82990542 0x116422f87790b96 0x239c49188d50a92)) (q (w 0x28462d888f50ece 0x167a52bc4db1062 0x205a287c8290a1e 0x208252cc29f0532) (w 0x295e2a3882d14ae 0x2a5e2e885b10e1d 0x20bc4ff89cf0d79 0x151c4168a57152e)))) (q (q (q (w 0x2a3a2a3c8251052 0x1a2422984510dbe 0x128235ec4eb0a82 0x295e26b84d10196) (w 0x296c2ac8a8f87da 0x151c2d883d307aa 0x20b42e8897509b6 0x64400c8a62953f)) (q (w 0x1ed43e8813f14be 0x153422f8779036a 0x298e3f68827032e 0x2a7a550c58d0af1) (w 0x139c277879914c6 0x1c444a3850509d6 0x284441888f51246 0x2a3a508c82d1062))) (q (q (w 0x2044804a6387aa 0x206c3bc87d1103a 0x283450581b5036e 0x25d426d85250f6a) (w 0x20c427787990a86 0x18e44a386cd0b62 0x20b450885d111ea 0x2a3e1ea8a86941b)) (q (w 0x1e642e589f313f9 0x116422f8779036a 0x2a3c2a381970a9e 0x248c36688d50b62) (w 0x141447a86390ece 0x14943da88310ba2 0x27ce506882d1422 0x14424fec3ed0af1)))))))) (q (q (q (q (q (q (q (w 0x134423985df1476 0x103420485c6941b 0xf4c52d8a0d1423 0x283628281970a8e) (w 0xa6440b86010c55 0x172c2e387790446 0x28342a6845908be 0x1d9447a89531246)) (q (w 0x20b42d884db105e 0x1722506c9f312ea 0x293c51dc5cb0826 0x2a3e15085cc949f) (w 0x248c2a484590a1d 0x16c43b288f512a6 0x20b44f9882f141a 0x143c52788e68a1f))) (q (q (w 0x143e506882d0b62 0xf9c264801908ad 0x293e2ab85a8941b 0xd441a6814f0569) (w 0xc6c18981d3048a 0x1b3432c83b10766 0x207440b82090c72 0xe541c883931036)) (q (w 0x27fc3188a0b06d2 0x150c29287b50fda 0xf4435186d913e6 0x207c413883109d6) (w 0x53e28785210a46 0xad630a82d90be9 0x15f22a1c4890bcd 0x17fc2a146a383fa)))) (q (q (q (w 0xad615a860e8a87 0x13dc0da80410265 0x20744c8831f0f32 0xe441e2481b8612) (w 0x151c40d87789323 0x207441881970366 0xecc22c89cc8a8f 0x183c2c085470a9e)) (q (w 0xe442f7881d11ca 0x16c4318862b06d2 0x23d436688d51246 0x20c441686390ece) (w 0x143c29287b50a0a 0x155c5384547829e 0x20bc282882b11d6 0x143c4f9814f105a))) (q (q (w 0x282c1b48a5c8ef3 0x11d402685b10c62 0x2834228845708ba 0x1bbc26285070a12) (w 0x1d9c47a86590e0a 0x20b43bc83e50c72 0x1fb441385471046 0x53e0a7850f0a46)) (q (w 0x15f2283c10b09ad 0x18042f4450987da 0x7ca2a3c2b90a1f 0x1854107801505ea) (w 0x160c20384550ade 0x209c34883d108ba 0x5646a872d103e 0x7ce21c843708a1))))) (q (q (q (q (w 0x171c2e48a5908d9 0x160454383d507b2 0x18ac2f782e90c1e 0x193a107c8310c62) (w 0x1154228804f0032 0xf462e8820e85d3 0x7cc00a86fd090a 0x132425380b90b62)) (q (w 0x1c1446a86ef098a 0x20c41f2876711ea 0x564ba8823029e 0x74410a85f511c9) (w 0x1cdc3a682b50b0e 0x1d9c46a86890db2 0x132405c8484880f 0x62c3e84691898a))) (q (q (w 0x121417487008dfb 0x1cde26284c90172 0x2354239855713d9 0x1de61ef882f0ece) (w 0x1cde22e83e10e6d 0x1bbc39b8827080d 0x1fb43b3870511ea 0x1de42634407903e)) (q (w 0x7cc2a784530dfa 0x20ac2038439086e 0x248c37787670e0a 0x53c41883d111ea) (w 0x235400a89751046 0x205a1e8c5b10ece 0xe541c9857d042e 0x18c41ef85810b92)))) (q (q (q (w 0x12b43da84c50c1e 0x16c41e88527094e 0x20c43b3870511aa 0x5441589751046) (w 0xf46217851c802b 0x2a4c309440782ba 0x1c4c29546fd8c1e 0x5441647138da6)) (q (w 0x10a446e8a74802b 0x20a428c851b085e 0x16cc21485a88e6f 0x2a1c25b8a788ef3) (w 0x234a3f6c5b11346 0x146428e849502ba 0x23ae1c4800c9037 0x1154228804f084d))) (q (q (w 0x27b621f80a6939b 0x1d9c46a85b1041d 0x244a107c82d0ba2 0x1d3415a89f38b02) (w 0x27fe40f88270db2 0x27fc25689f30c1d 0x116422e845b105a 0x42450149f39062)) (q (w 0x11441ef84d9147e 0x107c03089f30a9e 0x20bc24985190a36 0x23543778923041e) (w 0x209400a876711ea 0xfb447d420f829e 0x10a421783dd11a6 0x41f544519052)))))) (q (q (q (q (q (w 0x1b7c3728427139a 0x13ac34486d30d7a 0x206a000c54109ce 0x7cc3da83df11f6) (w 0x114400084330a52 0x209c4148737092a 0x13bc3cc84bf103e 0x209426d882b14f2)) (q (w 0x20c410788f50dde 0x146a000c14f002a 0x12cc126842f06be 0x2a1c31885a90b56) (w 0x156441685b11346 0x20942e880010ad2 0x124c53b4001829e 0xd7c000882e86bf))) (q (q (w 0x209400a820f09b6 0xa841e24001829e 0x60008a94802b 0x25d2107c24d0481) (w 0x53c41280010fda 0x20944ba84db06be 0x64168001029e 0x8a20a7c16307a1)) (q (w 0x10342bd435f807e 0xd6431844518afe 0x1af62d886308a83 0x1b7e2d888f11345) (w 0x1342372c3f309ad 0x105c48947379422 0x16c439b87b58822 0x180415e85e88e6f)))) (q (q (q (w 0x206e36283b48fdb 0x127a413c0d701a5 0x1312469c51d019e 0x38c54148f187ca) (w 0x273623985da92eb 0x107c28e49f38a36 0x4d405f80e093ff 0x26841d840bf8266)) (q (w 0xc241d849a191ca 0x1a1434a82309407 0x27bc13c8a448d0b 0xf7440b85951476) (w 0x18141b48429049a 0x18c42d485ab0c06 0x282e41485b11346 0x93450f8a090481))) (q (q (w 0x18c42d485ab085e 0x195c47a4a098b62 0x283615085ca8caf 0x18aa50fc0330409) (w 0x287c2bc4a3f8b76 0x13d426b4a1f8af6 0xc0450f4a4587da 0xc062bd8a310c4a)) (q (w 0x171a52cc42907b9 0x132a52ec5b308ce 0xf7253ac47f01e2 0x13c41ee4a778b2a) (w 0x16444fe44f589ea 0x29e608786e493fb 0x2a0e2bc840b146d 0x2a4e27e84fb07b9))))) (q (q (q (q (w 0x1894128821f102d 0x162c31885c90c0a 0x146254ac5b11346 0x2a5441648d391a6) (w 0x16e44bb8630952b 0x2a5654a8000953f 0x13f427d8a2b0c61 0x1c8439e881c89fb)) (q (w 0x116440b854f13de 0x2a741b4827904a2 0x18c42e485c70c0a 0x136c2d889a30b16) (w 0x454a873d905a 0x28265048a0a9457 0x20b2505c3390c49 0x156431c86cd1412))) (q (q (w 0x20943e880011456 0x28260ac851a904b 0x1882515c58b0601 0x27e254ec605064a) (w 0xe1431849f98852 0x18ba552c5b91547 0x1502553c6050702 0x175a2a0c9d50b6e)) (q (w 0x18c2554c7670e86 0x28a2555c5b9072a 0x87c3124aad8b26 0x2abe2d885970b92) (w 0x205a558c03f0265 0x172c4d1824b0c0a 0x16a452d85ab0876 0x156441685b1155e)))) (q (q (q (w 0x454a88250a0a 0x11e623c8a60952b 0x1cf654a873d0001 0x298622c89131059) (w 0x13d239ec73d0fa1 0x2a5430c8829151a 0x11ec47847d18002 0x23c43e8882291e3)) (q (w 0x1cf441588f50e0e 0x2a54417882509b6 0x6c40d48a9a8fa3 0x1c642db8a610a9e) (w 0x1e6441484f50cb6 0x1c1c478882309f2 0x136c39e882b11ea 0x2a54000882f104a))) (q (q (w 0xa642e7473d8fa2 0x3a40c747998b7e 0x13d421e85188fa3 0x290400048258926) (w 0x209451e40018e7a 0xc062ab83008e7b 0x28f2412c06f0149 0x20ae24683dd0b76)) (q (w 0x1ece2f387b30bd1 0x1672478c68b0c91 0x16cc1ee459d8446 0x298612782409483) (w 0x1a8254ac6070c45 0x2712143c2870d06 0xf72341c3d50c06 0x180c1ee46a18966))))))) (q (q (q (q (q (q (w 0x2ace2dc862c9537 0xfa253fca7f07b9 0xfa626384c50042 0x2ad61ee85b7150d) (w 0x16c43da89cf09fd 0x2ae606c80d2956f 0x2aee1c7838b102d 0x16162c281ed0ad9)) (q (w 0x244a55ec0f90325 0x162c1804abf88b2 0x1ed44e783dc8603 0x233c39047b58b62) (w 0xf4c1ec84fe919f 0x2b0e07c88cc9583 0xb12562c41709fd 0x163c4f742df85be))) (q (q (w 0x2b262f785ea958f 0x153a565c4b10941 0x1c1c3a347558eaa 0xf642dd8a86959b) (w 0x164c19d8624959f 0x2b4e23d84c695a3 0x5ea56ac47b0989 0x44104ad78712)) (q (w 0x208630286228003 0x18c431785bb1535 0x16542cb8abb1537 0x27bc55d48299052) (w 0x207441485b10c62 0x20b431d88310c7e 0x20b607489e89053 0xd42418c6010c59)))) (q (q (q (w 0x20a40004abb8cb2 0x20a619b86248003 0x16ec31586190b8d 0x105c11185a095b3) (w 0x2b7621f807695b7 0x23b256fc1430a21 0x32c0e44ae18aae 0x233c2a740cb805e)) (q (w 0x69c3e948cf863e 0x2b9618f884895c7 0x193a573c5570b5d 0x1922574c1450292) (w 0x1932575c27b04fe 0xec2576c1470296 0x256218cc36b0632 0x9fc0e9495988ce))) (q (q (w 0x343f94aef84f6 0x2bc60048841001e 0x179a579c2710af9 0x155c57ac4b70962) (w 0x2be6258849c95ef 0x146257dc04f0849 0x1aaa57ec51d019e 0x210457846ab81d6)) (q (w 0x2bfe0d087d295e3 0x612580c63f11e9 0xf72581c1810182 0x2bdc5418b05882e) (w 0x9442e54a838aae 0xcbc19a8af0960f 0x4fc29c81909613 0x6ae0d587ae9617))))) (q (q (q (q (w 0x2c3626880cb09ad 0x2c3e0ed828b12d5 0x135a588c43b08d9 0x3240e64b139596) (w 0x179c17082c4962b 0x102c1fb4b178bda 0x17b258cc4d909aa 0xb842f64b1b8926)) (q (w 0x261a58ec4930bce 0xb142f64b1f848e 0x81258ec493163a 0x2c862bc857f043a) (w 0x29862d78a610b51 0xf72591c4170af9 0x25c445a4b2587da 0x2ca63a085da964f))) (q (q (w 0x261a595c2b305ed 0x135a596c3cd0ab6 0x135a597c417081a 0x275c1ee4b3187da) (w 0x2cd62c5857a9667 0x29023afc4590ebd 0x16e43914b3792e6 0xb742b183610b56)) (q (w 0x188c4ec861f121a 0x17a41aa862e9673 0x2c143104b3b8bf2 0x2cec162890d03ca) (w 0x17a42f380d11672 0xe143164b058bf2 0xb742b187230b72 0x188c4ec861f121a)))) (q (q (q (w 0xb7457a8b0485bb 0x17a42f380d1151a 0x10f42d742dd8bf2 0x2443b94a8d8b56) (w 0x1fc3c14af58106 0x257acaf50fb6 0x2444b6495f92be 0x2ce607c84c6960b)) (q (w 0x2cee3eb81a50efd 0x1ef259ec0910fb9 0x2cfe42787db027a 0x216c3f3813d0f8d) (w 0x2d0e2da85aa9683 0x27a25a2c0f913d1 0xf9422b49e99326 0x1f5a5a3c88b116e))) (q (q (w 0x1b8a5a4c8630122 0x2d2e458800d0012 0x215c00680090fed 0x2d3e3f1800c969b) (w 0x1b0a5a8c7e30011 0x2d325a7cb51169e 0x3c5a74b4d801e 0x3c3fd4b4f8fc6)) (q (w 0x21ae4358009001a 0x15fa5a8c45107e9 0xf944324b538aae 0x155c2bd4b5590da) (w 0x2d662de8b0e96af 0x2d6e11a85b90b55 0x1e925aec45f1115 0x1ee23d2c8a909de)))))) (q (q (q (q (q (w 0x16c42e44b5f8a4a 0x2d8e24b8b1896c3 0x20e25b2c5f90c59 0x110c03c4b6787ca) (w 0x11d25b4c0a5015a 0x16b2210c4230842 0x16d42d64b6b8456 0x2d0e11a8b4296db)) (q (w 0x11be23783d308e1 0x15ec2bc840912d1 0xa7c5a744718b32 0x1040964b6f8532) (w 0x101400b803496e3 0x117c04d854f08aa 0x16c454289a2802f 0x26e2c585c8806b))) (q (q (w 0x18c2202c5bd160d 0x94451d4a858b7a 0x2a7a583c5bd150a 0x25da5b9cb071622) (w 0x1c643858513083e 0x6b429281430a9a 0x1840b249778c7e 0x259c5bac5190a36)) (q (w 0x138427787dd0f2e 0x1fac2e485810eaa 0x29fc31584b30bde 0x6b431f89770fbe) (w 0x2dcc233899307ba 0xe3c3ea87af0fae 0x18c41c2839504a2 0x16f43f18459160e)))) (q (q (q (w 0x2dce2d8862c92ef 0x18aa5bbc6051345 0x2ddc5a74b798b82 0x18644d14b7b955e) (w 0x24cc2a74b7d96f6 0xda44c981b30c7e 0x1f5c22c84db0c62 0x2dbc14e85c50ee6)) (q (w 0x2d3c5b0891304f2 0x18aa499cb7d16f6 0x2ddc4994b7b8c0a 0x2dde23483dc9267) (w 0x128452b800707ed 0x2dfe1c9862e96fb 0x236a5c0c1b30ee5 0x15ea5c1c4170816))) (q (q (w 0x168450f4b858b26 0x1f9a5c3c1db046a 0x9040fc857b0b1e 0x2e260318557169e) (w 0x2e245c5c24d0c61 0x2d3a5c4c5a7057e 0x163c31885cb04a2 0x76c1d18240971b)) (q (w 0x18041628b8d0b42 0x10c41ec843b0f66 0xfc41f98a370b4e 0x155c0318b890d86) (w 0xf742468a14858b 0x1b0c1f882c50852 0x18c2ab87e31712 0x1c24e42c586c2))))) (q (q (q (q (w 0x125c361436187ea 0x10a41b0449d87e6 0x1264361436187ba 0xd841e983f114b6) (w 0xb142f6875b093a 0x155c3f185a700c6 0xd862d887e6858b 0x155c16283f18b56)) (q (w 0xb141b08a4e858b 0x17a415c82dc858b 0x16e4487894e86c3 0x17a415c8a33169e) (w 0xb142ab85f905ba 0x2c842a38b4e858b 0x874002823d0476 0xb1446d85570afe))) (q (q (w 0x1b0c10082408477 0x179c2f480d1057a 0x93c5a782bd8c02 0x236c2ab857f043a) (w 0xaf224ec23b058a 0xb142ab857f03c2 0x25dc2e5423b8476 0x2d3c12587e7057b)) (q (w 0x15fc10e849d0476 0xfc416288db0aae 0x1840b5423b8aae 0xc1618284d6858b) (w 0x1f3a1f8c3950c69 0x12760d8863f0622 0x151e27084e30f59 0x1e5a2d0c4ef0f45)))) (q (q (q (w 0x34416545a789de 0x2272487c2e10bc6 0x22022a3c5470b42 0x28722d0c7a109c6) (w 0x2d3a50ac4d1081a 0x288250ec38d0712 0x1da51bc30d0556 0x18c402a8b89888a)) (q (w 0x2d3a5c6c17f030a 0x2d3a5c7c29d052e 0x1fa25c8c3370662 0x12dc59b423b8476) (w 0x17725c9c6250c42 0x2b3623d8ad3159a 0x1123e8c1990fa1 0x69c5c04b95881e))) (q (q (w 0x2e5e3008b7e9703 0x2bc25ccc2a11089 0x20e25cdc29d052e 0x2e7e40c8b9d8122) (w 0x13f25d0c5b70c61 0x2e7a5d1c3b91082 0x2e825cfc7d3073a 0x2d9c3554ba58772)) (q (w 0x20ec0d084db1086 0x18643174ba78fa6 0x15f425b89c09753 0x7a45d38ba90c42) (w 0x6841ce881912c6 0x210427a883b01d6 0x9e45d28b9d0fa6 0xe7440c83b9077a))))))))) (q (q (q (q (q (q (q (q (w 0x264c5d1879b0fa6 0x21143028b9a9747 0x2e8e1de8ba30c46 0x4d25cdcb9b1089) (w 0x17bc1764ba581b6 0x1b6c042864e974f 0x2e7e5cf81909753 0x2e6c1dc82eb0c5d)) (q (w 0x18043048ab485d7 0x2e6c1dc88410c5e 0x4f45cf4ab59746 0x20cc3e98993033a) (w 0x25744c986810732 0x2e6403b46819746 0x1edc0bf818500aa 0x2e6c0f083b90d02))) (q (q (w 0xbac55a83d3077e 0xee630483dc85d7 0x18c43178441137d 0xe5c31843bf8822) (w 0x1402304c44500e2 0x2b72340c3d307b2 0xe6c17549bf80ae 0x29262b18a4885d7)) (q (w 0x2cea193c3271611 0x17fc3154ab59702 0x1e66233879895bb 0x1c8a525c5391495) (w 0x14f459c4723801e 0x2ce629a8ad29613 0x291a59dc1e316b1 0x14fc50b4a4789e6)))) (q (q (q (w 0x14e629c88fe942f 0x2af247fc53d14e9 0x14cc5804a758a7a 0x2c060e38b2c957b) (w 0x1aaa1edc3db0d05 0x18ec3aa46838a7a 0x1d5629e876c8d57 0x18223b6c63f1449)) (q (w 0x18f4407407380e6 0x5e29880168c13 0x2c3a407c53515a9 0xdbc3b04a2583c6) (w 0x117c041845495ab 0x24a297c52f07ca 0x2d32049c6470cc2 0xa4544466190ae))) (q (q (w 0x1400381649513 0x2c3e1f2856e82cb 0x1722596c7290aa5 0x135a5a6c5630aca) (w 0xf943ed4b5987ee 0x2e662e9856a9703 0x16ac2d480630481 0x18c12582409737)) (q (w 0x18b25cfc94f149e 0xf8c23a4ba38782 0x34007871688eb 0x15fa38bc8b50012) (w 0x16f415e48b596a2 0x2d4625984d4857b 0x73a2ebc47b0bad 0x1584004800d001e))))) (q (q (q (q (w 0x72600781c89757 0x1b025d6c0811071 0x124c2f34baf8d0e 0x2ec62498a228bcf) (w 0x4e609d81390c9d 0x5c2529c42f14a5 0x1044312406580ca 0x31c36141718826)) (q (w 0x2ece15982f88827 0x72a4f3c9e70c5d 0x1ffa5dac00f0012 0x221c007800d0012) (w 0x22240f888388fff 0xa742cb8b60976f 0x18941df85cc9773 0x18c21dfc60d164e))) (q (q (w 0x165454d4bbb8b76 0xefe3068b27077e 0x287a54dc13d0f81 0x72c4ce4bbd8b16) (w 0x3c0068009177f 0x159c3028bc19756 0xefc14b8bb916e6 0x2f0e5d58bbe877f)) (q (w 0xe3c3068b271781 0xefe5dc83bf0716 0xf72593c5f90c41 0x53454d4bb988ce) (w 0x2f0614e8b609537 0xefc19883371785 0xd04120899c9787 0xefc19883371756)))) (q (q (q (w 0xdf43164bc584ba 0x242b38bc510ae 0xefc19b83311786 0x2e8c5b048578b62) (w 0x215c00685670ac6 0xefc19883370b62 0x158c1e08b6090af 0xcc419b8857001e)) (q (w 0x3c2b3862d077e 0xcdc19885b110ae 0xe7440b43c1877e 0xefc19b83310782) (w 0x205e30d8b608783 0x215e07c80e90f45 0xa5c1df88170c59 0xefe2d883c1071e))) (q (q (w 0x1da1e0c63b0cad 0x1de0c2817f00aa 0x1eba40bc63b11d1 0x20ea5d1c143029a) (w 0x215e42b879b01d6 0x2d2a5e1c00d0021 0x7c445c4b4b801e 0x124c28d4bc59092)) (q (w 0x10242088930978f 0x1d7629f875c9793 0x2f2e1f2809108ad 0x272a5e6c0f905f5) (w 0x1844482856d0bde 0x272e46a86530e5a 0xec25e7c4290b59 0xbf25e8c311033e)))))) (q (q (q (q (q (w 0x2f5605a8bd38562 0x157c10682d903a5 0x20a62c9882897af 0x258a5ecc60512b5) (w 0x1fc46449638122 0x4f450c4bdb8502 0x1125eec7dd02d2 0x187a050c4150142)) (q (w 0x21ba5efc5670ac6 0x88415249bb9376 0x1f3a5f0c0ab014e 0xf9422a47cf8626) (w 0x28362d88a0c97c7 0x264c44e8547119d 0x1f72467c7a30c7e 0x69c3ee4be580fe))) (q (q (w 0x2fa64c9865a97cf 0x28025f5c42f0b5d 0xc343284a0189d6 0x2cf44404bed862a) (w 0x10bc48f4b3d84d2 0x2fbe0a48640923f 0x2e125f8c58b0c41 0x2aec31c4b8583f2)) (q (w 0x14cc0d38a669577 0x2f3e2d98bce97e7 0x288436281870761 0x297a0c3c65b1432) (w 0x28625faca1905e6 0x1f7444888fd029a 0x17f4198862291fb 0x2fe607a864097ef)))) (q (q (q (w 0x1c725fdc22b04ed 0x2d825fec393072a 0x18045b94bff8b1e 0x17e43174c018e3a) (w 0x26262f789889807 0x2a4a129c25302f5 0x301e4ec8c058b6e 0x2272604c0d70225)) (q (w 0x302e2f785f91316 0x2392606c6bd1131 0x17bc2fc889d0a8e 0xd145104c0f9326) (w 0x18ac2d185e89823 0x30565b088989827 0x4dc0a6851d1121 0x264c31f8a66982f))) (q (q (w 0x3066432836914cf 0x17e43118c051479 0x225460c83091286 0x302c6094c05981a) (w 0x19dc46a818f182e 0x302e4c986c50d8e 0x2f441b48c0f0c5d 0xc4442b863f1816)) (q (w 0x21443ee883b0f46 0x1d82602c865180a 0x2194605c9930c7e 0x12a42fb4c0f84f2) (w 0x3d402686408bef 0x233429c8a1b01de 0xa4444c4c13829a 0x181431882550e3a))))) (q (q (q (q (w 0x18fc3e7889d0c5e 0xda413c883b1326 0x2a4a607cc0f10ca 0x250c60b8623087a) (w 0x22540c38a190612 0x20ec44d82b310ca 0x10f6432862b0c7e 0x28643a0813713e5)) (q (w 0x17bc31f88fd0eca 0xacc3ee8865087a 0x264c428883b1136 0x9dc0f482f6887b) (w 0x192403d822b061e 0x53460985391436 0x18e435888f5128e 0x7a41878b2a91fb))) (q (q (w 0x1ec02682771602 0x64407780f50456 0x146c09b8a5f1436 0x176c23988fd1122) (w 0x1d044a386b10bb2 0x21dc3b288f50c72 0x226c15988011126 0xdac31785ef0c7e)) (q (w 0x303c21e836906da 0x219441d88511326 0x16aa47ecc050fba 0xacc5ee49f3849a) (w 0x21941b7883b1136 0x304e09e834e97bb 0x20ec4288943030d 0x2ff20c3c2a910ca)))) (q (q (q (w 0x17e451e862f180e 0x22544c9843d030e 0x2fea0c3c8fd0fba 0x24141a5807b03d2) (w 0x19dc35386b50322 0x250c1d886370d8a 0x4f4432883b113a 0x18bc12b89c28697)) (q (w 0x2f741a585f9147a 0xaa43ee81870f7e 0x18fc42888fd181e 0x6d45c4418790ca) (w 0xb840bf81830c6a 0x2c06680c303c2 0x2e22163c2cd058e 0x5fc0c181b504b2))) (q (q (w 0x2c5c00580cd0186 0x18bc31885e1121e 0xdbc3df82c7858e 0x214447e818706d2) (w 0x301444d418790ca 0x20ec42882a90566 0x10f62f789cc8697 0xc440b4863f1441)) (q (w 0x20ec0c387a310ae 0x69c1a587dd10ca 0x286a0b4c8650fba 0x12e40c2415182a2) (w 0x5a61ce8168830f 0x1c721a5c5250cad 0x3d40c945e1871e 0x5140a486410116))))))) (q (q (q (q (q (q (w 0x2af45fa8aeb128e 0x18d60d38bf30ec2 0x18d631a830b17e5 0x3fc01085530ae1) (w 0xac4575868b0cce 0xbdc17d8b2b0556 0xff42c4463783e2 0x28621fec56d0ae2)) (q (w 0x18e435882b117aa 0xc540f582f68b13 0x2fba47ec6490ccf 0x273632489c3828a) (w 0x15b255ec0ef17f1 0x7ac4c24b898aa6 0x2f56116822f03de 0x26143278b2d0b09))) (q (q (w 0x18fc31a45858562 0x200444988770fba 0x214441d88651326 0xb7231ac1691046) (w 0x17dc2ee4b2d8aae 0x1d3c0f385f78bb2 0x1924328868b17bb 0x2fd6187830b17df)) (q (w 0x262c3b684ad0be9 0x2143a7863709de 0x6413f89850ca2 0x2cac1a1826d04ce) (w 0x2354396890505f6 0x18e43b3869f0d62 0xdac1b6863f03e2 0x261404488808c6f)))) (q (q (q (w 0x99c00c827f0edb 0x241417d834304da 0xdb4400889310ee 0x17a44c4857a97f3) (w 0xb1c2a349898aae 0x26242bd85810c2a 0x1efc1b4863f0aae 0x2194428863506de)) (q (w 0x2fe40f48943113a 0x1d9c34f86b111aa 0x18dc44b863f0c72 0x219431a889d1286) (w 0x20ec0b488231326 0x21dc449880110a2 0x19341178150858f 0x17742f880b90906))) (q (q (w 0x1b743b287410bb2 0x192434581e702a3 0x2cac33381ef03a6 0xacc31c8a210d62) (w 0x21dc31b82c71136 0x208c41d88011126 0xdb431f899302d2 0x2194428863506d6)) (q (w 0x176a163c943113a 0x6432680b91356 0x74c133826b045e 0x2cac17e830f0752) (w 0x1ac4601889b0566 0x1d9431c87410d3e 0x2004449887703e2 0xdb41b4863f1326))))) (q (q (q (q (w 0x2fd417b463786d6 0x2fba345c2b306da 0x1d04358868b03d6 0x226c15987650c72) (w 0x200444986371806 0xdb41b4863f1326 0x18d4163860d06d6 0x208c41d885110ca)) (q (w 0x6343ee42c782d2 0x1efc09e87dc8c6b 0x18da345c3910c6f 0x1a2c31bc3c5036e) (w 0xbec18483170f46 0x99c13682790c6a 0x30525fac1f106a2 0x9ac2b782790b02))) (q (q (w 0x2d825fcc0190042 0x7444c826b04f2 0x154c2b685710b02 0x2fe417d8bed0e52) (w 0x2fd4117822d0b0a 0x7c4400889310ee 0xc345fc89868b0b 0xbdc17e822f045a)) (q (w 0x224c43b834d0cce 0x16124c3c1f11002 0x1ac439689870566 0x1d9c2c486b70d3e) (w 0x16160f887650c72 0x18da2c4c38b0bc1 0x9e417d868b0612 0xd4413682670c6a)))) (q (q (q (w 0x7fc24c891e86a3 0x1c7428a84511122 0x2a342dc841f07ba 0x8ac1a4894f15ce) (w 0x17bc4c587a306a2 0x17b42f4875b08e6 0x1c4444a82a90a1e 0x155c3b388d511ea)) (q (w 0x1ac43b286b70d3e 0x18ec2c288970c72 0x143e55e87dc86a3 0x8b42f0c30d0c92) (w 0x199c17b82fd045e 0x224c43b8351069a 0x1ac43b286b71002 0x26221a8c63b0c72))) (q (q (w 0x7a444b82a905e2 0x155c4ce889885e3 0xbc41a686378456 0x1adc2c2889706a2) (w 0x18ec3b388d50eca 0x2cac2f082fc86a3 0x199c400889310ee 0x17cc2ec45e18566)) (q (w 0x1a2e39381d303ce 0x1a2c32681450fb9 0x8bc11685e103de 0xacc4d7834d0cce) (w 0x1d0435883511136 0x16143b286390d6e 0x2144400889310ee 0x264c0b488231076)))))) (q (q (q (q (q (w 0xd4644e863b058e 0x172c51d8add1771 0x9f444c87850b62 0x226213ec279112a) (w 0x30022c2c5811782 0x16162c288990b12 0x139c36a874b0be9 0x15b430886150aa6)) (q (w 0xa5c5b045898c76 0x16162c085851132 0x162646a872d0b11 0x1f722f0c08b0fb9) (w 0x178441145f5832a 0x9b4133827d0eda 0x2144400889310ee 0x9f60b488231076))) (q (q (w 0xd442f0c3bf1131 0x2143264351858e 0x9245f646d58116 0xaac1a1858904ce) (w 0x7c42b685530e52 0x8b413345898e5a 0x16223b6c2490e97 0x174440088930b0a)) (q (w 0x74c36a87dc8b13 0x20044498877062a 0x16262c4889c923f 0x16162e885851711) (w 0x261e50d863504d9 0xbdc5f687290b09 0x1ac4396876d0b12 0x18ec31c87670d3e)))) (q (q (q (w 0x264c4008893113a 0xb1c42885e103e2 0x5a4411883b06a2 0x18e434f89868b0b) (w 0x1624117850e8b13 0xbf4333830d0c92 0x1ac43b68b2b0a1f 0x227431d86390d3e)) (q (w 0xacc400889310ee 0x161444d85e10b13 0x208c41d885103e2 0xd44163899302d2) (w 0x1844109827c8b0b 0x23542ab85e90bde 0x208c13382a90ece 0x247c31c869f02d2))) (q (q (w 0xaac158834304da 0x18ec31c869f0eda 0x225c2c4889b113a 0x208c4c983510b0a) (w 0x99e428883b02d2 0x1db4133850f05ed 0x20ec400889310ee 0x1a7c1a881691046)) (q (w 0x227431d86390d62 0x18ba133c8511326 0x27e41ee827d8bfe 0x11443ee814d1122) (w 0xda450d88950aae 0x225c1788637112e 0xaae0f4876711aa 0x3fc32882db1315))))) (q (q (q (q (w 0x19340f381490e52 0x924345866d02a2 0x21dc31a80b504d2 0x1d943a088011126) (w 0x1d9c46a86390d3e 0x3fe31d82b31436 0x120a158c2491679 0x17740a181410be2)) (q (w 0x1b040f3837b0bb2 0x2fb434386dd0e52 0x304451b82b10d16 0xe9c400889301fe) (w 0x18e434f87650e82 0x226c31d82b31436 0x1ca42f9865081ff 0x54405c81e70bb6))) (q (q (w 0x17d43b287410d16 0xd1c132868b0c9a 0xacc07f822f045a 0x7bc0f582ab1136) (w 0x1d944a3874104ce 0x21dc44e863b11ea 0x20ec42888011126 0xb1c4c981691046)) (q (w 0x2f7207fc58506a2 0x178407f41418e52 0x16c42e540ff858e 0x5a642b87dc82a3) (w 0x2fca133c8f704d1 0x155c45a42ab8c7e 0xc94195871c8563 0x17342df8a76858f)))) (q (q (q (w 0x119c5bb42f18b96 0x1c72178c2f10657 0x1e141a8c29f0532 0x143e13c86990106) (w 0x161607f83a31045 0x18b22c4c06f0155 0x29fa2f0c2e705c6 0x105c2ce45f58ef2)) (q (w 0x2a122cec68d164e 0x87c31ac71d04a2 0x184231bc5b10bc2 0x19b636388d51522) (w 0x18c41b486878762 0x16c431b8b610b02 0x2264184889d0c7e 0x264c1b487608c6f))) (q (q (w 0x1b0643286998c7e 0x1b7613c85b10c62 0x119c3c282810d81 0x18c44d185ff07ba) (w 0x225436e81511476 0x1b062c285b110ca 0x90436ec24d1509 0x15644ce85a900c6)) (q (w 0x16c42c2825d0d82 0x1db623489b48d83 0x253c5ff8b8b0e39 0x4c245ac5b1173e) (w 0x1fc48c84bb01c6 0x1f744d18a8706d2 0x1e1422c88cf0c62 0x163c14f82211226)))))))) (q (q (q (q (q (q (q (w 0x16c431b863f1326 0x9e412e88b5156e 0x19fc44046358c6a 0x2ff43df87dd027a) (w 0xd431a8bff0c62 0x264c42885b10d82 0x226443285850c7e 0x163423485cc8c6b)) (q (w 0x19fe2d88a3c8c6f 0x18c1b48a850481 0x15644ce85a90ec2 0x18e2d8863f0cfe) (w 0x1e1433fc46714fd 0x9e414081511476 0x97444a85b100c6 0x189446185ac80c7))) (q (q (w 0x94428782c70456 0x18c444a888106d2 0x244c5b0862b0c06 0x162c54e863f0b62) (w 0x18e4c980ff00c6 0xb1e1d98be90d89 0x21942c280631131 0x16e431840638c6a)) (q (w 0x21945f380628a1f 0x194439c83fc80c7 0x18d652085ca8b0b 0x1722360c0910a71) (w 0x1a9415b47619726 0x1a960408a74856f 0x55245ac081111d 0x9b20aac6470ce6)))) (q (q (q (w 0x132a461c19311ee 0xada467c3c70796 0xed215bc1c50176 0x155247bc30f050a) (w 0xde248cc0f913f6 0xc2c3244379975e 0x21c0468154923f 0xf742cd8624930f)) (q (w 0x95c128809a9313 0x45a4896c936b 0x1a5c11949fb8fae 0x1a5e20d80448467) (w 0x277a51bcb5d0f1d 0x164c2be49df827e 0x29de03883dc9483 0x1e6a59ecb9d0fa5))) (q (q (w 0x1e7a572c98f15ca 0x1e5a4c7c98f137a 0x3b625f885701da 0x3ac4dec0910325) (w 0x2dde0068bb496bb 0x2e2630283330c45 0x27725c5c5f90f65 0x14423a8c7510a4a)) (q (w 0x25024eec7110982 0x85c50f494183e2 0x10d40458ba89727 0x144c5858481094a) (w 0x254c1ff88ef0a22 0x1d9432b863911ce 0x203a240c13f0a4a 0x277452f4b9d87be))))) (q (q (q (q (w 0x277a4eec8e711ea 0x22c45a549df8a4a 0x2e7e22c81509697 0x2ea61ee859b0ffd) (w 0x2ebe43180830efd 0x1b6a5dac29f17fd 0x1942293c5290a4e 0x18fc432452986ea)) (q (w 0x27760a689dc9783 0x2f762af855d0c1d 0x20f25f6c58b0c49 0x9b25f9c89101f2) (w 0xa642c44bf58456 0x10d621a85128b13 0x148c3b2865712a6 0x2fee037818097f3))) (q (q (w 0x13fa5fec03f0149 0x2f0a600c0dd12e6 0x1c8a5e1c009001e 0x1c0b542e185c2) (w 0x5344194c05800a 0x303e038817c980f 0xb12608c39517f5 0x5f260ac4471606)) (q (w 0x36c0954c1781ba 0x36c1c9817e9833 0x2ac61948ab09837 0x9b2334c6690201) (w 0xe545b2469d8d3a 0x3c452f4c1d8b72 0x307e04586d515da 0xbf2610c02f0265)))) (q (q (q (w 0x16d412d469b8d36 0x602611c06f0472 0xacc50c4c15982a 0x309e01f812a984b) (w 0x11e628984790a21 0x30a619985fd0c45 0x15c2587c1f1161d 0x1343264c2b87ca)) (q (w 0x30be1bf871c985b 0x30c641c8313111d 0x30ce57883130e2d 0x34004800f0dfd) (w 0x2400786e68dff 0x6b43de4c35801a 0xacc23d85dc986f 0x18fc0d68ad49873))) (q (q (w 0x30ee037825a95ab 0x1eea61ec33b1755 0xf6c4c44c3f9236 0x310623b86d09313) (w 0x6343278bf90db5 0x310e042808b0316 0x11d626384750991 0x1d3436d85830569)) (q (w 0x239c60f864f0a42 0x21423a818b01e2 0x196c3a984e10116 0x10d223ac7670e0a) (w 0x148c47385490312 0x1d9438c895308ea 0x1eea21ac4e10cb6 0x14943dd4475833a)))))) (q (q (q (q (q (w 0x2e7626d8b9c8a93 0x1fea60fc40f0265 0x92c5bb4c4582b6 0x1ee2623c2230497) (w 0xe3c5424c49833a 0x143628685dc9897 0x31361c7838b1755 0x1dc60ce81a50ee1)) (q (w 0x6ae3b881ab0ee5 0x1dc642780910fa9 0x5a627c19d13e9 0x2e6a628c5270cba) (w 0x6743a84c538aca 0x69c0d0879e8ea3 0x69c0d8879698ab 0x31661c9886a98af))) (q (q (w 0x3c0068009100d 0x6840ce8794900f 0x1e5c0d487ae8f2b 0x16c456347958f2a) (w 0x30d64568c34958f 0x229262dc3e5116d 0x217a62ec85b0d82 0x201a62fc8a9029a)) (q (w 0x13bc42f48079142 0x318619288209143 0x293a3c5c78b1785 0x1e725e1cae7049e) (w 0xa8461a48a19142 0x6bc3cb4c63852a 0x6843b741af834a 0xf120d7c1af0ee6)))) (q (q (q (w 0x2d2a3b7c1b9052a 0x1c8c4a64c658712 0x2c1459f8a5e8e47 0x319e1f28682929b) (w 0x319a634c5b11735 0xf0c0c24c678122 0x96e1c6806b04b6 0x60a1e1c38d0edd)) (q (w 0x96c02f838d00d6 0x96e1ec85028307 0x5fa281c38d11d5 0x240e4476f86d2) (w 0x196c4c041c9801a 0x1dc40a6888291d7 0x26060c9818f0122 0x143a559c38f1565))) (q (q (w 0x2d7c429450f871e 0x26a45a8860a96bf 0x2d4612a82a69353 0x31ae0db85030789) (w 0x1ee63dc813f10a5 0x1bfa019c033040d 0x138c44c46ff8f8a 0x105402347c58f52)) (q (w 0x282023c0a50156 0x7045eb40238046 0x3b617780ec8143 0x2f8a20ac29b18c5) (w 0x14cc6274bd78a76 0x2f2e29d8bca8a67 0x28024b1c53f12c5 0xa6461145318a62))))) (q (q (q (q (w 0x25ae5a6896a9403 0x2f525a2c53d1689 0x14ec5ae4bd5838a 0x14f629e893a8a77) (w 0x2f6a3a8c52d0ea1 0x7144c2493b8346 0xbc60f182f0930b 0x2c124efc52d13bd)) (q (w 0x2d343b0453f8a7e 0x120629684808ec3 0x2802296c63b0a61 0x14d456645318706) (w 0x1f3e31e87ce8a6b 0x277a178c29905e1 0xe5454249df833a 0x11e629b84789403))) (q (q (w 0x114a240c19d0901 0x117c5eb453788be 0x2a240168b12959b 0x93e1278b76960b) (w 0x2f5a589cb810fc9 0x6644fa4b4d8dda 0x27d61c483c48333 0x29b2428c4e110a1)) (q (w 0x124c28c4b5d87be 0x22f4270889897b7 0x2146428885e97c7 0x2e8e5d18a9b0fbd) (w 0x1f5a611c29b0789 0x81a627cc5518ae 0x2d54431421b8436 0x31560d387e696ab)))) (q (q (q (w 0x38c08584c900c5 0x1eec0ab8c4498af 0x10d2622c7d7033a 0x42c0ca806315a6) (w 0x6d40954ad381c6 0xe4c0074c6381ae 0x35c01f8c1102fe 0x138426a806298db)) (q (w 0x11d43eb4c6f89b6 0x31c6048888888eb 0x4639cc5d1115 0x2aea63ac8f5128e) (w 0x6441b78ad504c2 0xf4463a4ad58f8e 0x1f9a1e8c39f0fce 0x23d44a3800118e6))) (q (q (w 0x57456a87e698e7 0x447a894718e6 0x2b5609b885b10de 0xf42639c0911115) (w 0xf461cf839b15aa 0x183c15a83f91731 0x310c6378583102e 0x292c28a852108e6)) (q (w 0x1b545fc874d084a 0x534071808b010a 0x1f9c62e8a071202 0x21ec406886f114a) (w 0x1d4c058885b1156 0x23d438889470cb6 0x222a212c7670e5a 0x107c24a80631796))))))) (q (q (q (q (q (q (w 0x23d4377851d0a36 0x1b9c1cd84250fce 0x174c2628100884b 0x183c15a856b063e) (w 0xf3c2c183f911d6 0x1d34379866b08ca 0x21436a86410006 0x64403f80910116)) (q (w 0x1cb421c87e714be 0x239c3a989470e0e 0x196c47a8767102e 0x4dc058887b101a) (w 0x109406380cf18de 0x417783d10dce 0x22dc1cf839b10de 0x4061cd886f18aa))) (q (q (w 0x1e5c45088cd0f49 0x2faa15ac0e30216 0x12242f5423d847a 0x10962a4886687a3) (w 0x15260d681a70f5d 0x69c361447588ea 0x1d360d387da8ba7 0x69c3f247a590c6)) (q (w 0x174c3fd48a190da 0x4bc4c6812a9203 0x31140ab85d2931b 0xe8c08045d388ea) (w 0x280e1b48a028203 0x2b560e980191859 0x2782080c1011179 0x69c3f549e1811a)))) (q (q (q (w 0x1cee39d89789733 0x12841ea84b116b1 0x2d6629186da92f3 0x2fae0e281c70bb9) (w 0xf724bcc9791631 0x27ac48947578eae 0x205c46a84591346 0x28441fb49eb8ece)) (q (w 0x13bc03182b509ae 0x27ac4a384db09c2 0xe6c08085b111ea 0x1b744ce42b5873e) (w 0x15644f5cc690dbb 0x2efa616c101073e 0x2b3c2184bbf839e 0x402621c5b10b52))) (q (q (w 0xe7c1d1855913d6 0x196c36289a0988b 0x1d5c59789129343 0x26741268c688eaf) (w 0x81e4b4820698bb 0x147424c842f177d 0xad462281010a36 0x1664021841c856b)) (q (w 0xad44cb8c428087 0xc1a2ccc1010ab2 0xb8c1cb4207840e 0x18c40ac839692d3) (w 0x265c51281cb006a 0x16642d8899d13d6 0x4041cd8559073e 0x33c2f64599856a))))) (q (q (q (q (w 0x16c42d64a25819a 0x2efc030805f1887 0x81a622c101056a 0x23a447284590612) (w 0xe7c1cd8c6f0202 0x33c2f585ef018e 0x166415a8c45019a 0x69c43542078746)) (q (w 0x11d40ad85d2856b 0x1f5c0a68ad28b33 0x1c143fc884b10ce 0x2f7431c88ef0ece) (w 0xf943a6865b0ea6 0x1d9c3828c57119e 0x174e07184e1189e 0x13145e585830841))) (q (q (w 0x154c5aa88630ad6 0x3c407b864d0e4e 0x1f5c21a814d032a 0x21843fc884b10ce) (w 0x1d9c39687050ba2 0x1da4376863911de 0x196c3a98bdd0092 0x255a210c06309c2)) (q (w 0x2dbc26282b90c02 0x2ac43ed896b07ca 0x10840d385b1156e 0x65c03184e10ba6) (w 0x1d9c3828c4f156a 0x1b7a15cc39b1142 0x2c642398515083e 0x212c43387d7029a)))) (q (q (q (w 0x2ee2210c76512a6 0x1f8c5238757120e 0xae40858421034e 0x2ad462781011202) (w 0xae61cd820708ea 0x13141f2874d16a9 0x11cc24b806309c2 0xb0408180d701a6)) (q (w 0xe7c3b387050572 0x462784751142 0x661682070736 0xb1402f8c430201) (w 0xe6c10385991202 0xc2456486128573 0xc1c10d812a858b 0x3040678c6f058a))) (q (q (w 0x1d4c15c80cd018e 0x462785990cb6 0x81c0cb839b185a 0x1c145aa84c48003) (w 0x1312060c0630ece 0x3040d38b810ed6 0x11cc249806309c2 0x209a060c8a1138e)) (q (w 0x240424c82c10206 0x313c616839f0182 0xe6c103800108ea 0x5740ac89008183) (w 0xe6c00084750182 0x3102000c3a3040e 0x2f2c44740c188fe 0x86e0038b04840f)))))) (q (q (q (q (q (w 0xae62b081e318a5 0x17b2162c5ff07a1 0x171a160c2c1092e 0x5a21e8c5630aca) (w 0x2c9449840ed81da 0x108645683dc82d3 0x135a21ac98f1069 0x14422b1c02d0052)) (q (w 0x23343868993029a 0x160e0d388668a23 0x6ce43181b30f05 0x231a2c1c5830fbd) (w 0x16664c98bd101d2 0x174e4c981f10d39 0x172c2cb85b5169d 0xa64403465b8b9a))) (q (q (w 0x165c514469d853e 0x1c365ef89c48dbf 0x292a32bc9930cad 0x1c9e4c981a71256) (w 0x63a3a6c3ef11f5 0x4b23abc993126a 0x28ea3b5c0d7020a 0xc6c32447e38b62)) (q (w 0x209e31f886e900f 0x1c5a456c63b111d 0x30dc43148c78c76 0x24ae0d687c6919f) (w 0x198247cc8f910dd 0x1f52498c299053e 0x29024abc84b034e 0x8042bf498f83f2)))) (q (q (q (w 0xc4c4e5420187e6 0x22dc0f888448aff 0x271e08e817a938b 0x24d64c989351379) (w 0x16722bfc1f10afd 0x2eac391459d843e 0x272e2cb85c68e47 0x64a0c7c993031d)) (q (w 0x264c26241939326 0x153e4c9854e898b 0x6422a5c9930a95 0x264c0ca41919326) (w 0x144e4c98512832b 0x13222a6c9930a99 0x264c26544c99326 0x131e4c984c68997))) (q (q (w 0x114a28ac9930a29 0x264c22a44539326 0x115e4c9845688ab 0x23224b6c99312d9) (w 0x264c47348c99326 0x27464c989d091cf 0x2392510c9931441 0x264c31c48e59326)) (q (w 0x1d9e4c987668c73 0x23d23b2c9930ec9 0x264c3b448f59326 0xba64c982e88ed3) (w 0x1a4250dc9931435 0x264c52f46919326 0x7ce4c981f29453 0x2d1a1f4c99307d1))))) (q (q (q (q (w 0x264c4744a419326 0x297e4c98ade91d3 0x1aaa554c9931551 0x264c24e46ab9326) (w 0x1f464c987d0893b 0x1f3a50cc9931431 0x264c40b47cf9326 0xf064c983c0902f)) (q (w 0x27721a5c9930695 0x264c4a049dd9326 0x27ee4c989fa9283 0x2aea564c99317f1) (w 0x264c49d4abb9326 0x20b64c9882c9277 0x230a569c9931849 0x264c29b48c39326))) (q (q (w 0x6664c981988a6f 0x2532475c99311d5 0x264c4c0494d9326 0x64c980009303) (w 0x40239dc9930e75 0x264c50341019326 0x26f64c989bc940f 0x22ea4c9c9931341)) (q (w 0xcc454a49a1877e 0x2b7e38384c8952b 0x3b642b80ed0fa5 0x210a17fc2ff1219) (w 0x215e44b87e5168a 0x64a486cbe50f09 0xa410d4b058102 0x2c965ae84548437)))) (q (q (q (w 0x1b6a5a2c9750a29 0xcf2274c4e909da 0xe8c4af433d85ce 0x2316462819089db) (w 0x189431185950d41 0x2d1e04884548d43 0x188c183839f121d 0x116c291854c921f)) (q (w 0x2e0609e819096bb 0x1e425dcc1a70fd1 0x99c0c94bd18526 0x19dc38c854e84cf) (w 0x129c05e86d097cb 0x12bc05986d097f3 0x7c1068b1e8167 0x9ac13480b500a2))) (q (q (w 0x23bc34f81930322 0x95c0c044af85ae 0x7c028864e963f 0x6441358269016a) (w 0x24433b88df137a 0x30962d887ee91bf 0x7f42c7832906bd 0xd7e3018a3883fb)) (q (w 0x30b63f7825513e1 0x1b341da84af0765 0x1034524890e895f 0xcb426b84d50c4a) (w 0x2fa438c440d89f2 0x5dc4d98b4a9493 0x2d2a4d9c38d0712 0x36c05283c30536)))))))))) (q (q (q (q (q (w 0x22ea61bc11b023a 0x310e4388c418542 0x29401f812118d5 0x22c403380591886) (w 0x310e3c887ab10e2 0x612622c32f1695 0xcd46224c53986e 0x1bc62083c5188b)) (q (w 0xa401289b318a6 0x21c40638c430dc6 0x963e487910f56 0x1bc4d9cc451321) (w 0x2ff2620c7c91882 0xe341c48b4b0536 0x1f246208c3702f6 0x30de4a388f497fb))) (q (q (w 0x36c56b4c41832a 0x26cc04e829b1696 0xe344e383c2813b 0x945fe809d00de) (w 0x6743d587910f92 0x65c3f481a1034a 0x602012cbb910e2 0x264204ec06f071a)) (q (w 0x36c5a589b38536 0x31924e3c09d188a 0x271c095817b007e 0x2d2a4e3c09d188a) (w 0x311406d81791846 0x28c4fa8b4a82f3 0x271c0bc812b007e 0x1e443e4809d188a)))) (q (q (q (w 0x65c3f481a5033a 0x2760128bb910e2 0x5cc1e280a30255 0xcac057417382ee) (w 0x61409280dd1176 0xa54037838d0786 0x309c5a541779162 0x5e6622838902ea)) (q (w 0xa6c5a580db0309 0x31140b98179078a 0x6743c887c902ee 0x2ee44388197034a) (w 0x963f4809d004a 0x943d581a10fd1 0x27622085ac804b 0x5ce0be8127015d))) (q (q (w 0x23bc0c9417780e2 0x19ec3298bcc82f3 0x18ec4d088be938f 0x27d659c88669343) (w 0x19fa56bc00110e5 0x4fc61f467f88d2 0x11ec28a4bb9829a 0x188c171862e97fb)) (q (w 0x24cc3f54c238c0a 0x1bc44778190984f 0x310e31f886a987f 0x77e0f281df03c6) (w 0x20d2629c63f10d9 0x10146214c578c7e 0x216a632c631135a 0xccc3134c6f8566))))) (q (q (w 0x18fc4384c7597b2 0x31e631f886298ef 0x1ed263dc63f0f75 0x209c4ad8c7d95b2) (w 0x18fc5d74c7f83be 0x32061aa8630975f 0x974318835b0b59 0x3204165800b1622)) (q (w 0x209c2e28b7b147a 0xb2e63f841112b6 0xc1c0718b6b04cd 0x249c55a8c43042e) (w 0x18c431582510c3a 0x209c2e28b7b04f2 0xb2c63f84111622 0x26792b6)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,9150620989088540393593),(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(10,8892199941622528737425),(11,3925385817382702776456505317245334546639101966),(17,114910240563337),(18,16241279009),(25,1035937327380496551),(26,1974453),(33,4888595568657767060404891605606545),(35,435805674616520401644369838214),(49,117660630597718),(50,386605299826214757733571640212996262854666),(57,7564029863616033464461),(59,61662153550824910076674192),(73,1582191371073917348503010435743750),(77,1121528814205984944),(78,114912724074666),(80,1819518574713471015),(89,16617236399593237087901235419493253126),(95,534854176828936409132123234440),(96,19109680895795185690677187267669344262),(101,116009685147786),(111,64080005226082965445083276),(118,117659959230487),(127,117660227911766),(128,9150666050926625734784),(156,123615100178952994481725446),(160,123324084731801904936812594),(167,14698373259),(168,16174940336),(170,1825580289944514897476308764278790),(178,102265051635847),(179,119859250954395),(180,601708682971479263127449272524),(184,136903225057464),(185,4401797920247394928487996469682316),(187,4401797929012697430016864908681361),(188,1950076232918024206),(193,71333744633736622551236747),(195,8006846298075407032460),(199,1288047087694594070),(200,1288047087694594062),(201,1288047087694561294),(202,1288046537603203086),(204,10551803339584254976022),(213,10470162465),(215,10201727009),(217,105562780581921),(228,1026919682631073959),(229,94018043199622),(230,98416089710726),(231,124804368777350),(233,14905419600110310195234),(234,92918531571846),(235,95117554827398),(236,99515601338502),(239,15369502849),(243,23757373539),(249,1504253408134668358),(250,10847144907794660253702),(251,10847144912192706764806),(254,72846303851798961763590289),(256,1040455773166362759),(258,819750800968704134),(259,827018904071132626927080562719),(263,851282595832750218),(269,1089990971020664967),(280,1342097980676988938),(281,1819486138248028170),(285,15503081502),(286,124259512213643),(288,837765199746654346),(293,1026919682966642856),(295,1067478468093370536),(297,56826044448500371395133588),(301,1117012018358452376),(307,537324012241502088791840907278),(318,16309199036),(323,247603725700719154157431570448),(337,7084382987553988771984),(341,35738154893343),(344,1094501717406695558),(346,7084360466806669058079),(347,282270278373146871828672757766),(348,15369453742),(350,132502963724318),(352,1094498968694874259),(354,133605092925618),(355,576496490458251296),(356,1089971177462849682),(358,1089973376620322962),(366,136905506963638),(367,851282596369686674),(368,1103507265045233832),(372,8296332496021207130562548075782162),(373,12953460790),(376,1121528812594897041),(383,102266997989522),(384,9187573055923462799534),(386,972895730301067431),(396,96718788228419618550841369),(403,869296444452053046),(405,1085492868750647441),(414,9039769388963176186008),(421,576510785451458589),(424,8892294512816187121750),(431,1121528813870317781),(432,1121530463943147701),(444,247606446115881701997610811420),(476,1103507266723184821),(479,16712081601),(480,66526628151328),(481,869295894763380881),(488,16175112400),(493,1121528264047395029),(500,846849518089030855946956030024),(501,12027736550504451858438),(504,134156257697949),(510,108816532174561988472799270),(514,132505111339181),(515,14698127499),(518,75264487744112170787610774),(521,698140964632444958),(522,106114953126033),(528,131955624083656),(530,981890282352779328),(531,1486237360156401674),(538,9150449851754151936057),(542,1666466566462398514),(552,127008761258150),(553,1504246261309063182),(554,1504246261309030414),(555,1504245711217672206),(567,16107839632),(568,1085494518957547689),(570,12886179873),(572,57491443542417847953778846112267059206),(576,2596433185702952546779035680890909),(577,12470404365078758055954),(578,12470512453668838203410),(590,35737819283481),(599,589390329183402365469699661432475378507790),(610,1540279456911474758),(611,1540279456911474710),(612,1540279456911376406),(613,1540278906820018198),(617,68916704763853643288092819),(626,113643749955257344492765209),(628,15052993573043099418649),(630,1499182),(634,1121521666105204940),(638,1121521666104983705),(641,8412584596254762442891),(643,972895730301067417),(644,1044962121573015718),(646,111829881506892948152139803),(647,1581229),(648,27808651527885493341773846),(649,1558296054712582170),(650,1558295504352788506),(659,15052993575241854238749),(660,1012665177679282903948303024157),(662,1585333594590093344),(663,12322888959833657434129),(664,1085470326144606353),(665,1288061931101593622),(666,34760233285634986286137366),(667,1504245711217238030),(668,10551947470165694996494),(669,86441406191725022686732313),(670,26599578080272879938953242),(671,4722722293080878473238),(672,14698520763),(673,133605831139541),(675,136353804386393),(676,10469515297),(677,1585337443753328672),(678,1585337443753263136),(679,1585337443484827680),(681,23757471843),(682,10551929453568162258970),(684,16242229475),(689,118761685377159),(703,8539496120686536751460355525763119),(705,119859653066785),(706,59485386955573298366970991795922845730),(707,1621353597059530792),(708,72845455256526777952116878),(716,316932297315483092517182980121),(718,9187573055373639557289),(719,74962293209726508034818248),(720,117657945448526),(723,83571004612638),(745,4722830383870988599310),(747,13651113095330339184727),(752,15839207605),(755,1099011914909573335),(762,75264524664629065682739400),(763,112443752355270242096021554),(772,596758433233301074223644999712),(773,1117027414004367540),(794,8892357580805237178544),(795,1085494517279621265),(796,3539072),(800,14351864145614343323654),(801,11806767457876792770592),(802,14499438098204019736582),(803,14647012050793696149510),(804,14315123789751604543522),(805,2312442300355490579888528234397714),(806,14942159955973048975366),(807,15089733908562725388294),(808,15089887040847405711394),(809,3449143),(810,3481903),(811,70374918848544),(812,3547451),(813,9187564030578843320350),(814,3350793),(816,837768498281513018),(818,3481873),(819,11437526291494759424041),(820,118477903405421912725274630),(822,11843895133208593629240),(823,3449113),(824,3547417),(826,3514653),(827,3383583),(831,9187564045975227605137),(832,119311374590104),(833,26599578080260235488075790),(834,247603725590029681966163705866),(835,596725789026361436572081389600),(836,14499591248083033849922),(837,67133518578307852587661242631723483170),(838,136905506881720),(840,846853145309220565352855535686),(843,1049431081818857606),(844,103908211294240),(845,16624574905800796888285198),(846,8892312527214696603738),(847,3547439),(848,75264524628593670587252920),(849,1044962120432017577),(850,86441406191729420733243409),(851,3383607),(853,4464634540574997348384),(856,3547447),(858,3383611),(859,3416379),(862,1974460),(864,86441553765684210439553055),(865,80273610948638),(870,3547457),(871,3187015),(872,2028448957264014187361744988487686),(873,14647165200672710262850),(874,122406174417886809864421391),(875,3318091),(876,14942313105852063088706),(877,15052993570294320398402),(878,16175087789),(879,1121528812863414441),(881,1089951383434608754),(882,1040450275608019079),(883,131951194357894),(885,3383631),(886,3481935),(887,3514703),(893,3187027),(894,931039717589282765552942252104),(895,810742502202245148),(897,3383639),(898,3449175),(899,3514711),(901,3383643),(902,9187577558973267247304),(903,136355684122841),(904,3514715),(905,247616118703174372530829410332),(907,1116991675178483832),(910,963869287847886934),(911,4722762847470307696671),(913,9187573048773214306472),(914,96718788228419618752167965),(915,316940458708612265713833828383),(917,3383655),(918,3449191),(919,3481959),(923,132505581273289),(925,4722659247634904252433),(926,9187573048775831920855),(927,3383667),(928,3416435),(929,3449203),(933,11142099159290017587238),(934,8412683683695116361863),(936,38688983931454148384645149),(938,8296213655892576140887563882840074),(939,16926990787607296603275286),(941,133605831123122),(942,23879015370781403396653070),(943,132502963167313),(944,1121528813937164464),(945,8080646800016091431062),(946,3408000),(947,3440768),(948,3473536),(949,65289927079803932852248712),(950,1085497268072161425),(951,720662262378037309),(952,102258474082319),(955,9187573055923462799573),(956,132506319544525),(965,810742502202146832),(970,10470228001),(972,1085495067303846033),(978,12885540897),(985,9003105606939157643476),(986,132506453745868),(988,8043618171433854951451),(994,131955757875289),(999,544971292731113504),(1000,10551785325185745502233),(1009,16174882992),(1014,133605830910133),(1015,1121528814205984976),(1017,819735405792378934),(1019,837749804301860922),(1021,864771402066083904),(1023,98967590600782),(1025,14315123807345938333762),(1027,960678044181140015910979174434),(1028,7822338331537795268742),(1031,12618090910408166268998),(1033,12507189738243388162054),(1035,66526359715872),(1037,15200693613226860347424),(1040,136903694680245),(1042,53199119357155448965939336),(1043,16107700353),(1044,1121523315305357481),(1045,75264598474123358187970760),(1046,16926990841650492131713038),(1048,133606502006965),(1064,1117010367815032890),(1067,569517102317698549896393785358),(1077,864790096045736000),(1104,126456722931745),(1110,16644055118),(1114,1116958680366063631),(1120,1504246261309063238),(1121,14206428078128464511811598),(1122,1445673074652561422),(1123,1116991675178483841),(1124,316932297167877614730114940942),(1125,136355549216857),(1126,10551947470165694996502),(1127,105563585888289),(1128,2941215),(1129,1089991520709935306),(1130,3449209),(1131,3088705),(1132,316949224343213728106459562016),(1133,133606233923782),(1134,1026940026482163865),(1135,8377647825138995449960361045000223),(1136,1585315452715278367),(1137,38688873214930670927953942),(1138,576527280542253112),(1139,70374918914080),(1140,70374650413088),(1141,576527279736946744),(1142,74962256293719262832951494),(1143,3547423),(1144,13097638680886774136866),(1145,131956026343517),(1146,3506304),(1147,96718788228417418722279441),(1148,1080969474154668091),(1149,8412683683694915035271),(1150,64473845642157266535594521106070208546),(1151,12618090908207934595091),(1152,864771402066083873),(1153,1094477525801844870),(1154,11437526296992653131814),(1155,118211527385238),(1156,126457864577158),(1157,1288059732078305294),(1158,963849490866233359),(1159,75263602214811197378969750),(1160,2629947),(1161,16175136976),(1162,1121523864993988761),(1163,136905506832562),(1164,26296202859679909463449626),(1165,103914385440826),(1166,12952387614),(1167,960671696029278924051612762146),(1168,55314591967526261657600136),(1169,3514721),(1170,2892097),(1171,12885958686),(1172,105563317870616),(1173,131951864848417),(1174,105565599572026),(1175,119859653386330),(1176,8892168412026620747834),(1177,136905372303390),(1178,195611453197918226425913270294),(1179,229),(1180,2810143),(1181,38688024556625135568863249),(1182,2547999),(1183,963870386218524806),(1184,4722830383871055749134),(1185,9150548936445525671993),(1186,1117010367546597430),(1187,3514655),(1188,1121530462063755417),(1189,18136064257745605194104854),(1190,56220806572717846978355222),(1191,133606502359210),(1192,38688873214956512337248288),(1193,3416411),(1194,136905507012824),(1195,105565598990369),(1196,132504909906065),(1197,16644571265),(1198,136351656714294),(1199,1425454),(1200,136354877939814),(1201,23878056036510077672480790),(1202,8892375605098747134086),(1203,118211795427475),(1204,7084401006901038776476),(1205,9150670557827942449320),(1206,576478346570022926),(1207,16644964481),(1208,16711983288),(1209,132505715417264),(1210,118761684885527),(1211,132505178316830),(1212,73148498570861897797746822),(1213,8486484158686758821927),(1214,35063091961344752762634262),(1215,65289669010057027776749704),(1216,86446239720557494717898774),(1217,1998909),(1218,2028404386284037923462673126735878),(1219,14955417426364607916704153666395979791),(1220,616566683599825468032627966121),(1221,1693419988129865753),(1222,455612715245090992391564951686),(1223,1121523314097250473),(1224,869295894964732061),(1225,4722911466807431200800),(1226,13208332681418425950255),(1227,15167873163),(1228,1085497266260017296),(1229,96718788480624496352821280),(1230,16175087786),(1231,1933429),(1232,133053860028530),(1233,1999089),(1234,864757652734271518),(1235,13651108582383788974135),(1236,9150688575523980214422),(1237,1540213),(1238,1933493),(1239,11585073225236054728730),(1240,1103514963975757970),(1241,7121271967702794346641),(1242,1121528813870096557),(1243,1612416766616289350),(1244,16711852220),(1245,1080969473349263407),(1246,10551893420373096783894),(1247,111611974123661),(1248,1026940026280837319),(1249,117570471193471488694116358),(1250,1080990366620311591),(1251,10588822942266880737311),(1252,58337054090517623562469515),(1253,1121528814205796521),(1254,16616688732437931716369072554770653190),(1255,15839469781),(1256,3394597262067920928800),(1257,1094495120471548054),(1258,14698520730),(1259,133605361361050),(1260,136905573990569),(1261,118211594494102),(1262,38689020838453094954303519),(1263,4722776358816328163350),(1264,16617195854583186365523331486006263823),(1265,127007620407462),(1266,134156727935186),(1267,1999021),(1268,16926990841650492131688462),(1269,132506319274158),(1270,62871706699349633019265160),(1271,1085497268139204777),(1272,1121528813870252208),(1273,129757540229293),(1274,846816880412436791966988501014),(1275,68916704768357243251392650),(1276,15168397517),(1277,7084333421012669693974),(1278,1121523315976626377),(1279,14698102859),(1280,16174653597),(1281,11806767489217102094368),(1282,14698102867),(1283,4722776342873476685846),(1284,120410617389203),(1285,1121523865061171353),(1286,132505111371921),(1287,123314123327853821952589890),(1288,132506990485703),(1289,55616491349509745386070151),(1290,1049465171511795922),(1291,10551893412126692425745),(1292,576493741612089370),(1293,576493191252230170),(1294,869298643206905886),(1295,8560329705972183711912),(1296,576491542320398358),(1297,118761685926023),(1298,133605830647955),(1299,1950088878576943126),(1300,576478346570055702),(1301,9187564043226314375342),(1302,14697521179),(1303,289712427268365160154757873716),(1304,1121523315976634537),(1305,1121523315976364201),(1306,1121529913046130869),(1307,16107307089),(1308,1121530463808970968),(1309,132506990485680),(1310,16712098028),(1311,16376537293),(1312,12323506031598225670158),(1313,14698561741),(1314,1121523315238314134),(1315,1094492921246490777),(1316,2891904),(1317,12765561280205473407007),(1318,74961333870937287085834423),(1319,133606502359242),(1320,1121530461929537689),(1321,120410617634955),(1322,11437373169657520209951),(1323,8929206035155875692742),(1324,1026941125792456904),(1325,129757540466892),(1326,132506722082961),(1327,12765561280206010277917),(1328,1017924578943811722),(1329,8929264583050610270409),(1330,15975456864322930016288),(1331,35738154893344),(1332,10589007594799740944416),(1333,16376094877),(1334,118761685827607),(1335,1666466567536140370),(1336,132506319536332),(1337,259998239548003133278107533346),(1338,10551929453568162258958),(1339,8412670170694258139277),(1340,1040450275608289415),(1341,2068998919981883390543564107759622),(1342,14698496027),(1343,1121526064889823432),(1344,14697521227),(1345,8966158076695654613196),(1346,16174776493),(1347,136355684122836),(1348,118211594018951),(1349,14462706768234112671750),(1350,15168282794),(1351,1085495067505336465),(1352,1974389),(1353,1121521666105114777),(1354,1121515068766822581),(1355,136355616858227),(1356,15839273117),(1357,981870484633411611),(1358,136904768413877),(1359,1654957),(1360,1085494518957547718),(1361,15839223981),(1362,1532077),(1363,16711639221),(1364,576524531696156754),(1365,1417373),(1366,1121523315305275561),(1367,136905372663977),(1368,65288746528717261354746001),(1369,16376144045),(1370,12886081569),(1371,136355616858326),(1372,64383048328715367900954771),(1373,576493741612023834),(1374,117570471175457090184601610),(1375,16175136849),(1376,136354006221005),(1377,86441553801713007995387935),(1378,1117020815256895700),(1379,132506654875817),(1380,576510785250131994),(1381,1089990971155439762),(1382,12322888959833657188366),(1383,136355684163789),(1384,1121523315305160857),(1385,4722884429816101527578),(1386,16616688715104353277841031299877453839),(1387,74961887183172657988239424),(1388,1121528812930728141),(1389,1117024664621359281),(1390,16309387477),(1391,1932092624492609558),(1392,74962367014717751138255046),(1393,100059920646177),(1394,1116992773347090489),(1395,133606166577322),(1396,123615100291544634567647238),(1397,117269494144196338226946082),(1398,122407096840658888262115334),(1399,122105197422654854925770786),(1400,819754099772031030),(1401,1044962120431968431),(1402,9664061455),(1403,133606166700245),(1404,981904030141407378),(1405,23576857725373137717157894),(1406,14698496147),(1407,100059182276633),(1408,29922832695026112912244742),(1409,846764701413171340),(1410,10551893412126692392977),(1411,16174882989),(1412,12617969311018801094687),(1413,10551947455322220896270),(1414,972895730300936330),(1415,108202698242195238399959087),(1416,114912589840528),(1417,126449676247070),(1418,98416425255046),(1419,8966135548799832473746),(1420,1035946125889290374),(1421,1094498968963571890),(1422,73450582456316567458594962),(1423,8744535901645330137228),(1424,8523413684433464967302),(1425,1040450824424702118),(1426,100953275899579284265820174),(1427,136905507012792),(1428,1878064824006098994),(1429,11437499272096421175334),(1430,136905507004598),(1431,128107534688406),(1432,1040450275608436886),(1433,8966144560948097646746),(1434,1121528813870399654),(1435,8892398121998580613296),(1436,12618090910408166268950),(1437,1117025214175502509),(1438,100059182391311),(1439,102265051004955),(1440,131953878859803),(1441,132506319184045),(1442,104580053358429218768371735),(1443,12322785372643577421855),(1444,105557411618831),(1445,1089970077414260850),(1446,15680196381248863199246),(1447,98967590600734),(1448,8855504605810728960144),(1449,133606166544550),(1450,1035945574924869696),(1451,133606233923750),(1452,123314123368391716492607554),(1453,15168037037),(1454,12987084338676909056032),(1455,981886983817895994),(1456,16175136944),(1457,8966153565944704819334),(1458,136905507045564),(1459,819711762869313590),(1460,435806883542358030672054009992),(1462,132504708554922),(1463,1085466478122246174),(1464,65289410570967669760229521),(1465,16376537276),(1466,986403779598581906),(1467,1026919682631098536),(1468,134156593733841),(1469,16712040629),(1470,599232500292505206097327055048),(1471,16376045725),(1472,10551803340134145040398),(1473,133606166700233),(1474,1121523315976298665),(1475,614090803558139179633424572587),(1476,136903694655641),(1477,9187573047676253159636),(1478,6936750478822166659216),(1479,1085473625149415454),(1480,1121502422503882782),(1481,70126220951324129169359015),(1482,896308694488260742),(1483,16308936861),(1484,136347495440417),(1485,1062973769357050028),(1486,12618550336945597931607),(1487,16174678097),(1488,1679548),(1489,119857236893723),(1490,65288783476248604570755208),(1491,6936804533563976482933),(1492,616564567905782101944015618126),(1493,124806650757288),(1494,819684821075894287),(1495,864770301949763599),(1496,1094495120471548039),(1497,11437499272096421175318),(1498,132506654679185),(1499,1035927975088218151),(1500,7084400954666115129371),(1501,16174915772),(1502,75264524642109965081100456),(1503,132500950171782),(1504,117660630130774),(1505,133606166577325),(1506,9150620988537844391975),(1507,133605361377434),(1508,1094495120404390089),(1509,100949106358957323512569887),(1510,11437373169657520111647),(1511,132505849667754),(1512,8929309596504143314960),(1513,11437247068317056942099),(1514,247607957310063223079140941863),(1515,12322888959833724805134),(1516,134703060787329),(1517,133605361377482),(1518,1693423836756484184),(1519,16711983320),(1520,4868293345967603203088656224075916),(1521,136355549724761),(1522,1292603467705745440),(1523,117653516066849),(1524,3383424),(1525,203417369329699),(1526,1121528813870317752),(1527,61479228978961837655872615892151238690),(1528,1121530463808970936),(1529,8043744286519219970071),(1530,1360181098864492558),(1531,1121529912375124149),(1532,16617236416925606785221221818539524102),(1533,6936754982421794078865),(1534,12765664862997775466522),(1535,132506654736553),(1536,614091105273031192835504939157),(1537,16712097980),(1538,119859250946183),(1539,6863008500583537827867),(1540,64684246671374755394920582),(1541,35738154827808),(1542,14362837078),(1543,7563885732483294199953),(1544,779210707002671249),(1545,11584825526706189361181),(1546,4787188471190629277661340588286092),(1547,7859033637662647066764),(1548,55617266144289887205113992),(1549,815239504021635225),(1550,136905506529437),(1551,65289410746625098329038998),(1552,65288783413198209518993543),(1553,16711876789),(1554,136905372786896),(1555,132502694854686),(1556,1121529912375025817),(1557,13208332681419566997542),(1558,1121528813870252205),(1559,64684505060910222651138134),(1560,1116992768381034553),(1561,74960116241692341310070841),(1562,131953476337832),(1563,2351232),(1564,111829881506892948957519927),(1565,71333560125763489681875089),(1566,9187500967539676381337),(1567,1508723469435748366),(1568,576477796478664718),(1569,864790096045736065),(1570,8929093428119875035250),(1571,1049464069583937707),(1572,837755296490463263),(1573,16174817453),(1574,124807523311784),(1575,12886147105),(1576,17678366104437747007989719086057356938170941851829477191065614),(1577,126456723152998),(1578,16106659873),(1579,105565331136566),(1580,7084400999203316408384),(1581,1080990360245231687),(1582,1085491767695327406),(1583,9150566947541339070491),(1584,136903694672053),(1585,55616380669045303061651592),(1586,8892393607402158882945),(1587,255042247670909137507758366745),(1588,1085491767493902508),(1589,564558995374124356240726499467),(1590,564549020739889268130908872841),(1591,1080966172868272179),(1592,1035883992542601231),(1593,131944549703695),(1594,75264192533143952133660801),(1595,133053792919666),(1596,12885958734),(1597,105563586306076),(1598,1121528813668999376),(1599,119310971830401)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568132,get4 s2568132 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568132 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x171431883570b59 0x31fc2088b11104e 0x99e12e8267074a 0x99c14f82991885) (w 0x209c4ad85c516f6 0x119c3da426798fe 0x77c63f88270597 0x209c3bc846c86b7)) (q (w 0x18ac30c8b608b8b 0xd6c23684410c3b 0x1044413895b04ce 0xb2c5d7426798fe) (w 0x77c63f882704ce 0xa445bd8c4284cf 0x1874413895b0516 0x257c1ad846d0882))) (q (q (w 0x209c63f841104ce 0x2b9421a426792b6 0xd6e15982fc8597 0x187a21ac3a112bd) (w 0x173a30eca39142a 0x26d412885590b8a 0x25541e987990c62 0x126a2e7c95b04ce)) (q (w 0x272c632449b96fa 0x256c2d48a710876 0x4dc61f84528f33 0x2b9628c851b083e) (w 0x209a5b5c63f0efd 0x180c4d14b7d82a2 0x2dac1498b7d0656 0x249c048808112be)))) (q (q (q (w 0x77e4ad882703be 0x310a5b5c5950b99 0x2c1e2ca8a9d160e 0x209c133895b0dbe) (w 0x16f42e783dc96fb 0x2a7430f8c430c06 0x99c4ad86df126e 0x19fc2e245cf904e)) (q (w 0x173c2c585c10ab2 0x209c5be8ae51056 0x249c49b81df12b6 0x17e44d845c188b2) (w 0x314c57e85191472 0x1bb42298bd7083e 0x170462b8a750cfa 0x256c413826708b2))) (q (q (w 0x170625f892703be 0x1bb42658a8108ad 0x3e433d867d0e0a 0x4dc3ae49b194ea) (w 0x2a0628c851b083e 0x15642fac5b10be9 0x2df4540882b15fb 0x314c1f289b118ae)) (q (w 0x256c41385c1184a 0x1706493893703be 0x9444ac85c518c9 0x16ec31889ad1886) (w 0x121c41583dd0ab2 0x24dc2e7858b142a 0x256c41382670dbe 0x209c13386df160e))))) (q (q (q (q (w 0x17162e08bc112b6 0x14741ef841f08ad 0x644071813709ae 0x1d1447786ed0326) (w 0x276462145cf8e92 0x188c171826713ce 0x310a3a2c2670c5e 0x209c1338385155e)) (q (w 0x25d42ed482b92b6 0x20ac496497593d2 0x315c18489750566 0x77c49385cf0b8a) (w 0x31dc30285ef04ce 0x17045e087450bf2 0x165457e45c192b6 0x24dc413862517da))) (q (q (w 0x256c3a285f904ce 0x17142e086bc8b8b 0xbc60445c1904e 0x245411481350266) (w 0x1b7c14f833b007e 0x2f645bf45c58b2e 0x313c2e285cf9886 0x65c55a84751402)) (q (w 0x256c41382670b82 0x209c557895a8b83 0x87c5b046df84ce 0x173e50085ce8e8b) (w 0x20ae36f882708ea 0x173e36f85cf104d 0x1e624bac035104d 0x310c2de8a3d0ab2)))) (q (q (q (w 0x256c413858b12ea 0x31ea3ccc5c10dbe 0x2f024bac92f027e 0xf7c28a847b14ae) (w 0x255463b892f0eba 0x254c4ad82670f32 0x173c4ba81910cf2 0x249c41581df0b82)) (q (w 0x170420f8a9e8b83 0x209c2de862b0c06 0xacc41645c192b6 0x24a462b892d0612) (w 0x31d454e8aa70c4e 0x31dc2e08c4317b2 0x256c133879912aa 0x249c41586df03be))) (q (q (w 0x99e5bc862683bf 0x18c20efc1df18f1 0x1ffc2e0c5bd136a 0x173e51c8605155e) (w 0x642313cbe91035 0x186c31646df80fe 0x1d7623d84ca8c37 0x1e662d4843b14b5)) (q (w 0xcac13c81b3058d 0x1ffc2cb89cb16c2 0x180c3188369049a 0x221c4ce89a30c0a) (w 0x6ce2d881df10c6 0xec45d583f1119d 0x2d9418485e106d2 0x1564557868d0bf2)))))) (q (q (q (q (q (w 0x2fa436285b10366 0x6ce0ef85cf10c6 0x218a0cfc19f0b31 0x1c1c26543f19862) (w 0x173e59487648b33 0x132a2f0c0910329 0x113e28a8195089e 0x2c9c585894314d1)) (q (w 0xda40ef88650336 0x209e53286389037 0x20ae04a80370159 0xe64416c39b01fd) (w 0x18a443cbe710ca 0x41c4904063905a 0x77c47a482d8076 0x24861958898919f))) (q (q (w 0xd646064927815e 0x374490435980c6 0xe0c6174929912a 0x27e04f817c925b) (w 0xec4169824906f1 0x27a446486770d8a 0x4b418480e30326 0x221c4008893026a)) (q (w 0x8240b683411076 0x3fc1cc886503be 0x249a1bcc07b0fba 0x7540998067043e) (w 0x35c06e88950226 0x249e0da803f06f2 0x2484057841d14ed 0xb4099821f044a)))) (q (q (q (w 0xde406e89270052 0xde601f81b5112a 0x1b1425688df0db5 0x22744a183b50c26) (w 0x22641a881771526 0x152c22c845d08b6 0x12bc39087590a9e 0x225443b88011126)) (q (w 0x77c0ee81b5110e 0xd6407f839910ca 0x163c2e648df89b6 0x4ac06e84fe9243) (w 0x2ba27fc225082e 0xcaa233c07108ce 0x27e0da809f01ba 0x185407181790eb1))) (q (q (w 0x27c2e6858109fe 0x119c549889d1286 0xfc0da8887112a 0xd6407f839903be) (w 0x1f741bc84db00f6 0x35c0be409f9132 0x208c46f888082f3 0xde404f8279051e)) (q (w 0xec204fc7dd00f6 0x250c32143798ede 0x221c44a8a9302fe 0x10d227fc86503be) (w 0x13fc09680e3137a 0x220439086cd11de 0x116419588e101ba 0x22641a88467015a))))) (q (q (q (q (w 0x7740da8887112a 0x3fc1cc8865007e 0x13fe04f87dd06b2 0x2ec0aa864f16b1) (w 0xbec2a6801b0096 0x248c0c9818f05f2 0x1b1436586770d4e 0x13ac273845906f2)) (q (w 0x87c071889d015a 0x4d409683090676 0x221c43b88011126 0x6d40b683411076) (w 0xe6443281df007e 0x27c3ee835901fe 0x24a405dc4ff09b6 0xf74018841c82ab))) (q (q (w 0x19c038813303aa 0x2b4053821f0446 0x2ec06e80d702aa 0x225404f84ff09b6) (w 0x3fa04fc03f036a 0x24b45fd40bb8742 0x6d41ac80ff013e 0x1c7406d817e82ab)) (q (w 0x3fc04f892d02aa 0x187a04fc1b506b2 0x78415241558ae6 0xcf431241d583ba) (w 0xe6407f42a58c3e 0x3b418888c8867b 0x1f7441d88870f46 0xde606882c886b3)))) (q (q (q (w 0x144a27fc39910c9 0x84c53946438a4a 0x1dbe37788f48427 0x12ec1fa80310261) (w 0x24341ee87b506b2 0xd444f1857d0876 0x88410f891304f2 0x7742c78bff042e)) (q (w 0xc644c89a3112a 0x2a9438e83810c61 0x160446c41dd8b62 0xc40ee43f584f2) (w 0x16b41cc81df10ca 0x3fc2ac80bb1046 0x171a018c8990b62 0x30320eec5cb07ea))) (q (q (w 0x30321fac0ff06ae 0x1e8e07f871d0702 0x99a018c3f50061 0x99e301862f1406) (w 0x27c3df85290a4d 0x250c2a3852d0762 0x9fc13d8267113a 0x221c43b88011126)) (q (w 0x226444a832b1046 0x227204fc3a709b6 0x20ec04f87cf04ce 0xcac5f487190d8a) (w 0x23a426d8657112a 0x2ec22c88871132 0x5a04fc0ff09fe 0x197414088f7093a))))))) (q (q (q (q (q (q (w 0xfec1cc86db10ca 0x195c47484ab086e 0x1e14041845308aa 0x198c38c86ef013e) (w 0x22045f488f50d8a 0x221c43b889301fe 0x116405d88231076 0x8e411187a2802f)) (q (w 0x3fc4ce81511226 0x5e00b80311132 0x22641df863b1139 0x314200bc01703be) (w 0x14b4140854d1316 0x248c44087850106 0xcac37588d50cca 0x1b1c36486cb08b2))) (q (q (w 0xec43df81dd0d8a 0x224c1b483870c52 0x17bc44a888710ee 0x250c2cb8b268063) (w 0xcf400b88990612 0x2ee1c28a84813f 0x146a0eec0ff1132 0x1722133c5e306c6)) (q (w 0x17ac10f84b1166e 0x17e42cb8b2712aa 0x3840df812a87eb 0x38c4488499091a) (w 0x243449d881b06b2 0x9e41a882210f0a 0x22642f5874516c2 0xe8441187dd002e)))) (q (q (q (w 0x27c1c387bf06aa 0x77407f83810e3a 0xcf44328c0d03be 0xc62ff803081c3) (w 0x16042c7857f112d 0xfd444e803101c2 0x82404f83b10d8e 0xda41c083550e3a)) (q (w 0xe8441181dd181a 0x221c19e81df10ca 0x5c44c88951076 0x13c368401781fe) (w 0x297c52580b9094a 0x64400c87111592 0x4f451488f5128e 0xc632b88e707fe))) (q (q (w 0x27e26e84df0db5 0x23d2070c1430c85 0x50e1f280ff95be 0xec41418285100d) (w 0x118c40141bf8766 0x66c39241dd88c2 0xe041c28c348337 0xc8c1948c348413)) (q (w 0x43408786e68507 0x43e0ef8764821b 0x203c2648bf30fbd 0x217c189884a850b) (w 0x1fa40128a74867b 0x53442d4351908e 0x289c31c4359914a 0xfee027864087eb))))) (q (q (q (q (w 0xffe0ed85bd12d5 0x2d12230c2b31435 0x1212231c8cd029a 0x12ae26484cb094a) (w 0x18c2265c32b0c69 0x27340c844ff93e6 0x3d4185830f06da 0x25b431382c711de)) (q (w 0x14a61d381df0c72 0x1eac45f8a9317d9 0x22c418483110626 0xd3c1b586488aff) (w 0x247a2f1c18d157a 0x178c5148a211386 0x77c31c8659130a 0x19b445f45e3874e))) (q (q (w 0xda42bf809b0762 0x160421d86bd0ab2 0x2d840a8899d0b5a 0x9413982750b62) (w 0xe8c42383a703be 0x2d8450b8bd084e7 0x184428d8581026e 0x944d185ef0966)) (q (w 0x235436286770fd2 0x118c44d46358d8e 0x22fc31a88a71586 0xf644e7857f06be) (w 0xe9c0ef87e9004a 0x26742ac83a3108e 0x19dc2d885ad083e 0x2a1a1afc6c50e16)))) (q (q (q (w 0xd7c1ee843b0fde 0x15642d885ad1162 0x1634579435f933a 0x118e2d88a110fc6) (w 0x9e421d857f0769 0x77c0128b611226 0x9e44cd457f874e 0x15d42c58277117e)) (q (w 0x1564231835f0afe 0x77c012899d0b5a 0x16c41d18847074e 0x15642fa879886bf) (w 0x1f8c2d888b10136 0xc4c343446382a2 0x1af41b48463117e 0xd7c1378b610b02))) (q (q (w 0x22341d381df004a 0x22ec13983a3108e 0xf843aa8a0e84e7 0x27dc22984571136) (w 0x128c203851b083e 0x1f8c265851d07b2 0x4f40a487910f92 0x9e414088a7026e)) (q (w 0x12bc37786c10322 0x24431c88f511de 0x22bc43e827312be 0x1fa401288b11022) (w 0x223445d83a703be 0x21c04685e284e7 0xed4294836d061e 0x77c5f486c50766)))))) (q (q (q (q (q (w 0xd0c1d8435f874e 0x77c105821105ee 0x9cc42e4343874e 0xf746228c1e84e7) (w 0x121c55581b709ae 0x275428d87c911ba 0x6444538137027a 0x23bc3d5889b0d82)) (q (w 0x18e407180e901f2 0x9445889a10a7e 0x1fa4048839b108e 0x21c4446839d12be) (w 0xeca139c85d04e6 0x10ec4f64463918a 0x14a60748a068997 0x11aa2bfc1b516e1))) (q (q (w 0x88c48945e39346 0xf4c3a645f582a2 0x190e0ab817a8c6b 0x188430189c10c49) (w 0x198e04884568cbb 0x29f2332c4f909ad 0x1d0c2ec466d883e 0x1f940d087a68d0f)) (q (w 0x1c1450284c68d93 0xf943ae46d18ece 0x1c2e4fa88648dd7 0x128204ec43b0139) (w 0x89c05f471d8966 0x2b2c38e86228e8b 0x65c0528ab48e9b 0x1403480468ebb)))) (q (q (q (w 0x1a661b8538808f 0x28923c2c3bf1159 0x17f45f847a38aae 0x25cc2804325864a) (w 0x1e9e5f88bed096e 0x1e4a3dfc13702f9 0x13943cf47dd8c76 0x235436283b110e6)) (q (w 0x13960ef867b0cee 0x152a400c1bd015d 0xa4c2e6481b89c2 0x208e243851a8b9b) (w 0xf12127c565049d 0x9ca2b2c29b066a 0xefc0d9483b8732 0x217608a8c4e8367))) (q (q (w 0x15923c2c78503bd 0xa7c0fe45658376 0x631d800083fb 0x167a023c1db008d) (w 0x18fc39343d187a2 0x1c9e0ef8ad68c7f 0x84a342c1c30d09 0xf5402142138aba)) (q (w 0x15760da85c48087 0x5da2e2c3cb17f1 0x12fc1424177836a 0x3061e580c0850b) (w 0x264a432c3d508d5 0x77c1d9463d8c7a 0x19dc36283b3874e 0x183400048778326))))) (q (q (q (q (w 0xf5e1eb86348003 0x2192021c4690085 0x77c4fd446987b2 0x1036085840c8c6b) (w 0x118a240c63b0901 0x22231c07f0502 0x2eaa432c335065e 0x1f4a440c3850702)) (q (w 0x1640234891934a 0x172c62385c6808f 0x171e54685b30f32 0x5ac0b380550309) (w 0x4bc0dd804482cf 0xc5c47248958262 0x220c0a6884e912f 0xb0c2f6489d8fb6))) (q (q (w 0x1640b548ad892e 0x232616882b6918b 0x23660cb818108e9 0x1faa46fcb9910e5) (w 0xcf441948f79122 0x21bc18988bc867b 0x1494018490d908a 0x247e2e38a708063)) (q (w 0x28f2493c9470321 0x18fa494cc0304ae 0x2f940c8463f8a4a 0x24be0828c62925b) (w 0x1f9a4a1c8dd0ed5 0x77c524495598e6 0x25ae08280d292b7 0x17aa0b3c16702fd)))) (q (q (q (w 0x1312161c4990586 0x93c2d7497387ca 0x316c445424f8b52 0x210c07c87e48b53) (w 0x16b42db84f48b5f 0x1474258805f11a6 0x16b24bac42f0a32 0x16dc318820f841e)) (q (w 0x13524bac9750852 0x16cc4e5498b89f2 0xd862fe83609327 0x17b22fec1a118cd) (w 0x146c58a80c7039e 0x124c511842f09aa 0x33448b499b97b6 0x2d9c2d749a1819e))) (q (q (w 0x2c4c26384c51612 0x91434245af898a 0x1a161a7834d00a2 0xc7e3cb831f0fd5) (w 0x104e511841309a9 0x136c2708bb100c5 0xa241478b4e8f2f 0x190e06b8642934b)) (q (w 0xb9609982e50259 0x27623dcca9b0f71 0x285c3bd49b18bf2 0x23d407c89471072) (w 0x301c41e49c19452 0x273e4d887229397 0x12ba4f1c29117fd 0x77c4dd878f0346)))))))) (q (q (q (q (q (q (q (w 0x21bc40688ab10f6 0x238426f85268347 0x1c5b1454d8a9a 0x2bac3a5864893d3) (w 0x2f4a3a5c30b061e 0x8342b640f381e6 0x16e427f4215842a 0x26c22089f089ff)) (q (w 0x2f7c171872293db 0x1c8e601868d1362 0x27c624484f309a9 0xfb45c18b0d08a1) (w 0x1de42e349f38aae 0x27d627088e88b8f 0x117c0408b4d0cf9 0x2b3c3da49fb960a))) (q (q (w 0x28161d0884a9407 0x13bc0ef8abf0a9d 0x2ecc5024a0f90ba 0x21ba502c0e90d62) (w 0x1d6430a8581141e 0x13bc0ef8a050e42 0x1e7c165883510e6 0x1604489886e940b)) (q (w 0x13bc0ef87590c2a 0x100c059475988b2 0x45c17d801b010a 0x1ac4485818f0232) (w 0x10e43ac88ef0ce2 0x21a40ef854f0a96 0x217427787f910c2 0x28144af895b01d2)))) (q (q (q (w 0xb2c41a88730f3e 0x41408487fa8167 0x100e37784568233 0x1c8a277c4931511) (w 0x85c5de46719252 0x2742391cb350136 0x89c34b4759835a 0x2bdc5c183dc8d2f)) (q (w 0x124c588851890bb 0x53428a495b9792 0x1fc25749d188f6 0x175c4494a058502) (w 0x157c2ad889f115e 0x1e3c03f87e68baf 0x224e502863880ff 0x135a191c3231831))) (q (q (w 0x2eac59a40338066 0x5542684a058392 0xe241c6800e82ab 0x273618c89cc941f) (w 0x14fa50dc3a104e5 0x12a42424a2781d2 0x211c513888c9493 0x20bc139839f0fd2)) (q (w 0x20ec43881b103be 0x18145b941b18f56 0x148422e86da84e7 0x2d7427488e711d2) (w 0x1452274c8f51246 0x1c440a38a290172 0xda441347ab91ea 0x8a406e8ac4908f))))) (q (q (q (q (w 0x1bc5a5882d0652 0xdc01580af0646 0x5ca513c1b1036a 0x289c0564173836a) (w 0x6d406b81270dc6 0x128c1ee4a278362 0x4ac57780410db2 0xda415583090636)) (q (w 0x5cc0338a2702fe 0x2a4c44d88bf06a2 0x38c458817711ba 0x21f425782790a7e) (w 0x4dc45788110c72 0x251c41780910322 0x116c22c81b1036a 0x23d444688e908ba))) (q (q (w 0x20ec438802503be 0x5fc184884682e7 0x10c5a54351825e 0x2bc1ee802d00de) (w 0x22c401b8467015a 0x16fc2234043836a 0x10401f83dd1696 0x19c05580af00ba)) (q (w 0x36c021c0430dc6 0x5cc1a880d701ba 0x22ec45888e908b2 0x12bc13c853f01c6) (w 0x22bc408863910fa 0x22340488191026e 0x251c4388025105e 0x6d441d81df11ea)))) (q (q (q (w 0xcac02141738362 0x22c406b80dd01b6 0x5cc26d8351036a 0x38c45d81b1036a) (w 0x21f425782790a7e 0x4dc45788110c72 0x20bc44680910322 0x23d44a38871004a)) (q (w 0x192021c83b03be 0x2bbc32f80d506ea 0x193432086db0a4e 0xfe4010845b0272) (w 0x9ec048866308a6 0x229c4ff813b016a 0x4dc02187c9027e 0x24429f84af0322))) (q (q (w 0x19d44a386ef111a 0x21f440888f50c72 0x940ef882f115e 0x10e04c883b10e2) (w 0x10c3c888111125 0x20ec0ef8871004a 0x1fa443e88af105e 0xd1417c40259436)) (q (w 0x18e435880e91452 0x11f4078844e8087 0x209c1a28a2080cb 0x2661d381df1452) (w 0x207205ac7010955 0x65206ac39b0746 0x142c2294139829a 0x2045928b048277)))))) (q (q (q (q (q (w 0x155c3bc8a82827f 0x6565a9802482e7 0x6c646085450a25 0xd4629085231005) (w 0x921bac2dd0049 0xefc3d4444f9636 0x173a23ec63b0f5a 0x128e1598461145a)) (q (w 0x1dea255c85d1335 0x22d43c94545975a 0x197e40b87ea8b7f 0x9aa31dc63b0a9d) (w 0x194c0f58bcd0422 0x19d633e86550cf6 0xb8223ec47d03bd 0x17b401242e18ace))) (q (q (w 0xe3c1c588c68acf 0x2e4c2bd45ed83be 0x1b8e1cc8b9a8db3 0xf123c8c3bf03bd) (w 0x16e43148c350446 0x1d1461a462983be 0x18a4318838f0722 0x188c3c886050c06)) (q (w 0x18a60ef83391416 0x1d162db86190c55 0x77c1cc82b91526 0x14d445247c984ba) (w 0x2c9c01289750566 0xce437185510f92 0x1f9c07c885b09b6 0xe6c27c8017108a)))) (q (q (q (w 0xe6415c8a930b6e 0x18c23e4c25d03be 0x2a4c2db87c9071e 0x77c12e83990572) (w 0x18a60ef83bf0c52 0x9741cc82b909f9 0xeee0ef86290776 0x16e41ee859b1869)) (q (w 0x8ac2a885ab151a 0x1adc3a083530bb2 0x2e0401286790566 0x20843468603027a) (w 0x216c3f3807f0f8e 0xe6415c839b108a 0x6dc0dd819704ba 0x188c2f78a0b0c52))) (q (q (w 0xefc0ef83390776 0x15444be407f83be 0x189450f85ef0612 0x77c414839b0c3e) (w 0x77c1db861a86a7 0x30d41c78ba08777 0x20a42db83bb1042 0xe6442d82b306a6)) (q (w 0x1f9c0748b2d004a 0x1e44422807f08fa 0xeee12e81df0736 0x180c54a8ab31869) (w 0xd4c1dd859107ba 0x2cb441480250566 0xe6442d825d0572 0x1e4442287e701d2))))) (q (q (q (q (w 0x1fc23e81df0736 0x27641988c3486a7 0xcc60ef8ab30c46 0x22944fc84ff1751) (w 0x134400b847b161e 0xb7401285db08e6 0x15b42b7855107be 0x1ab4354872f0e82)) (q (w 0xe6412e82b905fa 0x1fc23e87e701d2 0xd4c45b81f107b6 0x17bc0ef839b108a) (w 0x16043c883310c0a 0xcdc27f8c3485bb 0x156415982dd0c4a 0xcc430285f9004a))) (q (q (w 0x1e44422885b06a6 0xb760ef83990736 0xcc60ef850f1869 0x77c1c586050c5d) (w 0x1d24477819886a7 0x15441c885d90f8e 0x3a412e86e30c62 0xe6442d82b30fce)) (q (w 0x6660ef839b108a 0x168c29a88d31149 0xe6c00b80250aa2 0xf9444543bb83be) (w 0xbf435787070992 0xeec2bc88b703e2 0x16dc27a865d002e 0x17e401282b30332)))) (q (q (q (w 0x136c2f784b70c32 0x21143f380e910b6 0x76c03f847d0736 0xb741a98331066e) (w 0x77c12e83990572 0xeee48b80248333 0x12c44a582a90566 0x1f1c1ee81f1027a)) (q (w 0xda41c885b7116e 0x18bc31584170b26 0xcc419b81990c42 0x216c3f380e906a6) (w 0xe6415c839b108a 0x1fc23e825d03be 0x540d7407f85ba 0xefc03f4015832e))) (q (q (w 0x24409c407f83be 0x25c427a89888273 0x2b1c2f686308333 0x1fc4b785b103be) (w 0x1fc35e896e8573 0xb741be8c5c85bb 0x1fc4b7825d03be 0x20c5fa85ac85bb)) (q (w 0xcac3ee87851622 0x1ccc34f89a30bfe 0x27bc3f185810ada 0x16c4626829d0bea) (w 0x25744b081f112de 0x15440ef839b00fe 0xae416e85590ac2 0x1fe03f896f0d7a))))))) (q (q (q (q (q (q (w 0x1fc041c39d12bd 0x249c47a407f83be 0xae64f4802483bf 0x21bc47c892b058d) (w 0x77a163c07f10b6 0x26920efc07f0122 0xad6144828f056a 0x70c0e281c10d35)) (q (w 0x52c2118514838b 0x1960a3806485bb 0x844159830b0d09 0xacc13283f48663) (w 0x9219bc07f08c2 0x155c1b04353929e 0x2bd4150895486c3 0xfd62f78b7287b7))) (q (q (w 0x9220bc5a70fd5 0xafc01244238926 0x11f63008024857f 0x92249c5e90049) (w 0x155c01244fd8bd6 0x14d62e8860a8a2b 0x922abc9030049 0x177c01245618bca)) (q (w 0xed603f83b48adf 0xb221d7c07f075d 0x174425042c98ba2 0x153e03f854e8943) (w 0x922a5c07f0a95 0x17fc01245798bf2 0x169e03f86128b37 0x183a2edc07f0c29)))) (q (q (q (w 0x1fc30845df80fe 0x17a603f86168bcb 0x92244c4890049 0x1244012448d891a) (w 0x127e2e8849e8923 0x9224cc4990049 0x17441664497892e 0x17ae2fd8024859b)) (q (w 0x25b21d8c07f0761 0x17442ac45ed80fe 0x17e603f88e68ab3 0x25422fdc9d70049) (w 0x1fc51045ff80fe 0x182e51e80248c03 0x1c7a307c07f11c5 0x1744543461180fe))) (q (q (w 0x18562e88a568c27 0x9230bc7770049 0x236c01245438a86 0x186e03f8be88c33) (w 0x1bf230fc07f11c9 0x291c012462980fe 0x18e603f86388cbb 0x1d92342c07f0ecd)) (q (w 0x1fc47a469b80fe 0x1ab603f87688d53 0x92357c75b0049 0x1fc51446fd95ba) (w 0xc0618080248e3f 0x298a399ca4f0049 0x1cf401247498ba2 0x1d6e2e888d28e7b))))) (q (q (q (q (w 0x1c3a3b2c7b30049 0x1744567470f8ba2 0x1da657080248ecf 0x9218cc07f0631) (w 0x1fc4744777963a 0x1e4659980248f0b 0x923d9c07f1551 0x179c01247c99762)) (q (w 0x195e03f86568bcf 0x923eecb650049 0x1fc50c47e9962e 0x20765e380249023) (w 0x92410cbc90049 0x300c01247ed8fda 0x1a363468024904f 0x92417ca350049))) (q (q (w 0x1fc1a5483b965a 0x211e57380248697 0x1d42438c07f13b9 0x1fc5ee475180fe) (w 0x223603f89de90fb 0x14fa44dc07f1281 0x1fc564453f80fe 0x22be03f8aba914f)) (q (w 0x92458c07f1275 0x1fc56948b59786 0x22fe2e889a89177 0x23aa463c9e50049) (w 0x1fc4a648d380fe 0x1cee03f873a91b7 0x92080c07f0201 0xb1401242c18582)))) (q (q (q (w 0x238e03f8a06858b 0x25e210dc5d10435 0x289401248e58ba2 0x67e03f819e91cf) (w 0x922e9c07f0ba5 0x307401248e997b6 0x5a60b4802491d7 0x2d722cec59d0049)) (q (w 0x1fc25748f580fe 0x189e03f8626895f 0x9224dc5d10935 0x2fdc01249039716) (w 0x66e03f819a922f 0x14a2230c07f08c1 0x1fc392452980fe 0x249e5ab80248e4b))) (q (q (w 0x50a0dfc07f037d 0x99c012414380fe 0xc603f803084cf 0x1b4240dc07f1035) (w 0x1fc62046d180fe 0x3fe03f80fe9277 0x1d32192c3250049 0x1fc2e7474d8ba2)) (q (w 0x118e03f84628b9f 0x24b238ec5d10e39 0x24a4012492d80fe 0x25064d080249253) (w 0x924a5c07f1381 0x266c012494d939e 0x25465cb8024929f 0x1a244bc07f112d)))))) (q (q (q (q (q (w 0x26c4012406980fe 0x1e5e3cb802492bb 0x922a6c07f0a99 0xb0c01248ad915a) (w 0x9f613e80248587 0x92449c07f1125 0x1e8c012496193e6 0x217642e80248f47)) (q (w 0x13a22ebc5d10bad 0x19c401244e980fe 0x25b64e980248ce3 0x924b7c9f10049) (w 0x1fc4e6495b92b6 0xde62e8837892e3 0x10a2e8c5d11405 0x13bc012404380fe))) (q (q (w 0x1eae03f87aa89df 0x924bac07f13e9 0x5cc01242b18562 0x1dbe03f876e82e7) (w 0x9203fc07f0945 0x20c401244a38956 0x20c661480248957 0x216a012c3610049)) (q (w 0x6d40be436191f2 0xa3c144800c92f3 0x1b143538bb28513 0x18bc2dd83b8851f) (w 0x6020f2c1e50c62 0x18021dccb0302d6 0x6743e9497d8566 0x21042a084f49313)))) (q (q (q (w 0x20f429285f88a83 0x1e6c0d484db0a82 0x21120d4c7b709f2 0x6a42a0c8410ba2) (w 0x20f431f87d28353 0xe5c54f841f0852 0x20cc26d89ad0c62 0x1edc2db83a70352)) (q (w 0xb2c0d68a66872f 0xe9c42084f511ba 0x6a441987b706de 0xf4c12d41a9872e) (w 0x21043da884484b7 0x18fe08a825b072f 0x6a441a83bf1089 0x16dc38741a98c7e))) (q (q (w 0x6a43cd88dd09f2 0x211463e8ab71082 0x136c2a784591082 0xf64214875a8353) (w 0x1d6e30d87188c7f 0x6a63db89890352 0x1a12175c2eb0789 0x2ff24cdcb390e0a)) (q (w 0x49c053404f809e 0x26863b38844824f 0x21124d2c0871071 0x136c3c284590b96) (w 0x253c3da846a9353 0x208647488210876 0xc9a4d8caff0f35 0x20d41c882eb1556))))) (q (q (q (q (w 0x1eda175c19715c6 0xbae4d882eb1312 0x18e2171c2e3067d 0xa4c5b5432791de) (w 0x18c412883fe9313 0x18c412683530b7a 0x26724d8c9290b7a 0x18c44da824d0ab2)) (q (w 0x27aa4e0c9b10b7a 0x2a141c285591676 0x273e4d889cd9382 0x13924e9c5ef0bc9) (w 0x5c53a81310596 0x1ec0118165127e 0x9dc28d84d1057a 0xbbc0f0833f08ea))) (q (q (w 0xe141b48c4b03b6 0x15cc2e88405072a 0x172412685ab0aea 0xf7425984bb0bde) (w 0x16f44d18a3b0ece 0x2a1412881e3139e 0xe92011c9b11382 0xbbc0118a85070a)) (q (w 0x6b43e540239896 0xe3c23a413190e6 0x2a820b2ca85072a 0x9fc2c241ad9422) (w 0x267c2f241e383e2 0x212c1d886c711aa 0x17242c0885f067a 0x179446b83b084ef)))) (q (q (q (w 0x1ae42a88686857b 0xacc5d189af14e2 0x2a141b4825104ee 0x16f40b28c4b1546) (w 0x28044e685c10ece 0x279c2f782ef0046 0xaf618982bc84ef 0xffc318824d06a5)) (q (w 0x9dc49482770b7a 0x9341288630849b 0x1bc057424d8b7a 0xdc09a42778532) (w 0xcd4006433f90ca 0x69400843ff865e 0x10162058b228023 0x176219bc3371275))) (q (q (w 0x1f1a050c1e70142 0x7bc17e44bb833a 0x1ddc473881c89cb 0x113c13385e68aeb) (w 0x167c42242678aea 0x168c27a85ff08b2 0xfbc1f988390852 0x210417584d907be)) (q (w 0x23a420f82670846 0x1f4a133c7c909b6 0x99c07182eb0e3e 0x99e211851b026e) (w 0x13f420584b714b1 0x31c06684d912da 0x146c03082670fe6 0x336211884111d2))))))))) (q (q (q (q (q (q (q (q (w 0x21c34889390321 0x200c574864f0df6 0x99e07880f70db6 0x16c437e81ad07b9) (w 0x21040d6c5150ef2 0x14b422d82668817 0x20fc424894512ea 0x141417588370fe2)) (q (w 0x1aa449180cd002e 0x206c253897284cf 0xbac424894504ce 0x248c38380cd002e) (w 0x16c430542678d52 0x102c42182670b0b 0x2c82133c833108a 0x1fa417080071686))) (q (q (w 0xf7424686af118e 0x87442287790b1a 0x210c28a81950c32 0x210413383df07ca) (w 0x15aa10ec0cd002e 0xfa2133c40107c6 0x264c42242e188f6 0x1b2c491854f08b2)) (q (w 0xe4441a82810766 0x26b43188af106d2 0x206417585b71556 0x2bc414f89a887d3) (w 0x28042dd86310726 0xe5c0d482eb108a 0x150426d83e90ef6 0x27b21f4c3970352)))) (q (q (q (w 0xe841f4440b8526 0x2114205877a8a83 0x1fca205c83908be 0x5dc415815902ba) (w 0x21143bd8293036a 0xbac3c2845908be 0xfa40d4883909b6 0xe5c1ec83d30a02)) (q (w 0x200c1fd8bfc82ef 0x5341fc802101e2 0xa144cd80690a42 0x1c144a98177107a) (w 0x17e4342869b0f0a 0x1fc441f84db002e 0xe5c21982eb106e 0x5de2a088330fa6))) (q (q (w 0x6a617589a500d1 0x190427481dd0125 0x39c07281a90c9e 0x1e1403488e30a42) (w 0x20dc3f8883f0bf2 0xfa412e84db05d6 0x1e6c2a088330fa6 0x2112049c17709f2)) (q (w 0x1e1420585590ef2 0xbac26d8093107a 0xe5c4d083e9072e 0x3963a186848127) (w 0x281201dc03b0255 0xa2c5f68a3905ce 0xc4c1d841778522 0x18e436683ae8353))))) (q (q (q (q (w 0xa161ce86e283bb 0x15e02b806102f9 0x5f2173c5990d51 0x443614397836e) (w 0x1f540d0879c8023 0x65c02b8474875f 0xfa62bc870c80af 0x56c0ae839102cd)) (q (w 0x1b41cb43fb836e 0x47c1fd893711ba 0xe6c00281110226 0x6dc110899087f7) (w 0xe6c00281110242 0x13a649b85028817 0x1ac033839d054d 0x102c63584e902f6))) (q (q (w 0x1408881b70242 0xffa205c9370736 0x6dc20581351392 0xfec1cd80050222) (w 0x1ac0c0440b926e 0x2edc1354503836e 0x18e4377869f08aa 0x10741ef83ed0d52)) (q (w 0x1b42378a3707ba 0xa344af8af50302 0x140c00685650446 0x6dc08983c504f2) (w 0x36c08d811d07f6 0x14088840b01ba 0x102e1c889370736 0x10763e982eb0bd9)))) (q (q (q (w 0x140e49d889b0fc9 0x24ec37784550fb5 0x140c2be83df0d52 0x2bd451b839b083a) (w 0x15061e2827912be 0xf14111828d042e 0x4dc0db83350aca 0x150408e8182842f)) (q (w 0x4dc0db82a716a2 0x38c10b8005040a 0x4740b341838736 0xf141ce8182840b) (w 0x56c1c881b7040a 0x14088840b02ba 0x1d2445a41838736 0x140c237844707ba))) (q (q (w 0x4d45d280dd001a 0x9e402a81830d2e 0x107410283c516a2 0x6dc09b895f15ea) (w 0x44c0308217073a 0x5740ad80e30722 0x1408883fb0816 0x2920c1c9370736)) (q (w 0x59a102c121077a 0x8141e1800d01b6 0x15402c81b70306 0x5740ad8391042e) (w 0xe6c00281110816 0x245202cc93701c6 0xa744c841838b2e 0x612102c1b7066a)))))) (q (q (q (q (q (w 0x1145d288dd00da 0x11649b80db000a 0x36c02283d300ed 0x31ac1508297001a) (w 0x11649b84e9036e 0x5ec030805f16d9 0x11408e83ff00d6 0x6dc02c820509d2)) (q (w 0xe6c00281130222 0x113c0b34045926e 0xe6417f87f712fa 0xe6c3f981cf0612) (w 0x38c08481b7076e 0x266202cc11d008a 0x20940c2807504b2 0x44c0148865071a))) (q (q (w 0x4740db839b00b2 0xa61de89370242 0xf7202cc9370b8d 0x24dc46e4061926e) (w 0x1b649b84d280d7 0x27da03bc93711f5 0x24dc4764113926e 0x3e49b800e8243)) (q (w 0x22006c9370019 0x24dc53f4009926e 0x85e49b84f4840b 0x1cf212cc9370f69) (w 0x24dc549428d926e 0xbfe49b8768854f 0x2dda1dec9370f21 0x24dc0b443dd926e)))) (q (q (q (w 0xfee49b867e82d3 0x1a82195c9370655 0x24dc125440b926e 0x72649b81c88497) (w 0x253220ec93710c9 0x24dc48f446f926e 0x13a649b885c89a7 0x283a27ac9371409)) (q (w 0x24dc2514503926e 0x5ce49b81728947 0x31b2144c9370511 0x24dc4104541926e) (w 0x166649b89428b2f 0xffa19fc937067d 0x24dc0d643ff926e 0x5de49b8176835b))) (q (q (w 0x129405e88130909 0x2341f2814305ce 0x2f62f6871f0096 0x189a242c4db0ce1) (w 0x5640bf42f585ea 0x17061ce88608b3f 0x5dc04e840508d9 0x1fbc149826f04e2)) (q (w 0x1af2138c5b10136 0x11b60d4840586d2 0x16041b48a910579 0x171e2d885c90d7a) (w 0x171c13789a706a5 0x21fc23686c50e7e 0x16c41ce886104e2 0xf2c1e683a1109a))))) (q (q (q (q (w 0x9bc0d385c084df 0x21d43b7866284df 0x9c640f83c9078e 0x1de4251426f84de) (w 0x9bc3ec43538a2a 0x11642e6878084df 0x21d422b88c10102 0xf241e386ad0dda)) (q (w 0x1ab21e5c5810fb2 0xf1c1e5856b0e5e 0xf2e1378879079a 0x1f62251c58113a5) (w 0xf241e388750cc6 0xf342b887310dde 0xf2c40f81f1078e 0x15d2137c26f10f2))) (q (q (w 0x9bc43d43c78a2a 0x5ce0b9830084df 0x15e43388a3f042d 0xf261b78c128603) (w 0x20dc3ec83a304e1 0x44c28d426f84de 0x193c05a42718852 0x21c0a58190816b)) (q (w 0xf2e19585ca8297 0x15f21e6c4b70c65 0x1b9406581130b1a 0x72a065ca2307e6) (w 0x122c55c4113892e 0x2f3402588c88917 0x1ac42aa8a7505fa 0x28ba25bc26f11de)))) (q (q (q (w 0x15ae13785230a42 0x145449384a30925 0xbe417d82a903d2 0x2cc2251c65311aa) (w 0x44a2b8c06109d2 0x3172089c4d50dca 0xbfc2d8863106ae 0x654546820306ea)) (q (w 0xfcc100896109d2 0x80628a80050dca 0x2e1c5cd81f907b9 0x17a20fcc5771226) (w 0x23541a688bd067a 0x153c390871b0cb2 0x2a45d08a3706d2 0x2e1a054ca8d0456))) (q (q (w 0x2a2101c3d30dba 0x894095819704ea 0xe742c782270446 0x16041018b9b07ba) (w 0x30c2f781f9124e 0x136446382a9057e 0x125c45682c10ace 0x44c0e5825b09b6)) (q (w 0x10ec21f842d0c16 0xf4c54685b70e66 0x80428a85430ae2 0x30e4868a668153) (w 0x70417a883f095d 0x18e429f809104d6 0x44e13786ad0caa 0x9bc04780890c81))))))) (q (q (q (q (q (q (w 0x77c0288abc811f 0x23c13687e704de 0x1f3c05b82d315d6 0x22f448682fb05ee) (w 0x22ac4068845138a 0x195434286531116 0x23e1d380c30d5a 0x189c0458263096d)) (q (w 0x2de07c85ed0c72 0x12c0a3801d14f5 0x17b438f82e709be 0x72e137847b1336) (w 0x202a0fcc3951875 0x80e0e081c71856 0x18ea111c5eb09f9 0x2af41a8422589c2))) (q (q (w 0x17e44a3845d0296 0x89e13786a90f0a 0x115c322845d1515 0x17b437780f508a6) (w 0x134a12dc26f0d52 0x24f40c74275806a 0x2cbc28442c185f2 0xbc1f9819485eb)) (q (w 0x89c2f6402f8402 0x20343f38955034e 0x21bc42284db1156 0x1f9a100c95f114a) (w 0x21ba17fc78f034a 0x1bbc467433d98aa 0x6743f343d3968e 0xd8453343dd8f8e)))) (q (q (q (w 0xd840cf443f90de 0x115e3f3839d10de 0x66c44c898b1219 0x1ad44a386c50aaa) (w 0x21bc49583c90d76 0x4dc22b87a9073a 0x1f1c3f380cf018e 0x58442d82b302b2)) (q (w 0x9845c043c9908a 0x1aa416388af128e 0xd843e3885b0fce 0x4dc22bc86f1256) (w 0x257c0ac839b02c2 0x2b545c044d38746 0x251c15782450422 0x2044457843f058e))) (q (q (w 0x22ac40686a90e3e 0xd843e3885b0fce 0xabe137886f1256 0x2cac18a898b1179) (w 0x2264320864903da 0x2e042aa80f5009a 0x1f443d483dd0e3e 0x251c329837306e2)) (q (w 0x1aa4342881108c2 0x22ac40680b10566 0x1f9c06780c7026e 0x5643e3816110b6) (w 0x9bc2698845116e 0xb1e06382b882c3 0x16a4043808d0169 0x155433d87051116))))) (q (q (q (q (w 0x2c4163889901f2 0x1f9c09b8505101a 0x9bc0b084d3108a 0x2d41938190816b) (w 0x5641ee87e7026e 0x5861d183c8816b 0x222a05ac7a30169 0xdc64af82c783be)) (q (w 0x1f9c09b80b502c2 0x146c05ac15907ba 0x1e121b9c49902c3 0x1f141e4c0ff089a) (w 0x22643d480eb0bda 0x3440b0443f834e 0x1136047843481a3 0x255424cc0f90bd9))) (q (q (w 0x2d0415744d38fce 0x211462a84d2855f 0x21bc1d0895f073e 0x146a269c8990732) (w 0x134e05a84d3092a 0x211419383c91215 0x3ac0d0886f0736 0x222c3d4843f0f8a)) (q (w 0x195a075c8990fce 0x7d422d83e503e6 0x19343278693013e 0x17b40a4808d0792) (w 0x1aa4377853f0e3e 0x2554041443f84de 0x15c61b4834c8a13 0x20a419082cf1869)))) (q (q (q (w 0x1b4426d8be309c2 0x7bc4e289c30d66 0x142449d839d12be 0x694437878f0786) (w 0x1f1c106843f034e 0x194c184853305fa 0x1aa43428601128e 0x2d4455880d0162)) (q (w 0xbbc07581151116 0xdcc269885b0566 0x9bc3f3889901f2 0x18fc24780608643) (w 0xcbc61a45098a36 0x20941414533866a 0x6d40208c6304f2 0x25c4aa81a3095e))) (q (q (w 0x2034005800712be 0x21bc08187e71156 0x25e2141c26f0736 0x1844aa81a300e2) (w 0xe8c247895f0506 0x18e415780d701a6 0xe6c081886f034e 0x2c40758321108a)) (q (w 0x1f9c1b984d3016a 0x12540b040b581a2 0x77c04140b5816a 0x34e147872481a3) (w 0x216c1ac82b30581 0x1f9c4aa893a81d7 0x5861d183708207 0x1f9c1cd886f034e)))))) (q (q (q (q (q (w 0xaa423983ba8347 0x136c42d834f1612 0x209c3388a6b06d2 0x19e435b88f30af2) (w 0x192a141c67b0e0a 0xb4c10584730a22 0xaa41d883b50776 0x2f3448c886f0486)) (q (w 0x2e241848339186a 0x22ac406895d0d1a 0x1b1433d865301f2 0x136c3e285550cee) (w 0x19dc38c82830a96 0xa0e44c88a50aaa 0x21bc1ce810312bd 0x2d40588283034e))) (q (q (w 0x68c422889901f2 0xe442b242838fce 0x1f1c1c88b8c851f 0x11f417642d38ea2) (w 0xa3c2818c35057e 0x1f1c0db80d705a6 0x22941418be30ea2 0x22640d18845016a)) (q (w 0x31c12942bf8fce 0xf0c1c6898d078a 0x35c00382bf03b6 0x2f8c3a887c7036e) (w 0x211405a88a50506 0x31e3f388990346 0x169c2a582d50ad5 0x19dc1fc88d50e32)))) (q (q (q (w 0x14f430789190cf6 0x6120edc0f90aaa 0x76c0d2878f00de 0xc2419a85330a06) (w 0x22f445581b7018e 0x2f8c3a887c701ae 0x211405a88a50506 0x31e3f388990346)) (q (w 0x21bc48681a703b5 0x94e45e88451156 0x1ea40d0831703b5 0x22f45f18253018e) (w 0x229445588990506 0x68c42287e7016a 0xb54200856a818f 0x1c642d385db0a96))) (q (q (w 0xb0433d867711aa 0x216a0edc18f0c1e 0xaa42ab82db069e 0x17bc20084fd0ad6) (w 0x1c642d385db0a9e 0x19ec33b86b711aa 0x22ac00580070cf2 0x229445e80c7092e)) (q (w 0x1f42324253816a 0x1b4c55e86f70296 0xa0e137852106a2 0x153c141852d1115) (w 0x10cc45288ab101a 0x1ac12981910eb6 0x1ea424b80e309aa 0x229445e81db01d2))))) (q (q (q (q (w 0x21143f388ab016a 0x1aa129c0c70346 0x6dc26a83b9088a 0x18c43d48399020a) (w 0x94c48683170722 0x2d400585f911e6 0x22f40638497108a 0x1c458142538346)) (q (w 0x135403581a50f1e 0x1ea40638497020a 0x1f9c0ce87c70342 0x140a15fc253032e) (w 0x1e3c3e382bf051e 0x6940ce886f0f52 0x1f9c12981a70342 0xafe08284d484a7))) (q (q (w 0x125c12984db1196 0x3241dd4253818e 0x31c24b84db09aa 0x67c43740c984a6) (w 0x1f1c41383690722 0xafa169c0e9111a 0x32416987a909f2 0x2114063849704a6)) (q (w 0x1f9c05a88a50346 0x32624b896a818f 0xa0d1c26f0c8d 0x9bc326400384de) (w 0xafe137864e84a7 0x1c4a169c26f0ea9 0x9bc40142d584de 0xc8613786da85db)))) (q (q (q (w 0x19021b8c26f0d11 0x9bc322437384de 0xba613782e8876b 0x2ba2200c26f15d9) (w 0x9bc36a443384de 0x123e1378abc888b 0x270a24bc26f1309 0x9bc5ea44d384de)) (q (w 0x140e137852689fb 0xada240c26f0901 0x9bc4c342b784de 0x12be13784ae8a23) (w 0x27a1afc26f06bd 0x9bc018409f84de 0x149e137854c8063 0x25c2299c26f1125))) (q (q (w 0x9bc1a8453d84de 0x2f613780bc86a3 0xe844af827b03c5 0x13e427d89030aa2) (w 0x2114188830b0f52 0x18842c9839f116e 0x1b3439583b10612 0x1d642a587210e32)) (q (w 0x1f1c47989d910de 0xda41c3820906fa 0x15e4306880d1156 0x152a0f1c505104e) (w 0x19bc38c811702de 0x67c3e8867b0cee 0x45e0d3831101d2 0x1ea40b7ca4300d5)))))))) (q (q (q (q (q (q (q (w 0x4dc0af87c7022e 0x136c1cc886f103a 0x108c1cf88450f92 0x294c37341178fce) (w 0x45e05a8423022e 0x67e26b80a907ed 0x19c443781010899 0xe6419e819f07da)) (q (w 0xfa4226419f89ae 0x67c017839f07de 0xe6419e886f09ae 0x1eac2258190833f) (w 0x1f9c0a58373028e 0x17e422e894706a2 0x22ac00988170d52 0x136c0f188bd101a))) (q (q (w 0xcf408b88a5033e 0x802137c88b0732 0x136c0f181010742 0xcf408b88a5033e) (w 0x2a4137888b0732 0xcf429f87e6822f 0x257c08b80e30732 0x11208bc88b0742)) (q (w 0x138c2fe40458016 0xc60ce8030833f 0xecc0f1c34704d1 0x1b3434f81910403) (w 0x9be4678639128e 0x7cc26f84dd05a9 0x1ab4376865711c2 0x84a1a3c61b0e32)))) (q (q (q (w 0x189c22e82db0492 0x25d430f88d30556 0xdcc1764213834e 0xaae01b84ca8493) (w 0xb6e1fc84390b89 0xc4c2d385d505f1 0xf9447f851085f3 0x2d0422b437d8dd6)) (q (w 0x192424787e68743 0x2034455885b06d6 0xd34028834e8767 0x35c01b86e687d3) (w 0x4be0da812f0266 0x113640882f30e3d 0x115e18880e901d5 0x13ee1ac88bb10b5))) (q (q (w 0x12403e812f0f1d 0x18c071848f09f2 0x20340c88555031e 0x24343248049864e) (w 0x20344558309061e 0x115c3d4835905de 0xe9c1b0836d06d6 0x122187c85b09f6)) (q (w 0x22ac406864906b2 0x21c034404986c2 0x2034075848f1116 0x30d447588a510b6) (w 0x192402483330676 0x1261b088ab101a 0x1243d48457104d 0x1192024c36910de))))) (q (q (q (q (w 0xdcc37a807d010e 0x1484291835106e2 0x223c18b87a080fb 0xdc628a87e8864f) (w 0x612288c29316c1 0x13d2290c06f072a 0x148e51c855d0c0e 0x1a0a2a5cbab049d)) (q (w 0x1aa2271c3e509c6 0x2112201c3e50806 0x3a4160454d98de 0x6a2160c2b3062e) (w 0x2bc218bc9af1222 0xe4c0f2454f806a 0x114c21b865683cb 0x10de35486ef08b6))) (q (q (w 0x11e2229c29f1241 0x212a23cc191011a 0xf022aec867029a 0xa0c23c413b8276) (w 0x19a2141c71f0322 0x139c2fc4479876a 0x139c176456b85da 0x251c0a5848f044e)) (q (w 0x16cc03042ed8d52 0x116c22e82828aef 0xa0e3548711128e 0xdac1b6820b050d) (w 0x82e0d487cf120a 0xb92143c1df12bd 0x1f522e0c109006e 0x6843f545c59892)))) (q (q (q (w 0x26ac44b45c78f5a 0xbac0d085c7082e 0x171e3ca83910736 0x1f9a2e4c6530d09) (w 0x2e443ca8a1d002a 0x2e444d985c70342 0x65c2e381af0f2a 0x13c420940158342)) (q (w 0x61406f8047096a 0xe3403782950302 0x6bc3ca801503c2 0x560cb81a10b8e) (w 0x1e541c886bd0f51 0x157c3244015802a 0x8b411785d906e6 0x2c04023c1c30566))) (q (q (w 0x8b4117849681bf 0x18e432c834f115e 0xa5622281d2835f 0xd3e05484cf0329) (w 0x24ea209c515143d 0x24ea24bc3370ee2 0xa3c00a44cf891e 0x1c44838808851f)) (q (w 0x29405683ff083a 0x374092811d104a 0x3a08ec3c502ce 0x25a092c0d70a42) (w 0x158c462818100ce 0x4940b3811d0252 0xe441ce83c5065e 0x4760cb8015051e)))))) (q (q (q (q (q (w 0x75c0c281290ac5 0xa445f412580de 0x242ba86e70c5e 0xa3c1cd83ff1756) (w 0xe441e2832f0672 0x2092014c015032e 0x4960eb8037024a 0x1bc092815d0301)) (q (w 0xe441e280150052 0x35c2cf4029832e 0x65c00a83910052 0x284a014c399023a) (w 0x28c581411d8212 0x19c0c240a3925e 0x36c08e80a303b2 0x65c00a8415065e))) (q (q (w 0x2d3a014c3910052 0x12ea051c6ff033a 0x542b280a302ca 0x5943f341258052) (w 0x542b280a3024a 0x4a61db81258052 0xb7a0ebc38f0249 0x2fc09a82c501b2)) (q (w 0x1ac4ac87e6817f 0xe6401f839b017e 0xa40cb8b4f0536 0x5409481d7024a) (w 0x31a4563855881b3 0xe7406c87e70253 0x12ec0eb8b4f0732 0xe6409440d98052)))) (q (q (q (w 0xa405180d9073a 0xa1209ac125071e 0x2fa0ecc5b70a2a 0xfc19a895900d6) (w 0xa841cc81d70146 0x65c092813501b2 0x28e01480150736 0x65c150838b0789)) (q (w 0x28e00a80a3065e 0xf7205fc4f91711 0x133a014c0290146 0x7ac0f7864909a6) (w 0x9a4135822f045a 0x1dd43be86390d3e 0x2e9a051c1a50f12 0x79c05885d9059a))) (q (q (w 0x1944324872906e6 0x8ec0f581ef09fa 0x9a4135822f045a 0x18e4342869f0e86) (w 0x1f843e687d50fca 0xb3c175889b0146 0x28c57a895e8147 0x36c1cd895f0732)) (q (w 0x6ac1c483c504f2 0x65c00a832f0052 0xec00440a3873a 0x4201dc109083a) (w 0x6ac00a8105008a 0xe6460240458052 0x4ac11083c48163 0x2e5403640d9866a))))) (q (q (q (q (w 0x36400780750b32 0x2c40228011019e 0x65c0bf818500aa 0x28c01481ab002a) (w 0x11601481ab0722 0x6ac0ae81590021 0xe5c4df851c80ab 0x65c1c6803b00aa)) (q (w 0x28c01481ab002a 0x1d8c030406d808a 0x1ac096803d004e 0x154084803b00ea) (w 0x114036817f030a 0xa40d58015032e 0x6943c5403b8146 0xf614e8297171e))) (q (q (w 0x46004800d0021 0x42022c3ed00c1 0xe440b283c5066a 0x28c01e81ab032e) (w 0x6ac00a803b01ae 0x9c34b40118052 0xbfa00ac13309ae 0x292008c0290022)) (q (w 0x1aa013c0ad0886 0x23a46278ab50556 0x13bc3e48011032e 0x15f42ac8a608053) (w 0x145c016802b000a 0x2540af80291512 0x11d40358071014e 0x2ad46278037032e)))) (q (q (q (w 0x170c56d40298022 0x2a2428b84470052 0x1c405380af09f2 0xdc0cb847500d6) (w 0x27540088ab5189e 0xa60088c4f00d6 0x60410f82510011 0xfbc4bf403b815e)) (q (w 0x1c403780610012 0x1562b180a6807b 0x4b409980dd007a 0x42401b80290b82) (w 0x65c6278475156a 0xdc02a40298022 0x313c0088ab5032e 0x4462740558022))) (q (q (w 0x4b406e803c80db 0x2ad401b85c10266 0x65c02a806d0212 0xf600884750022) (w 0xc8c08e82e30309 0x9dc14f800901b6 0xdc05784f90212 0x11d40358071032e)) (q (w 0x156008803d156a 0xc1c12085611519 0x5ac1dc803b04a2 0xac0038005073e) (w 0x29c04a80af03aa 0x2ad423a8071032e 0xee03d889a8057 0xbac01d80a91141))))))) (q (q (q (w 0x2a2410d80550056 0x2bc13c81090052 0xdc053809512be 0x11d40358071032e) (w 0x313c01e8011156a 0x4455a40298022 0xac01b8c4e8057 0x132c2d6402b8022)) (q (w 0x4cc10f824b0882 0xf5c03080270b82 0x42409680dd0ac6 0xa423a8c4f0056) (w 0x9e0cb8011156a 0x9c279832b0679 0x440148ab5189e 0x11d424a8a08804f))) (w 0x57428e40298022 0x11d401380291202 0x2b8022 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,126456119214201),(1,1805962143481282566),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,14429986849),(10,576945348234175100076168495248),(11,14362787926),(17,132505849405495),(18,136904701288562),(19,14429511713),(20,120410952851489),(21,120410953302049),(23,127008022519922),(24,3689758674745876013085),(25,69521204589650608743833750),(26,1974453),(33,18438295717155610491609113),(34,1040449725651321031),(35,503637012683250568798615480422418822086662),(36,22747295617144129538958239507346587258740269121567),(39,104576326557677773400432651),(43,914336287405727777),(44,132506319429812),(48,14228750536),(49,14362820694),(50,856757880895007686586643243027),(52,409860003831472142),(53,119311441690777),(54,14429650977),(57,7564029863616033464461),(59,968386083359498375),(62,16617236436734158570917707665446658054),(63,8080196385067437056042),(65,1581102),(71,74962256289190363632361504),(73,119309226369078),(76,19647221536770239666315286),(77,1121528814205984944),(78,14027432106),(79,1837523629521952844),(80,8195009662498524279108251458830375),(84,127008022642802),(89,74960485185570016082788383),(90,16107921555),(91,2312410116030310727779912348074015),(93,16174768301),(94,2312449737668424247267662166745110),(95,136903627546777),(96,2332724718724998253256490438705158),(97,74962256118053577792389152),(99,131951261270042),(100,64986330538815023928729714),(101,596756922371597863262438375559),(102,986406528108871734),(104,869238160939540506),(105,284745856257174233466464870422),(106,12281446446),(111,4125794401421121043079227024865435404541706246),(112,1558295503815794717),(114,371),(117,4868318102952822942996223997763606),(118,117659959230487),(121,11437373171306787553299),(127,48384350666774),(128,1117024664419754118),(129,131944549662742),(134,1080982120351064202),(135,3408064),(137,55009039670789640770813983),(139,131955825270898),(140,7932964726946336424000),(144,9150666051479267770566),(147,537328847096122236276697055372),(148,72844901912759059409608819),(151,594276507640350690316332966026),(152,1116998271174115361),(156,86441553765684210439544854),(157,826980519606345118983334879246),(159,6775032974612055878588697816588305),(160,123324084731801904936812594),(161,463919145969901590),(165,10551947481160811274251),(167,14698373259),(168,16174940336),(170,75264635322574959376261330),(176,1080964518030598170),(179,65893393982526506971332754),(180,69823546729544850863652978),(183,986407629835878553),(184,136903225057464),(185,75264524642106118937886834),(187,9187564043225642967215),(188,5903665253401217884300),(193,9187564034427402395801),(195,8006846298075407032460),(199,1288047087694594070),(200,1288047087694594062),(201,1288047087694561294),(202,127006881923186),(204,75264487744112172197150889),(205,11806208973589243486237),(207,3800421135785612533785),(209,1787947744971800582),(212,11806461178467179749408),(213,10470162465),(214,132506655088754),(215,247606143921333798935885725702),(216,856755455849084218238610710554),(217,136905372663886),(223,7870367244415686452791706793541649),(226,247723820377620494),(228,98967590600871),(229,2332729671694228797331117286088726),(230,98416089710726),(231,124804368777350),(233,14905419600110310195234),(236,1040444226817851506),(237,164715609117140443418213485426012663791638),(238,35738154893360),(239,355810211233259546),(241,91276150149420264703877134),(242,132504574402717),(243,23757373539),(249,1504253408134668358),(250,10847144907794660253702),(251,10847144912192706764806),(252,8707655931444491165841),(254,8892371075658583056529),(256,6491118808599484406086204083363854),(257,1612415116274950179),(258,136905037021384),(259,827018904071132626927080562719),(260,131954080440488),(261,3568541202006483504497666045155234643089555472),(263,8707773033831969702026),(265,2454424128409444459684472581013535),(266,1612345298024603689),(267,136903762043084),(270,542273958972736937284570701847),(273,1121513419297931378),(274,1585333595127021600),(275,2028466292051599846406918072688663),(280,1342097980676988938),(281,1819486138248028170),(285,15503081502),(286,124259512213643),(292,247613398103517339262421909510),(293,98967926169768),(294,16174653495),(295,124258371403944),(297,1823976541990764550),(300,16175014092),(301,138849496507191171376971297960972481839114),(307,13208332681419567013961),(311,475388622307086762605864542222),(312,8080642289818521518218),(313,136905372434613),(314,16175087834),(315,72845455256526777952116872),(318,14295728242),(321,19109680905698101652654307808546906138),(322,129757540262060),(323,783669768019501082),(324,810745251450986635),(326,1121516718302879858),(330,2028369720335754596056372753874959),(337,7084382987553988771984),(338,75264192533143952200892568),(339,136903761952921),(343,8855301948774091218962),(344,1040449172807925874),(346,7084360469555918807073),(347,34456525915544701768908806),(348,1035946121862733938),(350,36574286156377732552253472),(351,1841990940500246534),(352,299616248301339463385859964953),(353,1098998718152204402),(355,1080889751239909402),(356,819754100241612915),(357,1116998272919207993),(361,1012721393541430119660534218762),(362,30226576990133590396829724),(365,2028471242300673572443619741220870),(366,12765556771658379026443),(368,6937391256114866212516770131591240),(370,7969808679346279465096),(371,47834259308566),(372,1012735900393213761052850970642),(373,12214255649),(374,164713282785576419195440857789105092943895),(376,1121528812594897041),(378,1040449724912812182),(380,7626953570371634206016490975977494),(384,136905372655730),(386,972895730301067431),(391,4868318102952822983529721699237919),(395,299616248522722925113529073690),(396,11806208973589042167833),(399,1116976274834137118),(400,1837523629186318408),(401,55315034689386229911437448),(402,9187564043223428407410),(403,1116976275706552375),(405,132505379938449),(408,52174531559270023069093006316749070382),(411,34758794277445106609111062),(414,16107700257),(415,534848433988481306033139097735),(417,6491138615640113003696900110884896),(419,16617175579601525328585055278362517532),(421,50033148035101),(423,1040449725583900786),(424,1747451637243011144),(425,1085494518487900274),(428,1080983769818849307),(429,11437499272096353927190),(431,2028436574538595664740951072702495),(432,1080969476168712253),(440,8523341620242357043314),(441,1751918947952836614),(442,136904365752434),(444,950359589014364275),(446,3813583975953095399874167421898407295639011343),(464,1080969476168712239),(471,102264782405665),(472,1441187618913452064),(473,4868238838218310382446490882859018),(474,1769933346462318598),(477,136903291977842),(478,986400482003206258),(479,16712081601),(480,66526628151328),(481,869295894763380881),(483,8523382168582190710898),(484,3247018813573319278607),(485,1085497266796888209),(486,129756936446140),(488,9150670557827942711496),(489,7083910055710064762911),(491,118210990121095),(493,106114750734351),(500,1414163272303001611),(501,12027736550504451858438),(504,1116998272918601785),(506,16174776437),(509,1121528814205804689),(510,108816532174561988472799270),(512,14942272545964605792262),(513,463918595677175822),(514,1974333),(515,14698127499),(517,9187564034978970435768),(518,9187559539076192723097),(521,8560329681782390980722),(523,136349643120670),(528,131955624083656),(529,120410953375858),(530,981890282352779328),(531,1486237360156401674),(537,15089702383366206349318),(538,1531950),(539,43435876941838),(542,1666466566462398514),(543,136127403725285994049282505562781470867474),(546,14942074387581001416719),(550,18136064266755552825303066),(551,1017933926738837618),(552,127008761258150),(553,1085494517749325969),(554,1504246261309030414),(555,4868318102952822983528620644098073),(560,517946396431958042),(561,19647258389713345988214801),(563,72845344589573134576918664),(564,16107872465),(566,11807001641209125330976),(567,1121515066552057970),(568,1085494518957547689),(570,12886179873),(572,212942008510136900825406062598),(574,16443154546),(576,299616249814134615263167111197),(577,12470404365078758055954),(578,16711041113),(580,118211795902578),(581,64987621918987124745617555),(582,120410819158130),(583,14351814606019314769930),(584,117112149532786),(585,134155586650226),(587,56219293610941029929926678),(588,391843406298734606),(589,69521278381151396816289907),(590,35737819283481),(591,963886882650996851),(592,981901281160478835),(593,127247965455200005283831830),(597,129754990026866),(599,8782530966035846037480816169443342),(603,71946777681972486200700469567958466566),(610,1540279456911474758),(611,1540279456911474710),(612,1540279456911376406),(617,14351832620417824284678),(625,31133049944347491539558414),(626,11437229051170372370439),(628,127008157302898),(630,1499182),(634,9187564043223227007144),(637,72543592795026644483366943),(639,1851565),(641,1837523629790265373),(643,972895730301067417),(644,8080637784566539640947),(646,111829881506892948152139803),(647,1581229),(648,132506721837201),(649,1558296054712582170),(650,15504007282),(657,5050916748231637524401333480923281),(659,8276094658303894024842268803063837),(660,3357573164031870754841),(662,1585333594590093344),(663,12322888959833657434129),(664,1085470326144606353),(665,30225543778783187941187601),(666,1117027411990839411),(667,1504245711217238030),(668,10551947470165694996494),(669,86441406191725022686732313),(670,3568255355512842314900971159197495528282857478),(671,355810211233259542),(672,48362825755862776908226697),(673,124259244089458),(674,819734300642762767),(675,136353804386393),(676,10469515297),(677,111062755410088),(678,1080966177365057587),(679,1085467577298518070),(681,23757471843),(682,10551929453568162258970),(683,842271545871089778),(684,15436898419),(686,8043645209524696244251),(688,124808731189362),(690,869298093518168209),(691,124258908258418),(693,117270269065095413030780960),(695,134705409843314),(696,1414234190802993194),(698,8338914727845095194738),(699,132507057684680),(700,16712114290),(703,65289410557456870878118033),(705,119859653066785),(706,16712081522),(707,1621353597059530792),(708,72845455256526777952116878),(715,120410953359474),(716,64987289796530653948436616),(717,16443416690),(718,9187559539073642471538),(720,117657945448526),(723,1693419988130136120),(724,131956831084615),(727,12618608874393092939858),(735,1116971880478400527),(738,102265050841121),(740,311),(743,63779392602162),(745,463901001343385614),(747,1666451723256750181),(749,1693419987324829752),(751,1693419988130267224),(752,10551893420373029634070),(753,134154446012616),(757,136905641074802),(758,17594266599438),(762,16174940329),(763,112443752355270242096021554),(764,6174736416),(765,120410818691186),(768,30790016974870),(772,596758433233301074223644999712),(773,16712040562),(776,396364600662482975),(777,136355281272947),(778,8043753311868605218931),(779,9187564043225643262066),(780,127558852591730),(781,413),(782,9187577559522083528914),(783,66528238829624),(787,35737886392352),(788,113652309244507546731610184),(794,864786790261981206),(795,1085494517279621265),(796,432),(798,544983937785987104),(799,120410886217843),(801,56826413324833400894414988),(804,14315123789751604543522),(808,15089887040847405711394),(809,3449143),(810,3481903),(811,6174670880),(812,3547451),(813,9187564030578843320350),(814,968391028410359922),(815,1116941091468476446),(816,837768498281513018),(817,12322780866295170981919),(818,1121514518004048022),(819,11437526291494759424041),(822,14697455643),(824,16711876722),(826,86743637538542289527496718),(827,3383583),(832,119311374590104),(834,420),(837,67133518578307852587661242631723483170),(844,103908211294240),(845,416),(846,8892312527214696603738),(847,3547439),(849,1044962120432017577),(850,86441406191729420733243409),(851,3383607),(852,428),(853,4464634540574997348384),(854,424),(855,124259109585010),(856,3547447),(858,3383611),(862,1974460),(864,86441553765684210439553055),(868,126454038577185),(870,3547457),(871,3187015),(872,986372986695770134),(875,3318091),(876,8560329705972183736494),(879,10551749296938616569873),(882,1040450275608019079),(883,131951194357894),(886,3481935),(887,3514703),(894,15839436914),(897,3383639),(898,3449175),(899,3514711),(901,846816881224440323224990384150),(903,136355281313907),(904,3514715),(907,1116991675178483832),(910,1103501769634365555),(911,17594266632214),(913,75264524664630714949877934),(914,11806208973589243494429),(915,9150620994039631102016),(918,3449191),(919,3481959),(923,132505581273289),(925,292764765259038737),(928,3416435),(929,3449203),(930,136904835801293),(932,8523377665534265466995),(933,64473683330876377718920003313610309666),(934,9187460449436949430387),(939,16926990787607296603275286),(942,7084342435913606955041),(943,132502963167313),(944,1121528813937164464),(946,9003029041347177382002),(947,136355616759923),(949,65289927079803932852248712),(950,1085497268072161425),(952,102258474082319),(956,132506319544525),(962,5906235424),(971,8080511648040630501465),(972,129757540466897),(977,127003996086386),(978,12885540897),(979,75264524642103368145567896),(985,63779392733266),(988,981886983817388059),(991,720662261975318555),(996,986407080079450226),(999,544971292731113504),(1006,136905036890226),(1009,16174882992),(1014,124257364779122),(1015,1121528814205984976),(1017,819735405792378934),(1019,837749804301860922),(1021,864771402066083904),(1023,98967590600782),(1024,515041091276016255618669183112),(1027,960678044181140015910979174434),(1031,12618090910408166268998),(1032,32989308665882),(1037,1585333595462623264),(1038,120410952908914),(1041,120410953392282),(1043,16711647346),(1044,1121523315305357481),(1046,6752269527285920596103),(1047,1121520564311597170),(1048,1121515066619011186),(1053,136904701296754),(1059,127007150391410),(1064,1117010367815032890),(1067,569517102317698549896393785358),(1077,864790096045736000),(1080,3394610784961363705887),(1083,19647258394216945615552526),(1086,206716307021912),(1088,124807254859944),(1091,14362001441),(1096,864791192133902366),(1098,4381495708741934918596408827347078),(1101,463901001410535438),(1102,119859250315291),(1104,126456722931745),(1107,50032946708506),(1110,1017931725836279922),(1111,32989308600346),(1112,2398328957001978265617),(1117,517946946456313882),(1119,9150688560678224183411),(1120,1504246261309063238),(1121,14206428078128464511811598),(1122,981886983751221391),(1123,134155922456690),(1126,10551947470165694996502),(1127,3506368),(1128,2941215),(1129,66527433523256),(1130,3449209),(1132,864794492884058145),(1133,6862891382802493988886),(1135,136352327729185),(1136,1585315452715278367),(1137,409860003831472150),(1138,69521278376613707965841523),(1140,120410953302130),(1143,3547423),(1144,13097638680886774136866),(1146,1585317101915709472),(1147,1116998272918429726),(1148,1080969474154668091),(1150,64473845642157266535594521106070208546),(1151,12618090908207934595091),(1152,864771402066083873),(1154,11437526296992653131814),(1156,126457864577158),(1158,1117024661869609017),(1159,75263602214811197378969750),(1161,16175136976),(1162,1121523864993988761),(1163,1121515067424546930),(1164,26296202859679909463449626),(1165,103914385440826),(1166,12952387614),(1169,3514721),(1170,2892097),(1171,127558852329586),(1174,3246987262537337356302),(1176,8892168412026620747834),(1177,136905372303390),(1178,195611453197918226425913270294),(1181,17044175241230),(1184,136899600736370),(1186,1117010367546597430),(1187,3514655),(1188,1121530462063755417),(1189,6715263409007521685530),(1191,120411020517490),(1192,12147990642),(1193,3416411),(1194,16106512399),(1195,105565598990369),(1196,132504909906065),(1197,986406529921056882),(1198,136903694557298),(1199,1425454),(1201,23878056036510077672480790),(1202,8892375605098747134086),(1203,118211795427475),(1204,7084401006901038776476),(1206,986407080079573106),(1207,968391028141899890),(1209,12618036865563303231567),(1210,66526292607008),(1211,132505178316830),(1213,8486484158686758821927),(1214,517946396499173398),(1216,86446239720557494717898774),(1217,1998909),(1220,9187564030580252598417),(1223,1121523314097250473),(1226,13208332681418425950255),(1227,15167873163),(1228,1085497266260017296),(1229,517963990832963606),(1230,16175087786),(1231,1933429),(1233,1999089),(1238,1933493),(1242,1121528813870096557),(1243,1612416766616289350),(1244,16711852220),(1245,1080969473349263407),(1246,10551893420373096783894),(1250,1080990366620311591),(1251,10588822942266880737311),(1253,8043618185727237677083),(1256,104576326557677776622018591),(1258,14698520730),(1261,118211594494102),(1264,16617195854583186365523331486006263823),(1265,132506654728361),(1269,132506319274158),(1271,1085497268139204777),(1276,15168397517),(1277,31133049944347491539533841),(1278,1121523315976626377),(1279,14698102859),(1280,16174653597),(1286,132505111371921),(1290,1049465171511795922),(1291,10551893412126692425745),(1301,9187564043226314375342),(1304,1121523315976634537),(1305,1121523315976364201),(1307,16107307089),(1308,1121530463808970968),(1312,12323506031598225670158),(1313,14698561741),(1314,1121523315238314134),(1316,12470525977662262501394),(1318,74961333870937287085834423),(1320,1121530461929537689),(1321,120410617634955),(1322,11437373169657520209951),(1325,129757540466892),(1326,132506722082961),(1331,35738154893344),(1333,16376094877),(1334,118761685827607),(1335,1666466567536140370),(1336,132506319536332),(1338,10551929453568162258958),(1340,1040450275608289415),(1342,14698496027),(1351,1085495067505336465),(1352,1974389),(1355,136355616858227),(1356,15839273117),(1358,136904768413877),(1359,1654957),(1362,1532077),(1365,1417373),(1366,1121523315305275561),(1367,136905372663977),(1368,65288746528717261354746001),(1370,12886081569),(1375,16175136849),(1376,136354006221005),(1378,1117020815256895700),(1379,132506654875817),(1382,12322888959833657188366),(1384,1121523315305160857),(1388,1121528812930728141),(1394,66196436616743308373516302),(1397,117269494144196338226946082),(1399,122105197422654854925770786),(1400,819754099772031030),(1402,9664061455),(1404,981904030141407378),(1405,23576857725373137717157894),(1408,29922832695026112912244742),(1412,12617969311018801094687),(1413,10551947455322220896270),(1416,114912589840528),(1417,126449676247070),(1418,98416425255046),(1420,1035946125889290374),(1423,8744535901645330137228),(1424,8523413684433464967302),(1429,11437499272096421175334),(1431,128107534688406),(1436,12618090910408166268950),(1437,1117025214175502509),(1438,100059182391311),(1439,102265051004955),(1440,131953878859803),(1443,12322785372643577421855),(1444,105557411618831),(1447,98967590600734),(1450,1035945574924869696),(1453,15168037037),(1455,981886983817895994),(1456,16175136944),(1460,435806883542358030672054009992),(1463,1085466478122246174),(1465,16376537276),(1466,986403779598581906),(1469,16712040629),(1471,16376045725),(1472,10551803340134145040398),(1474,1121523315976298665),(1476,136903694655641),(1479,1085473625149415454),(1485,1062973769357050028),(1486,12618550336945597931607),(1487,16174678097),(1488,1679548),(1489,119857236893723),(1493,124806650757288),(1497,11437499272096421175318),(1498,132506654679185),(1499,1035927975088218151),(1500,7084400954666115129371),(1501,16174915772),(1502,75264524642109965081100456),(1503,132500950171782),(1506,9150620988537844391975),(1509,100949106358957323512569887),(1510,11437373169657520111647),(1511,132505849667754),(1515,12322888959833724805134),(1520,4868293345967603203088656224075916),(1521,136355549724761),(1525,203417369329699),(1526,1121528813870317752),(1527,61479228978961837655872615892151238690),(1529,8043744286519219970071),(1534,12765664862997775466522),(1535,132506654736553),(1536,614091105273031192835504939157),(1541,35738154827808),(1543,7563885732483294199953),(1544,779210707002671249),(1546,4787188471190629277661340588286092),(1547,7859033637662647066764),(1549,815239504021635225),(1552,65288783413198209518993543),(1553,16711876789),(1555,132502694854686),(1558,1121528813870252205),(1561,74960116241692341310070841),(1562,131953476337832),(1564,111829881506892948957519927),(1566,9187500967539676381337),(1574,124807523311784),(1575,12886147105),(1580,7084400999203316408384),(1582,1085491767695327406),(1583,9150566947541339070491),(1584,136903694672053),(1592,1035883992542601231)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568132 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9c014842f1201 0x182014c02b0022 0xeac4be402b93b6 0x1b3431c403b9176) (w 0x110c0bc84a0807b 0xf642f1405587b2 0x150203ac4a10e3a 0x2a204ac76b019e)) (q (w 0xe4c006407580ea 0x25403a40a3872a 0x2ad423a8197099a 0x102401383f70052) (w 0x1d60088c4f0216 0x13e4220870f0151 0x42c03a84d500d6 0x9c1fb8011189e))) (q (q (w 0x16d429140758812 0x256220806108d6 0x15602a80cf0941 0x2aac5688bab0f31) (w 0x11a204acb89012a 0x15cc30983a50a22 0xfdc04a87990a2a 0x11d455a8409004e)) (q (w 0x2560148011189e 0x29622085b108d5 0x2562048075012a 0x1bbc3a1850d1181) (w 0x8ac354868508c2 0xacc04a806b013a 0x2943cc85510a2a 0x10241fb807505d6)))) (q (q (q (w 0x313c22c802707be 0x1e94014858312ae 0x267c30f40758022 0x9c08040958626) (w 0x2960088c4f09f2 0x294315856f0241 0x136402a809505d6 0x13dc26d8475032e)) (q (w 0x2ad419584f911be 0x313c035844109e6 0x9e43ae40558022 0xc4c1b488c503ba) (w 0x47c175816702fa 0x154091810b020a 0x1d423a8029032e 0x1ac22184f911be))) (q (q (w 0x134202ac011189e 0x1efc01d40958912 0x2540cb84d701c6 0x141c175832b01ba) (w 0x2ad423a8067189e 0x9c480833d0022 0x1d4008805512ae 0x17e02f88468077)) (q (w 0x15401d810509ad 0xee0088c4f00ea 0x2ad401d832b10dd 0xa7c3ae403b8022) (w 0x5f446280a3007e 0xa4627819702ce 0x11d4013890100ce 0x3744b38011156a))))) (q (q (q (q (w 0x11ac0088475189e 0xee01d83d507b2 0xcf202ac6510641 0x1d9c53840758022) (w 0x25601480750ab2 0x111a052c1050571 0x1ac21680b18b6e 0x3660088ab500ce)) (q (w 0x87c4628c110019 0x4cc05780a705ca 0x36426b83f7081e 0x19c014803b032e) (w 0x9c03680a51202 0x4455a809508ea 0x1ec44d895e81b3 0x2bc05382790512))) (q (q (w 0x1ee03380db0236 0x406053803f0145 0x1ec0be8185118a 0x19c06c810b05d6) (w 0x65c55a88a11202 0x4423a803b004e 0x1b404a80a50052 0x1d3450a891480db)) (q (w 0x42c175897d0612 0x13e401388e501c6 0x2c642bf849a80f7 0x1ec08280d712ce) (w 0x13e455a8475004e 0x303a03dc011189e 0x259c26a8061019e 0x255a04ac10501ae)))) (q (q (q (w 0xa4036801100f6 0x4462784f90ce2 0x13dc2bf406d80da 0x25c2dd8be080f7) (w 0x95c45d82eb0746 0x441b48027032e 0x1bbc38881b081b3 0x364223841f0d52)) (q (w 0x13643d283df0f46 0x4dc06789570b06 0x184038817d030a 0xa4008819700f6) (w 0x259c082800b0076 0x4455a80d700da 0xbaa03dc01108ea 0x257a067c95f0746))) (q (q (w 0x28c0b340d9856a 0x2ac426a84a101ba 0x11d401481970216 0x9c03d8901156a) (w 0x231458f410b8022 0x47614c85890b96 0x59c09b83691175 0x114c006411f82fa)) (q (w 0x1d408e811f01b6 0x19c4ab803b032e 0x11d4013807b1202 0x1b40148011156a) (w 0x257a03ac10b05d6 0x15c02f410b8526 0x19c036819702fa 0x11d4013807b1202)))))) (q (q (q (q (q (w 0x15e03a8011156a 0x29c02e805b108d 0x1b401d81970236 0x9c03d890100ce) (w 0x11d402b8075156a 0x87c099405b8022 0x16c051803f015e 0x2404033803b032e)) (q (w 0x11d455a802700f6 0x95460a405b8022 0xfc020800d00c2 0x236446280a70156) (w 0x15c06d80dd00b6 0x11d455a890100ce 0xa40138011032e 0x49a006c07b0076))) (q (q (w 0x65c46c8185118a 0xa401d8ab508ea 0x9c03d890100ce 0x440068ab508ea) (w 0x11d403380b08053 0x18401d805d156a 0x1ec48084f309ee 0x404008800d004e)) (q (w 0x2ad448080670052 0x440cb807b08ea 0x44627803b004e 0x56c0338180801b) (w 0x322014c00d032e 0x24042ab815701ae 0x11d4627800d004e 0xe1c014403b8022)))) (q (q (q (w 0xec0088475156a 0xdfc0bd4029801a 0xb241b3403b81b6 0x56c11b8041873e) (w 0x1bc1c186431202 0x34013819703c2 0x4455a8475189e 0xec02040578052)) (q (w 0xa41c38197001a 0x313c23a815b0016 0x3411f800d0022 0x24040ab81788053) (w 0x3401381970052 0xa60088475189e 0x18400782bb0915 0x41406b857f007e))) (q (q (w 0x2404035859902ae 0x15c014806700e2 0x65c6278475156a 0x3600680270022) (w 0x3e18489150f51 0x2fb2008c5b70c15 0x23d417640278672 0xa630d871911c6)) (q (w 0x234a01dc08d0865 0x38201fc7850ebe 0x1c7a020c34b0892 0x130c1744057828e) (w 0x15444db405b81e2 0x17e4c7895e80bb 0x17b2033cb391151 0x2cc3eb406d8792))))) (q (q (q (q (w 0x1d622c860880e3 0x21f203dc51504e9 0x53433d81db11aa 0xbe426340a3919a) (w 0x29e46a86530e0a 0x1e1444287fd05b5 0x12c00e806d0bf2 0x1c1c263871f0bda)) (q (w 0xd4200ec0ff0d52 0x203c1fc82e10d9e 0x1aa42fc87850e0e 0x26d40c386168157) (w 0x3fa057c06f05e2 0x100a058c01d1626 0x304043819100a6 0x1bb40f9845d12e6))) (q (q (w 0x1e1407b88ef0e0a 0x18e434286ad0bf2 0x1a4a059c3e50286 0x642064c1f504a6) (w 0x251c4538bfd15f6 0xcc206dc6a90e22 0x24ea06ecbb30752 0x1a3c1da80870292)) (q (w 0x2ecc17e831503ea 0x38631c86b10566 0x1c2c38280a700cd 0x3e41ad40678e0a) (w 0x22dc45580b2814f 0x1a14396820317c6 0x210c352878c81ff 0x1dec2a28acc8203)))) (q (q (q (w 0x7b43c4843e820b 0x41407c80a713f6 0x1ac439682030202 0x1a140a289470dde) (w 0x4064a586a90c72 0x27c07880f7057d 0x2ae05581cb114e 0x3e43f880b31071)) (q (w 0x2c605880f9107e 0x4160e181c104d9 0x1a208dc5810bbd 0x20cc4e580ab009e) (w 0x1d045f586a90e22 0x72a027c47b0d36 0x175c5f5804f01f2 0x5c23d869b0e82))) (q (q (w 0x20cc01887b6809f 0x3e45f9883f0fe2 0x4763dc80630e3e 0x47e23e839316e5) (w 0x20e2090c2930795 0x49607c8123843a 0x223a093c011054d 0x205445c812b817a)) (q (w 0x27a096c01d09c2 0x29d2099c6ef00b6 0xafc3944135938e 0x21f445941478aa6) (w 0x1edc018883c82af 0x56641f87f11066 0x56e32b844b0a25 0x1ec43e1820b0f95))))))) (q (q (q (q (q (q (w 0x10945af85250566 0x18e435886cd02b6 0x1f041b7831682b7 0x56c42988671152) (w 0x64450b83a302b2 0x1aa44af8953128e 0x1ee423a81df021e 0x47407180a882b3)) (q (w 0x56423a87b90e3e 0x5661d18286823b 0x47623a87b9023a 0x56e50089ad1755) (w 0x5962d8827513c6 0x217c419852d05d9 0x1aa449188f510aa 0x4760b2811c82d7))) (q (q (w 0xc8209fc4db027d 0x9e45cf416589ce 0x215442f84af0276 0x251c0ef85390aba) (w 0x24408286a90dde 0x18e434f811d12be 0x79c54887b28277 0xb7407b82bf0e52)) (q (w 0x255c23d80650272 0x15a409d800d110e 0x1c1c4a3810f12a6 0x257c04881050d52) (w 0x4e631c869f023a 0x17c41b582bd03ed 0xc84575868f0b0e 0xafc1b983b50e72)))) (q (q (q (w 0x198a00fc27f003e 0x1b5c12984270042 0x7c13683490d16 0x51413f827b003f) (w 0x77c4c082010292 0x219c454852d086e 0x4e444f858310a6 0x4744af8091020a)) (q (w 0x1bbc49186cd0d3e 0x1aa431c8741128e 0x47603d8569021e 0x38c07c80a900c5) (w 0x79445f89a28273 0x2ac24080630f7a 0x21444787fd110a 0x1c7c071884f00d2))) (q (q (w 0x22740348af50eda 0x257c2d88569109e 0x20e2055c11d0746 0x4ee431888f08da) (w 0x2ac31c86cd023a 0x28044a88baa8157 0x2ae055807a82f3 0x220a0bdc58f0d45)) (q (w 0x27aa055c11d0156 0x2aa0adc5b102b6 0x562055c11d0f4a 0x2294445811d829a) (w 0x606055817d90b6 0xa601484eb044d 0x25425084b502cd 0x2560da84d50e92))))) (q (q (q (q (w 0x22ac486802901d5 0x2ac45e8845101a 0x2ac0c0885b1116 0x3ae0d380ab114a) (w 0x238c0ac80291069 0x219c43487f910c6 0x21ba0b3c84b0aba 0xd3a075c0ab01d6)) (q (w 0x28c3ab8be303d2 0x2114486813906e2 0x229442d888b02b2 0x2ac1ac80c7117a) (w 0x59c43940a381d6 0x28e0d380a281d7 0x28e05180ab10dd 0x564040866d0a6d))) (q (q (w 0x1aa4377884f0efa 0x5240a2801e8103 0x4142f686a90dde 0x9ec13f86390d3e) (w 0x1e24296843703be 0x9bc14087830f26 0x2041d1895f15ea 0x186c08787190e82)) (q (w 0x7e05185050ad2 0x1844d184b30a35 0x9e4040c7670fc6 0xe8c4af8771095e) (w 0x1fd44278159026e 0x22ba055c63910aa 0x302c09b819104c2 0x18c425983690a36)))) (q (q (q (w 0x16c43b680611346 0x257c31c88ef0ece 0x28c00f80ab0746 0x189c01a8c32803f) (w 0x9e400f89e30516 0xe943b385b11332 0x1bbc09f40ab803e 0x18e4354878511de)) (q (w 0x24c45ff8660821f 0x28c4198023006a 0x1c5a09fc0ab003e 0x77c011895f13c6) (w 0x1aaa0b3c88f1092 0x2d6c2b984d1128a 0x2d8457884590b02 0x257c14989e302a2))) (q (q (w 0x59c18b883903be 0x12cc1b4851b026e 0x268c01a86310bde 0x16c454b876d00c2) (w 0x9c428e41678ece 0x59c09f4181880e 0x7e051801f0156 0x24427640ab90b6)) (q (w 0xe8c137895e827f 0x1eca09fc0ab027e 0x79c4af8aef0be6 0x10cc12987290746) (w 0x101c23986e70026 0x5240a28b410a36 0x22ac4068569026e 0x28c09f8159016a)))))) (q (q (q (q (q (w 0x7c45e80ab003e 0x79c07285dc827f 0x1b9c00984330e52 0x2d0428d840708e6) (w 0x39605a880d026e 0x1b9c1f98ba100ed 0x23e43d48063080e 0xc5c160891906d2)) (q (w 0x1534422890d01ca 0x15a445e80a3016a 0x222c055801f027e 0x6b4051401f803e) (w 0x216c072c01f0157 0x84c2698806827f 0x1d4c34f8157020a 0x18e407b827f04f6))) (q (q (w 0x1b40ef826f0c36 0x1b20b3c4e10122 0x150c0b4418589c2 0x5a40b3806282d3) (w 0x14542b489f909d2 0x22f41d1895f0146 0x4fe072813f003e 0x18c09281851179)) (q (w 0x28c072813f0aea 0x2072072c01f0a2a 0xbc2278b15132e 0x222a09fc5150152) (w 0x7e00f80e50156 0x218c055ca7d03bd 0x59e2d8861281cb 0x5a60518519090e)))) (q (q (q (w 0x18c27080f90039 0x35441a8169030b 0x7c43980a301ca 0x17c423b87b281cb) (w 0x1b8419081e707d6 0x198c01084330e52 0x1aa438c86ef0a5a 0x77c29f84370c36)) (q (w 0x218c43487f91692 0x135424a87fa8043 0x61403581190196 0x8406a883500e2) (w 0x39420f8429085e 0x21cc42580a30ad2 0x21bc05181ad003e 0x1e8c1b8401f803e))) (q (q (w 0x7a010c5fb091a 0x2ed44354071834e 0x11d455a80351402 0x1c4437801f00e2) (w 0x1c622f810e803f 0x302c25783770529 0xdbc226819a8147 0x32e30d86c5027a)) (q (w 0x35638f81371039 0x64a072c0b516e9 0x2074031410f81ea 0x1c7c09b86d08233) (w 0x17b401d871e82d3 0x6161a482fc8077 0x80408284d315d5 0x156413a41878322))))) (q (q (q (q (w 0x20ca0d8c01f0337 0xe8c4f541cb8746 0x4dc45741d58ab2 0x18c425983690a36) (w 0x8ac0e581671346 0x15642d889eb133a 0x11b20b3c1b1003e 0x59c42f803d807a)) (q (w 0x268c2f7807e8363 0x267413a822b0362 0x1fe0b3801f0ab2 0xd64163416790b6) (w 0x3fe07f80628363 0x5240a2831908f1 0x14fc4aa81df030e 0x400983a312be))) (q (q (w 0x251c30d86c505de 0x222c31c869f0d52 0x72e25f88ab101a 0x7b450b81490765) (w 0x264595820b06da 0x2114486854d0352 0x22dc07f81cb011e 0x1b14445880d1156)) (q (w 0x194c35489470c36 0x1fc45e801f0d0a 0xa4462c407f82ce 0x157409e80810f76) (w 0x1af41b488af026e 0x27ac4ce8b3b0456 0x7c03f884b0ab2 0x59e148886a81ff)))) (q (q (q (w 0x1fe03f80ff10dd 0x256435e8431041d 0x14cc3be893101ff 0xe8c000895f000a) (w 0x16c4236811f1066 0x186c36287f510aa 0x1fc42f87b906b2 0x1a7407f41cb803e)) (q (w 0x257c00285330f0e 0x47c4e583a30002 0x20143dc85b108da 0x22a430d86c5113e) (w 0x72c0a688a5029a 0x213a07fc07f003e 0x207420f80631796 0x21641d1895f0a3a))) (q (q (w 0x20ca0e5c6a90dde 0x217c03f81cb08da 0x216c00f861b0d8a 0x1bbc10388b88397) (w 0x3e409541d78d52 0x75c4af83a31092 0x18c45c88150a0a 0x4dc53e841f103a)) (q (w 0x11cc26380628257 0x61c28d881d031a 0x1e5c31e81570636 0xe8c000895f0026) (w 0x186c3a986c5026e 0x1a7c3548707128e 0x63442b41d78c72 0x6a404c8345103a)))))))) (q (q (q (q (q (q (q (w 0x1b1409b88430626 0x11b406641db8c36 0xf8c0df846483bb 0x19244b984c506da) (w 0x1fc426984730de6 0x3dc18d831d0a36 0x18f40ab843901f2 0x13844ba881b0da2)) (q (w 0x75c0ed81dd00c6 0x1d4c38c86c5026e 0x7c35487070c36 0x4dc0e5812b00fe) (w 0x6fe00f807f01fe 0x61c4af83a31219 0xb54256861f0636 0x146c23984c507f2))) (q (q (w 0x1b4421c818d01ee 0x13844ba881b02ae 0x4f4282881d00c6 0x186c3a987190d8a) (w 0x1a7c3548707128e 0x4dc0e5812b0c72 0x6fc00f807f01fe 0x27543f183bc81ff)) (q (w 0x18c42b78c5c8257 0x4620abc5b11346 0x1dc40c8411981f2 0x135a0c3c6a9128e) (w 0x1ac1eb8b2f12ca 0x1e744b78bbb00c2 0x3a413c806306d2 0x20cc3e785550352)))) (q (q (q (w 0x1b140c3895f0746 0x38c35489470c36 0x1fc42f885b0e3e 0x1e4a0c3c01f01fe) (w 0xda41e884630656 0x268c31887370b36 0x6fe4af85b102ae 0xe8c4af81df111d)) (q (w 0x16fc2d881208397 0x1eb432e8069037e 0x3e403188a90a52 0x1c7c42480cb0f96) (w 0x1fc00f88bd0396 0x24220dfc18701fe 0x10ec526820f000a 0x1cdc2cd83d100c2))) (q (q (w 0x16c40ab89a30c62 0x99c03e41cb8746 0x1ff40c88871044a 0x3c44448883110a) (w 0x1c644a3872d01ee 0x1aa4342871f03be 0x72c2a880630c36 0x1f61d1895f04ea)) (q (w 0xe942a2859b0241 0x1b142d8846d1346 0x1aa44a381910c36 0x1f600f807f00fa) (w 0x3fc0c381bf02c2 0x229401488448243 0x1c7c445880d1156 0x61c0df807d0242))))) (q (q (q (q (w 0x1cdc1e8402981fe 0x16c41e8407d8b62 0x48621189db0b2e 0x2bbc05183cf0a55) (w 0x10e418d831d08ca 0x1e5c4ba881b0c7a 0xafc37c87150002 0x48403180f1088a)) (q (w 0x64436f8019010a 0x38c44788850ffa 0x1c7c0ef8719128e 0x141430d86a90c72) (w 0x7c0b083a312be 0x28e01480ff00fe 0x3e403181dd10b5 0x58603f885f1066))) (q (q (w 0x108c47484290055 0x1f2c03187ad0cba 0x212406580f901d2 0x129c124418781c6) (w 0xfc42d780870a5a 0x206c31e84391036 0x20fc3f8894512ea 0x774031855501e2)) (q (w 0x64400c87070e32 0x5840c386a9128e 0x3fc38f861b0d8a 0x7c03f80290146) (w 0x168c1e6802a8033 0x6a428c83690852 0x108c066857512da 0x18c2aa88448353)))) (q (q (q (w 0x5840c380190352 0x186c362807f0052 0x1c7c354894701c6 0x146200cc0ff0146) (w 0x5441e58b1102ae 0xa62d886fd0fc6 0x28e211895b00f9 0x38c090812500c5)) (q (w 0x4862cd89a281ff 0x5864af83a31069 0x59a075c01901d5 0x4ac28d81571402) (w 0x4dc09e87bb023e 0xe8c07f412b9096 0x4ac38f81df12be 0x3ac03f8019003e))) (q (q (w 0x21ba03fc01910c6 0x69c00cc07f0032 0x12e4562822880ff 0xa7c19481fb1562) (w 0x9dc191886b105a 0x1c9c22c886f006e 0x38c0c582eb17ae 0x1aa40a186110dde)) (q (w 0x2ad4627886d032e 0x218c443887309c2 0x7c23a800d16aa 0x302a00cc01900fe) (w 0x1fe5b08279080a 0x1fa075c4db0f09 0x244a03fc0190b16 0x72207fc5b107f6)))))) (q (q (q (q (q (w 0x13a452d8a310b6a 0x9428a892700b2 0x180c03040258b16 0x2034455828280b3) (w 0x4ae45283591116 0x4ac422807f02f9 0xc0c311412b80fe 0xf7c30a84d70c06)) (q (w 0x1b0433e86ed08aa 0x222c452809110b6 0x24b209ec3a312be 0x257c26d835912aa) (w 0x36a09ec13d0746 0x2d1c5f58883113a 0x1bbc3c284c30982 0x3c407b86850e86))) (q (q (w 0x18c35489471302 0x30d206dc13d09da 0x2fc56883611556 0x211422b87a91176) (w 0x36c00c835910b6 0x3ac03f80190256 0x278403440eb8256 0x20f43f8806513a2)) (q (w 0x1aa43888707128e 0x1941ac855480cb 0x1374354894710b6 0x220a032c78509be) (w 0x1d0c2eb8065009e 0x36c07580630d0a 0x1fc2b480190256 0x19c40088216809f)))) (q (q (q (w 0x19c457c88c68023 0x5342bc80c70022 0x1fc02788a510b6 0x234087404f8032) (w 0x13c0cd858480cb 0x47442d40c78032 0x31c45280c71116 0xdb41a1804881b7)) (q (w 0x13ec1af846106d6 0x20344558845061e 0x1a14329861b0d8a 0x222c0a6819b0032) (w 0x66c42d88a50336 0x62024c0db009e 0x3e4422404f8b0a 0x4403188e301d7))) (q (q (w 0x12406388a510b6 0x152a024c0db0032 0x107c1ef8a9f02f6 0x12bc3788537168e) (w 0x2a7413c877d08b2 0x21545b080ff1226 0xe8c4af858b0fea 0xe8c4af87710032)) (q (w 0x15f2063c85b109e 0x23841ef84db060a 0x36e3788721168e 0x1b9c61a842f153d) (w 0x3c605a8a7918c2 0x3c2087c745042d 0x1cc223411d955a 0x47410b85b70852))))) (q (q (q (q (w 0x1ce54e8459146e 0x4dc52289d50841 0x23bc4de819101c6 0x1cc57280db090e) (w 0x1241d1895f0122 0x43c07840738032 0x6402480730b26 0x101c097407380fe)) (q (w 0x1ea41d0832d054e 0x80429d80e31376 0xe8c4af80910a7e 0x251c30d86c50c7e) (w 0x18c31c869f0d52 0x1fc06380490032 0x1fc445807302b2 0x10a4274867080e7))) (q (q (w 0x1454519882f049e 0x1ce024801900e6 0x31e411832b02a1 0x752059c09f0165) (w 0x39c29e40db80e6 0x9fc13d88ab0f52 0x77c29f810504de 0xe8c4af840d0122)) (q (w 0x186c31c86c50d3e 0x1cc06d885b0032 0x10cc45580b281cf 0x10dc2f6819101ee) (w 0xd1a078c6a9128e 0xabc059816d08b6 0x1c1c1f288ff1156 0x23404382bf0d52)))) (q (q (q (w 0x1c1c1f288ff01e2 0x80c45b808d8d52 0x39c03186850e5a 0x12428280db10b6) (w 0x15644f540b380e6 0x2cc0ea888a81b7 0x19b452040b380e6 0x1aa437789470322)) (q (w 0x15e4146861c81cf 0x107c33140f18846 0x43426c83df11d2 0x1bb407880e502ba) (w 0x207409b81910cfa 0x39a072c0910846 0x24407280630b0a 0x1cc00c83a312be))) (q (q (w 0x13a039c0490166 0x13e039888b0166 0x2bc2039c58b01fd 0xa94199809b0b7a) (w 0x24c5578bed02ee 0xfec0a840b38b16 0x60c33040e58b62 0x189c3ce8309017e)) (q (w 0x102c50a40e7893a 0x262403040f18c4a 0x299c1b489b90656 0x256410b80f10612) (w 0x4dc06340f18526 0x3c413c895f03be 0x1c4011877d01ce 0x2662011c84f1066))))))) (q (q (q (q (q (q (w 0xd7c13c85b113f2 0x1c43bd87890eea 0x116456c40c78ab2 0x6cc26d821711c2) (w 0x186c38c80f1018e 0x8e2ac802313d6 0xafc060845b0a4d 0x23fc173808706fa)) (q (w 0x29d42aa806509be 0x20cc05883e501f2 0x21543fa8859109e 0x1c1c4a3861b0e32) (w 0x156c2fb40878d52 0x834185874f087e 0x29c52a803b028a 0x251c15980f90aaa))) (q (q (w 0x1a143a186530d52 0x40414980e48077 0x6cc26d80b08183 0x3044f540b19112) (w 0x8c03180870162 0x124027807f0ab2 0x2c642d80238032 0x16e4311817512d1)) (q (w 0x26e44118487097a 0x30603082050c06 0x85a063c9f913fa 0x17bc23981551486) (w 0x39e2a885d90bba 0x39c4fc8217018d 0x1a143a188450566 0x124011804f0162)))) (q (q (q (w 0xafc0a040c78032 0x5140e0801b0616 0x216c15980a70132 0x3e453a85550096) (w 0x251c3298743108a 0x31c03186a90d0a 0x13c00c860d0ad2 0xfbc53640998046)) (q (w 0x2d41af86e701ba 0x196434286531156 0x160400740b58c72 0x202c595856d0622) (w 0x1cb432981c1038e 0x2d4060400f8d0a 0x97411e89f9042e 0x1d2c59540b58032))) (q (q (w 0x77c26988ab138a 0x18e434f86850ca6 0x306354894700ca 0x156406080b512bd) (w 0x299c02187a0816b 0x1ffc0cc83090676 0x2aac4fc82171846 0x3c05a80cb0f7a)) (q (w 0x12401188450162 0x6404c8559009e 0x20e43f8808c801f 0xec44540439086) (w 0x21c02180a70382 0x1a14329800f00c6 0x141400c860d0132 0x3e011804f0092))))) (q (q (q (q (w 0x3c02783c70091 0x3e424281688077 0xec031807f108a 0x64007804f0092) (w 0x18c09280bc8077 0x210c41c87f1019a 0x70406440438a0a 0xe6c41d407f841a)) (q (w 0x251c4c08082810f 0x14fc041408d8d52 0x13fc0ec80448133 0x14541ce85431642) (w 0x2292058c39b005e 0x213a05ac8e300f6 0x3e405a885100da 0x21e04380b100c6))) (q (q (w 0x2c641c89cb01a1 0x20a043c39b010e 0x229435489470d82 0x25400a40b5877e) (w 0x24543de8369036e 0xc445d833909f2 0x22143fe889d0f42 0x3a403180b51106)) (q (w 0x21c04680e301f2 0x2254062874c802b 0xce441484d50dca 0x18c3ce84db148a) (w 0x38c07c80e9044e 0x1fd4429884f0132 0x56043801510aa 0x514402801b01c1)))) (q (q (q (w 0x260417e8c5f113a 0x251c2f6871f11c6 0xacc34286530d52 0x251c3608230811b) (w 0x1a5445d82470d52 0x3d4034804d0346 0x53423081c301de 0xdec0e8868a812b)) (q (w 0x25444788850062 0x13424782530d7e 0x118445d81c3048e 0x15a41d3814d00d2) (w 0x3bc15986850e86 0x17c4314404d81ea 0x10cc39c832109ce 0x257c04881df086e))) (q (q (w 0x227c441852d073a 0x3d402688a9100a 0x1d4c38c8569011a 0x13600a80870c36) (w 0x15c1b983510ad5 0x23d4032814b02d6 0x217c429884f0a5a 0x5402688550fea)) (q (w 0x186c3548719128e 0xe6c05840158736 0x162c547877a809b 0x20e422c884508be) (w 0x5402640578736 0x1ba4213825a802b 0x77c21b84330292 0x1a7c0418091020a)))))) (q (q (q (q (q (w 0x13628285690c72 0x1a607a80ef01f2 0x21e1ef89ff0cc5 0x135c035876710b5) (w 0x257c0ef8137010e 0x38c35486ef073a 0x3e403180690f3a 0x112034c0e9002a)) (q (w 0x11626a84d7090e 0x1a404c408780d6 0x8b4222868a80d3 0x1aa44a384610322) (w 0x1a1432986670e86 0x306c29a408d8566 0x208c1c881b70c5e 0x257c0468137167e))) (q (q (w 0x3a403187a1073a 0x542b480f901de 0x1ff44278885111e 0x306c3ff408d80d2) (w 0x7d457a83910aca 0x6dc324868f0486 0xc9c00d8373076a 0x51459f8315061a)) (q (w 0x180417e804b026e 0x194c04685ed0e3e 0x213c3fe82b30d0a 0x15a4034888f110a) (w 0x264046c13900d3 0x2c61cd83c6812b 0x18a05ac4e102d1 0x25444780b501aa)))) (q (q (q (w 0x1a600a8069011a 0x13e44a4843d09a9 0x194026408d8672 0x216a026c6a9128e) (w 0x1e7419c84f917da 0x3bc0748063009a 0x136034801501f2 0x2ecc0a2807f05f9)) (q (w 0x13404c407f8566 0x18c04687a0809b 0xacc07180f901d2 0xf6c1e2408d909e) (w 0x6e41a68369012b 0x6c03f8af504ca 0xbf40258b3f0612 0x2342f6871f1766))) (q (q (w 0x1964026884f0566 0x1a1431c86530e86 0x25b200dc0690ad2 0x3a403187a109f2) (w 0x1ffa03fc0e301f2 0x245c56883390786 0x236c26d85a115ea 0x2c403181690bda)) (q (w 0xe744af804d00fe 0x6e00a80690036 0x10ac1ce80ab12bd 0x11426a84950fe6) (w 0xe6c04988390dca 0x28343bd404d81c6 0x21144ba845908be 0x20e400a804d00c6))))) (q (q (q (q (w 0x26400d839b1092 0x1361cd801b1072 0x2e0409b81810f6d 0x2d1c37888ef0322) (w 0xf7c1ce895f167a 0xe6c41c8a4509ae 0x7cc190406980ae 0x137426f84c300b6)) (q (w 0x1aa432b87850dde 0x54071806900c6 0x1fc4419883f1072 0xe6c02680570126) (w 0x6c41c80990036 0x6c091804d8736 0x2514036839b002a 0x13406680631072))) (q (q (w 0x16e1cd80150036 0x1e1429f84370265 0xe744af8b3d0d52 0x334031805b00ae) (w 0x20e441f87f1009a 0x561cd80150036 0x104a00dc5eb14a1 0x13a2026c58d08e2)) (q (w 0xd4c0b940579582 0x79c0234025804a 0x1a7c342874304d2 0x15c41e240478c72) (w 0x176202dc27904be 0x16c02381e705b2 0x7bc0f584330e52 0x196418481c5014e)))) (q (q (q (w 0x6240a286530e86 0x125c34286390c02 0x3e40cb85690566 0x34443839b05d6) (w 0x11e041885b002a 0x8b412987290141 0xfa41a681450866 0x1a143a182b31176)) (q (w 0x7bc0e086390cb2 0xcdc0c481e280d3 0x257c02dc05b00d2 0x196418480a7073a) (w 0x18e430086530d3e 0x221c07c81970d0a 0xe6c17582b3001a 0xcfa034c569002a))) (q (q (w 0x12c425a8c1700de 0x142428d80610fee 0x178409b84070c7e 0x257c07c8197109e) (w 0xa8431b83af073a 0x251c02381a50efa 0x221c03485c50d52 0xe6c00a82eb001a)) (q (w 0x136c013885080db 0x1b44cd8852804f 0x221c1cd82eb01f2 0x11c03483af004e) (w 0x16a013c015001a 0x18e432c869f032e 0xacc07c86010612 0x221c3428653014e))))))))) (q (q (q (q (q (q (q (q (w 0x11e1cd82eb001a 0x1864590841b1841 0xb9c58483df0a8e 0xaa4184856708e6) (w 0x11440f482fd05f6 0x20ec4fc805700c2 0x1aa434287070ca6 0x221c17580f9032e)) (q (w 0x540108515001a 0x46a010c39b004e 0x1d9427084130bde 0xe4413e888f0aca) (w 0x6843de87a11076 0x24ec2f08af5033a 0x1aa43a9894706b2 0xe6c17580f90c36))) (q (q (w 0x257c00a800d110e 0xe7401080270a2a 0x8628a804c802b 0x54013851513d5) (w 0x7c40534015873a 0x3444382eb008e 0x12a424140278736 0x1ea2023c5dd0bb2)) (q (w 0x109c33183df0cca 0x41421b84330dd2 0x63407a80e9011a 0x1d0c35486ef01c6) (w 0x52431c869f0d0a 0x14fc5db82fc809b 0x2c0418688bc80af 0x226c595822d0422)))) (q (q (q (w 0x11c0f381f10ba6 0x10cc02687290e02 0x5240a2818d020a 0x141431c869f0e86) (w 0x15c07c806301ea 0x257c34286530566 0x1361cd8015073a 0x2cac0dd83090129)) (q (w 0x2edc3d0878306d2 0x77c36f81911176 0xe6c02b80e9009a 0x194c354894712be) (w 0xacc00a839d0d0a 0x221447e888e809b 0x22a4018837a80b7 0x199c06f40319166))) (q (q (w 0x1afc16b808d0062 0x8b413283731656 0x3bc07a80850386 0x1c7c0c888bb08c2) (w 0xacc026835903be 0x1aa44a3895f074e 0xe7434287430ca6 0x46429f888a8063)) (q (w 0x1ac3d0404d826e 0x18c4b684231486 0x1c7c2aa80e301d2 0x1aa44a3804d03be) (w 0x1a60e38146809b 0x257c018804d0361 0x77c41c4031873a 0x1ae1cd8844809b))))) (q (q (q (q (w 0x1361cd804d12bd 0x9a018c03100d5 0x9e1ce895f0b92 0x174a035c015116d) (w 0x1ac036c1f1030a 0xbac44380f90312 0xe74342865312be 0x1ae1cd8031001a)) (q (w 0x257c03580f90205 0xbac0068887073a 0x1b2018c39b0062 0x3444380f90312) (w 0x4642e988a280d7 0x17e2036c137031a 0x120c252806f894e 0x8440e982d90b9e))) (q (q (w 0x174c44d8b2b045a 0x11c2ad81e703e2 0x10cc12987290e02 0xacc07a818d020a) (w 0x194c0a28149029a 0x18e434f86850e86 0x15e02b895e808f 0x194c02b80f9008d)) (q (w 0x11e159895f0d0a 0x77c34287430119 0xe744af839b008e 0xb5c02d4057802a) (w 0x64424782651656 0x194c0e1822f045a 0x1a1423088bb128e 0x257c0ef82b30d52)))) (q (q (q (w 0x541ce804700ae 0xe6c023871f0736 0xff2023c015073a 0xbdc10a81d3061a) (w 0x1cd434286530e5a 0x94c0348349045a 0x228c44f806d091e 0x52408c897b100a)) (q (w 0x3d40778137029a 0xa844b783ca80af 0x6442d88af50f42 0x3a407186a9128e) (w 0x257c0ef80f900c6 0x541cd805700b7 0x207444e405792be 0x4b2036c1370a7e))) (q (q (w 0x1fe0318015077e 0x15c4af814d00da 0x1c7c018839d008e 0xe74018804700ae) (w 0x18c092807e808f 0x36c0a689cb019a 0x54018839d008e 0x11c02640578736)) (q (w 0x9c023c057073a 0xf2c2ca8576804f 0xa8419c801b0ec2 0x1c045248628809b) (w 0xf8426984330e6a 0x22240a2814d07ce 0x22e42708611098e 0x1ac364878d009a)))))) (q (q (q (q (q (w 0x7143a987070ca6 0x3e430d86a90d0a 0xe6c175800d110e 0x541ce895f034a) (w 0x11c0c48031004e 0xf141b481ae809b 0xbec0348309042a 0x22145db82a101e6)) (q (w 0x194c1cd8af51112 0x22c04286850e5a 0x3e40cb893b0122 0xe6c175800d110e) (w 0x9c1ce895f009a 0x9e0238031002a 0xa5c62684ab1755 0x16c44f58029053a))) (q (q (w 0xbec16882b68053 0x11e013885a8063 0x7c4045803105f9 0x100411940318096) (w 0x226c4298051048a 0x4dc0c681190ba6 0x3d41ce895f00b6 0x20cc00a88590fea)) (q (w 0x12e02380270736 0x17b432980310105 0x5442c86850e3e 0x12c1cd80271066) (w 0xc2448d83c48097 0x7c4342865305f6 0x11c1ce82a112be 0x6942e280f90efa)))) (q (q (q (w 0x12c0cb800d110e 0x20cc00a8859074e 0x8ca013c0270736 0x226c028824504a6) (w 0x3bc07a818d0ba6 0x11c1ce89ea8097 0x5600a80270ab2 0x1ac40c780310325)) (q (w 0x16c4142402791de 0x15643f38031849a 0x543f34047802a 0x31341fa85d8809b) (w 0x13456380310aa2 0x1f5415986850e86 0xa2018c015008e 0x27bc0bc4029873a))) (q (q (w 0x15b402085810f5e 0x16c44f58551132a 0x1f940f887db0faa 0x1aa438887df0476) (w 0xa400a86850e5a 0x5448e839d009a 0x541cd87d30062 0x8ac2b886bc8053)) (q (w 0x16c415985590b56 0x10611a895e8063 0xe92023c29112bd 0x97404b405184ba) (w 0x16e12e82a280af 0x2c82034c25d1455 0x9745de406b84ba 0x1fe12e8b9a80db))))) (q (q (q (q (w 0x27aa045c25d0c69 0x2e144af408d84ba 0x25e5ad895e812b 0xca04cc25d0e45) (w 0x97436c403384ba 0x29e12e81288143 0x92055c9e312bd 0x9740ad402584ba)) (q (w 0x8612e80208163 0x221a059c0b312bd 0xf2c0d540b5801a 0x26b454c859b171e) (w 0x1f542d880310c56 0x5402686390cb2 0x165403040298052 0x29c4d68b4e8063))) (q (q (w 0x20c28787e70b62 0xa600a80290476 0x1362c880590c45 0x1662a88c390a29) (w 0x541cd80290fa5 0x5400c87e6802b 0x2040858ab48053 0x1184362813708da)) (q (w 0x16ac11582750c36 0x1fac3ea8559011a 0x16c400a80190fae 0x2dbc1e540818052) (w 0x1f5c2a48ab5023e 0x1b1423681210b62 0x1fac01480810c36 0xa600a80190fae)))) (q (q (q (w 0x1d627080750449 0x28c211832b00f9 0x18c203ec5b10dfa 0x16045b082790d32) (w 0x16c4342872d0ada 0x1384548861e8103 0x28e00a886e8107 0x28c3f38015001d)) (q (w 0x3e4242801c814f 0x29c00880170fce 0x5419e802905de 0x157c2ad85d8803b) (w 0x6c0188624817b 0x8c3ea4031854e 0x9ca011c0151096 0xd34023824b06d2))) (q (q (w 0x2674102822b0fc6 0x18e432c87790b62 0xa401182b30ab2 0x42c0724023803a) (w 0xa400a8023156a 0x156400e8275003a 0xa42c2801c8047 0x54028401d8046)) (q (w 0x7600e802385de 0x1f9a014c01512ad 0x11e00a801d003e 0x2d3a03ac92500e9) (w 0x2ac35e80c18726 0x1d423640c5849a 0x182063c5b100eb 0x8ac17a8bcf1046))))))) (q (q (q (q (q (q (w 0x1ad4482834d03d2 0x38c09b8ba30d4e 0x1c9406983170d8a 0x5c06287af06de) (w 0xbbc3f58891018e 0x2d2062c2b30fae 0x1fac44880c50106 0x7400f87d505de)) (q (w 0x1f5a041c047002a 0x31600a801d003e 0x7400f803d0fd5 0x3160628047002a) (w 0x1a2a063c0fb09c9 0x54c0b681310cce 0x31c0d182530ce6 0xd341f481c3045a))) (q (q (w 0x17bc5b983691022 0x177402c85d908fe 0x1ac432c8743017a 0x2d42b486390d0a) (w 0x20c04685510566 0x7c02380c50052 0x7c11d801d002a 0x189200fc01d002a)) (q (w 0x2dfa014c2a7009a 0x2e7456840478c0a 0x2dec27a404d80be 0x29c12685b10156) (w 0x7c177801500a2 0x69c5a7405f803a 0x25c23a804710d6 0x7c00a8023012a)))) (q (q (q (w 0x30f2011c05f003a 0x3431f80291556 0x1040fc4083808e 0x1c1c0268bab0b72) (w 0x20c2c180590e8e 0x313c23a804701b2 0x7c00a8957156a 0x14402f80b5003a)) (q (w 0x8e17780150046 0x2fb4568833309e9 0x5401d4041854e 0x8c41d801e808f) (w 0x127a00ec2ef003a 0x146c0bf84b501ae 0xa410b87a6803f 0x2842dd8aaf0432))) (q (q (w 0x162c2bd809900da 0xa624882228047 0x13600a80b108e9 0x124a028caf90ce1) (w 0x135202cc1cf039a 0x13b43e9405f921e 0x7400a801900db 0x12401d80428107)) (q (w 0x7400a88350fa6 0x28c02787e68077 0xee00a80a70076 0x2ad204ac01d019d) (w 0x5419e4097802a 0x1564046403b8076 0x740ea87d28133 0x28600a80190076))))) (q (q (q (q (w 0xcac4ba896f00c5 0x3002051c03b08b2 0xb4558882d00ee 0x28c13b80ad169e) (w 0xc8c5b784670142 0xec0008037020e 0x5400c87d30fd6 0x1af401d402d803a)) (q (w 0xdc1ca80c0806f 0x643e9802d03fa 0xb601d801d002a 0x189c13c8417007d) (w 0xec3eb831f0fd6 0xb400a8019006f 0xfe00e806c805b 0x6401681b5006d))) (q (q (w 0x139c02a402d802a 0xc6c18e836d09d6 0x1cec21b8c0b0cbe 0xa043f087cd0fd6) (w 0x1dcc57a87db08be 0x5400c87d70faa 0x592016c02d0106 0x140c1e085f908b6)) (q (w 0xc7413d86510a5a 0x299c60589230636 0x1f843e687eb119e 0x1f6c3ea87d706de) (w 0xb43d780150032 0xb600a80190106 0x100c1d68053115d 0xc117808904d2)))) (q (q (q (w 0x25cc05c80fd0cd6 0x18e40a187070d3e 0x2d400e8015119e 0x1fac00084e10026) (w 0x1f343ea801d0fa6 0xb405a87db0fae 0x5400c87e50106 0x540168c4f022a)) (q (w 0x2ad40fe804c8003 0x7400a80190fa6 0x4041802d0076 0x600a802d189e) (w 0xe00e801502c1 0x13c024800f0085 0xc007c01d002a 0x60c019805e8027))) (q (q (w 0x25ca00cc32d09f2 0x117404f832100de 0x640318bd705a6 0x23bc37687070292) (w 0x1aa40ef843701c6 0xec29f86390d5a 0x218c41a8b4910da 0x3c42587f910d2)) (q (w 0x4009801d002a 0x157404c881c8033 0x218c01d81df026e 0xb6009800f002a) (w 0x21b401684e300c5 0x3c4318b490f3e 0x3e0098019002a 0x23401d4013807e)))))) (q (q (q (q (q (w 0x4c18080198ab2 0x196a009c03b0002 0x24cc0f089770532 0x14bc3b980010076) (w 0x18c3f287db007e 0x3c00986ad0dda 0x5427680b2801f 0x18a009c03b003a)) (q (w 0x1c43c283d30986 0x54431845f0116 0x5401d80730efe 0x11c000800f0026) (w 0x11c0014013801e 0x401d8013004a 0x25dc6164003801e 0x4007803b1266))) (q (q (w 0x6404a80038006 0x3e000803b00e6 0xc9405781fd09e9 0x297402e807e8027) (w 0xc427685b305e2 0x1cbc1f2832d0036 0x4c45087a50d5a 0x11d400e82eb189e)) (q (w 0x400a8097001e 0xc05a803b032e 0x2001c3410003 0x10d4000400f8732) (w 0x561c080008027 0x200cc2390001 0x58c000401b8aae 0x960af8000803b)))) (q (q (q (w 0x2016c35d0001 0xe1c000403186ce 0xde1cf80008067 0x201dc3630001) (w 0xd54000403f86ca 0x11e1ab80008087 0x2024c3850001 0x2a94000404d829e)) (q (w 0x14e5298000809f 0x202ac7ed0001 0x2204000405d8a62 0x18e456800080bf) (w 0x2036c2c30001 0x2ec000406f94d6 0x1de00184b680e3 0x203fc003016d))) (q (q (w 0x45c00040838412 0x12e001804a8003 0xfc2001c003004d 0x1ac45e6807700ca) (w 0x3e4033402781f2 0x5c439883509c2 0x17b4025819080cb 0x233c4a389550097)) (q (w 0x22dc42287e7101a 0xbda033c00f0026 0x19a03bc2ad0616 0x7a033c00f067a) (w 0x65c23a8c4f0066 0x11c318401f801a 0x19c2ac899d0b62 0x251c082804a80cf))))) (q (q (q (q (w 0x12e35686550d52 0x1f3c575848f05f5 0xfc444287fd00ee 0x24434286531692) (w 0x98c3e74077810a 0x244431888f00ee 0x93401e8c2680ef 0xf63f3800f0fae)) (q (w 0x14fc33b86c50275 0x2a5c02240858326 0x101453340458ece 0x1ef401986bc8113) (w 0x220c36286771616 0x2fba045c00f0276 0xbcc3a188151166 0x9ec13f83130616))) (q (q (w 0x22c08980890d0a 0x3e400b80450ad2 0x4c007808501c6 0x77c5dc86bc8113) (w 0x114044886710c6 0x21407180f9002e 0xec2042c00f0026 0x2140334089880a)) (q (w 0x2ed43ff4085807a 0x24457a86bd002a 0xf40338013010a 0x11c04e4085849a) (w 0x180c35e817100c2 0x1fbc039862b00b6 0x9342d880850136 0x16e033800f0026)))) (q (q (q (w 0xbb445289d5010d 0x22f43d484370a5a 0x41400b81371156 0x38c07480f903be) (w 0x17b444587190d3e 0x19c009861b0c72 0x3c03b805b007a 0xc2039c013007a)) (q (w 0xde40418c350032 0x13e405f8ad109aa 0x3a40c881370f52 0x18e42f688ef01c6) (w 0x1cc033805b007a 0x6424c80168033 0x4c02d8955007a 0x2abc02f86308033))) (q (q (w 0x4c42285b10046 0x8e03380190126 0x2afa01ec53f0025 0xf7c13a83d30ae6) (w 0xf407184d7008a 0x153a01ec00f0026 0x17d42a7404597fe 0x13c00b822508b2)) (q (w 0x9e425787211092 0x2114027803d008a 0x24c0098839167a 0x20d441f87f10fa6) (w 0x640118067001e 0x8e2d280308033 0x28e201eca5d0081 0x2ce426d806914de)))))))) (q (q (q (q (q (w 0x162c01e404188f6 0xdc00c403d80ba 0x7c01284748033 0x64007833c803f) (w 0x360068064804b 0x7e007801f0031 0x1d0c35487070081 0x1a1400680b50d0a)) (q (w 0x2d407c80130b06 0x641758025003e 0x19c00c81a7001e 0xdc033400d806e) (w 0x169c2f7806e803f 0x10401b88908083 0x1d4c01e87eb09c2 0x2ad400680b50c36))) (q (q (w 0x9400c8c4f08ea 0x73a006c00f003e 0x2da200cc06d009a 0x11bc2ce85010832) (w 0x18bc00a804900be 0x8c316401f8af2 0x15c014801f0066 0x4400980590036)) (q (w 0x342bc83751076 0xeec021862e8037 0x4400d800b00a2 0x342bc83750032) (w 0x15e403781bc8017 0x21da005c00b001a 0x15e457a89bb1306 0x340098c4f0fce)))) (q (q (q (w 0xeec016862e8033 0x25040e7801d00a2 0x641ba85790016 0x3400880ed10de) (w 0x147c2b080308017 0x15e431685a30b4a 0x167420888008037 0xcc02f846f00f2)) (q (w 0xe400d80150092 0x1400689d5077a 0x10c0068826800b 0x1c7a00ac00d0776) (w 0x540288005026e 0x21bc00c800b000e 0x20ec1ba801101da 0x160068c4f0fce))) (q (q (w 0x19c4002868104b1 0x1600680370022 0x4c28a83ed00d5 0x23c4374007801a) (w 0x16dc03080070017 0x4c31786310b36 0x18c0884007801a 0x30a008c5150152)) (q (w 0x14437800706d2 0xbc0054007989e 0x313c0028013000e 0x2cf40c94007801a) (w 0x132438488ef004e 0xac403581e907be 0x3400985150476 0x271409a400b802e))))) (q (q (w 0xb2c3f38955108a 0x176c4474015989e 0x1c0c4778753137a 0x16041ef84c90e12) (w 0x240ff8927032a 0x8ec005805509fe 0x3b42a380150a2a 0x340098007002e)) (w 0x1e62780050596 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16107888754),(1,1072090532207275337998464704534),(2,16711680152),(3,131954281726104),(6,115),(7,193),(8,8523364136039457276018),(9,46),(11,14362787926),(16,8892371085555059802159),(21,968390482211733654),(23,127008022519922),(25,1548445),(26,1974453),(27,183),(29,1466523),(31,1400987),(35,1548459),(37,3800277003004344000526),(41,14698561675),(47,15235260584),(48,14228750536),(56,1974445),(58,596758430023414470365864714272),(61,132506655080562),(62,9150670554528669687922),(63,282276625491972282262648782879),(64,8891794568170055188512),(68,1441284376272240672),(82,1035946122064060530),(117,1080963971965771799),(118,117659959230487),(137,55009039670789640770813983),(147,136903761535090),(159,127008291610738),(183,986407629835878553),(207,3800421135785612533785),(214,132506655088754),(239,355810211233259546),(285,15503081502),(314,16175087834),(357,1116998272919207993),(405,132505379938449),(414,16107700257),(442,136904365752434),(485,1085497266796888209),(513,463918595677175822),(529,120410953375858),(567,1121515066552057970),(570,12886179873),(593,127247965455200005283831830),(650,15504007282),(675,136353804386393),(681,23757471843),(695,134705409843314),(717,16443416690),(724,131956831084615),(758,17594266599438),(762,16174940329),(764,6174736416),(765,120410818691186),(772,596758433233301074223644999712),(773,16712040562),(796,432),(798,544983937785987104),(826,86743637538542289527496718),(827,3383583),(855,124259109585010),(862,1974460),(894,15839436914),(923,132505581273289),(956,132506319544525),(996,986407080079450226),(1006,136905036890226),(1038,120410952908914),(1048,1121515066619011186),(1053,136904701296754),(1112,2398328957001978265617),(1121,14206428078128464511811598),(1128,2941215),(1144,13097638680886774136866),(1147,1116998272918429726),(1158,1117024661869609017),(1178,195611453197918226425913270294),(1186,1117010367546597430),(1191,120411020517490),(1194,16106512399),(1198,136903694557298),(1201,23878056036510077672480790),(1226,13208332681418425950255),(1233,1999089),(1246,10551893420373096783894),(1250,1080990366620311591),(1338,10551929453568162258958),(1416,114912589840528),(1438,100059182391311),(1444,105557411618831),(1493,124806650757288),(1503,132500950171782),(1506,9150620988537844391975),(1511,132505849667754),(1575,12886147105),(1592,1035883992542601231)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568132 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (w 0x1cdc2d6832b1621 0x166c2b780470bea 0x1c44d186311756 0x16c403e8275006a) (w 0xbc0084009801a 0x21b2005c00d0012 0x1f5c431879f033e 0x19dc36280888023)) (q (w 0x6b403d4015937a 0x18f43f54019801a 0x1bf419586088037 0x22c400a8783111e) (w 0x151c00c80110036 0x16c4005801701da 0x340098c4f000e 0x1601b80050596))) (q (q (w 0x19ec45e84a31089 0x222c0068013137a 0x2f3a003c00d0476 0x108c40e802b007e) (w 0x1f4c03a87ea8017 0xc63840118b62 0x18e400680130bda 0x1600780048007)) (q (w 0x5600680371075 0x1aba00cc00d027d 0x1a00dc5fb0076 0x3411d80eb121a) (w 0x182003c019002e 0x6c00987790042 0x54003800d0a2a 0x16e43ee4007806e)))) (q (q (q (w 0x20c44ae846f00be 0xdd40938005001a 0x265200ac005001a 0x16a445b8a7511a2) (w 0x23c200cc7e712aa 0x24d42a982450616 0x29d433a88c312c6 0x2714455801901f2)) (q (w 0x21bc4aa880d1116 0x66009800d0fce 0x253a00dc0370029 0x34211816f001a) (w 0x6400b401d800a 0x664228007003a 0x1f2408484f30015 0x108c0528053177e))) (q (q (w 0xa002c005001a 0x64002801701f2 0x23dc0084003800e 0x1400b80030fae) (w 0xe003801b0032 0x9e414083cb0ef5 0x16c437e81130026 0x20d441c800d0026)) (q (w 0xdc00c80030fa6 0x243403f80168007 0x1f9c4378001108a 0xdc00a8013001a) (w 0x16c4006860a8003 0x1e006807a800b 0x21b441a8b490095 0x4c0018001000e))))) (q (q (w 0x22e45e280808017 0x1413a85510026 0xc4c03a400d800e 0x142c20140158b62) (w 0x2cf44a285f903be 0x5441e88431072 0x4c0048017001a 0xc0058005000e)) (q (w 0x2400b400b8002 0x2c3eb88f70022 0x40018005000e 0x1af419e4001806e) (w 0x3c00084750066 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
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
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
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
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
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
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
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
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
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
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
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
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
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
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h48 h55 h56 h59 h61 h79 h95 h97 h103 h110 h112 h117 h125 h126
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u53 := (R u117 Z2700 117)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568132 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3995,(R u1 Z8 1),(R u1 Z8 1)⟩,Z962,(R u34 Z1811 34),(R u126 Z2998 126)⟩,⟨⟨Z309,(R Z4103 u103 103),Z309,Z309⟩,Z1190,Z2083,Z3467⟩,⟨Z536,(R u95 Z1372 95),(R Z2271 u112 112),Z3706⟩,⟨(R Z721 u110 110),(R u126 Z1533 126),Z2647,Z3904⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4022 u103 103),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1008 82),Z1854,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z386,Z4126,Z386,Z386⟩,Z1228,(R Z2115 u97 97),Z3546⟩,⟨Z599,Z1420,(R u48 Z2330 48),Z3764⟩,⟨(R u48 Z784 48),(R u127 (R u95 Z1594 95) 127),Z2699,(R Z3928 u103 103)⟩⟩,⟨⟨⟨Z185,Z4043,Z185,Z185⟩,Z1070,(R u98 Z1943 98),Z3317⟩,⟨(R u65 Z437 65),Z1277,Z2174,Z3602⟩,⟨Z624,Z1447,(R u48 Z2446 48),Z3835⟩,⟨(R u18 (R u1 Z833 1) 18),Z1643,Z2897,Z3951⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4065,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1132,(R u48 Z2026 48),Z3385⟩,⟨(R Z510 u66 66),(R u82 Z1323 82),(R u48 Z2229 48),Z3651⟩,⟨Z663,(R u95 Z1484 95),(R u98 (R u82 Z2577 82) 98),Z3880⟩,⟨(R u82 Z910 82),Z1751,Z2947,(R Z3973 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4004,(R u65 Z26 65),(R u65 Z26 65)⟩,Z970,(R u98 Z1826 98),(R u126 Z3010 126)⟩,⟨⟨Z316,(R Z4108 u103 103),Z316,Z316⟩,Z1211,Z2093,Z3493⟩,⟨Z547,Z1394,Z2283,Z3724⟩,⟨Z726,Z1538,(R Z2673 u56 56),Z3910⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4027,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1021,(R u117 Z1886 117),(R u126 Z3221 126)⟩,⟨⟨Z402,Z4131,Z402,Z402⟩,Z1235,(R u34 Z2125 34),Z3574⟩,⟨Z607,Z1428,(R u48 Z2344 48),Z3774⟩,⟨(R u48 Z790 48),Z1617,(R (R (R u117 Z2747 117) u119 119) u125 125),(R Z3936 u56 56)⟩⟩,⟨⟨⟨Z194,Z4048,Z194,Z194⟩,(R u18 Z1087 18),Z1959,Z3323⟩,⟨(R u65 Z446 65),Z1285,(R Z2195 u59 59),Z3617⟩,⟨Z632,Z1464,(R u48 Z2456 48),Z3841⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 (R u1 Z1666 1) 34),(R (R Z2907 u119 119) u128 128),Z3958⟩⟩,⟨⟨⟨Z276,Z4071,Z276,Z276⟩,(R (R Z1153 u31 31) u55 55),Z2056,Z3424⟩,⟨Z518,(R u82 Z1332 82),(R u48 Z2236 48),Z3670⟩,⟨(R Z668 u79 79),Z1500,Z2594,Z3884⟩,⟨Z917,Z1769,(R (R Z2960 u123 123) u125 125),(R Z3978 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4011,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u18 Z981 18),(R u98 Z1836 98),(R Z3093 u59 59)⟩,⟨⟨Z320,Z4114,Z320,Z320⟩,Z1215,Z2100,Z3503⟩,⟨(R Z559 u79 79),Z1400,(R Z2299 u61 61),Z3739⟩,⟨(R Z748 u31 31),(R u126 Z1542 126),Z2681,Z3915⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4032,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1046 u53 53),(R (R Z1900 u97 97) u103 103),(R (R u126 (R (R Z3227 u110 110) u125 125) 126) u128 128)⟩,⟨⟨Z406,Z4148,Z406,Z406⟩,Z1247,(R u98 Z2145 98),Z3579⟩,⟨Z615,Z1433,(R u63 (R u48 Z2390 48) 63),Z3791⟩,⟨(R u48 Z796 48),(R Z1629 u31 31),(R u126 (R u117 Z2781 117) 126),Z3941⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4054,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1113 82),(R Z1979 u55 55),Z3328⟩,⟨(R u65 Z452 65),(R u18 Z1290 18),(R (R Z2217 u111 111) u123 123),Z3632⟩,⟨Z638,(R (R Z1471 u31 31) u61 61),Z2488,Z3854⟩,⟨(R u18 Z891 18),(R u34 (R Z1729 u2 2) 34),Z2912,(R Z3963 u79 79)⟩⟩,⟨⟨⟨Z288,Z4076,Z288,Z288⟩,(R u95 Z1160 95),(R (R Z2062 u103 103) u112 112),Z3439⟩,⟨Z525,Z1343,Z2252,Z3688⟩,⟨Z697,Z1506,(R (R Z2620 u55 55) u59 59),Z3896⟩,⟨Z935,Z1782,Z2968,Z3983⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4017,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z998 82),(R u98 Z1840 98),Z3111⟩,⟨⟨Z353,(R Z4120 u56 56),Z353,Z353⟩,Z1224,Z2109,Z3536⟩,⟨Z590,Z1406,(R (R (R Z2323 u110 110) u111 111) u125 125),Z3758⟩,⟨Z778,(R u127 (R u95 Z1583 95) 127),Z2692,Z3922⟩⟩,⟨⟨⟨Z174,(R Z4038 u103 103),Z174,Z174⟩,(R u117 Z1058 117),(R u34 Z1916 34),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨(R u1 Z421 1),Z4156,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1265,(R u98 Z2158 98),Z3593⟩,⟨Z619,Z1439,(R u63 Z2398 63),Z3800⟩,⟨Z817,(R u95 Z1634 95),(R u126 (R u117 Z2788 117) 126),Z3945⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4059,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1121 82),Z2011,Z3339⟩,⟨Z489,(R u18 Z1303 18),(R (R Z2222 u111 111) u123 123),Z3639⟩,⟨Z651,(R u95 Z1476 95),(R Z2538 u97 97),Z3864⟩,⟨(R u82 Z903 82),(R u98 Z1739 98),(R (R Z2934 u59 59) u61 61),(R Z3967 u79 79)⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4091,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1182,Z2070,Z3462⟩,⟨Z531,(R (R Z1364 u31 31) u59 59),Z2259,Z3696⟩,⟨Z714,(R Z1525 u62 62),(R (R Z2641 u119 119) u123 123),Z3900⟩,⟨Z950,(R u34 Z1800 34),(R u126 Z2992 126),Z3987⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3996,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z963,(R u34 Z1812 34),(R u126 Z3003 126)⟩,⟨⟨Z310,(R Z4104 u103 103),Z310,Z310⟩,Z1196,Z2086,Z3488⟩,⟨Z541,(R u95 Z1373 95),(R Z2275 u112 112),Z3716⟩,⟨(R Z722 u110 110),Z1534,Z2655,(R Z3906 u103 103)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4023,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z1009 82),Z1867,(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z391,Z4127,Z391,Z391⟩,Z1229,Z2117,Z3559⟩,⟨Z600,Z1423,(R u48 Z2331 48),Z3765⟩,⟨Z785,(R u127 (R u95 Z1597 95) 127),(R u117 Z2732 117),Z3929⟩⟩,⟨⟨⟨Z186,Z4044,Z186,Z186⟩,Z1076,(R u98 Z1944 98),Z3318⟩,⟨(R u65 Z440 65),Z1280,Z2179,Z3613⟩,⟨Z628,Z1452,(R u48 Z2448 48),Z3837⟩,⟨(R u18 (R u1 Z836 1) 18),Z1649,Z2898,Z3953⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4067 u103 103),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1135,(R u48 Z2029 48),Z3392⟩,⟨Z512,(R u82 Z1325 82),(R u48 Z2230 48),Z3654⟩,⟨Z664,(R u95 Z1485 95),(R u98 (R u82 Z2583 82) 98),Z3881⟩,⟨(R u82 Z912 82),Z1754,Z2948,(R Z3974 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4005,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z971 18),(R u98 Z1827 98),Z3015⟩,⟨⟨Z317,(R (R Z4110 u56 56) u103 103),Z317,Z317⟩,Z1212,Z2094,Z3495⟩,⟨Z548,Z1395,Z2285,Z3733⟩,⟨Z729,(R u126 Z1539 126),Z2678,Z3911⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4028,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1023,Z1887,(R (R u126 (R (R Z3224 u110 110) u125 125) 126) u128 128)⟩,⟨⟨Z403,(R Z4145 u56 56),Z403,Z403⟩,Z1236,(R u34 Z2128 34),Z3575⟩,⟨Z612,Z1429,(R Z2354 u62 62),Z3784⟩,⟨(R u48 Z792 48),Z1618,(R (R (R u117 Z2748 117) u119 119) u125 125),Z3937⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4050,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1103 82),Z1962,Z3324⟩,⟨(R u65 Z447 65),Z1286,(R Z2196 u59 59),Z3618⟩,⟨Z633,(R Z1468 u31 31),(R u48 Z2458 48),Z3847⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 (R u1 Z1668 1) 34),(R (R Z2909 u119 119) u128 128),Z3959⟩⟩,⟨⟨⟨Z281,Z4072,Z281,Z281⟩,(R (R Z1154 u31 31) u55 55),(R (R Z2058 u103 103) u112 112),Z3427⟩,⟨Z519,(R u82 Z1334 82),(R u48 Z2240 48),Z3680⟩,⟨(R Z670 u79 79),Z1501,(R (R Z2615 u55 55) u59 59),Z3885⟩,⟨Z922,Z1770,(R (R Z2961 u123 123) u125 125),(R Z3979 u79 79)⟩⟩⟩,⟨⟨⟨⟨Z88,Z4012,Z88,Z88⟩,(R u18 Z983 18),(R u98 Z1837 98),(R Z3094 u59 59)⟩,⟨⟨Z323,Z4116,Z323,Z323⟩,Z1218,Z2102,Z3505⟩,⟨(R Z564 u79 79),Z1401,(R Z2300 u61 61),Z3745⟩,⟨(R Z749 u31 31),(R u126 Z1545 126),Z2682,Z3916⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4034,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1048 u53 53),Z1905,(R u126 (R (R Z3228 u110 110) u125 125) 126)⟩,⟨⟨(R u1 Z411 1),Z4149,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1248,(R u98 Z2151 98),Z3581⟩,⟨Z616,Z1436,(R u63 (R u48 Z2392 48) 63),Z3792⟩,⟨(R u48 Z797 48),(R Z1630 u31 31),(R u117 Z2782 117),Z3942⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4055,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1114 82),(R Z1982 u55 55),Z3333⟩,⟨Z455,(R u18 Z1293 18),(R Z2218 u111 111),Z3633⟩,⟨Z640,(R (R Z1473 u31 31) u61 61),(R Z2511 u53 53),Z3858⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1735 98),Z2920,(R Z3964 u79 79)⟩⟩,⟨⟨⟨Z289,Z4077,Z289,Z289⟩,(R u95 Z1163 95),Z2064,Z3445⟩,⟨Z528,Z1344,Z2253,Z3689⟩,⟨Z702,Z1508,Z2623,(R Z3897 u79 79)⟩,⟨Z938,Z1792,Z2969,Z3984⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4018,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z999 82),(R u98 Z1841 98),Z3112⟩,⟨⟨Z378,Z4121,Z378,Z378⟩,Z1225,(R Z2111 u97 97),Z3539⟩,⟨Z593,Z1407,(R (R (R Z2325 u110 110) u111 111) u125 125),Z3760⟩,⟨Z780,(R u127 (R u95 Z1586 95) 127),Z2693,Z3923⟩⟩,⟨⟨⟨Z175,Z4039,Z175,Z175⟩,(R u117 Z1059 117),(R u98 Z1932 98),(R u63 (R u48 Z3270 48) 63)⟩,⟨⟨(R u1 Z423 1),(R Z4162 u56 56),(R u1 Z423 1),(R u1 Z423 1)⟩,Z1267,(R u98 Z2163 98),Z3595⟩,⟨Z620,Z1440,(R u63 Z2399 63),Z3823⟩,⟨Z820,(R u95 Z1635 95),(R u126 Z2793 126),Z3946⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4061 u56 56),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1126,(R u48 Z2013 48),Z3341⟩,⟨Z497,(R u18 Z1306 18),Z2223,Z3641⟩,⟨Z652,Z1478,(R u34 (R u18 Z2551 18) 34),Z3866⟩,⟨(R u82 Z906 82),(R u98 Z1742 98),(R (R Z2935 u59 59) u61 61),(R (R Z3969 u79 79) u103 103)⟩⟩,⟨⟨⟨Z300,(R Z4095 u56 56),Z300,Z300⟩,Z1184,Z2076,Z3463⟩,⟨Z532,(R (R Z1366 u31 31) u59 59),Z2265,Z3697⟩,⟨Z718,(R Z1526 u62 62),(R (R Z2642 u119 119) u123 123),Z3901⟩,⟨Z951,(R u34 Z1801 34),Z2994,Z3988⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3997,(R u65 Z24 65),(R u65 Z24 65)⟩,Z964,(R u34 Z1814 34),(R u126 Z3004 126)⟩,⟨⟨Z314,(R Z4106 u103 103),Z314,Z314⟩,Z1199,Z2089,Z3489⟩,⟨Z542,(R u95 Z1384 95),Z2276,Z3719⟩,⟨(R Z723 u110 110),(R u126 Z1535 126),Z2656,Z3907⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4024,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z1011 82),(R Z1875 u53 53),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z400,(R Z4129 u56 56),Z400,Z400⟩,Z1230,(R u34 Z2119 34),Z3560⟩,⟨Z605,Z1424,(R u48 Z2333 48),Z3771⟩,⟨(R u48 Z786 48),(R u95 (R Z1600 u79 79) 95),(R u117 Z2733 117),Z3930⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z4046 u56 56),(R Z190 u66 66),(R Z190 u66 66)⟩,(R u18 Z1077 18),(R u98 Z1950 98),Z3319⟩,⟨(R u65 Z441 65),Z1282,(R Z2191 u59 59),Z3614⟩,⟨Z630,Z1453,(R u48 Z2450 48),Z3839⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z1658 u128 128),Z2901,Z3954⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4068,(R Z270 u2 2),(R Z270 u2 2)⟩,Z1141,(R Z2034 u56 56),Z3395⟩,⟨Z513,(R u82 Z1328 82),Z2233,Z3665⟩,⟨(R Z665 u79 79),(R u95 Z1487 95),(R u98 (R u82 Z2586 82) 98),Z3882⟩,⟨(R u82 Z914 82),Z1763,Z2958,(R Z3975 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4009 u56 56),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z972 18),(R u98 Z1828 98),Z3071⟩,⟨⟨Z318,(R Z4111 u103 103),Z318,Z318⟩,Z1213,Z2096,Z3496⟩,⟨Z554,Z1398,Z2294,Z3735⟩,⟨Z735,Z1540,Z2679,Z3912⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4030 u56 56),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1025,(R u117 Z1888 117),(R (R u126 (R Z3225 u125 125) 126) u128 128)⟩,⟨⟨Z404,(R Z4146 u56 56),Z404,Z404⟩,Z1239,(R u34 Z2134 34),Z3577⟩,⟨Z613,Z1430,(R u63 (R u48 Z2385 48) 63),Z3787⟩,⟨(R u48 Z793 48),Z1620,(R (R (R u117 Z2750 117) u119 119) u125 125),Z3938⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4051,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1107 82),Z1965,Z3325⟩,⟨(R u65 Z449 65),Z1287,Z2198,Z3619⟩,⟨Z634,(R (R Z1469 u31 31) u61 61),(R u48 Z2459 48),Z3848⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 (R u1 Z1669 1) 34),(R (R Z2910 u119 119) u128 128),(R Z3961 u79 79)⟩⟩,⟨⟨⟨Z282,Z4073,Z282,Z282⟩,(R (R Z1155 u31 31) u55 55),(R (R Z2059 u103 103) u112 112),Z3428⟩,⟨Z522,Z1337,(R u48 Z2241 48),Z3684⟩,⟨Z671,Z1502,(R (R Z2616 u55 55) u59 59),Z3886⟩,⟨Z926,Z1780,(R (R Z2964 u123 123) u125 125),Z3981⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4013,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u18 Z985 18),(R u98 Z1838 98),(R Z3096 u59 59)⟩,⟨⟨Z332,Z4117,Z332,Z332⟩,Z1222,Z2103,Z3521⟩,⟨Z565,Z1403,(R Z2302 u61 61),Z3749⟩,⟨(R Z750 u31 31),(R u126 Z1546 126),Z2690,Z3918⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4035,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u117 Z1053 117),(R u34 Z1906 34),(R (R u126 (R Z3229 u110 110) 126) u128 128)⟩,⟨⟨(R u1 Z417 1),Z4150,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1259,(R u98 Z2152 98),Z3589⟩,⟨Z617,Z1437,(R u63 Z2394 63),Z3793⟩,⟨Z814,(R Z1631 u31 31),(R u117 Z2783 117),Z3943⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4057,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z1115 82),(R Z1983 u55 55),Z3335⟩,⟨Z478,(R u18 Z1297 18),(R (R Z2219 u111 111) u123 123),Z3635⟩,⟨Z643,(R u95 Z1474 95),(R Z2513 u53 53),Z3860⟩,⟨(R u82 Z901 82),(R u98 Z1736 98),Z2922,(R Z3965 u79 79)⟩⟩,⟨⟨⟨Z293,(R Z4079 u103 103),Z293,Z293⟩,(R u95 Z1169 95),Z2065,Z3456⟩,⟨Z529,Z1349,Z2257,Z3690⟩,⟨Z703,Z1512,Z2624,Z3898⟩,⟨Z940,(R (R Z1794 u97 97) u103 103),(R Z2990 u62 62),Z3985⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4019,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1000 82),Z1850,Z3113⟩,⟨⟨Z382,Z4122,Z382,Z382⟩,Z1226,(R Z2112 u97 97),Z3540⟩,⟨Z594,Z1412,(R (R (R Z2326 u110 110) u111 111) u125 125),Z3762⟩,⟨(R u48 Z781 48),(R u127 (R u95 Z1588 95) 127),Z2696,Z3924⟩⟩,⟨⟨⟨Z176,Z4040,Z176,Z176⟩,(R u117 Z1065 117),(R u98 Z1937 98),(R u63 Z3271 63)⟩,⟨⟨(R u1 Z424 1),(R Z4163 u56 56),(R u1 Z424 1),(R u1 Z424 1)⟩,Z1268,(R Z2166 u110 110),Z3596⟩,⟨Z621,Z1441,(R u63 Z2401 63),Z3830⟩,⟨(R (R Z826 u79 79) u112 112),(R u95 Z1637 95),(R u126 Z2794 126),(R Z3949 u103 103)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4062,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1129,(R u48 Z2016 48),Z3359⟩,⟨Z498,(R u82 Z1316 82),(R u48 Z2224 48),Z3642⟩,⟨Z653,Z1479,(R u34 (R u18 Z2557 18) 34),Z3868⟩,⟨(R u82 Z907 82),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2938 u59 59) u61 61),(R Z3970 u79 79)⟩⟩,⟨⟨⟨Z302,Z4097,Z302,Z302⟩,Z1185,Z2077,Z3464⟩,⟨Z533,(R (R Z1367 u31 31) u59 59),Z2269,Z3703⟩,⟨(R Z719 u110 110),(R u126 Z1530 126),(R (R Z2645 u119 119) u123 123),Z3902⟩,⟨Z952,(R u34 Z1802 34),Z2995,(R Z3993 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3998,(R u65 Z25 65),(R u65 Z25 65)⟩,Z966,Z1824,Z3007⟩,⟨⟨Z315,(R Z4107 u103 103),Z315,Z315⟩,(R Z1205 u56 56),Z2091,Z3491⟩,⟨Z546,(R Z1391 u123 123),Z2281,Z3722⟩,⟨Z725,(R u126 Z1536 126),(R Z2670 u56 56),Z3908⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4026,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1012 82),(R Z1877 u53 53),(R Z3123 u128 128)⟩,⟨⟨Z401,Z4130,Z401,Z401⟩,Z1231,(R u34 Z2122 34),Z3572⟩,⟨Z606,Z1426,(R u48 Z2342 48),Z3773⟩,⟨(R u48 Z787 48),Z1606,(R u117 Z2736 117),Z3934⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4047,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u18 Z1081 18),(R Z1955 u110 110),Z3321⟩,⟨(R u65 Z443 65),Z1283,(R Z2193 u59 59),Z3616⟩,⟨Z631,Z1455,(R u48 Z2453 48),Z3840⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 (R u1 Z1663 1) 34),(R (R Z2906 u119 119) u128 128),(R Z3957 u56 56)⟩⟩,⟨⟨⟨Z275,Z4069,Z275,Z275⟩,(R (R Z1151 u31 31) u55 55),Z2053,Z3422⟩,⟨Z517,(R u82 Z1329 82),(R u48 Z2235 48),Z3668⟩,⟨(R Z667 u79 79),(R Z1498 u125 125),(R u98 (R u82 Z2587 82) 98),Z3883⟩,⟨(R u82 (R Z916 u66 66) 82),Z1764,(R (R Z2959 u123 123) u125 125),(R (R Z3977 u56 56) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4010 u56 56),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z973 18),(R u98 Z1829 98),(R Z3092 u59 59)⟩,⟨⟨Z319,(R Z4112 u103 103),Z319,Z319⟩,Z1214,Z2097,Z3500⟩,⟨Z558,Z1399,(R Z2297 u61 61),Z3737⟩,⟨(R Z747 u31 31),(R u126 Z1541 126),Z2680,(R Z3914 u56 56)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4031,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1037,(R u117 Z1898 117),(R (R u126 (R (R Z3226 u110 110) u125 125) 126) u128 128)⟩,⟨⟨Z405,Z4147,Z405,Z405⟩,Z1242,(R u34 Z2135 34),Z3578⟩,⟨Z614,Z1432,(R u63 (R u48 Z2388 48) 63),Z3789⟩,⟨(R u48 Z795 48),(R Z1628 u31 31),(R (R (R u117 Z2752 117) u119 119) u125 125),(R Z3940 u79 79)⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4053 u103 103),(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1109 82),Z1971,Z3327⟩,⟨(R u65 Z450 65),Z1288,Z2211,Z3620⟩,⟨Z637,(R (R Z1470 u31 31) u61 61),(R u48 Z2460 48),Z3849⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1720 34),(R Z2911 u128 128),(R Z3962 u79 79)⟩⟩,⟨⟨⟨Z287,(R Z4075 u56 56),Z287,Z287⟩,(R u95 Z1157 95),(R (R Z2061 u103 103) u112 112),Z3434⟩,⟨Z524,Z1341,(R u48 Z2242 48),Z3686⟩,⟨Z690,Z1503,(R (R Z2619 u55 55) u59 59),Z3895⟩,⟨Z934,Z1781,Z2965,Z3982⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4014,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u82 Z997 82),(R u98 Z1839 98),Z3097⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4118,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,Z1223,Z2106,Z3524⟩,⟨Z588,Z1404,Z2320,Z3756⟩,⟨Z777,Z1547,Z2691,(R Z3919 u79 79)⟩⟩,⟨⟨⟨Z172,Z4036,Z172,Z172⟩,Z1057,(R u34 Z1910 34),(R u63 Z3235 63)⟩,⟨⟨(R u1 Z420 1),(R Z4154 u56 56),(R u1 Z420 1),(R u1 Z420 1)⟩,Z1260,(R u98 Z2157 98),Z3591⟩,⟨Z618,Z1438,(R u63 Z2396 63),Z3794⟩,⟨Z815,(R u95 Z1633 95),(R u126 (R u117 Z2787 117) 126),Z3944⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4058,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1120 82),(R Z1984 u55 55),Z3337⟩,⟨Z486,(R u18 Z1299 18),(R (R Z2221 u111 111) u123 123),Z3637⟩,⟨Z650,(R u95 Z1475 95),(R u117 Z2525 117),Z3861⟩,⟨(R u82 Z902 82),(R u98 Z1737 98),(R (R Z2933 u59 59) u61 61),(R Z3966 u79 79)⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4081,(R Z296 u66 66),(R Z296 u66 66)⟩,(R Z1178 u119 119),Z2067,Z3460⟩,⟨Z530,(R (R Z1363 u31 31) u59 59),Z2258,Z3691⟩,⟨Z705,Z1514,Z2630,Z3899⟩,⟨Z941,(R (R Z1795 u97 97) u103 103),(R Z2991 u62 62),Z3986⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4020,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1007 82),Z1852,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z383,Z4125,Z383,Z383⟩,Z1227,(R Z2114 u97 97),Z3543⟩,⟨Z595,Z1413,(R (R Z2328 u111 111) u125 125),Z3763⟩,⟨Z783,(R u127 (R u95 Z1592 95) 127),Z2697,Z3925⟩⟩,⟨⟨⟨Z184,Z4042,Z184,Z184⟩,(R u117 Z1069 117),(R u98 Z1938 98),(R u63 (R u48 Z3274 48) 63)⟩,⟨⟨(R u65 Z434 65),Z4165,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1271,Z2170,Z3598⟩,⟨Z622,Z1442,(R u63 Z2402 63),Z3833⟩,⟨(R (R Z827 u79 79) u112 112),(R u95 Z1640 95),Z2795,Z3950⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4063,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1130,(R u48 Z2020 48),Z3372⟩,⟨(R Z509 u66 66),(R u82 Z1319 82),(R u48 Z2228 48),Z3644⟩,⟨Z654,Z1481,(R u34 (R u18 Z2561 18) 34),Z3875⟩,⟨(R u82 Z909 82),Z1746,Z2946,(R Z3971 u79 79)⟩⟩,⟨⟨⟨Z308,Z4099,Z308,Z308⟩,Z1187,Z2080,Z3465⟩,⟨Z534,(R u95 Z1368 95),(R Z2270 u112 112),Z3704⟩,⟨(R Z720 u110 110),Z1532,(R (R Z2646 u119 119) u123 123),Z3903⟩,⟨Z953,(R u34 Z1810 34),(R u126 Z2997 126),(R Z3994 u103 103)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
