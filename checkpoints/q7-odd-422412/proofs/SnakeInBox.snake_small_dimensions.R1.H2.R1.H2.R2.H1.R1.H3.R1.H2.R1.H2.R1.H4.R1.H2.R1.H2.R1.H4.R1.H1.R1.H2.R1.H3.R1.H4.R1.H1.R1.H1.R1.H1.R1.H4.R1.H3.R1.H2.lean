import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s2568800 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 32439284424723) (lf 48384350666774) (lf 3244397)) (node (lf 5570224147) (lf 136901614297269) (lf 5973352481) (lf 5570224147)) (node (lf 120409073868947) (lf 1679561) (lf 129207784521898) (lf 120409073868947)) (node (lf 12416524425) (lf 14832738445) (lf 66527500640313) (lf 12416524425))) (node (node (lf 13355835527) (lf 1089973376620322962) (lf 66526426882073) (lf 1277980)) (node (lf 954862087250813074) (lf 33539064422427) (lf 57181517660230) (lf 954862087250813074)) (node (lf 121508719730829) (lf 126457260597382) (lf 131957301805228) (lf 121508719730829)) (node (lf 129205167022219) (lf 7583965261) (lf 7248511036) (lf 129205167022219))) (node (node (lf 5033385995) (lf 16443220149) (lf 51133398278171) (lf 102266795671606)) (node (lf 1253401) (lf 4094124077) (lf 66527500754985) (lf 1253401)) (node (lf 160532187676712) (lf 15638012041) (lf 64329148424243) (lf 160532187676712)) (node (lf 15906250925) (lf 133605361361107) (lf 3195173) (lf 15906250925))) (node (node (lf 13758603405) (lf 35737953558581) (lf 6241869909) (lf 128655746220096)) (node (lf 7969714099905612644488) (lf 1532087) (lf 1117020816129196200) (lf 7969714099905612644488)) (node (lf 100066833784966) (lf 128657491845258) (lf 66528306159701) (lf 100066833784966)) (node (lf 7583703081) (lf 14564368595) (lf 3178821) (lf 7583703081)))) (node (node (node (lf 9799024774) (lf 11289920813158069854226) (lf 118211661586583) (lf 3342709)) (node (lf 14161191059) (lf 136901614297241) (lf 5906235424) (lf 14161191059)) (node (lf 981886983818403978) (lf 1630279) (lf 7315742797) (lf 981886983818403978)) (node (lf 1400875) (lf 5436399631) (lf 66527433523256) (lf 1400875))) (node (node (lf 7305658333200028598407) (lf 7852171315) (lf 5973286937) (lf 128653330300956)) (node (lf 47832447000599) (lf 32438948806682) (lf 128108608643271) (lf 47832447000599)) (node (lf 8117414157133615939724) (lf 7047028807) (lf 62129655578672) (lf 8117414157133615939724)) (node (lf 3288703019) (lf 131955422757064) (lf 3227907) (lf 3288703019))) (node (node (lf 10403045515) (lf 31339772796967) (lf 50033282596890) (lf 128655075131446)) (node (lf 84122774184073) (lf 4362575901) (lf 13282196222757367775272) (lf 84122774184073)) (node (lf 12081004712) (lf 58829979623499) (lf 63779392602162) (lf 12081004712)) (node (lf 8707709976289488486540) (lf 133605092909203) (lf 3326245) (lf 8707709976289488486540))) (node (node (lf 9597698182) (lf 35737953558553) (lf 761933) (lf 126458467762266)) (node (lf 7969822190145161560200) (lf 35738221944865) (lf 58830516477995) (lf 7969822190145161560200)) (node (lf 3288670247) (lf 7315497035) (lf 8121131061) (lf 3288670247)) (node (lf 12953460909) (lf 14832836821) (lf 3162439) (lf 12953460909)))) (node (node (node (lf 4764852231) (lf 102816485367955) (lf 118761685827734) (lf 1245208)) (node (lf 12013756563) (lf 106115288604825) (lf 194621209362531) (lf 12013756563)) (node (lf 51131384569883) (lf 5839052807) (lf 7315497005) (lf 51131384569883)) (node (lf 3959775243) (lf 5369282574) (lf 1121530463204868280) (lf 3959775243))) (node (node (lf 13490135177) (lf 12416622771) (lf 136903762043081) (lf 1572928)) (node (lf 100615582834835) (lf 12550758555) (lf 1044962122311188646) (lf 100615582834835)) (node (lf 2214830105) (lf 14027399367) (lf 132506990739664) (lf 2214830105)) (node (lf 7315267629) (lf 63228026216531) (lf 3326211) (lf 7315267629))) (node (node (lf 13624369291) (lf 30790016876566) (lf 120960977617050) (lf 126456320278586)) (node (lf 101715094462601) (lf 103916399665309) (lf 132506789404841) (lf 101715094462601)) (node (lf 56628540153895) (lf 12175328519691929477130) (lf 134706483585203) (lf 56628540153895)) (node (lf 3221569574) (lf 1089988771796639890) (lf 3309867) (lf 3221569574))) (node (node (lf 792721504878035080) (lf 66524279136281) (lf 121510733389981) (lf 136354072559706)) (node (lf 50031738707979) (lf 35738154827808) (lf 58830449360938) (lf 50031738707979)) (node (lf 7046897705) (lf 14027432139) (lf 134706483601589) (lf 7046897705)) (node (lf 132504104607913) (lf 14832803989) (lf 3293523) (lf 132504104607913)))) (node (node (node (lf 11208302727) (lf 133603213598867) (lf 5973401673) (lf 126454038577176)) (node (lf 86321931657363) (lf 7084382990303170461848) (lf 16242229475) (lf 86321931657363)) (node (lf 103914654638221) (lf 118210990497927) (lf 130307900154029) (lf 103914654638221)) (node (lf 10994736881380184383498) (lf 7583965261) (lf 7852499005) (lf 10994736881380184383498))) (node (node (lf 1138699) (lf 12685090997) (lf 136903761928345) (lf 1917034)) (node (lf 118209782161559) (lf 35738222026797) (lf 66528037642343) (lf 118209782161559)) (node (lf 10805813401) (lf 14564335817) (lf 132506722107568) (lf 10805813401)) (node (lf 11611234445) (lf 12470512453668838203410) (lf 3244315) (lf 11611234445))) (node (node (lf 11610988683) (lf 12416639143) (lf 6241869909) (lf 136351925076026)) (node (lf 119307280490633) (lf 864795044787683500) (lf 136905372803241) (lf 119307280490633)) (node (lf 10847144912192706764806) (lf 129207314768011) (lf 134156727763122) (lf 10847144912192706764806)) (node (lf 1450033) (lf 6241820755) (lf 3326259) (lf 1450033))) (node (node (lf 936845490254889096) (lf 66524816023593) (lf 121510263619740) (lf 131957099724906)) (node (lf 120407060603027) (lf 869298094524989600) (lf 129758144512202) (lf 120407060603027)) (node (lf 15637749927) (lf 14832771277) (lf 136355885252788) (lf 15637749927)) (node (lf 1466419) (lf 48934106587159) (lf 3342691) (lf 1466419))))) (node (node (node (node (lf 1138823) (lf 63225878470707) (lf 47834259308566) (lf 3309933)) (node (lf 3422773267) (lf 136902151184567) (lf 6174736464) (lf 3422773267)) (node (lf 120409073868939) (lf 1745097) (lf 1941613) (lf 120409073868939)) (node (lf 15637881001) (lf 15906480269) (lf 66528238960728) (lf 15637881001))) (node (node (lf 11208417415) (lf 1482805) (lf 8120901717) (lf 102265050841116)) (node (lf 954862087519248530) (lf 32989308665898) (lf 57181517660198) (lf 954862087519248530)) (node (lf 6936696433977169445004) (lf 1646665) (lf 1974385) (lf 6936696433977169445004)) (node (lf 102266125508746) (lf 7583965257) (lf 3162371) (lf 102266125508746))) (node (node (lf 10403029131) (lf 16443154581) (lf 50583642456138) (lf 105565330604086)) (node (lf 31338296188951) (lf 4094124061) (lf 66528037642313) (lf 31338296188951)) (node (lf 1417385) (lf 8560262142083443769480) (lf 63228563054643) (lf 1417385)) (node (lf 12684992653) (lf 120410819158163) (lf 3227941) (lf 12684992653))) (node (node (lf 1171471) (lf 31339772813337) (lf 6241869853) (lf 131954281152576)) (node (lf 7969822190145161576596) (lf 12886425782) (lf 1117024664621220008) (lf 7969822190145161576596)) (node (lf 126455112851590) (lf 1679437) (lf 66528306159669) (lf 126455112851590)) (node (lf 7583834161) (lf 14832804051) (lf 3260741) (lf 7583834161)))) (node (node (node (lf 1105927) (lf 11289920815357093109778) (lf 118761685926086) (lf 3252619)) (node (lf 10403111059) (lf 106115288703129) (lf 1859683) (lf 10403111059)) (node (lf 981886983751221386) (lf 5839069255) (lf 7315742765) (lf 981886983751221386)) (node (lf 3959791659) (lf 5033746447) (lf 136905574121688) (lf 3959791659))) (node (node (lf 10268778631) (lf 4094107701) (lf 8120901657) (lf 133051376877596)) (node (lf 47832446984211) (lf 12685107379) (lf 128108608643239) (lf 47832446984211)) (node (lf 8117414155484147122316) (lf 5973352521) (lf 62129655382064) (lf 8117414155484147122316)) (node (lf 4094009387) (lf 1728595) (lf 3260675) (lf 4094009387))) (node (node (lf 11476787339) (lf 31339772698647) (lf 120410684874907) (lf 136351656640566)) (node (lf 101715094462613) (lf 4094074909) (lf 13282196226605859799080) (lf 101715094462613)) (node (lf 1368103) (lf 7181393995) (lf 63228495937586) (lf 1368103)) (node (lf 3288686631) (lf 133605361344659) (lf 3162407) (lf 3288686631))) (node (node (lf 11879424137) (lf 66524816023607) (lf 6241755165) (lf 128657491050586)) (node (lf 1269787) (lf 35737953509409) (lf 59380809351242) (lf 1269787)) (node (lf 7046766631) (lf 6241787981) (lf 13724918087124272185396) (lf 7046766631)) (node (lf 132504104607917) (lf 16443449557) (lf 3162443) (lf 132504104607917)))) (node (node (node (lf 4764917767) (lf 133603213615283) (lf 118211594469526) (lf 100065759117336)) (node (lf 14161240211) (lf 136902151184553) (lf 194621209395299) (lf 14161240211)) (node (lf 121506840682651) (lf 6912794631) (lf 13429734148749316948012) (lf 121506840682651)) (node (lf 7181131819) (lf 4966629390) (lf 136904768684216) (lf 7181131819))) (node (node (lf 13490266249) (lf 12685058227) (lf 119311441666201) (lf 1753174)) (node (lf 118207768879251) (lf 846779546229620890) (lf 127558852591782) (lf 118207768879251)) (node (lf 4362346525) (lf 14564270279) (lf 132506990739632) (lf 4362346525)) (node (lf 7315365933) (lf 50033618214931) (lf 3350935) (lf 7315365933))) (node (node (lf 13624500363) (lf 30239925518358) (lf 120960977551514) (lf 128655343566906)) (node (lf 119307280507017) (lf 103916399599773) (lf 136904835915977) (lf 119307280507017)) (node (lf 6912663591) (lf 129207314784459) (lf 133605898215603) (lf 6912663591)) (node (lf 3221569550) (lf 1089990970819895442) (lf 3162419) (lf 3221569550))) (node (node (lf 936836692953890952) (lf 35737953542169) (lf 121510666338508) (lf 128658296356966)) (node (lf 10404224881745549475850) (lf 35737886392352) (lf 130307900334283) (lf 10404224881745549475850)) (node (lf 11879653543) (lf 14832738507) (lf 136905641074869) (lf 11879653543)) (node (lf 16174686377) (lf 16443416725) (lf 3318163) (lf 16174686377)))) (node (node (node (lf 13355786375) (lf 837769598330101906) (lf 8120901719) (lf 131951596797976)) (node (lf 117108257235091) (lf 9150449853405433594024) (lf 16242262243) (lf 117108257235091)) (node (lf 121508719763613) (lf 127007083520135) (lf 132507057627309) (lf 121508719763613)) (node (lf 102815948431499) (lf 663625) (lf 7785513052) (lf 102815948431499))) (node (node (lf 1812062219) (lf 12416622741) (lf 1117012018962530504) (lf 1966192)) (node (lf 118209782145171) (lf 35738222026781) (lf 62129454243913) (lf 118209782145171)) (node (lf 106113677893785) (lf 15638077641) (lf 1085497268139327664) (lf 106113677893785)) (node (lf 15906218155) (lf 120410953392339) (lf 3244321) (lf 15906218155))) (node (node (lf 95118293049483) (lf 12282290327) (lf 6241869901) (lf 117660629778496)) (node (lf 119309428007061) (lf 851282596235411612) (lf 132506789159081) (lf 119309428007061)) (node (lf 127005875314855) (lf 128657491853515) (lf 133605831098546) (lf 127005875314855)) (node (lf 4362477613) (lf 6241853525) (lf 3211577) (lf 4362477613))) (node (node (lf 936845490254872712) (lf 66524816023577) (lf 6241853521) (lf 136355548954736)) (node (lf 102814874558603) (lf 630857) (lf 129758144512170) (lf 102814874558603)) (node (lf 12416589993) (lf 15906513101) (lf 2039929) (lf 12416589993)) (node (lf 32439284441139) (lf 48934106488855) (lf 3211625) (lf 32439284441139))))) (node (node (node (node (lf 1204359) (lf 63225610002451) (lf 119311441748167) (lf 3285391)) (node (lf 5570256915) (lf 101717107875993) (lf 6174736416) (lf 5570256915)) (node (lf 837755303000948874) (lf 1745101) (lf 7584194667) (lf 837755303000948874)) (node (lf 15637749897) (lf 8707854109071898132620) (lf 66528238960696) (lf 15637749897))) (node (node (lf 13355901063) (lf 3825639475) (lf 5973385241) (lf 105563585773596)) (node (lf 1237015) (lf 32989308665882) (lf 57181517430822) (lf 1237015)) (node (lf 8117288054694580748428) (lf 5436416071) (lf 62129722695729) (lf 8117288054694580748428)) (node (lf 128654404575370) (lf 16174948557) (lf 3187075) (lf 128654404575370))) (node (node (lf 11476770955) (lf 9002857885867424759956) (lf 50583642456090) (lf 117659958689846)) (node (lf 48930482233367) (lf 4362575925) (lf 66528037642281) (lf 48930482233367)) (node (lf 1482921) (lf 1663051) (lf 63779392733266) (lf 1482921)) (node (lf 15906349229) (lf 133605361377491) (lf 3260709) (lf 15906349229))) (node (node (lf 122891) (lf 66524279136309) (lf 761941) (lf 133053792796736)) (node (lf 7969822186296669536392) (lf 1581121) (lf 1925227) (lf 7969822186296669536392)) (node (lf 126456052375686) (lf 5436448843) (lf 7852679221) (lf 126456052375686)) (node (lf 62126769446957) (lf 16443416787) (lf 3293509) (lf 62126769446957)))) (node (node (node (lf 1543626759) (lf 100617462112403) (lf 118761685926038) (lf 3187075)) (node (lf 12013723795) (lf 136902151184565) (lf 63229100089443) (lf 12013723795)) (node (lf 1286173) (lf 6912811079) (lf 7584194637) (lf 1286173)) (node (lf 7181017131) (lf 5369315398) (lf 136905574121656) (lf 7181017131))) (node (node (lf 92919001325703) (lf 7852204085) (lf 136903762043093) (lf 1490998)) (node (lf 47832446984199) (lf 12685107371) (lf 127558852821190) (lf 47832446984199)) (node (lf 8117414157133615890572) (lf 7047094345) (lf 62129386946608) (lf 8117414157133615890572)) (node (lf 7315234859) (lf 50033618231379) (lf 3285391) (lf 7315234859))) (node (node (lf 13624270987) (lf 30790016974886) (lf 120960977617098) (lf 105565599039546)) (node (lf 119307280507029) (lf 106115557187757) (lf 136905372803303) (lf 119307280507029)) (node (lf 3691323431) (lf 6107521035) (lf 134706483716307) (lf 3691323431)) (node (lf 3288686607) (lf 1089990970954121427) (lf 3309863) (lf 3288686607))) (node (node (lf 14026907785) (lf 31339772715033) (lf 761885) (lf 131956025983066)) (node (lf 50031738724379) (lf 35738154893360) (lf 59380809351210) (lf 50031738724379)) (node (lf 3825606697) (lf 7315529805) (lf 136905641320661) (lf 3825606697)) (node (lf 16174686381) (lf 14564368533) (lf 3342667) (lf 16174686381)))) (node (node (node (lf 9597689991) (lf 133603213631667) (lf 1777753) (lf 102264782405656)) (node (lf 14161436819) (lf 136902151184537) (lf 133606435250403) (lf 14161436819)) (node (lf 103914386186389) (lf 12027736550504451858438) (lf 132507057873101) (lf 103914386186389)) (node (lf 7181000715) (lf 1712209) (lf 7852630109) (lf 7181000715))) (node (node (lf 110512261243017) (lf 12148170901) (lf 136903762043033) (lf 1785946)) (node (lf 100615582834823) (lf 1548349) (lf 127008761233574) (lf 100615582834823)) (node (lf 4362346521) (lf 15638012103) (lf 1085497268139327664) (lf 4362346521)) (node (lf 11879686315) (lf 63227757748243) (lf 3211543) (lf 11879686315))) (node (node (lf 7453250302387237781643) (lf 12416639155) (lf 120410617757850) (lf 131953878499386)) (node (lf 119309428007063) (lf 106115557138589) (lf 136904835915945) (lf 119309428007063)) (node (lf 6912532487) (lf 120410282221707) (lf 134156727894226) (lf 6912532487)) (node (lf 3221536782) (lf 1744981) (lf 3277107) (lf 3221536782))) (node (node (lf 936845489046913160) (lf 66524816023605) (lf 121510666338460) (lf 131956831289446)) (node (lf 10404368996933625331722) (lf 12953559225) (lf 130307900334251) (lf 10404368996933625331722)) (node (lf 12416524455) (lf 15906480331) (lf 136355885498580) (lf 12416524455)) (node (lf 16174817457) (lf 9003002018649834406036) (lf 3162467) (lf 16174817457)))) (node (node (node (lf 10134610055) (lf 1089971177462849682) (lf 5973401625) (lf 133051108442136)) (node (lf 99516339658901) (lf 1531963) (lf 1892455) (lf 99516339658901)) (node (lf 103914386137229) (lf 127008023044231) (lf 131957302050988) (lf 103914386137229)) (node (lf 129205167038635) (lf 7583965257) (lf 7785513020) (lf 129205167038635))) (node (node (lf 2885804043) (lf 16443187381) (lf 1117012018828214424) (lf 1982578)) (node (lf 819738705199775878) (lf 4362575931) (lf 62129454243881) (lf 819738705199775878)) (node (lf 12953329821) (lf 14027399305) (lf 1990771) (lf 12953329821)) (node (lf 12685025453) (lf 133605092925651) (lf 3293473) (lf 12685025453))) (node (node (lf 112710479093899) (lf 828762948696850582) (lf 761947) (lf 119859653066816)) (node (lf 119309428007049) (lf 1581243) (lf 136904835670185) (lf 119309428007049)) (node (lf 127004935774343) (lf 119860459298954) (lf 2007157) (lf 127004935774343)) (node (lf 7583703085) (lf 7852466261) (lf 3277113) (lf 7583703085))) (node (node (lf 1204243) (lf 94300641436780481642561560) (lf 6241853473) (lf 136355683172466)) (node (lf 120407060603019) (lf 696397) (lf 1062978719843958954) (lf 120407060603019)) (node (lf 11879653513) (lf 14027432077) (lf 66528306077785) (lf 11879653513)) (node (lf 63225610018867) (lf 48384350765126) (lf 3309929) (lf 63225610018867))))) (node (node (node (node (lf 1204363) (lf 63225878437907) (lf 119311441649815) (lf 3309941)) (node (lf 10403094675) (lf 136901614297257) (lf 6174670880) (lf 10403094675)) (node (lf 981886983818403986) (lf 14228750536) (lf 62129722712109) (lf 981886983818403986)) (node (lf 8560118009301034123400) (lf 5436432455) (lf 66528238829624) (lf 8560118009301034123400))) (node (node (lf 13356032135) (lf 4094074931) (lf 8120901705) (lf 119857237147676)) (node (lf 30238247673875) (lf 32989308600346) (lf 56631426072614) (lf 30238247673875)) (node (lf 8117414157133615939732) (lf 5973286983) (lf 62129655578704) (lf 8117414157133615939732)) (node (lf 1417261) (lf 16174948553) (lf 3195139) (lf 1417261))) (node (node (lf 13624254603) (lf 1499191) (lf 50583642390554) (lf 126456051843126)) (node (lf 48932092846103) (lf 4362575917) (lf 13282160193960348811304) (lf 48932092846103)) (node (lf 1482925) (lf 6107537483) (lf 63779392733234) (lf 1482925)) (node (lf 15906218125) (lf 120410953375891) (lf 3309861) (lf 15906218125))) (node (node (lf 122887) (lf 35737953558569) (lf 6241820701) (lf 136352327729216)) (node (lf 7969822190145161576584) (lf 35738222010401) (lf 59930565173323) (lf 7969822190145161576584)) (node (lf 1384489) (lf 6241755211) (lf 8121131093) (lf 1384489)) (node (lf 62126769446953) (lf 14295916693) (lf 3342661) (lf 62126769446953)))) (node (node (node (lf 2617368583) (lf 133602945179827) (lf 972895731106496662) (lf 3219847)) (node (lf 14161207443) (lf 136901614280857) (lf 194620672491619) (lf 14161207443)) (node (lf 33537319477275) (lf 6912925767) (lf 7584194605) (lf 33537319477275)) (node (lf 58827831877675) (lf 5369315342) (lf 136905573990584) (lf 58827831877675))) (node (node (lf 11342651529) (lf 7852236853) (lf 119311441764505) (lf 1523770)) (node (lf 10256632912558071889926) (lf 12550824107) (lf 127558852821158) (lf 10256632912558071889926)) (node (lf 1318945) (lf 7047159881) (lf 132507057856689) (lf 1318945)) (node (lf 4094042157) (lf 63227757764691) (lf 3293443) (lf 4094042157))) (node (node (lf 11476885643) (lf 30790016974870) (lf 990912328639266970) (lf 119859250413626)) (node (lf 101715631349911) (lf 106115557187741) (lf 132506789404873) (lf 101715631349911)) (node (lf 6912548903) (lf 7181262859) (lf 134706483716275) (lf 6912548903)) (node (lf 2886000655) (lf 981902380739747986) (lf 3162411) (lf 2886000655))) (node (node (lf 14027202697) (lf 66524279136297) (lf 121510733455517) (lf 133055537627226)) (node (lf 50031738707987) (lf 35738154893344) (lf 59380809154602) (lf 50031738707987)) (node (lf 7046832169) (lf 7315628109) (lf 136905641320629) (lf 7046832169)) (node (lf 12953460905) (lf 16443482325) (lf 3162451) (lf 12953460905)))) (node (node (node (lf 10134560903) (lf 133602945163411) (lf 5973401685) (lf 105563317338136)) (node (lf 7748434236364146507923) (lf 136901614182553) (lf 15705358563) (lf 7748434236364146507923)) (node (lf 121508719730843) (lf 127008023060679) (lf 132507057873069) (lf 121508719730843)) (node (lf 58827831861259) (lf 663629) (lf 7852630077) (lf 58827831861259))) (node (node (lf 900812294652502150) (lf 16443154611) (lf 136903762026649) (lf 1884262)) (node (lf 118207768879239) (lf 35738222026805) (lf 1908841) (lf 118207768879239)) (node (lf 1297071879269613592) (lf 13490512009) (lf 132506990543024) (lf 1297071879269613592)) (node (lf 12684992683) (lf 12470512451469814947858) (lf 3277079) (lf 12684992683))) (node (node (lf 10537246859) (lf 101717107957911) (lf 1810525) (lf 133053390143546)) (node (lf 101715094446217) (lf 106115557073053) (lf 136905372803273) (lf 101715094446217)) (node (lf 56628540137479) (lf 129206375243915) (lf 134156727894194) (lf 56628540137479)) (node (lf 2818883598) (lf 5973385299) (lf 3309875) (lf 2818883598))) (node (node (lf 936845490254889100) (lf 35737953443865) (lf 121510666272924) (lf 133056342933606)) (node (lf 102814874558611) (lf 12953526449) (lf 130307900137643) (lf 102814874558611)) (node (lf 11342766217) (lf 13758980237) (lf 134706416484532) (lf 11342766217)) (node (lf 1080969475564863656) (lf 1761367) (lf 3309923) (lf 1080969475564863656)))) (node (node (node (lf 11208351879) (lf 1089973376486105234) (lf 66526426882121) (lf 136349643374616)) (node (lf 117108525703317) (lf 33539064487963) (lf 57731273482311) (lf 117108525703317)) (node (lf 121508719730837) (lf 117661167575174) (lf 130307833036972) (lf 121508719730837)) (node (lf 129204227498123) (lf 925777) (lf 7785381948) (lf 129204227498123))) (node (node (lf 5033287691) (lf 12685058197) (lf 1794139) (lf 2031736)) (node (lf 963870385950048390) (lf 4094124085) (lf 66527500755017) (lf 963870385950048390)) (node (lf 12953329817) (lf 15638143177) (lf 64329148555347) (lf 12953329817)) (node (lf 11879686285) (lf 118211795902611) (lf 3178789) (lf 11879686285))) (node (node (lf 11611119757) (lf 1515577) (lf 6241869853) (lf 126456722931776)) (node (lf 6789122479188201341064) (lf 1581239) (lf 1080992019110232232) (lf 6789122479188201341064)) (node (lf 127005875298439) (lf 128656552321162) (lf 8121131123) (lf 127005875298439)) (node (lf 4362477609) (lf 7852499029) (lf 3350935) (lf 4362477609))) (node (node (lf 3422740499) (lf 101717107974297) (lf 6241787937) (lf 3422740499)) (node (lf 120409073885339) (lf 178126521466952) (lf 129758144315562) (lf 120409073885339)) (node (lf 15637815465) (lf 15906611405) (lf 66528305946681) (lf 15637815465)) (node (lf 63225878454323) (lf 48384350765078) (lf 3342697) (lf 63225878454323))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc1a33fc39f0719 0x54c25346818672 0x12e421586188d07 0x19ec215861a8d0b) (w 0x1a2624a84ac8d0f 0x160a345c433060d 0x5e4271468d8972 0x1a461b886808d1f)) (q (w 0x742349c385060d 0x78c179469582a6 0x1a6605b84108d2f 0x18bc34dc19303a5) (w 0x1a7e20d84888d3b 0x174a350c2190011 0x50410485bf0c1a 0x1a8e135824c8ba7))) (q (q (w 0x15e2352c2bd05d9 0xafc2ce46a7847a 0x131429446a98ad2 0xce420846ab83c2) (w 0xcc419046ad8662 0x1ac6118821a8d5f 0x164a359c2bd05dd 0xa1406f46b5886a)) (q (w 0x3e407e80088d6f 0x2235dc64f0d73 0x1afe07b86bd81f6 0x16cc2f346bb8d76) (w 0x1a2a360c5c905fe 0xf14205468b885e 0x42400381068d87 0x4260fc82a4820f)))) (q (q (q (w 0x1916322841b0c95 0x18c2362c4350b1d 0x183c2e046c785e2 0x17522edc1410bb6) (w 0x16b62e2820b0b5a 0x17222e2c5e105fd 0x11422d9c1410b66 0xf1c20645c9811e)) (q (w 0xfc408f80a28bab 0x12e425240a3847e 0x1b2e24686388d93 0x1032366c4710249) (w 0x1b4621786cf877e 0x1b4e0b981790a71 0x14dc299833b09c1 0xce419f85388dab))) (q (q (w 0x14427f849a8daf 0x1b6e1bd85208db3 0xb0c36ec193054d 0x11402580708dbf) (w 0x1b8e0c183428dc3 0x16fc372c60d0b45 0x654373c1410002 0x15842c346e9831a)) (q (w 0x1bae2af863e8ac3 0x2376c19303ad 0x15222d1c5a50b46 0x9ac30f45a58abe) (w 0x115c2cd461f84d2 0x13c02885008ddf 0x12c02685008de3 0x1bd613586308de7))))) (q (q (q (q (w 0x114237bc4b70685 0x80c15246f98202 0x1bf60c984ee8df7 0x17ba37fc1530499) (w 0x17aa2f7c5e10c1a 0x14142d045eb8c1a 0x199e13886668e03 0x14aa381c3c508a9)) (q (w 0xfa418347058a0a 0x14dc0bf84e08e0f 0xf8c18347098a62 0x164c11e85768e17) (w 0x12dc2c9470d8b16 0x163c0c184de8e1f 0x1b942f047118b16 0x1b9a2f0c2ff0002))) (q (q (w 0x48a372c1fb0402 0x502389c05b05ae 0xcc18346c18d82 0x1c56199831e8067) (w 0x11d623a830508ed 0x1a6223bc3c50819 0xfbc2aa47178d16 0x162c0c1858e8e33)) (q (w 0x104c199840c8307 0x16b62d681408e37 0x1c761bc838100e9 0x1c7e22a837308a1) (w 0x161a390c2150ab5 0x117422147238abe 0x1c9e1d884448e4b 0xd1e1a3834d0bc1)))) (q (q (q (w 0x1144226805106bd 0xd7e16482ee869b 0xfd2394c37f0a3d 0x14ca203c409080e) (w 0x1414275472b83e2 0x1cbe26685388e5b 0x14e429881c10e51 0x1cc61a584f08e53)) (q (w 0x1ec03b8015006d 0x156c11b8578802b 0xe7c29347338aaa 0x1cde26884ae8e6b) (w 0x121239cc39b0911 0x115c242473b88ba 0x1cfe0b981628e7b 0x103a3a0c46d0909))) (q (q (w 0x179c17f440f8642 0x1d0e01580de8bcf 0x524290815d0e6d 0x1d1625c84a08e6f) (w 0x1a823a3c13505dd 0xc8420547498342 0x1d3616182a48e97 0x1d3e0548271049d)) (q (w 0x1d4620580250819 0x1d2a3a9c1350909 0xa1c2c9474b8ea2 0x1d561cf852a850f) (w 0x164a3abc30f07f9 0x1d6626a84af02ea 0x1d6e26a815b095d 0x1d762b7820f0aad)))))) (q (q (q (q (q (w 0xc7a3afc39f0905 0x1d8625684af004e 0x1a3e256868f0969 0x137a3b1c4cd0b15) (w 0x15742cf476582f2 0x17962f282fe8ecf 0x15523b4c3530899 0x17bc17f476b8916)) (q (w 0x1db6216874a8bdf 0x11523b7c4370b1d 0x12dc25047718206 0x13e4029835c8ee7) (w 0x1174243477589f6 0x1de6187867e8eef 0x163a3bdc4cd0a61 0x2cc36842838506))) (q (q (w 0x16be2d780008da3 0x22d8c5b10001 0x16a400045a78b4e 0x62d580008b53) (w 0x5022d5c5bf0281 0x170c0a045bf8b82 0x5062e381408b83 0x17d217fc5e305fd)) (q (w 0x18342f445c38c1a 0x172e30685ca8b8f 0x169a2e7c60d0b9d 0x183c2df45a78c1e) (w 0x16a630585a88b7f 0x22e0c60b0b81 0x181417f40018c0a 0x16f62f985bc85ff)))) (q (q (q (w 0x16ba2f1c5f30be1 0x17cc2f245af8be6 0x17662ef85d88bcb 0x1b622d8c5df0b61) (w 0x57c10d45df809e 0x2418e83ce8bd3 0x138429c45f1812a 0x17ce28f81c10286)) (q (w 0x1ac22fac0ed0e99 0x640b1425784ae 0x182e1bf85368c0b 0x183625f84c10d81) (w 0x1c622ebc5af0bad 0xf942ad460f87c6 0x70428f46d98aae 0x16ca38cc5310a72))) (q (q (w 0x15b43b1474d858e 0x1dae1d5876a8efb 0x17e23bfc095079d 0xeac2ac47818b62) (w 0x1ca626687288f07 0x14e43c2c1d905e1 0xc742094787899a 0x1e2e1a584428f13)) (q (w 0x167c2fa85410889 0x17d60dd85208a83 0x9c42c3478d8a02 0xc4418583468f1f) (w 0x17f62f285fc8f23 0x180e28985e50c05 0x17ec26347938366 0x1e0424745bf8b7e))))) (q (q (q (q (w 0x143c28686c08bf7 0x1e5628285268a1f 0x10323cbc4cd0ec1 0x3b42a047998756) (w 0x21c050454188c6 0x104a3cdc12d0252 0x17bc1db479d8042 0xc5600883148f3f)) (q (w 0x166a3d0c48b0a95 0x5b42c247a38abe 0x166a3d2c4c50a5a 0x23c1e947a78a0a) (w 0x144a3d4c4110816 0x133c25645138c02 0xeac2224601862e 0x1eb618b84ac8f57))) (q (q (w 0x17da3d7c3010ee9 0xede24883b70bc6 0xc561c783150719 0x14e234cc31d0d31) (w 0x341c947b183ea 0x13e2188c3110802 0x2e420847b3892a 0x1ede18b84b28f6b)) (q (w 0x1ee61b583670719 0xe3401f800d0b61 0x2041dc47bb8722 0x13e21dcc3fd0802) (w 0x5223dec51506a6 0x2dc20947bf85aa 0xe3401f83508f83 0xddc03947c38722)))) (q (q (q (w 0xdbc1b384ea86ef 0x1f1e0fa82f88f8b 0x1c0a3e4c5b30bfd 0xd6422947cb81fa) (w 0xbc0c347cd8206 0x12d419a84ae8f9f 0x1ecc1b987748fa3 0x26404b47d3892a)) (q (w 0x114c04983d08fab 0x79c13c86a48faf 0x1f6e15e82f08fb3 0x1f761ae8007079d) (w 0x167a3efc3ab07f9 0x79c17647e18afe 0x15a42b3850f04f2 0x14823f1c5a10b3e))) (q (q (w 0x1f9628084f9033a 0xe661cc850d0a4d 0x1f9e18183170f51 0x1fa618084cf0e31) (w 0xc1a3f5c3ab0a91 0x17d23f6c47108de 0x17d627c850106fe 0x1e1c3f7c395090d)) (q (w 0x1f0c2f585c48f0f 0x1f0e2fe84c88bd7 0x14da3f8c46d090d 0x9c0b047f383ea) (w 0x10423fac4af095a 0x163a3fbc3170862 0x1fee12f87f9882a 0x1d642c982590fe9))))))) (q (q (q (q (q (q (w 0xe942984259895e 0x135c18347fd8a2a 0x10c421683068fff 0x1eb626987ac9003) (w 0x200e23284170905 0x201625683330ec1 0x201e21c8437060d 0x1d8c404c3ef0e19)) (q (w 0xde4340480b899a 0x135c386468187d2 0x1f5c226480d8606 0x203e14a85928faf) (w 0x204612f81f904b9 0x15da409c2810b1d 0xbc07348158482 0x13ea40cc297102f))) (q (q (w 0xe7c3ca481b8916 0x207e1d88756903b 0x204a410c3950a6d 0x1d643fa48138ade) (w 0x20961e5855a9047 0xc1a413c2bd0f0d 0x84c2ac482986f2 0x17c038482b8ade)) (q (w 0x15543bf8556905b 0x1eb624a87ac8eff 0xc1a2a0c2c30a81 0x6ec0d1482f8a2a) (w 0x20ce1f283069063 0x151a41ac7ed08a5 0x25a2b2c56503fa 0x157c2cf409b8136)))) (q (q (q (w 0x7940f385b2906f 0x13040a884a283cb 0x20e611285d282a3 0x181e2f286070ad5) (w 0x181a41dc3730e0d 0x1032117c22f07ba 0x1552303c3c90176 0x20fe1de883d8ada)) (q (w 0x8be2d0822f0b35 0x14d2420c17b0a71 0xdd42f945358a06 0x210e119821a8be7) (w 0x1c2a2f9c5f30e11 0x7e42a5470b86e6 0x65e0cb84f0908b 0x1a3a423c3e107a5))) (q (q (w 0x164a347c4ad067e 0x582424c4d5052e 0xec41ff484b82e6 0xc1c1bf8530909b) (w 0x21461498592909f 0x15da40ac3ef1029 0x21562c6885387d6 0x215e19f817f09c5)) (q (w 0x21662b485670a1d 0x23e011808f0011 0x140242dc27b0c95 0xb0c2d0485d892a) (w 0x192e215864a90bf 0x218626184c50a1d 0x218e13a82c505dd 0xbbc116c22d0b3d))))) (q (q (q (q (w 0x77c2d54865858a 0x77c0a0486783b6 0x7c425486983b6 0xfac1f085549097) (w 0xf3a436c49510d7 0x140c410486f87c2 0x21c616b87be9043 0x21ce09480870259)) (q (w 0x1e363d984950f19 0x155a43ac33f060d 0x166a43bc2130ade 0x1dac39648798afa) (w 0xa2c14881488ed7 0x21f6161862090f7 0x1042404c8090b15 0x114243fc40b011e))) (q (q (w 0x1042440c30707d2 0xf8c4144883908e 0x86a414c45508a6 0x22162ad8555046e) (w 0xc82443c50b0b39 0x2226209840d0666 0xf142ad488b878e 0x155411b855a911b)) (q (w 0x86c2ad488f878a 0x2202447c3c5111e 0x9a417948818e3e 0x12d40bc81609123) (w 0x2640714893895a 0x225e1bf8520912b 0x20c6280883109f1 0x2266206871b1101)))) (q (q (q (w 0x1b9a44dc317060d 0x151244ec155029e 0x80c2a4489f891a 0x228e2e785aa9143) (w 0x1042452c2030499 0x12d2453c33f066a 0x2202454c01f0042 0x2206209840d062e)) (q (w 0xf42455c8a7060d 0xafc15148ad87c6 0x1b5c41741fb83f6 0x1ac443a858c905f) (w 0x5ec29c852090eb 0xcfc2c682990286 0x140440383070d22 0xabc43b82dd09f6))) (q (q (w 0x155c2aa809510ea 0xdd4280487590d6 0x101418f48af89f6 0x68a458c0031126) (w 0x254157821b028e 0xc0428a84df1162 0x22bc157821b028a 0xd5c0d148b1812a)) (q (w 0x51c2c688b109f2 0x22bc157821b0d62 0x155c2aa809510ea 0x22c6187839090eb) (w 0x1ea459c39f0911 0x145c27d48b580c2 0xc18f8892916f 0x20fc45cc3c106ba)))))) (q (q (q (q (q (w 0x22bc45b8711060e 0x524358819d0a02 0x21d40c1858f0462 0x20fe2ab8555012a) (w 0x18cc31d87790c6d 0x33c03d48bb868a 0xd0416e88a70532 0x20fc26988bb0676)) (q (w 0x140427d81c70382 0x524358819d116e 0x162c0c1858f0462 0x155c2aa809510ea) (w 0x20fe15e82a28463 0x14e428fc37b0a3d 0x1f4418f48758a66 0x22f624a84b49177))) (q (q (w 0x196e32f830f0cb5 0x138245fc3e3079d 0x17e424844e1914e 0xd2c1c648a78b66) (w 0x230e1e488889183 0x189e22e846d0c4d 0x18e23c1c55d0f05 0x1d4405e48c58a0a)) (q (w 0x6ec0a448c7881a 0x163c19f87649193 0x1d942c948cb8b1a 0x232c2bb83eb0606) (w 0x232e07e84528ecb 0xe7c24348cd86b2 0x234625c8528919f 0x7b4469c1f30291)))) (q (q (q (w 0x235e01880e091ab 0x5cc17c48d9827e 0x1b6418348db82ea 0x237e266853291bb) (w 0x412470c34b071d 0xd2c31a410580a2 0x23961a5844691c7 0xc82473c3a7060d)) (q (w 0x23a61e987a9000a 0x9542c7880110dd 0xdd41188557012a 0x64c276486f89e6) (w 0x23b622e859e91d7 0x1a22477c45d0c69 0x20c2478c33f0666 0x23ce0ad821b000e))) (q (q (w 0x156c2b787490292 0x4aa47ac4950aaa 0x12ba47bc621056a 0x1d240a484d111e6) (w 0x1ecc280878d0376 0x14c0d148f3892a 0xd74182873291f3 0x1fd419a831f1102)) (q (w 0x24404688f90286 0x12540028095042e 0x50c0d148fb80a6 0xc142f8873291fb) (w 0x17c624a805306ba 0x3ac151812b10f9 0x5240dc81b70552 0x15542b883f311fa))))) (q (q (q (q (w 0xd4c183860f0782 0x23ec004831b0be2 0x14c0c484950c5e 0xf3a0dcc2af03f2) (w 0x221e7c31f000a 0x21f618e85f18792 0x23ee1838353079d 0xc6c3ba83cb0011)) (q (w 0x1b6443e88fb0602 0x13dc02981b90ab6 0xd6400441b9892a 0x1f763ee83cb11fb) (w 0xc0c18b831b0e66 0x23fe24a81b9115e 0x2440468881063d 0x22dc2714881800a))) (q (q (w 0xc7439b87610286 0x15542b888810012 0x1b6427d83590782 0x6e445788ff060e) (w 0x118c47b4881892a 0x15741f9859b0b3a 0x14418f83bd0aaa 0x18d41ae8003008e)) (q (w 0x23fc183860f1102 0x6e427d88af0a06 0x15c447941b9892a 0xc1436c83bd0aaa) (w 0x4cc3634881892a 0x188431882c303c6 0x904121812b05be 0x138c3fa820f0aae)))) (q (q (q (w 0x4ae31d837f028a 0x12bc0bf818500e9 0x5242ab821b02b6 0x14541bd812b0af2) (w 0xc7c3178881060e 0x1bcc02781a1008a 0x1ecc0dd8003000e 0x4ae24a81b90a02)) (q (w 0xc7443e88810e65 0x1cca121c1b9092a 0x68a1e7c495079e 0x6ec39b82138426) (w 0x1b6418285010f66 0x90c18f83cf092a 0x1cda095c1b90256 0xc141e085550ae2))) (q (q (w 0x138c0bf8074879f 0xc1c3de838306f6 0xc7c454801b079e 0x14043d981bb0ec2) (w 0xe0e09584950372 0xe0c381804f0485 0x12540dc85010256 0x7440ec80748257)) (q (w 0x14040c486f3008a 0x52c19b83310372 0x90e24a812b0fa2 0x20c21c1c3cb0e65) (w 0x10843c7862d05c2 0x23c04480e50c22 0x1dfc2ae87330d4e 0x18cc12180090706)))))))) (q (q (q (q (q (q (q (w 0xc5c18d83370fa2 0x6e409583030666 0x522044c4950c7e 0x14040dd808f8eb2) (w 0xccc18d87dd0f66 0x15bc2b684950602 0x1354464412b8112 0x23ec3b088af0f66)) (q (w 0x125443e812b060e 0x4ae044856f0ada 0x1354257802711e9 0x12543d981bb0292) (w 0x85c00441b98112 0x90e25787f5004e 0x1dec31d83090cfd 0x6e41a2837106ea))) (q (q (w 0x15bc2b68307115e 0x90a0dcc4950112 0x134c04784950286 0x4ac2ad81b90666) (w 0x23e04484950ade 0x4ae2ab820f0461 0x21b447d41b9892a 0x86c12a858f1062)) (q (w 0x12542aa8557012a 0x90c10a82308487 0x254004831b0372 0x23c2aa855710fa) (w 0x1552047c089092a 0x13ec280835910de 0x1254044808f033e 0xcc419b80748373)))) (q (q (q (w 0x7040dc856d060e 0x140427d88af008e 0x83c3ad8149033e 0x1254044808f0de6) (w 0xccc26988228373 0x86c3a488af060e 0xc24a856d0ade 0x6e4044808f000e)) (q (w 0x22424a81b90462 0x5cc0bb80748373 0x6ec02281490db6 0xc1c18b87dc808b) (w 0x23c0018501115e 0x12540dc86d90ab6 0x1ecc37980448463 0x52426a84af00a6))) (q (q (w 0x15bc0478231033e 0x125404481b90aae 0xc1c36b8758808b 0x12bc0b980450a2a) (w 0x67c3d9814909aa 0x1b642b7823100a6 0x22404781b90aae 0x133c1834045892a)) (q (w 0xc043c640898a2a 0x15bc047c08909c6 0x52410785570db2 0x14c0cf87b31126) (w 0x125425a81790006 0x68a029c0450d12 0x84c2ab41b990ee 0x84c2b8808e8427))))) (q (q (q (q (w 0x6ec27b81490372 0x1a2424a84b502f2 0x68a047c053008a 0x9ac2c241bb85c2) (w 0x12dc0d182dd0c62 0x18b431f855d0d12 0x51c0dc82130376 0x68e24a804500a6)) (q (w 0x220dcc7250c69 0x84e04a81bb8bd2 0x134c18383530371 0x84c2ab86d90af2) (w 0x1ecc1a280530756 0x68c0a4819d011e 0x1a2424a84b502f2 0x85c449408f808a))) (q (q (w 0x6e625a81bb000a 0x6740dc808f0ab5 0x5e402981a30292 0x1143448495096a) (w 0x6e4379807480a7 0x1d2047c495008a 0x23c10a88931152 0xcec1a085790aae)) (q (w 0x12d40bc84e30606 0x7040a380450d12 0x13ec4578521038e 0x1c92047c49500a6) (w 0x18d41d58501068a 0xc1c2b685550782 0x22bc022868909a6 0x23e047849500a6)))) (q (q (q (w 0x83c2aa83bd1171 0x2240a486d90ae2 0x5e404784cf116e 0x22bc0228689096a) (w 0x125402984fb0a02 0x14e028810a808b 0x105420d85930c7d 0x23e09a88908113)) (q (w 0x18420bcc48d094d 0x25410f41a38856 0x1d2a04ac2370aa2 0x18ca0dcc40b066a) (w 0x7ac0a441bb8172 0x522107c1f1038f 0x8561498213851a 0x20ba118c0450c79))) (q (q (w 0x164c43a858d07d6 0x90e26c8874846f 0x14b218dc30b0f85 0x7bc0a44341873e) (w 0x274074437583d2 0xf3e403828f0707 0xc6a121c1430485 0x15e42ab431b861e)) (q (w 0x743ce44218db2 0x154624684a289ef 0x10422b8c30f0949 0x23e427c45e98642) (w 0x1f2426446c789f6 0x1b66120858c8993 0x19de33b84b90cf9 0x184233ec8bb0969)))))) (q (q (q (q (q (w 0xf942bb41bb8376 0x1d2625c85848e6f 0x114a3bdc3c50ea1 0xbc0a4477f81fe) (w 0x16d4057478d80f2 0xd643b845a78b4e 0x1e763b3858e8b6b 0x103420983330e0d)) (q (w 0xcce199843c8e0f 0x1f0e206841307d2 0x1f7619d83390b25 0x22411c0b90c21) (w 0x1e0c2cf482f8116 0x140c2d04783888a 0x11431c486f8a6e 0x164a43ec63d008b))) (q (q (w 0x22462c6888190a6 0x160a45cc29309aa 0x22ee2878861083e 0x93a479c2930b19) (w 0x23cc10948f58406 0x13343fa42138b1a 0x17f62fe84ca91e7 0x120a47bc0ed0c41)) (q (w 0xf1444c48f98856 0xcd419f86c29133 0xcc419c86c2867f 0x1b0c25481b891f7) (w 0xcfc183883b0c1e 0xf14228871f0e06 0x20ee0f182f0867f 0x2247fc20104a5)))) (q (q (q (w 0x240e0598901816e 0x11ca482c3eb0ae9 0x241e093812300c2 0x1822484c3b11141) (w 0x8a4104856b0bb2 0x15ae2ae87f88413 0x1a6c32481530ce5 0x5ec0fb45d983aa)) (q (w 0x192628288ea8c13 0x1dc039817d03ed 0x19ce13582f282fb 0x4a23fcc08d0819) (w 0x11942f2490b88ae 0x1d1e13d8746921b 0x1e7a3a6c2c50e99 0xf40cc490f8ace))) (q (q (w 0x11a423285e69223 0x74448881d49227 0x245621387389223 0x229a486c4691219) (w 0x56248bc55f0ad2 0x5660e881d3001e 0x2243cc8790905 0x2143cf491981ee)) (q (w 0x247602b81229237 0x172e2d585cb02b1 0x16cc48987e10909 0x1f8643182ef122a) (w 0x144a48fc4cd0b19 0x141427645138b82 0x248e0c4883e9243 0x249628a835309fd))))) (q (q (q (q (w 0x249e2b7828d0b1d 0x1faa494c099017d 0xfb409647eb8aba 0x157420a876287db) (w 0x24b60f187da9257 0x132a497c48b11d5 0x24c625184a70652 0x24ce137814d0499)) (q (w 0x167a49ac4270905 0x64c15149378452 0x16ac2e1848e9273 0x24f60c581d09277) (w 0x21a23f0c1db0fc1 0x77c0e8493f921a 0x1ffa4a0c5d3113a 0x146e29b85390a36))) (q (q (w 0x146c473c3a511cd 0xa8c04188388a37 0xe6c1c64839854e 0x17b42f38351061a) (w 0xd4615e8784861b 0x222f6c05f00ed 0xc407247858162 0x134c21c859281cb)) (q (w 0x123427844d38512 0x16cc2ff89309287 0x251e1a586fc928b 0x18aa11bc2370a65) (w 0x175c105462b8abe 0x252e22e86709293 0x13fa4a4c0831291 0xc3c34145198a32)))) (q (q (q (w 0x7140de88de929b 0xc2c20c8400929f 0x254e0ce851892a3 0x216e30f885b0c25) (w 0x187e30f86670c2d 0x163a333c0a90c21 0x54c0ea4955851e 0x54c187817892af)) (q (w 0x256e0f1875492b3 0x179a4aec1e30c61 0x1d32233c46b08ce 0xc941dc446b84f2) (w 0x258613582ee92bf 0x164a4b1c63f0c5a 0xdb43c94965899a 0x17b23c9c59b0b3e))) (q (q (w 0x17c09445ed83da 0x27c36b843a92cf 0x1b5e3a689128877 0x4924b4c2b50391) (w 0x21cc029496b80c2 0x27c0924053870a 0x27406f496d88de 0x205e142881692df)) (q (w 0x19ca4b8c09d01c5 0x15c039497383c6 0x67428b81c892eb 0x14c094497780be) (w 0x16a42dc80f280a7 0x25e624584a681e7 0x1a523c2c0b50f09 0xe6c49a497b8312))))))) (q (q (q (q (q (q (w 0x25f62b7858e926b 0x54c2b8497f851e 0x10dc04f80e28ae3 0x260e0c987309303) (w 0x152a39cc4190e71 0x18124c2c2030762 0x12dc2b8460582ee 0x14cc0e28874930f)) (q (w 0x262e22e866a9313 0x70e16c81c30249 0x16322edc5db04f9 0xebc2f0498d8ade) (w 0xff404085a68bc3 0x6d40a445a78802 0x15424c8c17f131f 0x4d4308455182a6))) (q (q (w 0x184409886209327 0x265621586588263 0x18524cbc3090965 0xfc40504995932a) (w 0xbe2050c1230252 0x1cca1f8c13d03d2 0xb5c1f8486b90d6 0x26661bc847287e3)) (q (w 0x1c24cdc45d0c9d 0xccc209499d8092 0x12e42c44333881a 0x16562ca8526933f) (w 0xe7c25c868d0ebe 0x7c426888749343 0x21c417c48758286 0x1a403b49a38276)))) (q (q (q (w 0x9e0138162934b 0x1f5a4d3c4b90a59 0x26a618283530bea 0x26ae167813b05f1) (w 0xda4d6c55f0d19 0xcf60388077067a 0x25da45cc1451171 0x146a4bbc2d303da)) (q (w 0x1ef44d4451b83da 0x13dc01088829353 0xebc0ff860c9107 0x15142a385090a16) (w 0x26be2af848d11d6 0x4124d8c30f0c6d 0x156c228844d042e 0x1aac35488a6820b))) (q (q (w 0x18aa355c5050c92 0x18ae2d0859d08da 0x1132311c7410c45 0x183c39948a7878a) (w 0x4161e281051367 0x17524dac8f70c69 0xe7c45849b78176 0x26ee4c986309373)) (q (w 0x1d20bbc17702c5 0x74203ac0790232 0xaf43a3411992ba 0x186e33186550c36) (w 0x186a4dec55f11d9 0xb8416f89bb1166 0x1f6c43181e48c37 0xe643f185e708fa))))) (q (q (q (q (w 0x1a1c3428617057a 0x10ac2118427132a 0x79616f82e10c36 0x186e31b89ad0c79) (w 0x24343a6886905e1 0x179a342c4851226 0x131428688370e9a 0x78c296852b0cee)) (q (w 0x18ea33bc47d0902 0x52c408461b8c36 0x1b242af85490b0a 0x1a1e32f86650972) (w 0x9e413a850f0a51 0x109c21186970b02 0x1a1c33b87e383c6 0xeac31d84270846))) (q (q (w 0x2e4208840d0612 0x186c20a841b0c66 0x195a30dc1e505be 0x15fc2af82ef057a) (w 0x1a1e4d0865e8cef 0x234429683a310b1 0x267c13c84b90d1a 0xb7c34381e30c6e)) (q (w 0x204607e88348d0f 0x168a343c6870c75 0x11142e2815501de 0xe422e83990d92) (w 0x1934004865d0972 0x269c31b48d18cbe 0x1f8c0f18481135b 0x181c213842311a2)))) (q (q (q (w 0xf1420883090756 0x106c31980b9081a 0xb8430d8687082a 0x1b02303c2df03ca) (w 0x1a940d88369029e 0x15fc2b485a1094a 0x108c39288ed0afa 0x195415e8675084e)) (q (w 0x181c331866d08ba 0x10441d583c50612 0x106c31980b9081a 0xb8430d8687082a) (w 0x17520a7c2df03ca 0x10ac31986170172 0x37a0f2c4150836 0x18ca1b4c0990272))) (q (q (w 0x175620a841b081a 0x1882303c1390245 0x247430dc6310266 0x87c1198235025e) (w 0x1a1e48c861a8ceb 0x2092352c7ab1111 0x53c31f47ab842e 0xc0c1f085e8829f)) (q (w 0x12fc34243e187a6 0x1c8c431858304f2 0x106c39d45e98abe 0xf8444447e38c66) (w 0xbc423582f287c3 0xd242f385e510d2 0x18e21a4c8630e4a 0xd24318446b8f16)))))) (q (q (q (q (q (w 0x208c2ea83ab0c72 0x1cec2158423084e 0xbca1a4c7e305be 0x1e4c2f2857f10d2) (w 0x218c392848706ca 0x18c4213842308ba 0x148c41185d50756 0x18cc215814f09ca)) (q (w 0xb7c1a4873b0836 0x20dc213893e8693 0xaf42f487db10c6 0x19a416f865d06cb) (w 0xb841a4864f0cde 0x1a142f1895e8cdf 0x119443181df10d2 0x106c24484850fb6))) (q (q (w 0x1b0419284a48d0b 0x77c41c81cb0c1a 0x218c23282ef03b6 0x12241b582bd0fb6) (w 0xb7c32e8247090a 0x167a3f1c6690a7a 0xbbc434857f121a 0x109c15e87db10c6)) (q (w 0x193c32e87e3104b 0xb841a4866f05be 0x167425b85348693 0xcdc19045358b06) (w 0x23461e380088fc7 0x19841fe83590c66 0xeac2a2848d093e 0x160c22b845108a6)))) (q (q (q (w 0x1bba24fc55f090a 0xd6427c84530a06 0xeac2a2848d0cc2 0x185c00480b90baa) (w 0x106c21581e50c66 0x19942af8499093e 0xc0c2f9449f8cbe 0xf46244839507a2)) (q (w 0x9ec3a385990b0d 0xd9430e45f3890a 0x2e42f986150c32 0x17cc45587188be7) (w 0x1c1aa83d10776 0xe540a78349093e 0xf4616f82e10912 0x19443ed8863127d))) (q (q (w 0x17a434286568be7 0x18cc1fe83250be6 0xf444688489090a 0x115c22884530756) (w 0xb8424f843f090a 0x17ca1e8c34905be 0xeac1fe8325061e 0x1214244845708a2)) (q (w 0xf1c47e45e98c66 0x17a439e845108a6 0xd24170849f07a2 0x227c32943d185be) (w 0x167c15e86510cae 0xd9432945e98cee 0x195a1b2c545091a 0xd942f94615904a))))) (q (q (q (q (w 0x109c33b85e90c2a 0x20dc15e899486cb 0x11442ea84570172 0x18cc30a83650756) (w 0x19dc2cd45e98836 0x13e4229850308ae 0x26dc2f4800906b2 0xf4420a841b0c66)) (q (w 0xd24170849f0932 0x1b4c0b143d185be 0xc3c2f9865a893f 0xff419285e98c66) (w 0x18cc20d84850912 0x11441d583c505c2 0x17ce1a483d105be 0x18cc1e288230819))) (q (q (w 0x121420a841b0856 0x17cc22b834907a2 0x136c019834287a3 0x40408180088067) (w 0x40e23686248203 0xa9c0c987410c51 0x188c2428103057a 0x185607580fd0be7)) (q (w 0x185400480f90be5 0x18922f9c10101d6 0xd9432686610dbe 0x3ac0dd85d50756) (w 0x3f416f841b0856 0x106c31989b70012 0x19bc08085f3082a 0x18aa080c3d105be)))) (q (q (q (w 0x6a411282790a26 0xa9c17882a505de 0x188c081836b057a 0x3e427284850912) (w 0x126437880eb0012 0x18cc4db80088207 0x1bc408184150836 0xb7c08082e10cde)) (q (w 0x12641e8814f0a46 0x40e24f825c8203 0x6ee04880930ab5 0x18cc20d86150011) (w 0xb7c1e8834905c2 0x2407e8104844b 0x6ec11283c50e42 0xf4408084970692))) (q (q (w 0xe5412f8102820b 0x1f7a081c4890b0e 0x115c22687390bd2 0x896319841b090a) (w 0xc0c152c3e90e95 0x8941e2844d08f2 0x13c07e84ff0a2a 0xb7c170800900a2)) (q (w 0x404082814f07a2 0x157408141058692 0x22c04985590baa 0xf440a781050122) (w 0x239431c41018202 0x41631a88ef0207 0x18bc37582bd11d9 0xb8431a863d0c62))))))))) (q (q (q (q (q (q (q (q (w 0x3ec343422585be 0x9e42c443498c36 0xa9c041860d0ba6 0xaf40c989390a16) (w 0x5540ed893c86cb 0xc3c49a85a70c06 0x15a42b3836d06ca 0x120c15e88ed0b42)) (q (w 0x18d420d803911de 0x91c31986310c5e 0x26ec060853d0a46 0x1a921b2c2df0c6e) (w 0x142c4a0436b88ba 0xdb615e81931272 0x554189897909f1 0x24d42218347068a))) (q (q (w 0xdb431c88890756 0x3bc2b485670a06 0xaf41b588ed0b42 0x18d401c853d11de) (w 0x2e4318836d8c5e 0x53c123800906ca 0xb7c08086371376 0x18cc20d875687a3)) (q (w 0x25c1d583c90857 0xf4410b80b10132 0x26ec30d863705c2 0xf46112810105be) (w 0x2e416f836b0cb9 0x241b280b906da 0x26ec075814f048e 0xb7c08083490c6e)))) (q (q (q (w 0x161c2ae85588693 0x5dc06f436584be 0x24c2ea836504ba 0xd24048808b010e) (w 0xb7c11283d11376 0x20d2043c101025e 0x10cc345817786aa 0xd2616f8630844b)) (q (w 0x129c175853f0b0d 0x169c006815503aa 0x106c187840107fa 0x9fc46a41558072) (w 0x58c270825d0a72 0x89420888170d5e 0x18f40aa86330172 0x2417086750692))) (q (q (w 0x186c097814f048e 0x21c31b89bb0182 0x14d20aac2df0202 0x49415a806d00d6) (w 0xda401887ed024e 0x7942af872304be 0x264058812f0cca 0x21c0aa861b1376)) (q (w 0x1b616f814f0202 0x140c30181a70d8d 0x167431c846508d2 0xaf425f89af106e) (w 0x18bc29186eb0b06 0x222c31941638836 0xb84036863d02c6 0x53c24c81550162))))) (q (q (q (q (w 0x40404386371376 0x125c399406d85be 0x10aa0aac45506b2 0x25b40aa83ab078a) (w 0x186c4dd812f00ae 0x2c43ea41558c6e 0x55400483cb042e 0x21c30d89bb00da)) (q (w 0x186c35c82df0202 0x1b608082df010e 0x11ca043c48d0e61 0xed42f041018c1e) (w 0x58e002888282ab 0xc820f2c3550899 0xf1c37c4217866a 0x7960f2834c844b))) (q (q (w 0x17d219ac6670c65 0xd2630787330e16 0xd3618283c10699 0x20121b2c89b0d85) (w 0x5cc121436b899a 0x90e47984cd095e 0x190a1b6c3310815 0xdcc1ad43cb8c3e)) (q (w 0x8400e841087a3 0x11ae23586348857 0x13bc47282a10e01 0x1c0431d42a18a0a) (w 0x1d7c331449f857a 0x1e0a24fc639093e 0x1b7c31041098212 0xc041818472895f)))) (q (q (q (w 0x14d61d5878a89c3 0xde41bf83510a6d 0xd4624b860f08e6 0x18fc3ed81df0fc1) (w 0x169e394853f857a 0xde4239877d0a7d 0x75a1a8c3510b4e 0xd4431841d782a6)) (q (w 0x24d4284879e86a3 0x2e429a840c8a7f 0x115c31c89bb05c6 0xd4631a8351053a) (w 0x1f4c24a837f0201 0x14d628b81488203 0x169e29c853709b2 0xc4c0d881690dcd))) (q (q (w 0x122c25082ed0946 0x120c3ba857d0afe 0x140c384839506f2 0x3c407785690b42) (w 0x115c31f810911da 0xb8a250c637057a 0x169a2bfc8d51026 0xf8c409847306f2)) (q (w 0x12842bf874b05c6 0xd4408084e1053a 0x97c3ce43518c62 0x15fe1bc860a8943) (w 0x16821a8c3510c69 0x23b407785670a7e 0x18e429e846b0212 0x175624589b28a7f)))))) (q (q (q (q (q (w 0x64c23583ab09e2 0x18e41a5863908ae 0x1ca43be89988bc3 0x83c10a897c8bd3) (w 0x11cc2bf85f383d6 0x17842f484970c1e 0x7d42bf45e186a2 0x125c30784730c07)) (q (w 0xde41bf87088c17 0x11cc1f1874a8c1b 0x404270860d0c2b 0x15fc30a46178bc2) (w 0xd4427086170be6 0x103a1a8c5e10202 0x11ca207c005011a 0xd4431a45e18c1a))) (q (q (w 0xa1e26c828686a3 0xa0c2c7840f0d61 0xa0e1f183ef0ab2 0x422150c34b0541) (w 0x18ea076c2c301da 0xd4422b86390542 0x1e9c2be87948213 0x19c4335839f0ebe)) (q (w 0xd4422b81090cda 0x103e49a88588543 0x18c20abc1570d91 0x167c31d840f0fb2) (w 0x165c3d2440f8b42 0x24d439a84230a1e 0x197c25c839f0ebe 0x103c15e82bf0cc6)))) (q (q (q (w 0xd4422b81010c7e 0xc4c0ab440f8542 0x268449a8423068e 0x3bc31d86370c5a) (w 0x1d2c1d584450886 0x1384207845705be 0x18fc1a882a10202 0x167c115858481df)) (q (w 0x128c0b488590a1e 0x108c2e285c30926 0x268439a89350a5a 0x14f422b8399073e) (w 0x40433484b909ca 0x19c41a8866d0542 0x40408440ef81de 0x23b42ae87108213))) (q (q (w 0x4242708631057a 0x95a0abc0ef06a2 0x12a42aa4169811a 0x231431d42578b16) (w 0x153427c846a8543 0xdcc388874b0756 0x1384141830706fe 0xd4414e84570212)) (q (w 0x102a077c0ef02ae 0x3bc31a410984ae 0x18fc15e853e81df 0x40422b83f70c62) (w 0x1ca424f41578c6a 0x105422b810102ae 0x3bc1f4847306f2 0xa0e4d0863a82af))))) (q (q (q (q (w 0x105431f87090c6e 0x11cc270837f06f2 0x55e0ab80ef07d2 0x55c21a89bb0909) (w 0x55e077841508ae 0x18ea1a8c505128d 0x1054301840f8ebe 0x3bc1f4847308ae)) (q (w 0xd2c39640ef82ae 0x127e18c871682af 0x14fe04c80b301c1 0xbb22bec39f0c75) (w 0x1d1431b45c383c6 0x1daa2f9c63f0c76 0xd2c3d3878b0aba 0xfa4394843c8c07))) (q (q (w 0x1fe4463443d89c2 0x414211891a8c1b 0xe6c242863f08d6 0x14f41fb8487072e) (w 0x10f230ac457020b 0xfa421a847306f2 0x17a630a843d8bd2 0xe41c9800f01e5)) (q (w 0x2cc004830904a2 0x10343a8840b014a 0xd8c48740399376 0xe420a868b0b0e) (w 0xeac4728935010a 0x18b41a5826b0f16 0x26ec1fb86390c7e 0x14f422b86310073)))) (q (q (q (w 0x11d42f480ef021a 0x18d4077862f05c2 0x13842f045e9887a 0x18562f484970c1e) (w 0x11aa30bc0ef0c5d 0x105430cc74b0756 0x17a42708457090a 0x26ec21a86188c3b)) (q (w 0x185427084570c3a 0x142427545e98bd2 0xf54307879f0916 0x2140fa857f08e6) (w 0xfdc39288e5126a 0xd2c2f4853d08ae 0x3bc32c80ef0ca6 0x182a042c5e905ba))) (q (q (w 0x2162f48085087a 0x3bc04282dd0c9d 0x17540ab40858bd2 0x194c32a878b0756) (w 0x180c33143d588ae 0xe4082443d8cc2 0x43429e8457087a 0xb840778475010a)) (q (w 0xe6077808507aa 0x3a2082c39f0cf1 0x1d4435043d5805e 0x55c32a443d8ab6) (w 0x69415941578ca6 0x2124463800701ee 0x1af409145098292 0xa6406780cb0166))))))) (q (q (q (q (q (q (w 0x11cc1c085090286 0x4242c983ef0a9e 0x1d4420582e10952 0x122c0ab882b081a) (w 0xe4077808508ea 0xe441a58104819f 0x4bc24241058726 0x42620a80a18142)) (q (w 0x6d40a180370e39 0x86403482b3034a 0x115c35f8109000e 0x20041c084351056) (w 0x2840898072806f 0xc7427b8413002e 0x1a041c08037000a 0x33c20a84351002))) (q (q (w 0x122c0ab84e11056 0x3bc04284750072 0x1cc431c401788ae 0x111201bc2b30312) (w 0xeac2a9803701d6 0x2142458157002e 0x1ea00bc45701de 0x18240c0847306f2)) (q (w 0x13540c1859307de 0x10140ba84b2806f 0x167c2ae85590b1a 0xdc26a82b50556) (w 0xb440a4811b0242 0x122c0ab801705a6 0x115c077808508ea 0xe7c38240178072)))) (q (q (q (w 0x1954050c1e3006f 0x10f2067c6530c9a 0x18c08241098be2 0x4240a4819b00aa) (w 0x224c3ac83090d7e 0x41606788770702 0xc18e887f0969 0x33e06782e1020a)) (q (w 0x33c20a8457081d 0xe400b860f08e6 0x2141e8847501de 0x19ac050866c802f) (w 0x5e04280170cba 0x3bc00b82dd0c5d 0xe614889aa802f 0x1864050c415081d))) (q (q (w 0x115c042801709c2 0x2161f182a4802f 0x5c08084e10bc2 0x9340a98636819f) (w 0x184c3258752820b 0x1bfa084c85b020a 0x42432f86430796 0x44e3af867a8213)) (q (w 0x4244a482c5126d 0x104418485f28213 0x10400581091206 0xf2422184450012) (w 0x42629e874b0756 0x24020800b1291 0xeac1e48443088a 0x14f42ae82290ab2))))) (q (q (q (q (w 0x44c1358587020a 0x6841578109082a 0x18b41a484ff0916 0xdfc1b9863108ae) (w 0x185c077808508e6 0x33c00b810109c2 0x185c170861705ba 0x241c09782f2819f)) (q (w 0x426318825f0476 0x105421a89930909 0x15bc31881090b1e 0x136415682b10292) (w 0x14c44a984ff03b2 0xdfc1bc84570afe 0x1c42084c47306e6 0x28408dc74b0a9a))) (q (q (w 0x11d4084845709f2 0x185c1b9837f019e 0x1384080808508e6 0x7644bd40a1802e) (w 0xdcc1bf857f09fe 0x105408d85f48213 0x190408486550ebe 0xdcc07784570ca2)) (q (w 0x1384080808508e6 0x28416e8017019e 0x5c1708616802f 0x238c31c40178c6a) (w 0x1d2c04288e88143 0x133444040cf802e 0x136442840ef923e 0x51426c829310aa)))) (q (q (q (w 0x42619a862c8203 0x125a08dc2550d61 0x740b141218a2e 0x259411e8736803b) (w 0x15c09241578ec6 0x109421485e682c7 0x606184839082eb 0x20ca05dc0bb0d9d)) (q (w 0x6962c9858f09ae 0x163c12e82e10129 0xe5c22d8486812b 0x72602c81c8836b) (w 0x56c26882850f9d 0xa1628b88de84ab 0x120a149c1710991 0x1a0407442a58836))) (q (q (w 0x1a0403d42ad824a 0xdec27f42af81c2 0x49406c807a866b 0xaa21c0c0610693) (w 0x6b415342a98326 0x6e42c541b38366 0xf3647483cc8797 0x3a407380231251)) (q (w 0xa5c01786b5030e 0x8e26c828703e6 0x176432889570c81 0xf461d88402850f) (w 0x103e27c83710ee9 0x10963b083310959 0x1ada076c46301d9 0x1ea016c02d016a)))))) (q (q (q (q (q (w 0x492214c061074a 0x8e436c443d8132 0x5140a381f688c7 0x11d6146898c83ef) (w 0x16b2264c5050b39 0x5bc2df44d780fe 0x13be1a584ee89c3 0x2372284c3530efd)) (q (w 0x153e34484950662 0x154e20b84190bcd 0x19322c5c30f0801 0x7422dfc65904d6) (w 0x115c46745d583c6 0xdde1b883768bb3 0x235a045c08b0b91 0x3dc09145c98272))) (q (q (w 0x17a609f807a8bc3 0x17c631c881d0c75 0x14a22f9c1e30e09 0xf422fac63b0542) (w 0xdc419a43d1861e 0x163c1f283d2866b 0xd5c27f43e5908e 0x186c07d81628c07)) (q (w 0x4bc038460b825e 0xc02c833c8c1f 0x247c21b829880b3 0x51c28d856d0efa) (w 0xcb414942998286 0xa042b7891e867b 0xc9419485268503 0x10740548400864b)))) (q (q (q (w 0x184e20d8484886f 0x18560f7829105f1 0x185230bc19d116d 0x7cc12a413f827e) (w 0x127e180849e84ab 0x21202cc14300b1 0xc0c01940858606 0x8e09c80228067)) (q (w 0x1b2181c1390701 0x51c077406d8af6 0xce1d3803281df 0x147a1c0c4350ef5) (w 0xa6646f872f0532 0x13821d3c6f50c59 0x1534205451f83b6 0x185616088868a9b))) (q (q (w 0x112422180eb1215 0xd6e1b8835a8887 0x156202cc04900b1 0x15b412b416982d2) (w 0x14dc4c8853084af 0x14c64578515081e 0x42c08380430259 0x70e0e18126820f)) (q (w 0x8661e482190ab5 0x42a1a1c3430d25 0x23bc24346198092 0x4bc094861a8c3b) (w 0x188e1d3863e8c3f 0x15e22dfc5bf0c81 0x260c02243eb87d6 0xda2022c6350c5e))))) (q (q (q (q (w 0x1a2c29f45798166 0x25e05980968c4b 0x1152083c107024d 0x1402314c453115a) (w 0x203a315c4f91192 0x1a044274641900e 0xd643e5464387d2 0x4ae2b7812a8c97)) (q (w 0xd64206882f08a1 0x193645383c50ea2 0xd9e1c683670bd5 0x244a2f5c9b107f9) (w 0x193e24284890736 0x9ee308827b0c7d 0x19463a8882f0819 0x1782329c91709d9))) (q (q (w 0x190c40545e18132 0x8ec0704655899a 0x1341c2423b81ce 0x19660f1852a8caf) (w 0x5a32dc1bf00e5 0x14461465f8e06 0x198e29e880c8cc3 0x19960c8806503ad)) (q (w 0x1cba335c0ab11fd 0x6ea337c8df06f6 0x10bc2064671892a 0x1ef42984675877a) (w 0x71e43a81c68a63 0x253233bc1930d29 0xc3c1c981d709d2 0x111622e844489d3)))) (q (q (q (w 0xc1a33cc3c509ed 0xa9233dc86d11e2 0x78c4d6468588ba 0xc1a343c63b0c7e) (w 0xfce3ee858f07e6 0xbcc17781d912d1 0x9fe13f896e8d13 0x1d42013c0270821)) (q (w 0x6c3f1469390d6 0x161c1ed859a8037 0xbb43a685e70ace 0x18ea352c5290986) (w 0x153430046b18f2a 0x1eb438c83070662 0x20043be8763060e 0x163a2a6c4cd0cde))) (q (q (w 0xef42b6840d02d2 0x1364420859282d3 0xdb61b6874a8c03 0x1564254808d0825) (w 0xeb43c545558aaa 0xe6c2f343ad88c2 0x5d4242848908b2 0x9dc1794461836a)) (q (w 0x4e41a4427783be 0xc3c20d84008693 0xcbc2c085fc8803 0x5cc259417182e2) (w 0x165c2a3417382fe 0x17f616188368b03 0x1aca35bc55f0991 0x1522250c2bd0942)))))))) (q (q (q (q (q (q (q (w 0x80c41b86fb0882 0x22f431e44418abe 0xe3423f84468d7b 0x116422d85c48d7f) (w 0x11bc400836488b3 0x223431e436588e2 0x108c430887888b7 0x1c8c2c2848108fa)) (q (w 0x11d424d46cf8abe 0x1b4e16f84cd0486 0x40a2adc55b0c79 0xa8a36cc63511ee) (w 0x150c2ad46df8dca 0x18f22a1c3ab0916 0x4bc3e346e58fa6 0x1986330863c8ddf))) (q (q (w 0xe7429682eb0b11 0x1e441c7439d8986 0x4ae24a812a871f 0x151c24586c70541) (w 0x12dc281858d0aba 0x18ec2be852d0a56 0x18bc3168203051a 0x7640fa82df05ba)) (q (w 0x68c31f428d83d2 0xf161e2863c8347 0x18f210fc53d043d 0x155c31e44c38ade) (w 0x15662ac863c8aaf 0x15d224ac4950c79 0x14f42bb456f8a7a 0x15de350863c8aeb)))) (q (q (q (w 0x87224dc53d0935 0x14f41e9421d8a7a 0xef61de863c87a7 0x18f21e0c3c10c79) (w 0x14f411043c98792 0x15b62b6863c8443 0x18f22efc53d0bbd 0x14f424c46a18e06)) (q (w 0x1bd629e870c8933 0x18f237cc53d0f51 0x14f440547038efa 0x1c363d9863c8e17) (w 0x18f2388c53d0fcd 0x14f43eb46c38d86 0x1c86436863c8e3b 0x18f2394c88f0c79))) (q (q (w 0x14f4404473190ee 0x1ce629e88148e67 0x18f239ec53d0ec9 0x1dec31e44218842) (w 0x1d1e29e88b88e8b 0x18f23a9c8850c79 0x23ec31e433f867e 0x1d9644c863c8ebf)) (q (w 0x18f23b5c53d10a5 0x217431e475d8eba 0x1df629e89a88ef7 0x723c1c7ab0c79) (w 0x14f41f0401d8a7a 0x6ee0dd863c87c3 0x18f200bc0170c79 0x229c31e434d869a))))) (q (q (q (q (w 0x3b6076863c8f23 0x55a080c53d0201 0x14f407741578a7a 0xf3629e83cc81df) (w 0x1cda3cac9270c79 0x153c31e47378a7a 0x11d623a863c8a9f 0x18f2140c2810c79)) (q (w 0x14f448242998532 0x1e7e29e88908f3b 0x211a1f2c53d07c9 0xe0431e47a58a7a) (w 0x95e12b863c8703 0x18a23d3c83d0c79 0x11431e46298a7a 0x1936326863c808b))) (q (q (w 0x18f232fc65f0c79 0x86431e464b8c96 0x14f629e86548433 0x18f232ac6710c79) (w 0x19ec31e45558aaa 0x5a60b4863c8ce3 0x18f223bc4770c79 0x153431e46758cea)) (q (w 0x19ee349863c8a9b 0x18f233cc6790c79 0x25fc31e436586ca 0x4ae095863c8d27) (w 0x1b32072c43901c9 0x9a4177463d8272 0x1ea624684ec8d9b 0x18dc31c86cb11d5)))) (q (q (q (w 0x21cc08581288f57 0x14ac19e85288f5b 0xaa610182a8867b 0x1ece2ac855d0b0d) (w 0x1ca2fec46d0bf9 0x239c30447c781b2 0xb62304c07100e6 0x8e414d47cb837a)) (q (w 0x1f3e0fc85588537 0x1ea288c5110b41 0x267a3e9c1ed00be 0x236c0b047d58836) (w 0x2343b247d785be 0x236394845b0376 0x15120ddc55d0f9d 0x198a1efc3af07be))) (q (q (w 0x15221b5c79706d6 0xec437d87270b32 0x6b40cc47298406 0x1f3e0ec89568f2f) (w 0x18cc31f841b07fd 0x1f6625b852c87ff 0x11e02380510249 0x186a0b1c13902c5)) (q (w 0x1a5a023c12f008e 0x1f7631d86310c46 0x41a3efc9630c61 0x1c41bc81ef0f7e) (w 0x12402e83f100e6 0x1a2c09d80fb01fa 0x5240f785e88f7f 0x48c15682d505ae)))))) (q (q (q (q (q (w 0x34c345805d0f7e 0x4ec05f80cd01aa 0x17616f8003017a 0xb7c001802f0179) (w 0xab61e9801681ab 0x4ec06a88711239 0x35616f8003017a 0x354074871310f5)) (q (w 0xb7c00180bd0276 0x4fc0a440d580ba 0x35404e80cb07e2 0xb5616f8003017a) (w 0xdb424b83d30841 0x108424580448e27 0x11616f82cf1086 0x1c4c02281810df1))) (q (q (w 0xe5416782df1086 0x262c264866c808b 0x1b142ae859f11da 0x1b6c22984ff008a) (w 0x1c42f48063009a 0x47c08e81ef0dc2 0xb5415a82d710e2 0x32c064809d013e)) (q (w 0x2f409d80bf01aa 0x11602e82df0006 0x21c408a887b07a9 0x52206ac13b05ae) (w 0xbe41f8806f0706 0xbdc038406f8276 0x7642fa418181a2 0xdfc40784ff096e)))) (q (q (q (w 0x9141f783070ade 0xc408380170442 0x1bc0a48073013a 0x4ec0c082f907e2) (w 0x35409f80430092 0x14407e80fb009e 0x2fc05e805d008a 0x1ad2021c2df0006)) (q (w 0xd4183404589b2 0x5941b68187077a 0x1c4201ac68b0a9e 0x47c0b28307119a) (w 0xbc0748187013e 0x14e428a868b006a 0xc16f872b1312 0x4ec14881f105f2))) (q (q (w 0x1d2c1f380e8806b 0x614214868b060e 0x86c01a84d109b6 0x51414881f105ba) (w 0x268a01ac13b05be 0x2674091405183ea 0x34443d81eb00b6 0xd443880510196)) (q (w 0x2fc05e813b0086 0x240401ac2df0006 0x14609086d48087 0x16e18284710559) (w 0x17618283530e39 0xbca037c38f0721 0x1b4c0e340bd8496 0x3e409340bf91be))))) (q (q (q (q (w 0x105425040d58fda 0x1c341bd87e4823f 0x15743fd4121892a 0x4ee2a4824f109a) (w 0xc1a0b2c573060d 0xefc04d41818776 0x11cc1f187068137 0x76c11385b2830f)) (q (w 0x118412782ef04ee 0x4d609a8269011e 0x168a0e3c4950841 0x18fa0f5c06700ca) (w 0xc9c46041f18d3e 0x20e2113c47b08b2 0x5b617882ef02da 0x181a125c5ff098d))) (q (q (w 0x2cc38342cf80c2 0xc9e15a82a285ab 0x114402e83c3060d 0x2cc206436d8fda) (w 0xe3e1e480968707 0x6ee2c381bb049d 0x22fa01ac0070069 0x1fc431042ad855a)) (q (w 0xf0e1e28450877f 0xdda10cc2190119 0xc2436443c98056 0x1ee42a943d58d86) (w 0xfbe05583fb0f76 0x1d4a0cbc34f032d 0x201c074434f892a 0x15cc0a443fb852e)))) (q (q (q (w 0x1c9a210c7630046 0xc3c1c9446188fa 0x11ce35a86108727 0x22cc115832f0525) (w 0x1d8a149c2f105e6 0x8da23dc66f1002 0x2592077c4cd01de 0x11ea263c66f1002)) (q (w 0x1e8a11ec4c7047a 0xac11d44c788ba 0x20dc31f423b816e 0x18b4138872289a3) (w 0x1c841a644db85be 0x1bfc19987c30c6e 0x6ec0fc860d014a 0x6ee31683c50ab2))) (q (q (w 0x23e41ca87b10af9 0x157425b81bb11de 0x136c138878f0b12 0xb7c316863f0346) (w 0x5a621681688377 0x80c45280c304a5 0x15b426e83068187 0x1e542c785930292)) (q (w 0x1f6423a43339002 0xa3431d81d90292 0x52417c86ef0afa 0x854097813110e2) (w 0x54c061428d8376 0xb7c31687470c6e 0x18ec292859c89b7 0x12dc2c687fd0aba))))))) (q (q (q (q (q (q (w 0x18e4457848b0946 0x255c0eb86ed0312 0x1574476452582a6 0x6143c8858d0c6a) (w 0x1dc038837906e2 0x16342ae84c8830b 0x153426a887d0c76 0x61403185250c6e)) (q (w 0xccc0988061025e 0x7bc17c82b509b6 0xb7c3168215051a 0x4bc0dd82dd0c5e) (w 0x192c3a289a4830b 0x1fb424b88010ebe 0x5c046836508e2 0x19420b4c1690f36))) (q (q (w 0x1e6c02c83e7085a 0x120c22b8129025a 0x18dc3fb8015072a 0x29406280c302a6) (w 0xfc412f816911ea 0x50c16b805f03d2 0xb743178185028e 0x18b409781bb0262)) (q (w 0x14aa00ac61105be 0x23bc41b40598a1e 0x1ec1b88829018b 0xbc219868b00c2) (w 0x5a44a5811282d3 0x120a089c435082a 0xc9436041699296 0x141449081a90d52)))) (q (q (q (w 0x19a4386898b006e 0x117433684651342 0x5a424183911336 0x44c1f585570916) (w 0x239c414836300c6 0x1c41ca837b06e2 0x105421a84330d16 0x27c051811d0692)) (q (w 0x10c06f811501ce 0xe415a85790436 0x7bc09f802f0522 0xb7c00a814502ce) (w 0x1ab41834039825e 0x32c038807900c2 0xbe4083809f01ae 0x4b406d842a8197))) (q (q (w 0x21c206fc05f0012 0xe40a441138072 0x4bc08982f90516 0x1fb406f4115802a) (w 0x24015849f105a 0x35c356807a81bf 0x3f409481230fda 0x45402f80df006a)) (q (w 0x4bc08982f9002a 0x35421988d881af 0x44c06b80b30132 0x103206bc12f002a) (w 0x181c157809301ba 0x2640a4805f0f5a 0xab206fc0070166 0x44e083840d07c6))))) (q (q (q (q (w 0x1a2c06e86811169 0x52206ec1070226 0xab4065861912ce 0x37404f80db081a) (w 0x10c17c828b01be 0x5417c828b01be 0x21c406b8039025e 0x1d0a021c2dd0072)) (q (w 0x1e7400b40cb816e 0x21cc0918091048a 0xc4035843501aa 0x274059857901c6) (w 0x8843ce824480d7 0x4b421a80fd002e 0xd402b80e30246 0x274065806b0012))) (q (q (w 0xb741ba82df0516 0x21c4021812f002a 0x1b840e440358072 0x21e406889010a06) (w 0x161433a848108fa 0x15642ae86a70b0e 0xe608d825f025e 0xf52021c55f1141)) (q (w 0x3b44cf8635082a 0x1b3c165883680d7 0x54c03540d188da 0xb0c380887d0c6e) (w 0x97c035c46d01a2 0x18fc16f862d0c42 0x18bc0f482f9052a 0x4fc0a4812f05ba)))) (q (q (q (w 0x14ca068c035002a 0x157402880390aaa 0x167c04683c50a06 0x17f4076863510be) (w 0x34431d846d0586 0x188431f82dd0c5e 0x5240f482f9052a 0x5416f812f027e)) (q (w 0x14617a8039806a 0x1b1425487370815 0x12642688435101e 0x80c49c863909f6) (w 0x244059876481a3 0xf142ae85591086 0xad407686350b3e 0x18bc23680d101ab))) (q (q (w 0x18b416681b7038a 0xe415a801505be 0x14602880350c42 0xd402882dd05b5) (w 0x239c43740398072 0x15641e283bd0c4e 0x18fc23687a280a3 0x239c29b85030c42)) (q (w 0x90411986c500a2 0x7d417c8035056a 0xe409780150516 0x189c1dd83f481a3) (w 0x34421784d108ae 0x8fc11986c500a2 0x7d417c82b50482 0xe41458035025e)))))) (q (q (q (q (q (w 0x17f406a4051802a 0x1884317863f08da 0x904362801505be 0xa2c01a812f05f2) (w 0x143a068c0150072 0x1ac4d3826f0746 0x16842cf86370ace 0x18fc38085fd10fa)) (q (w 0x1b12035c46d0586 0xb0c236806b0ece 0xa2c11182df0c5a 0x764310862f002a) (w 0x14431d803901a2 0x24ec2a34015806a 0xb7400a40359266 0x1e41be8070802b))) (q (q (w 0x26ec1e4868a8073 0x1d1400a812f0f22 0x10cc4dd40518cf2 0x186c3a280510fda) (w 0x127c3f64051802a 0x1ae00a89bb0c36 0x112c1c285030ea9 0x9fc0a440d189ee)) (q (w 0x18ec41881f3050e 0xc25980d10932 0x704010801f016e 0x14427b844b070a) (w 0x1cc03181d901fe 0x1a2c030807b00d6 0x26ec015812f0c36 0x14bc42b40d1802a)))) (q (q (q (w 0x13dc225838501a2 0x1cc03d843500d6 0x4bc30d868b00c2 0x34600a89bb0056) (w 0x142431d86b70c71 0x1f2c15a80150c36 0x2740de814903e6 0x1ec068863d0252)) (q (w 0x10d4345863f00c2 0x186c0358051025e 0x14600a89bb0056 0xc1c0a483190dc5) (w 0x1ca035c06100be 0x27c03580d18856 0x14411d80e101ce 0x26ec30d80b70056))) (q (q (w 0x342028c015025e 0x544dd812f0056 0x35600a89ba81a3 0x39c070809f00d5) (w 0x35405b802b0476 0x5430d812f01a2 0x32c14d812c80d7 0x7cc0a4809d04fe)) (q (w 0x1ec21a80b70fa6 0x1a2c030812f0056 0x32e00a806b0c36 0xc17087cb0f59) (w 0x184097807b03ee 0x18c4ab40d18c36 0xe140e0851c81af 0x35c31b823106c2))))) (q (q (q (q (w 0x16c06580d10c5a 0x1400184f7003a 0x1cc03d81d900a2 0x1a2c030812f0056) (w 0x26ec03580150c36 0xac4dd401d802a 0x13fc31c4051802a 0xddc1ca870500b7)) (q (w 0x5ec4c781d906f6 0xc1c01c823b01ce 0x239c31d842b093e 0x14405b80e1013e) (w 0x5400e861b1376 0x7644d3406b825e 0x8418e80390c6e 0x18fc0288395025e))) (q (q (w 0x239c31d868b086a 0x744dd806b085e 0x1f044dd40cb802a 0x10544d040d1802a) (w 0x239c31d84350c7e 0x744dd806b085e 0x238c27540db802a 0x7c27184b10916)) (q (w 0x1f2c16c80390286 0x49431c809d0a0a 0x4bc1e9810b0462 0x10d419c861b00a2) (w 0x10bc473863b06fa 0x1a0406d86370006 0x32c0688005003a 0x544dd806b0d16)))) (q (w 0x1514245868e8073 0x18dc01c87910abe 0x32c06883ab01b6 0x1a4421a863f0d02) (w 0x26ec035842f11ce 0x1cc015003a 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(10,14429986849),(11,121510666362994),(13,15436669065),(14,118211459735585),(17,9187564034976151478425),(19,8486475169634681413782),(22,6752269527285920596103),(25,8892303533211192443049),(26,2454458798891494812583011251798060),(27,7584178224),(28,968377836216836129),(33,544998782333837367),(34,9187564034427402395801),(35,8117481728719608438817),(40,118206695006241),(41,39216688545572550453213186462837874828),(44,34155253817445213488414760),(45,129755929460842),(46,8670960626972396986483),(53,118761685311521),(54,126456119214201),(55,3357699280767576850446),(58,7674696811760306995336),(66,126458670014677),(67,517972787932651562),(68,127555697582167),(69,120960977133715),(70,8338914727845095194738),(71,35737819283481),(74,75263602214811197378969750),(75,64987511238522682488291475),(77,64987621918987124745617555),(80,15705260107),(81,121508719665298),(93,972895731307700371),(94,2398324453952643661847),(95,9187564045975630438593),(97,4243016879570331901977),(98,119854888542268),(103,8486497689285307326664),(104,968389381894234145),(106,14429650977),(107,78621994049584),(114,9187383873397796814996),(118,62678270173213),(119,9187564043223495475315),(121,2139948428184489377798),(128,1121528811319795827),(129,128649035210778),(130,126447595741234),(131,544759510679549847462585991314),(132,117659959230487),(140,105560699912230),(143,9186892928805704785952),(144,72544220187038820416839794),(149,1121525515335147634),(152,10470228001),(154,409863303909810198),(157,616528899539132577154924429334),(160,222104838832168),(167,1117024664419754118),(168,544992186337779753),(170,34759827421229969580310534),(171,9187564043225643245683),(172,10847144912193243660328),(177,8117274542246364086411),(178,1121531011081502901),(182,282269976215510471314017435680),(184,4132543599405718667321),(185,127006882013353),(186,224306345377817),(187,8080597252170094690443),(188,517972787932479526),(190,72543223887198110849548428),(192,986406530055766216),(193,136905573990569),(195,995415378846384278),(203,58830449238027),(209,16644243545),(210,9187564034978970435768),(217,59927343505434),(218,6107537440),(220,1049465171511795922),(225,544751652587908354480348020884),(227,9150643533478043730034),(235,56628540162062),(242,1053963273782313099),(245,26105495567),(248,136345280970784),(251,131954281717937),(253,32439284441130),(260,36272091640008663909163026),(263,132504104632497),(265,1121530463204679852),(267,128108541304966),(268,8338914727844826472562),(270,819754100241612915),(271,837768498751094899),(274,990912328974688403),(275,1747455485533708377),(278,50581561876533),(279,36271980932527024283156552),(280,15772475506),(283,9187564043773251289260),(286,9187564043225575891120),(289,9187564044875917443254),(293,15053047625036465766440),(298,1085494516071604377),(299,75264155639667351533183090),(300,1121523866068074712),(315,35736879628313),(317,136349642924089),(319,55315034689386229911437448),(320,9187564043223428407410),(321,131949516349528),(322,9187564045425672847533),(329,297139765457171037628322381856),(332,616566985978867821882864173170),(336,16108044397),(338,66526628208720),(340,517972784979566618),(343,547222696003848361992449523848),(359,7564011833272860614804),(362,8154429269961918849171),(383,220457719136328),(385,544759209186050283942687490201),(390,123314344774356047525150730),(392,48384350699527),(394,12027736550504988753992),(397,36271648796553706417479720),(403,103907808657450),(410,129206643695786),(414,297139765567851497672801648684),(415,1049459124130234482),(416,7584153648),(417,39216931939441972540383522010923368584),(419,3357685765020355543046),(422,1053963273782337650),(423,71032915243979706371031154),(424,62129588363323),(429,128657491894475),(431,35737886261277),(435,32039965719555534427324486),(436,6789108968389319221384),(437,9187564043226314358899),(438,581898015048859899945064489075),(443,923349534779752584),(448,9187464955233519591538),(449,972895731106128019),(455,64986330538815023928729714),(457,56630687907854),(460,7584153677),(462,4464621020979015458849),(467,105565331071033),(470,58829979705429),(475,34458149440711615975153682),(476,102158438020457321854566470),(478,118211795902578),(479,10469638176),(480,120410819158130),(481,990912328974418034),(482,120410953375858),(485,9187577553474769576146),(486,69521278381151396816289907),(487,75263159357832243644145800),(488,517970588104056854),(489,981901281160478835),(495,517967839459205205),(496,69521278376613707965841523),(498,9187460449436949430387),(502,66498926925102680015872140),(503,3431495265910937542679),(504,106115221528733),(505,9187451441139525550229),(509,75263159303789047847223432),(511,136353803812886),(512,66527366406166),(515,73752592532275843088703636),(519,1062978719844090065),(528,616566985868119814990397153433),(530,1044962122311319761),(532,8892253978219376779400),(539,47833453879321),(541,614091105273031192835504939157),(542,66496823744058005826723980),(544,4464630029826665177143),(545,56825417187133271686398026),(546,6107578394),(556,213311497658440),(557,1017933926738837618),(560,4243161013453393764378),(561,136904768463029),(563,224306613780509),(565,128657490935890),(569,1121523864993988632),(570,1121523863517569138),(571,986407080079573106),(573,9187577559523090161840),(586,129208120270962),(588,15436898419),(589,15705333875),(592,9187451376808766169120),(599,85769088098330),(609,136905640812658),(611,66528171884635),(616,136347160117308),(617,1121523314298642585),(619,34456525915544702910005271),(624,33853797224871843798065196),(628,481941790816395278),(631,59380809293866),(644,8670960626971792859293),(648,50582702751789),(649,33853944816841031007174696),(652,1058458625931321514),(653,136905372631213),(655,33853797224871844670505009),(664,1085496717980836020),(666,1085497818096238760),(670,9187564043225978699891),(671,65289927079803932852248712),(672,63228025987101),(673,97863179329587),(680,517972787999858743),(681,224306345467980),(683,134155586650226),(685,124258908258418),(688,544998782736703544),(690,63228495716405),(693,136901546647641),(694,136905641074802),(696,57181517570103),(698,134704402956403),(699,842271545871089778),(700,7932928700348475007112),(702,1966161),(703,132505983885488),(704,517973887108489266),(709,56630755123222),(714,526983285789401168),(722,66528171671602),(723,9187564045424129376432),(724,218254266155014),(725,213308745809960),(726,34456525915544702910005266),(727,222652312666118),(728,224851335921670),(729,224853617901608),(730,1058466323049701515),(734,3318049),(735,9150449853955188408377),(736,218256548134952),(737,62126769537080),(738,213310893555784),(739,3187015),(740,7969898749689559433364),(741,30829600882746576442048552),(743,3186987),(745,34456378341592113233592338),(746,62126769389606),(747,168776242905094),(748,14831984672),(749,36270136028414079079350296),(751,1062974317032202355),(752,56826413324833400894414988),(753,3318099),(754,222656742391880),(755,224306009833544),(757,126449743487058),(758,8892267487368991449230),(759,186372858675272),(760,16108044392),(761,62129588273217),(765,3911169165215450349574),(768,1121528812863619241),(769,1062978718434410635),(770,15436406921),(772,524944611922412753136517218440),(773,8117432186374928293921),(775,792711609139134497),(777,66526628208672),(778,63778855542829),(779,1085496717980688557),(780,981886983751221391),(781,12886179873),(782,14630387744),(783,8117432186925086769185),(785,136352328237113),(786,64987289796530653948436616),(788,8080637785666051260531),(789,1058470170803470504),(800,1121523864255864985),(801,1085495068377948360),(802,1117010367546597430),(804,62129588420667),(806,8670960626972531286130),(807,27381137440),(809,299616854572264415588386160680),(810,1058472916428152946),(811,71334740861516985543000203),(812,62129655382081),(813,7674642766915712434312),(815,995413728706117746),(816,1035946121862733938),(817,1121528812863561843),(818,56628808704011),(819,83568722632727),(821,391845606865551379),(823,1121528813870227632),(824,1058472920589369458),(825,544971292731113504),(826,968391028141899890),(827,481941788937347120),(829,9150602992287317287026),(830,1040455773099180166),(831,7583907910),(832,14832836817),(833,56631426072631),(834,66526561099856),(835,1117024664418910273),(836,71333006696401531641987104),(837,119311441690777),(838,544999334170386520),(840,119311240405195),(841,1121515066619011186),(842,56628540211242),(843,62126769504288),(844,1040450275608043655),(845,58827831902222),(846,102261762424846),(847,66526292607008),(848,986406529451376754),(849,544971292731129894),(850,299615645646305169030603210792),(853,36574212409956926923169836),(854,118211527385238),(855,126457864577158),(856,131948576833616),(857,35738087784480),(858,1121523864993988761),(859,544998784414605372),(860,120407060603014),(861,707150362641645626),(862,1058472919313989746),(863,409868252718833690),(864,3099395317540793450536),(865,986407080079966322),(867,1062978719843827884),(869,128650578813027),(870,292766964819165209),(872,118211795427475),(875,418874352126631976),(876,1053962170041860155),(878,58827899101210),(879,148570638399424978352305422342),(880,792727553399939208),(882,8707921675711766282354),(883,1918659564040838266886),(884,3947837442596651810822),(885,16643956851),(887,1085473625686343713),(888,129207784136843),(889,129207784038539),(890,1121523865061326963),(891,7969930299079226622057),(892,8043753311868605218931),(893,517946946456313882),(894,59380809154619),(896,62129588371516),(897,9187564043225643262066),(898,62129588273200),(900,9150670557827942711496),(901,9187564043225978830963),(903,136903694680169),(904,8523377665534265466995),(906,119311374540934),(907,968386083359498375),(908,1085496168627699916),(909,118211594494102),(911,120410617782426),(913,66528171720760),(914,6107578442),(915,517964540790104090),(916,4243161012352003268634),(918,62129588420682),(919,1121528813870252208),(920,1121520564580032626),(921,1121523865396904051),(922,7584186472),(923,134704335847539),(924,134705007009907),(925,6107627552),(926,75264487744095128156168307),(927,126455716831366),(928,5905842205),(930,986407080079450226),(931,1121523313761656947),(932,544999334170386488),(933,1035946675981140168),(934,224854490456104),(935,544983387359035417),(936,118761685926023),(939,56630755123282),(940,1121523315976634537),(941,1121523315976364201),(942,1121520564311597170),(943,986406529921523826),(944,1044962122311319752),(946,986406526230118514),(948,1058466873409683661),(949,134704738500723),(950,9187514494833447813320),(951,1121530461929537689),(952,986403780672577675),(953,128100017651782),(954,1062978719844090060),(955,6107562016),(956,62129319895114),(957,1058472919582457970),(958,8670987648570161209459),(959,990912328102273181),(960,195164521971718),(961,1017933924591100018),(962,100615582834826),(963,75264524642036289949368352),(964,1040449725516660871),(965,58830046847058),(966,62870784240555355679170702),(968,990912328974811250),(969,35062981316928900679999560),(971,10994750418568285085706),(972,118761685434451),(975,1121523862913581171),(976,124802287943730),(978,981904029939548275),(979,1121520566325100658),(980,517973337956999210),(981,1053968764360294459),(982,544759510679549847462585925770),(983,1062978719844090057),(984,132506722107585),(985,7748434218219788238904),(986,972895730301067417),(987,1044962121573015718),(988,6241755206),(990,1085496717980950733),(994,58830449516621),(995,65591900280288358920470668),(996,198465338834984),(997,864795044787683505),(998,1058466873409495179),(999,97313691721742),(1000,127008761258150),(1001,8892267487368991449224),(1002,544997684231725112),(1003,869298093384007814),(1004,128100688592944),(1005,35738087718944),(1006,1117024661869608992),(1007,1116998272918454304),(1012,1085496168560591049),(1013,134704335314994),(1014,121510733349021),(1015,14026506272),(1017,132506990543041),(1018,1044962122311057576),(1022,132506923630797),(1023,1121528814004502732),(1024,136903762043084),(1025,5839167568),(1027,136903761952921),(1031,1121523865061171353),(1032,986399382491603083),(1035,7969817691493806317718),(1036,9187451419146339950742),(1037,129758144053347),(1039,517970588104065111),(1040,132502963200081),(1041,118209782145048),(1043,75264524642036289949360160),(1048,1058470170803519626),(1051,66528171753532),(1053,62126769537056),(1055,35738087735338),(1058,98414009008210),(1060,1121523315305160857),(1061,100067437764751),(1062,517963990832963606),(1068,4464639049123836264488),(1071,59379802398749),(1073,66524815990816),(1074,50581897388064),(1075,213309618290737),(1076,222105711312945),(1080,106115557032093),(1082,1085496168560468137),(1086,15503081578),(1087,972895730300936330),(1092,1035946125889290374),(1098,65288783381671362860073107),(1099,131957301944492),(1102,3800263490556664102922),(1104,522480784196984887),(1105,164380478373928),(1106,517946396499173414),(1108,127008760782983),(1111,129207784546474),(1112,56630687957006),(1113,7584022560),(1117,299616552525285951623789969448),(1120,58829979648070),(1124,130304208887976),(1125,990912328102027403),(1126,1058466873409249419),(1127,7584055328),(1129,132503232192684),(1130,16174710961),(1135,1121528814205984944),(1136,58829979648014),(1139,16174973137),(1141,59380809351227),(1142,7785373756),(1143,1785949),(1145,9187564043226314096808),(1146,517946396499173398),(1153,118207768879242),(1156,4280162589091381600311),(1158,27179851848),(1160,10994736881380452827174),(1161,27381178440),(1162,8120770592),(1167,1121530463808970936),(1169,94012606734386),(1170,1085496717511073962),(1173,1121528813869506649),(1174,62126769528864),(1175,124801818386491),(1176,108807751488354105707266086),(1177,66524144877609),(1180,58827899101234),(1183,418874352126558257),(1185,517972787932512298),(1186,297139463151911136130586968102),(1190,56631426211895),(1191,1121528813870096557),(1192,5839069206),(1194,1121530462130839705),(1195,56628540211214),(1196,517972787932618807),(1197,7584186433),(1198,12885827633),(1200,544971293066715168),(1202,1121528813870317752),(1205,8117490718327281238164),(1206,66196547657538609962229900),(1208,65288783476248604570755222),(1209,544997681681326112),(1210,7674566196924746129544),(1211,1085496715363328157),(1216,75263491412736369298186390),(1218,4243192539750297198647),(1219,128100017561655),(1220,1085496168627544240),(1227,127558852329543),(1232,66528037625944),(1238,1035894442332651568),(1240,15435751495),(1242,119857236893723),(1244,62129319895054),(1245,12886147105),(1246,66528171745340)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568800,get4 s2568800 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568800 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c140f188e10cb9 0x57431c802900c6 0x268431b831d0242 0x18fc20a8051072a) (w 0x1dfc473863b086a 0x1ac21786910d02 0x5244dd80b7003a 0x186c01c82d105a6)) (q (w 0x1e943c44029802a 0x1dfc4d080290c6e 0x2dc30d80050072 0x10d431f8681082a) (w 0x10bc473863b0d22 0x5400e89bb00d6 0x18e41a584428053 0x104c1d583d30242))) (q (q (w 0x18d44d08637063a 0x105405b80050efe 0x18ec34884350c7e 0x1a04014842f11ce) (w 0x74345837d025e 0x544dd806b0c36 0x18b445085be8073 0x12cc068815f0756)) (q (w 0x160c31b84b7063a 0x1e44391855f1342 0x18ec01480390f5a 0x18fc473869106fa) (w 0x1a0421a842f0d16 0x26ec30d806b082a 0x540978003003a 0x4a415a86b68007)))) (q (q (q (w 0x15c46680fd0c72 0x113a00ec61b025e 0x22014c3c701f2 0x186c00180291196) (w 0x133c3db4029802a 0x76442589570c6e 0x239c039807b00c6 0xc0048057025e)) (q (w 0x544dd80310c36 0xc2437b4039848e 0x18c0ec83910a5a 0x12ca028c07300f6) (w 0x255c0ea86370296 0x18c4491805480d7 0x15c4ae806b00c6 0xcec19880150c36))) (q (q (w 0xe431d839f00a2 0x15c317812f0406 0xc430d80030012 0x53a01cc0151376) (w 0x52418b82890fa6 0x205c20880e70d5a 0xe431680b904fe 0x11c4345846f025e)) (q (w 0x197c4dd87ed0062 0xc00480fd0052 0x172201cc0150c36 0x2cc04c87ed0d16) (w 0x26ec01484710072 0x1f2a014c0150c36 0x15c0b18129013a 0x146382863a8073))))) (q (q (q (q (w 0x1c41ca88e703b2 0x18e4183803100e6 0xd64026835512da 0x186c4dd812f00ae) (w 0xc4312406b802a 0x70a065c4710fda 0x25c06581270466 0x1ac0048099078e)) (q (w 0x186c4dd8003025e 0x186c01486b9002a 0xc1a014c003002a 0x26d437d406b8e36) (w 0xdf421e83d2812f 0x22065c30506f2 0x61c05d809f02c6 0xc09780cb060e))) (q (q (w 0x544dd80b90c36 0x55c062863e8177 0x24c1e983050752 0x230431c82310176) (w 0x18d43178395057a 0xc19083090052 0x230205dc4050662 0xc240148635072a)) (q (w 0x8c415e89bc81a3 0x10d431f80d10c72 0x26ec05c80bb081a 0x5401486350c5e) (w 0x2ee19880030642 0x230431c84410461 0x26ec1ca84350c7e 0xcc400183210612)))) (q (q (q (w 0xeac02140d1802a 0x1102021c40d0462 0x2cc204834f057a 0x18d431789bb0086) (w 0x10e00a862d0052 0xc1c1d485170841 0x27c0b140db86f6 0x183a06ec8e70a7a)) (q (w 0x58c01c804b0192 0x3741d48379066a 0x26ec097840f0bbe 0x241a7861b00ae) (w 0x18fc06d80b30812 0x18b415e80d10086 0x18bc01486350176 0x186c19880030642))) (q (q (w 0xf4a06dc0151376 0xc14065c0cb0126 0x103411881570752 0x4bc021863f01b6) (w 0xc190861b1376 0x18b415e80d10662 0x18bc01486350176 0x230431c4043802a)) (q (w 0xa431a83950086 0xd4431c40438612 0x268431b86350462 0x10d431f84150c76) (w 0x104c06580151376 0x10bc473861b025e 0x2ee00a89bb0d16 0x186417681d90c1d)))))) (q (q (q (q (q (w 0x41c092826b056a 0x2e405980cd0c5a 0xa409780bb01a6 0x18fc021862f0c36) (w 0x1a2c1be8681086a 0x102a05dc0151376 0x1ed417140cb877a 0x10c00a80bb1376)) (q (w 0x2252021c0150c62 0x1dd41ab80091206 0x97c263850309f2 0x354001812f0e92) (w 0xa431a861b0932 0x5431f855f0c6e 0x18ec3d787088177 0x140c24c80430176))) (q (q (w 0xa431a863f098e 0x18e40c980868177 0x14ec0f686c6819b 0x160c34684b70c76) (w 0x126402180bb082a 0x131c06685030abe 0xa431a86370c7e 0x2cc33040bb8c5e)) (q (w 0xe1428a8282819b 0xbb2068c63f06ae 0x1b4181862303b2 0x112431882b501d6) (w 0x34431c834b0886 0xc09784150d16 0x5402b863f0c6e 0x1cc30c803881a3)))) (q (q (q (w 0xc8419b80db80f6 0xeac06880dd8822 0x5c021812f1112 0x2402b80290c6a) (w 0x186c00180d5019a 0x35a068c0150176 0x32403d807303b2 0xeac22240d780ae)) (q (w 0x34c3a540df8c6a 0x1864039803101be 0x18b406b812501d6 0x2402b80d10172) (w 0x10c001812f0c6e 0xa400b80150c36 0x2ee06a80bb019a 0x2e412f88f50c59))) (q (q (w 0x85c1f08593014a 0xc0401886f90c4a 0xc00b80cf010a 0x4bc4dd84350c36) (w 0x6e435a4085802a 0x18b447a825f07ca 0xc1f080a50172 0x17241e640cf886a)) (q (w 0x2cc04c86d11112 0x10d430d8003019e 0x25aa067c0151376 0x1b4420683070126) (w 0x18ba068c0b30132 0x33e01480bb019e 0x58c3e5861900ed 0x18b2069c057020e))))) (q (q (q (q (w 0x37409780b901ae 0x334004805701a6 0xc04280cf0d26 0x18dc317861b0052) (w 0x4bc02189bb086a 0x36a042c0bb002a 0x1e2c02d40bb80ae 0x48c11c8149036e)) (q (w 0x38c01783ab0126 0x2cc097853f081a 0x16e01486350132 0x33e41b82bd0c61) (w 0x5c02d84350c7e 0x18bc030837f06e6 0x1b440148015060e 0x10cc2e4405b88ae))) (q (q (w 0x13ac1ec83b681ab 0xe1428184470892 0x195431c83610696 0x3ac03e8007093a) (w 0x140c26340db8c6a 0xe141a286be81bb 0x104c18480db01ba 0x3ac04986350c7e)) (q (w 0x1840688125086a 0xfdc06a830700b6 0x2cc0218029025e 0x186c04c80850da2) (w 0x78c296405b802a 0x18ec2be8733096e 0xaf441b863f0a7a 0x5c38884570c5e)))) (q (q (q (w 0x5431880850052 0x2ec064840c8127 0x34a068c09f07a6 0x27c07181070472) (w 0x4bc05c840d07a6 0x2430d80430052 0x24c00a800300b6 0x3ac15a86fa81a7)) (q (w 0x4bc0688125020e 0x15c31780430052 0x186c001805b0012 0x34c3168093002a) (w 0x2ee06480ba81a3 0x1bf2064c4070195 0xc1c1c280cb8a06 0x90411c80e30192))) (q (q (w 0x6f431c81490696 0x1dc3bd802f0062 0x41c30c804f00e6 0x10c0978125008e) (w 0x21401486350c5e 0xc02d800900ae 0x34404980150c36 0x10c09780ba809f)) (q (w 0xc02d80090052 0x5430d804f0126 0x1ec0bd80e68177 0x195c03b40c9805e) (w 0x3240a487cb038a 0x2ec2088317060e 0x15c0428043025e 0x24c001805b0012))))))) (q (q (q (q (q (q (w 0x186c027809f013a 0x70402940bb802a 0xbc0188149060e 0x187c30c807300ee) (w 0x13c04e809f0176 0x186c00480570126 0xa40018015025e 0x1f1a027c05b0086)) (q (w 0x4bc30f812d0c32 0x33c00b40538c36 0x18bc021805308ae 0x15c21a863f0052) (w 0x186c001805b0012 0x20da029c015009e 0xe4181407788ae 0xe630d812f00ee))) (q (q (w 0xc0c31c81d90d35 0x186401c80170ef6 0x10c031804d0096 0xc1c014862f010a) (w 0x10d431f842f0866 0x186c001805b0012 0x14c15a8015009e 0xe141a580ca8127)) (q (w 0x5c11880470c72 0x5430d80570c6a 0x15c02383848177 0x45c01c40478c36) (w 0x36405d80dd008e 0x14c15a809300e6 0x24183863f00ae 0x10d430d862f0c6a)))) (q (q (q (w 0x16c027842f0866 0xa40018015025e 0x544dd80850086 0x1d7c02689748053) (w 0xb543f680090062 0xf141e186a10e3e 0x26ec001812f01fe 0xc601480150c36)) (q (w 0x15c01cc0170251 0x10e014812f01f6 0x15dc07b8099071d 0x26ec01480030012) (w 0x18ea023c0150c36 0x76431f81c7135a 0x1c41ca83f311ce 0x13e09780730c12))) (q (q (w 0x18dc47380d70191 0x13427f877b0a42 0x15c097868b009e 0x5c30582e10c5a) (w 0xb4c1688149005e 0x186c4dd80310086 0xa402381a1002a 0x18dc3e7807a809f)) (q (w 0x1543bd837b00c6 0x4bc027835709fe 0xb8431681a100ae 0xb440a4802f01f6) (w 0xc4023804305a6 0x544dd80290c36 0x11c01880430556 0x10e01480150c36))))) (q (q (q (q (w 0x10c04f80170c15 0x11c01480311376 0x18da021c0150c36 0xc1c4ab8343062e) (w 0xe140ec817f0d16 0xb84316812f00f6 0xbc305809f00c6 0x187c16982d10292)) (q (w 0x3ec0188055002e 0xa430d804700ae 0x2382027c0151376 0x18d428e804f072a) (w 0xb4c03180430c72 0xc402a80170c3e 0xa4023805701f6 0x1ea027c0150c36))) (q (q (w 0xbc02788e703e6 0xb4c168809f0292 0x4bc00b861f0c16 0xa407d80311376) (w 0x5430d804700ae 0x2741688122809f 0xad4477870080a7 0x7cc31d80170c3e)) (q (w 0x66c0a4802f0dc2 0x14c02186390062 0x186c02380fb00ae 0x4bc01480151376) (w 0xbc1ad8072802f 0x524169803880ab 0x5c027804d00aa 0x3ec02b804300a6)))) (q (q (q (w 0xa40978031008e 0x5e00a861b1376 0xc6170821d0565 0x178400480fb0336) (w 0x4bc0a3805f05a6 0x186c4dd80290006 0xc201cc017002a 0xc6097802900a6)) (q (w 0x18d2021c1f30851 0x18e40bb860301ba 0x18fc021863b0d6e 0x4bc21984350d16) (w 0x52401780fb002e 0xa415a89bb0072 0x1672023c0150c36 0x1adc31c86030a06))) (q (q (w 0x60c31f404d8abe 0x10c31d8017009a 0xe40a489bb005e 0x10e00a812f0c36) (w 0x10a026c0b9102d 0x10e00b83050aea 0x1ce42ba809f0c15 0x1342027c61b1376)) (q (w 0x4bc30583fb08ae 0x18da02ac9bb005e 0xcc418b80c901ae 0x15404f83070c5a) (w 0xad40238043009a 0x1c01c81490062 0x186c07d8053002e 0x5409780291376)))))) (q (q (q (q (q (w 0x5c00e80c4809b 0x164200ec0150c76 0x7431f829709ba 0x28c183804d0066) (w 0x10c0278055013e 0x5c01882b5008e 0x3ec0298149000e 0xa400a89bb0c36)) (q (w 0x14200bc039025e 0x1cc0ec81f3072a 0x68402586e10c72 0x14c0a4802f002e) (w 0x26ec014812f01f6 0x5e01c80150c36 0xbc2bc817b055d 0x26402981250292))) (q (q (w 0x5c00480f70166 0x26ec0148003025e 0x5e01c80150c36 0xc1c0a482110135) (w 0x2cc04c85c9005e 0x24345862501ee 0xe400b805700c2 0x5409789bb0c36)) (q (w 0x48a001c0290006 0x6bc2d040158466 0x149c294814108fe 0x159c1cc88590bca) (w 0xe8c2ca82a4802f 0x9bc1328583002e 0xbfa00bc41b0b12 0x176c2ee82c10a22)))) (q (q (q (w 0x8ac116401d84fa 0x16c42a9401d803a 0x3c00881788053 0x462458772801f) (w 0x150a018c5e50bed 0x54c4a6825303f2 0xe61e087a68067 0x18cc31b881f0c69)) (q (w 0xe6c2f783b88087 0x121424487b908ca 0x1c0c1f483ec808f 0x12e02f851b129e) (w 0x1222026c28f12e1 0xf741a3404f8746 0x5e25c801680a3 0x1fb424383950fd1))) (q (q (w 0x106c023405388ae 0x16e0ed816c80ab 0x932038c7810925 0x108c2f3407b83f2) (w 0x24e0db87ac810b 0x26e1cf82930a59 0x121a04fc09d02c5 0x193a051c39708d2)) (q (w 0x9cc2d980b382ea 0x25b447340b98146 0x17e09c805f0bda 0x154a05dc5af0ba1) (w 0x52c08c40c58146 0xf7c0ff88ba8193 0xa92065c55f0a8e 0xbf4234855f0f26))))) (q (q (q (q (w 0x5dc0c040cf85f6 0x193a068c0fd08a2 0x28c48a85e70846 0x13b4245855681a7) (w 0x63c30a850b0aba 0x1f6c15e805a81ab 0x35e345879880b7 0x1e4a06cc2071139)) (q (w 0x1ddc39d89150846 0x13b206dc55f08ba 0x114206ec18f0a16 0x151c1d5829f00ee) (w 0x1de075855f0a8a 0x193206fc1e50011 0x22cc467841508ae 0x18cc20f839c81c3))) (q (q (w 0x1d6429a40f78006 0x125429886710eea 0xa3c2c640f98256 0x79c17940fb8986) (w 0x10c4385410784ce 0xd4c400410b8a7a 0x42c228845302ae 0x200439b840c8227)) (q (w 0x3ba08ac66f08f6 0x1acc077c1d904be 0xf0412b41178fb6 0x57c35e87d1060e) (w 0xd4c1ac86710012 0x1d6c3c1875d0c56 0x3f40bb411b892a 0x4861dd876c823b)))) (q (q (q (w 0x6e2091c4310cc5 0x1dba092c593034a 0x190c02e41298ada 0x203c09fc8070872) (w 0x72c19382f8829f 0x764294415783b2 0x13e213804e82bb 0x5e00180170c65)) (q (w 0x58e0ff82bf1271 0xe543c884f30e11 0x1c6c242848908ae 0x23423b83c5082a) (w 0x5b62d8830c82d3 0x5d605685fb1309 0x55e127825f02ad 0x2fe28180bf0541))) (q (q (w 0x18dc3d5848d0b01 0x233c187836682ef 0x5ee20c8417073e 0x10420bfc57d0c39) (w 0x184431980e70036 0x22cc20a80c702f6 0x6e12f80a50c6e 0x9c42d280d70c21)) (q (w 0x18fc400812481af 0x193a06bc25f01ae 0x2b425b85b10112 0x35c319866b0ae2) (w 0x10fc00d863b0f7a 0x294332849909ca 0x229412f820304a6 0x6e31b81530c5e)))))))) (q (q (q (q (q (q (q (w 0x40402683f10291 0x31c31f86210c22 0x1cec06d8541082a 0x6c31a817f0a46) (w 0x94c45280a504be 0x18bc31b81530406 0x15f40f8401b89ca 0x31e1e383828113)) (q (w 0x114c1d587a10de1 0x31c0048359089a 0x68c319869911de 0x105431782030112) (w 0x18ec46784571166 0xf1c045840c81af 0xeac3d084b48117 0x2418e875110fe))) (q (q (w 0x22e1df88cd0116 0x94c40781570fb1 0x105420e83ef0c22 0x18cc04588ee81b7) (w 0x105422b80d701b6 0x18ec2be88b3119e 0x22e31782030036 0x24342f283d70909)) (q (w 0x16942a3848f0bee 0x28c31f89150dd6 0x84c17b828481af 0x122c2a3855d123e) (w 0x35c3a384cd11e6 0x127431782030116 0x6e16f84e50036 0x179c2b185070b65)))) (q (q (q (w 0x1f142a383db0e6a 0x233c25c804f02a2 0x18fc10186cb1166 0x18e431786370c76) (w 0x3c0aa408b8036 0xf2c31989b90832 0x151c2a5855d0756 0x1b2c20a81970f8a)) (q (w 0x18ec10188b3119e 0x18e4045862f0c6e 0x171c18a408b8036 0x28631a80a1044e) (w 0x1f5c00487d101a1 0x18cc34c80990142 0x18fc04481a3009e 0x10542be849d0936))) (q (q (w 0x18ec46784571166 0x96425b86b0809f 0x4443108127009e 0x3ac20a8457056a) (w 0x80c45988cf0546 0x18ec2be81930552 0x6c24d86390c5e 0x5dc49c404f8116)) (q (w 0x16cc06940898406 0x24e449981630582 0x404479408b8406 0x18bc044808b0c7e) (w 0x6c31c849b009e 0x5ec319401b85be 0x22cc0bf877701c2 0x21f431b863b0afa))))) (q (q (q (q (w 0xcc201404f89ca 0x19ac03880ad0067 0x54c187894d0cca 0xc4c2d8408989ca) (w 0x122c12986830402 0x54c0b4808d014a 0x26c402a408b8cca 0x18fc069808b0c66)) (q (w 0x10fc11886370c5e 0x15fc3b4405585be 0x102c23a8801041e 0x1a0c2518309096e) (w 0x18cc04683c50916 0xb7c31780550112 0x156118863702a6 0x166c24983dd0061))) (q (q (w 0x14dc25b85030946 0xe5419581f50f62 0x6d430e88ef0e76 0x54c02780550c6a) (w 0xc627282310c6e 0x7840ee81fb0d81 0xdc23483db065e 0x64c45984870d62)) (q (w 0x18e42be862f0c76 0x14c07584ae809f 0x13c41a287910d42 0xb7c046848b092e) (w 0x13c2029c62f0326 0xe1c18785f70922 0x106c3098047121a 0xa202ac9150d3e)))) (q (q (q (w 0x75c023866b00ce 0x18dc4d881530cca 0x2fc49740298146 0x15431f80290486) (w 0xb7c21f80530c66 0x1fca014c62f0326 0x13bc2818777072a 0x64c02780290c6a)) (q (w 0x6c31780310c72 0xa639d80468037 0x6e16f801b0c59 0xefa018c46d10bd) (w 0x13e2be801b027a 0xb0c3a0856b0b3d 0x2084018405388da 0x7d409e8621077e))) (q (q (w 0x6e00d804f0c5e 0xb0c31a809701d9 0xc319404f8c42 0x18dc00b863a80ab) (w 0x5b200bc01b0c7e 0x199404083af015a 0x1bac06785490b16 0x139431b862f0406)) (q (w 0x10fc291863f0836 0x253433280708117 0x17ac2c58081015a 0x106c27286370c5e) (w 0x15400b808b0c7e 0x1bac484408b8036 0xe544c387b0811b 0x5c04586350d0a)))))) (q (q (q (q (q (w 0x18dc00d80550c7e 0x16c4489801c802f 0x229433584bd0976 0xfc0a9857100ce) (w 0x26e43bc84371006 0x18dc17289b10afa 0x22431d80550af6 0x6c02a86370c5e)) (q (w 0x16ec09b401d802e 0x25e05685a90117 0x1844403870f0ae1 0x229406187bd04be) (w 0x54c02a862f0932 0x18dc00d8017003a 0x18dc31780550112 0x3c404b40178036))) (q (q (w 0x80c39480c304a6 0x18dc0a9866b05ca 0x5c027810d0c6a 0x22400d80550c5e) (w 0x18dc317801b00aa 0xb0448985a0802f 0x130437385b10362 0x15c433281fb097e)) (q (w 0x20405681930cee 0x18e431b85eb0802 0x18fc20d862f002e 0x1b7a00ec01b00aa) (w 0x7740f082f9056a 0x64c33b806703b2 0x10dc01f8611052a 0x18ec4d889b90ef2)))) (q (q (q (w 0x15431c8637025e 0x7431780170036 0x12dc4c482f8809f 0xa5433b857103b2) (w 0x13c4d884370c22 0x18dc00b8639003a 0x6c02a812f0c5e 0x761d8813a802f)) (q (w 0xa8a027c41b0e45 0x99401a818b0582 0x106c37582030e46 0x127400d80550c7e) (w 0x5c118862f09ca 0x12dc0ec852c806b 0x22614a864105f2 0x5340ab826300b1))) (q (q (w 0x10dc06188f50616 0x80c09786110cce 0x17202cc0551006 0x15f402c808908e2) (w 0x18bc001812f10e2 0x201a02cc63b0462 0x157427f858f06a6 0x140c151859f0312)) (q (w 0x11b442f82c3052a 0x16402ec6210262 0x6c31787470406 0x16600b80350462) (w 0x199c377825f11e9 0x21c402c84cd029e 0x1d1c101800300ba 0x5c11880350c5e))))) (q (q (q (q (w 0x5d202cc01b00aa 0x7439480ab01e2 0x127402a80590c6a 0x8c401a820309ca) (w 0x7600d80170c5e 0x3d40ec803b0d35 0xed412f85b905f2 0x18542d287230b82)) (q (w 0x18fc21f86eb02c6 0x18d201ac939056a 0x24cc0878035011a 0x4bc10182a91272) (w 0x15431f841b0c72 0x3540fc8938806b 0x1704045403b8582 0x1540fd874f1266))) (q (q (w 0x239c3d840598326 0x16243d984b70782 0x7e40fa82f904be 0xb94086887100b2) (w 0x18ec43a841b025e 0x127401a803b0d56 0x16602a86390c7e 0x217c0fa88210549)) (q (w 0x18ec02c862108da 0x18e424e803b0d56 0x7401a863f00aa 0x16600b801b0c5e) (w 0x18d4310845f0db1 0x1aac160870080bb 0x12dc12f85888113 0x21c40fa87b105f2)))) (q (q (q (w 0xe54044863b10ea 0x18d402e88ef0d0a 0x18fc20d803500b2 0x18bc00b849d025e) (w 0x6c02a801d0c72 0x1fd425b85f0806b 0x23ac24582430e8e 0x16631780bf05be)) (q (w 0x53413680a904a1 0x17e42de85b3026e 0x164248803b0bee 0x2fc0fd88eb0062) (w 0x18e40c9849d05ca 0x6c02a801d0c5e 0xb7c3168017006a 0xb1c0ed82ec802f))) (q (q (w 0x163c3f581b88037 0x20640a4401d8b26 0x10d400e4031809a 0x66403f80ba803b) (w 0x94401e800d0356 0x255c34a88a5049a 0x264004400d82a6 0x342e1403581d2)) (q (w 0x24b431d403b83c6 0x117408f873a80b3 0x4a43ff859280bb 0x4841834089900e) (w 0xb8a045c8010cc6 0x201c4aa408d802e 0x28622e8826812f 0x2594424828f0291))))))) (q (q (q (q (q (q (w 0xc1437a40a9900e 0x2ee26680a9086a 0x31a05fc14b132d 0xb1c19e40c3886a) (w 0x78c34b883b04c2 0x8bc24240c792e6 0xe8c1d082670dae 0x78c38286971076)) (q (w 0x1a92068c50512e6 0x188c3ea40d38742 0x35e3e484ca81ab 0x36e0c681db0d29) (w 0x94416281df09ad 0x38617782f3049a 0x5342c4816f03a1 0xca41dc40e784de))) (q (q (w 0x76c43484e10bc6 0x3b63a6824a81d3 0x102a046c2470119 0x1032078c8010776) (w 0x52c0e84095812a 0x40600b863081eb 0x2fe0ea80bf0721 0x16608080590c5d)) (q (w 0x5c318857d0d0d 0x12b424580ca821f 0x19c0aa83fd0612 0x12dc26280bf00ca) (w 0x78c4ad852d06de 0x18bc11880f7054a 0x106c2be80170c62 0xbb2065c05900aa)))) (q (q (q (w 0x13142e58275056e 0x256c0c9852d0a0e 0x15f4065863903c6 0x18c4317863f011a) (w 0x18ec087849d002e 0x181439f860e8197 0xeac1ac8454821f 0xc3c1e884030c6a)) (q (w 0x8d400a411180aa 0x444052825d043e 0x4bc37886f3021e 0x26ec14486370c36) (w 0x2424c808d0c5a 0x3f43144015802e 0x21c4a18635068a 0x15c00a86390326))) (q (q (w 0x18bc30d80030012 0x97200ac0170c6e 0xac13f821f0e7a 0x186c0978015016a) (w 0x18b400b89bb0512 0x56065808d00b2 0x97426f820d0f3d 0xda40728605005e)) (q (w 0x186c00a80b10132 0x18b400b89bb0512 0x56065808d00b2 0x18e427e850312b5) (w 0x129c0c481930916 0x5c187862f0232 0x73c4dc408780aa 0x156a072c1f9107e))))) (q (q (q (q (w 0x10541d585930022 0x974052858b0806 0x39402a40fd861e 0xd14043814b01fa) (w 0xa2400a81010ef2 0x5c4dd862f0c6e 0x23402c862d00aa 0x122c42240158196)) (q (w 0x27a043c67d04ba 0x225c0be81490092 0x62430183350a32 0x21c0a5815b0232) (w 0xd5c08e86350762 0xc0978981060e 0x18b426980550512 0x32c31d8015011a))) (q (q (w 0x16430d80571376 0x12dc1a04049802e 0x96c08084b303c6 0x134c18f80090092) (w 0x18ec00a808d0c5a 0xc00b89bb0196 0xdb431a404980b2 0x97404380910762)) (q (w 0x154144861b0006 0x26ec046862d0162 0x51c3b54087802e 0xcd4255817d0b1a) (w 0x52c08c8189115e 0x38c1838061010e 0x2c404c80691302 0x186c0978049000e)))) (q (q (q (w 0x23431684d30512 0x26ec065863b002a 0x87a003c059002e 0x2d4015825d04fe) (w 0x18b4097800502be 0x32425a4005811a 0x1c31c849b0326 0xc2698005063e)) (q (w 0x18ec317861b002a 0x18b400b89bb0512 0x1e065808d00b2 0x524372819f0125) (w 0x4ac457875b1192 0x18b4097811b092a 0x4740044049811a 0xd4424586350f06))) (q (q (w 0x186c046862d0c92 0x16400b86390c5e 0x12dc0ae860e80d3 0x18400187611152) (w 0x5c4dd802b0c36 0x1414497862e810f 0x1a4043863b0c72 0x18402486390a0a)) (q (w 0x1c2698129060e 0x18b44dd861b0512 0x32c31d8015011a 0x20da003c01700b2) (w 0x1f6c43182bd127e 0x18fc48a86310c5e 0x19d43194015802e 0x1c1ca88e70d3e)))))) (q (q (q (q (q (w 0xb438b843a8093 0x1e40a48021102e 0x10a400a80490fa6 0xac05a827f11aa) (w 0x18b431f800700da 0x23402d4021811a 0x64c00b86310c5e 0x84317801510fa)) (q (w 0x8613d86b2802b 0x5c318862f002a 0x5409c8020802b 0x5600b86310c5e) (w 0x121c24283970109 0x76c2d9891508ce 0xbbc178827504f2 0x18bc31882bb0c7e))) (q (q (w 0x5600a8621002e 0xe4c1748041054d 0x40c8806503a6 0x1d5c04080af0b6e) (w 0x2c02a808d0b16 0x18b431f806d0836 0x154318862f011a 0x30400b8637002a)) (q (w 0x600b80151376 0x18fc20d86eb0b0d 0x64c07a867c8017 0x8600186390936) (w 0x6cc363848b00ed 0x23bc2898503034e 0x1bac41b80cf0b3a 0x9e4002802109ca)))) (q (q (q (w 0x2c12f82eb04ea 0x18c4317863f0a46 0x1c00b861b00aa 0x14173804e800b) (w 0x5c31f80550c62 0x76c0ef85d2800b 0x1b7417682290106 0x5ac0e8400b9272)) (q (w 0xae415b82e90b96 0x64c2c385890016 0x173404185ae8017 0x24e436e806500ce) (w 0xb9c13c869d02b2 0x21f40c9800b05d6 0x18fc046841b000a 0x127402a86310c5e))) (q (q (w 0x26ec0008015002e 0x252000c017002a 0xa2421a8045004e 0x2e2002c6111046) (w 0x9dc3ed86b303b6 0x1400b86310c5e 0x1c000808d0c5a 0x23343c28980800b)) (q (w 0x12843318457060e 0x1acc12f877d100e 0x560cb80d88017 0x1b2c0b1893902f2) (w 0x188409c800b0c72 0x97c05c80530c22 0x1acc31a81db03be 0x126402e82bd0fb6))))) (q (q (q (q (w 0x18b4318862f000e 0x44d88017011a 0x2e00286330c6e 0x72c20b81710949) (w 0x16c01486b30146 0x148c046800b0fb6 0x18dc318862f000e 0x1400b86331362)) (q (w 0x2e05180b2800b 0x40028117000d 0x8600b86310c5e 0xfa41a680a10c69) (w 0x235439788e70e06 0x18c401082310502 0x5c002862d0c5e 0x160008007011a))) (q (q (w 0x20c440386631021 0x8600380010f7a 0x198c3c28981060d 0x1ef4010880706b2) (w 0x26ec1448499025e 0x1430d808d0c5a 0x860038001002e 0x18d4021856b11d9)) (q (w 0x18b44dd82890006 0x18c431782bd011a 0x5449c4027802e 0x1b2c0bc816301ba) (w 0xaf401380210c72 0x26c431b86310c5e 0x40028055002e 0x274030812c802b)))) (q (q (q (w 0x1e7c29e880708c6 0x186c14484d312ca 0x18b409780171376 0x54266808d000a) (w 0x52200ac001000e 0x86140804b04aa 0x146c3fe80110d8d 0xa2409480890a2a)) (q (w 0x26ec0108637061e 0x5430d808d0c5a 0x1c0978001002e 0x1d2008c00500aa) (w 0x2446a8019003e 0x1e0c3ae80fd0c3e 0xa2402a811d08e2 0xc04046862d1376))) (q (q (w 0x1c1d2861b00c2 0xeb41044019802e 0x20c00c863511da 0x1b7449c80eb03f2) (w 0xaf40088639092e 0x22401086370c62 0x186c4dd862f0512 0x4bc02a862d002a)) (q (w 0x5c000857b000a 0xa74000c007011a 0x1e1688000800b 0x2008c19d0001) (w 0x15dc00040158342 0x6607f8000802f 0x66200fc2b30001 0x141054021800a))))))))) (q (q (q (q (q (q (q (w 0xb61708000804f 0x2020c2b10001 0xb4c000404585ba 0x14e00286ba8093) (w 0x202cc7cd0001 0x1cc4000405b8ee2 0x1a62da800080bb 0x2036c0051221)) (q (w 0x14079407592ee 0x20e112800080ef 0x2042c0050b59 0x143cb40878c2e) (w 0x62848000811b 0x22002c00501c1 0x2461e282190cf6 0x18ec31b80d50c7d))) (q (q (w 0x18b433986308127 0x188204cc63f012b 0x18fc1d3863106be 0x28602287dc813f) (w 0xad4051c1f9003d 0x6ac451806c815f 0x6b4451808c80db 0xf42e78020811b)) (q (w 0x75416382c50b56 0x78c41d81070baa 0x18dc316863102a6 0xe1c396402189ca) (w 0x54c36581790be6 0x18dc31686390c62 0x98412640218042 0x8431d40b183fa)))) (q (q (q (w 0x11fc2d04021808a 0x99c01e808d0cb2 0x2c42ea81d505ce 0x18c40a9803b03c6) (w 0x18ec31684e50c6e 0x54c4d881788077 0xec046c6370c72 0x114010862d00aa)) (q (w 0x28e0c480a28043 0x16142c3832f01d9 0x75a059c26b12c2 0x81400f818903d6) (w 0x16ac35180b583f2 0x59c0ed82b5058a 0x5240a9809505de 0x18dc31f83a70c62))) (q (q (w 0x11424c8021010e 0x99412640c18c5a 0xfc37340c983fa 0x1ea4278800f0a16) (w 0xc4c374403f83ae 0x151c0648205007e 0x1b2c0a981510d06 0x18dc375863f0c72)) (q (w 0x306060862d007f 0x122404583ef0c65 0x169c1ca861d090e 0x84060853111aa) (w 0x235411b40c98932 0x1364064825104be 0x21c31b814902a6 0x32601080c10932))))) (q (q (q (q (w 0x75c0b7818d01ad 0x22c30e40cb92ae 0x13ac281853b074a 0x23541c583890c66) (w 0xca42b280cb1362 0x1b2c2a88683096e 0x148c06486370c72 0x18b401080c10af6)) (q (w 0x1141d3804e8183 0x8a064c0550c7e 0x11430d89bb100e 0x21c0a480c90a62) (w 0x256431c40238932 0x15431686370046 0x1752010c0210182 0x20ec34b826700da))) (q (q (w 0x18c40a9802383c6 0x88c02286370c76 0x1b631684e50042 0x81412980810a95) (w 0x17544ab800f0dd2 0x12f4022863103c6 0x18e436581530aa2 0x18b411186370c76)) (q (w 0x592007c02100da 0x1b640380970cc6 0x62413488af0c22 0x412040c69505e6) (w 0x184413486cd015e 0x21e24c88af00da 0x97c319801d0c21 0x94c12680ab014e)))) (q (q (q (w 0x6240eb81eb040a 0x12640408867010e 0x54c00780210446 0x7602286310c6e) (w 0x1a8c00380b510cd 0x7431f809f0132 0x11401082230c62 0x76316863702a6)) (q (w 0xbcc12f826908e5 0x11431986310103 0x15440bc84b71362 0xfc31b81530c72) (w 0x76c4a24087803a 0x114365863103be 0x88c01f857b010e 0x7400785230042))) (q (q (w 0x3e316863702a6 0xbb200ec06d1375 0x22bc00e8623001a 0x18dc31886950312) (w 0x114272862d0932 0x152006c021001e 0x18b4006801d811a 0x201c026400d801e)) (q (w 0x1c04e863f059e 0x294084861b009e 0x18c40a982eb04a2 0x4bc01080450c6e) (w 0x3c31680550006 0x11401d4007801a 0x18b400e8007001e 0x157c0594007801e)))))) (q (q (q (q (q (w 0x18cc045809e801b 0xd141ae83930032 0x75c0c488af0a02 0x18dc24c80070de2) (w 0x314327400f808a 0xcc00ec0ab0b62 0xd72010c6371362 0x10445785010116)) (q (w 0x16ba01dc4990de2 0x188c434824d040a 0x84319803b0132 0x2c4007806500ce) (w 0x1c31b863102a6 0x8a007c62d008a 0x18c431d81530162 0x3c02284e50c6e))) (q (q (w 0x814374400f8c5a 0x32c2af81510a8e 0x5e4194856503ae 0x942010c55102a6) (w 0x32c01083a70026 0x54c0bc83290aca 0x20404c40138aa2 0xe2c31984f1039a)) (q (w 0x1b2c29180131362 0x18e40bc8551096e 0x4e318863702a6 0x78c396838b12ad) (w 0x11431880130c76 0x18e4365815302f2 0x3e316800f0c6e 0x13fa009c0bd03a9)))) (q (q (q (w 0x151a00ac359002a 0x75412481891036 0x20ec281859703a6 0x8606381e30d2e) (w 0x84011c0450c61 0x86007849d0c76 0xee0ec823d0229 0x145c14281bf0d11)) (q (w 0x1ad405d825f0022 0x21344958544807f 0x77c006404d8762 0xc740788306801b) (w 0x1640208009124a 0x48c08581130106 0xfe266803e80b3 0x4d417980a50075))) (q (q (w 0x18d401f861104d2 0x3c022863100b2 0x6427a801e8077 0x76431081f911be) (w 0xbcc1af824f056a 0x11431882690d9a 0x1d43fe80a8807f 0x13341af862100b3)) (q (w 0x2592036c0450c62 0x1844036825f027e 0x18d201fc4cd007e 0x122c319803f009a) (w 0x4c077806c807f 0x18cc1b5803f0cce 0x8402286310076 0x3404c4013801e))))) (q (q (q (q (w 0x36022863f0c62 0x127401085230026 0xb1c04d4013801e 0x114318883b03c6) (w 0x18ec050849d0af6 0x7401f4021801e 0x19401d863306d6 0x4c010800f00ce)) (q (w 0x12740108523001a 0x31c0114013801e 0x3c24e863b0542 0x90c006401d8026) (w 0x4c24d801d0a46 0xb4316800f093a 0x2e43a682ee801b 0x2e00581db03be))) (q (q (w 0x13341b580590935 0x44024801e801f 0x7ac19185c48023 0x4e00c807d06da) (w 0x1e432d81730291 0x440b38148803b 0xf3c33f821d0636 0x18a4015834506ee)) (q (w 0x2fc03180130012 0x154001812f0af6 0x4625b8019001a 0x4431f8623009d) (w 0x256c281850d002a 0xdc29686391006 0x344dd861b00aa 0x142008c63103c6)))) (q (q (q (w 0xff41c68323040a 0xc2418f85450a96 0x5843fa84b30916 0x15c01a40138762) (w 0x4bc00e817d0e2a 0x23bc39340158006 0x122c2a5820500ee 0x18d41d88003084a)) (q (w 0x52010c00d00aa 0x5140a18297005e 0x26ec30d80030026 0x19c01080630c6a) (w 0x14b425b80bf00ca 0x15f400881e300aa 0x34099863b0c5a 0x9401840138c62))) (q (q (w 0x196c030801d100e 0xac03c807303ee 0x186c09780210026 0x18c31681331376) (w 0x12dc05f806700ca 0x15f400680110a5a 0x4e318863b03c6 0x2ac22c81eb00dd)) (q (w 0x3dc20d82a50ac2 0x4c31f862307fe 0x18b400886350762 0x18c400680550006) (w 0x46016857d0c76 0x6431a84610085 0x4e02a800301d6 0x186c009802d000d))))))) (q (q (q (q (q (q (w 0x46008800d000f 0x106c391802d074d 0x154001800f0c7e 0x4400689bb0c36) (w 0xe022800d000e 0x2492003c30f0065 0xf143b2806b0082 0x160ed8004801b)) (q (w 0x194038400f85e6 0x26ec005808e8023 0xb430886310c5a 0x4e07682ec8017) (w 0x18b400180050129 0x2e022800a800b 0x193200ac0030461 0x2c21a863b0bb2))) (q (q (w 0x2434467401d8006 0x25444a684930bee 0x18cc00184e50c6e 0x2532010c015003a) (w 0x2b42be88b10022 0xc01086370156 0x74319801509ca 0x623880008023)) (q (w 0x4631680110c75 0xf1406180690011 0x76001800b0702 0x11b446a87ef0b4d) (w 0x86001800b0d26 0x22414b80750291 0x1a4c01086210002 0xb4008800b0006)))) (q (q (q (w 0x1c7c1d585ea8003 0x105440389250082 0x400e86330016 0x600a802d0022) (w 0x2dc20983090d05 0x18dc04880090916 0xc1e280cd00d2 0x4600a80010016)) (q (w 0x5400880930c65 0x32008c62d0002 0x243a280b7085e 0xc1e280cd00d2) (w 0x54c00740098016 0xc31886230c6e 0x11a006c0150002 0x343228647061e))) (q (q (w 0x10fc00180090c66 0xb40088001002a 0x18fc0a980048003 0x40bf40098c6e) (w 0x4600180f8801b 0xd8c0d38513045d 0x1a4c30080890292 0xcac432825f04ce)) (q (w 0x54c242800f082a 0x187431b88ef072a 0x15ec00886310c5a 0x4272800b0006) (w 0x22000c00d0a46 0x18c431686230462 0x601680030002 0x253403380ab00e1))))) (q (q (q (q (w 0x255c01e8003000e 0x54c02a81e30baa 0xc43fe88068013 0x1c2b880a5096e) (w 0xc11886370016 0x1394004863b00ea 0x154316861b025e 0x8c431b86310002)) (q (w 0x6c04240098006 0x15a4351825100fe 0x106c2c485870982 0x54c004863f0c46) (w 0x18b431882310c6e 0xb400080550006 0x16c1b984788003 0x30c22d801701be))) (q (q (w 0xe40058381078a 0xcfc38c40098006 0x24029871f0d5e 0xe0421a83c50d86) (w 0xc24b843f0016 0x11b416487868013 0x4e402588d2801b 0xc26680fb0532)) (q (w 0x34431d40118016 0x18b400ac6310006 0x188200bc0010c72 0x18c400b800d0022) (w 0x5431c400d8002 0x26c401440158002 0xc00486330aa6 0x139c1eb87248013)))) (q (q (q (w 0x1cec195822f0bca 0x2431a88ef0c3a 0x16cc1b185ff1262 0x98406d80890282) (w 0x148c007825f04ce 0x3431b8153002a 0x15ec318862d0c72 0x26000800b0006)) (q (w 0x76c05985970ca5 0x1a5c0a681530396 0x18c400280950fbe 0x18e431f86230c5a) (w 0x1601680090002 0x4431d857d0be5 0x431c86310c36 0x1ec00f4009800a))) (q (q (w 0x62438082b505ce 0x362f985d508fe 0x13a4031805f0f19 0x3431d88e711aa) (w 0x18dc02e803902a6 0x2c00c8009092e 0x18e4001861b025e 0x1402a862d0c62)) (q (w 0x19403b400b8002 0x13a41d983f90622 0x11ac081834b000e 0x15430d810d0c72) (w 0x23bc00286350002 0x18b400580090c6e 0x17cc26280d2800f 0x18c431d82a103c6)))))) (q (q (q (w 0x18e402a841b0b12 0x24cc05180e68013 0x1664152832d01da 0x6407482ed056a) (w 0x159c2c48003087e 0x2e20d85870ad2 0x9c0ca80ad0bad 0x24cc073825100fe)) (q (w 0x4a006c003029a 0x18d4342832d0a3e 0x1624318861b0016 0x15a400680090a46) (w 0x18fc311841b0b0e 0x431c862d000e 0x212004c00500aa 0x36c351825100fe))) (q (w 0x15a4006800902a6 0x18c4311841b0b0e 0xc31680070c7e 0x4002863900aa) (w 0x45005a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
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
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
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
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h15 h23 h39 h48 h55 h59 h61 h62 h72 h79 h95 h97 h103 h112 h126
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u64 := (R u63 (R u62 (R u48 Z3267 48) 62) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have u47 := (R u63 (R u48 (R u39 Z2390 39) 48) 63)
  have u191 := (R (R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63) u64 64)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u167 := (R Z3684 u211 211)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2568800 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1247,(R (R (R Z2195 u47 47) u59 59) u171 171),Z3813⟩,⟨(R u1 Z421 1),Z1424,(R u48 Z2453 48),(R u1 Z421 1)⟩,⟨Z663,(R u98 Z1735 98),(R (R Z2752 u119 119) u125 125),Z663⟩,⟨(R u82 Z1010 82),(R u98 Z1949 98),Z3091,(R u82 Z1010 82)⟩⟩,⟨⟨(R u65 Z127 65),(R Z1287 u81 81),Z2233,(R (R Z3940 u15 15) u79 79)⟩,⟨(R Z509 u66 66),Z1455,(R (R (R Z2615 u55 55) u59 59) u179 179),(R Z509 u66 66)⟩,⟨Z717,(R (R Z1795 u97 97) u103 103),(R (R Z2805 u114 114) u126 126),Z717⟩,⟨Z1069,(R u48 Z2025 48),(R (R (R u62 (R Z3201 u61 61) 62) u64 64) u190 190),Z1069⟩⟩,⟨⟨(R u1 Z212 1),(R u82 Z1332 82),Z2283,Z4034⟩,⟨Z565,(R u62 Z1509 62),Z2656,Z565⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z1841 98),Z2922,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u82 Z1115 82),Z2096,Z3489,(R u82 Z1115 82)⟩⟩,⟨⟨(R u72 Z288 72),Z1395,(R u62 Z2335 62),Z4074⟩,⟨Z613,(R u127 (R u95 Z1592 95) 127),(R Z2697 u114 114),Z613⟩,⟨(R (R Z964 u81 81) u87 87),(R (R Z1904 u97 97) u103 103),Z2968,(R (R Z964 u81 81) u87 87)⟩,⟨(R u23 Z1189 23),(R u98 Z2145 98),Z3632,(R u23 Z1189 23)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R Z1259 u17 17),Z2211,Z3849⟩,⟨(R u65 Z441 65),Z1430,(R (R (R u48 (R Z2460 u47 47) 48) u64 64) u176 176),(R u65 Z441 65)⟩,⟨(R Z668 u79 79),Z1746,(R u62 Z2761 62),(R Z668 u79 79)⟩,⟨Z1023,(R u39 Z1965 39),(R (R (R Z3096 u59 59) u64 64) u188 188),Z1023⟩⟩,⟨⟨Z139,(R u18 Z1297 18),(R u48 Z2241 48),Z3956⟩,⟨Z522,(R (R (R Z1473 u31 31) u61 61) u157 157),Z2623,Z522⟩,⟨Z721,(R u34 Z1802 34),(R (R (R Z2881 u55 55) u64 64) u184 184),Z721⟩,⟨(R u18 Z1077 18),(R (R Z2058 u103 103) u112 112),Z3321,(R u18 Z1077 18)⟩⟩,⟨⟨(R u65 Z231 65),Z1343,(R (R (R Z2302 u47 47) u61 61) u173 173),Z4045⟩,⟨Z593,(R u62 Z1516 62),(R Z2671 u50 50),Z593⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1860,(R (R (R Z2935 u59 59) u61 61) u185 185),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1126,Z2106,Z3496,Z1126⟩⟩,⟨⟨(R (R (R Z352 u79 79) u87 87) u103 103),Z1400,(R u62 (R u48 Z2343 48) 62),Z4127⟩,⟨Z617,Z1620,Z2719,Z617⟩,⟨(R u18 Z971 18),(R u34 Z1911 34),(R u62 Z2978 62),(R u18 Z971 18)⟩,⟨(R u72 Z1222 72),(R u98 Z2154 98),Z3642,(R u72 Z1222 72)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1267,(R (R Z2221 u111 111) u123 123),(R (R Z3919 u15 15) u79 79)⟩,⟨(R u65 Z449 65),Z1437,(R (R (R Z2512 u17 17) u33 33) u50 50),(R u65 Z449 65)⟩,⟨Z681,(R u39 Z1764 39),(R u62 Z2773 62),Z681⟩,⟨(R u23 Z1037 23),(R (R (R (R u39 Z1983 39) u47 47) u55 55) u167 167),(R Z3121 u123 123),(R u23 Z1037 23)⟩⟩,⟨⟨(R u72 Z185 72),(R u82 Z1316 82),Z2257,(R (R Z3966 u15 15) u79 79)⟩,⟨Z541,(R u95 Z1487 95),(R Z2644 u123 123),Z541⟩,⟨(R u48 Z790 48),(R u98 Z1826 98),(R (R Z2906 u119 119) u128 128),(R u48 Z790 48)⟩,⟨(R u18 Z1089 18),Z2076,Z3327,(R u18 Z1089 18)⟩⟩,⟨⟨(R u65 Z238 65),(R (R (R Z1366 u31 31) u59 59) u155 155),(R (R Z2325 u111 111) u125 125),Z4059⟩,⟨Z599,Z1532,Z2680,Z599⟩,⟨Z926,(R Z1877 u33 33),Z2948,Z926⟩,⟨(R (R (R (R u23 Z1151 23) u31 31) u55 55) u151 151),(R Z2114 u97 97),Z3524,(R (R (R (R u23 Z1151 23) u31 31) u55 55) u151 151)⟩⟩,⟨⟨(R u72 Z400 72),Z1404,Z2364,Z4131⟩,⟨Z638,(R (R (R Z1630 u31 31) u64 64) u160 160),(R (R (R Z2726 u55 55) u61 61) u181 181),Z638⟩,⟨(R u18 Z985 18),(R u98 Z1932 98),Z3001,(R u18 Z985 18)⟩,⟨Z1226,(R u98 Z2161 98),Z3704,Z1226⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1280,(R u48 Z2228 48),Z3934⟩,⟨Z486,Z1441,(R (R (R Z2538 u81 81) u97 97) u114 114),Z486⟩,⟨Z711,Z1781,Z2789,Z711⟩,⟨(R Z1048 u17 17),(R u39 Z2014 39),(R u62 Z3196 62),(R Z1048 u17 17)⟩⟩,⟨⟨Z194,(R u82 Z1325 82),Z2269,(R (R Z3976 u15 15) u79 79)⟩,⟨Z548,Z1502,Z2652,Z548⟩,⟨(R u72 Z814 72),(R u98 Z1836 98),(R (R Z2910 u119 119) u128 128),(R u72 Z814 72)⟩,⟨(R u82 Z1108 82),(R Z2089 u33 33),Z3445,(R u82 Z1108 82)⟩⟩,⟨⟨(R u72 Z276 72),(R u95 Z1372 95),(R u48 Z2330 48),Z4063⟩,⟨Z606,(R Z1548 u126 126),Z2691,Z606⟩,⟨(R Z941 u17 17),Z1898,(R (R Z2961 u123 123) u125 125),(R Z941 u17 17)⟩,⟨Z1182,(R u34 Z2122 34),Z3561,Z1182⟩⟩,⟨⟨(R u72 Z404 72),Z1412,(R (R Z2381 u112 112) u126 126),Z4158⟩,⟨Z651,(R Z1658 u128 128),(R (R Z2747 u119 119) u125 125),Z651⟩,⟨(R u82 Z1000 82),(R u98 Z1942 98),(R (R Z3017 u114 114) u126 126),(R u82 Z1000 82)⟩,⟨Z1235,Z2174,Z3774,Z1235⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1248,(R (R (R Z2196 u47 47) u59 59) u171 171),Z3816⟩,⟨(R u1 Z423 1),Z1427,(R (R (R u48 (R Z2456 u47 47) 48) u64 64) u176 176),(R u1 Z423 1)⟩,⟨Z664,(R u98 Z1736 98),Z2753,Z664⟩,⟨(R u82 Z1011 82),(R u98 Z1950 98),(R (R (R Z3092 u59 59) u64 64) u188 188),(R u82 Z1011 82)⟩⟩,⟨⟨(R u65 Z128 65),Z1288,(R u48 Z2235 48),Z3945⟩,⟨(R Z510 u66 66),(R (R (R Z1469 u31 31) u61 61) u157 157),(R (R (R Z2616 u55 55) u59 59) u179 179),(R Z510 u66 66)⟩,⟨Z718,Z1799,Z2859,Z718⟩,⟨(R (R Z1070 u81 81) u87 87),(R u48 Z2028 48),Z3317,(R (R Z1070 u81 81) u87 87)⟩⟩,⟨⟨(R u65 Z225 65),(R u82 Z1334 82),(R (R (R Z2297 u47 47) u61 61) u173 173),Z4035⟩,⟨Z571,(R u62 Z1510 62),Z2664,Z571⟩,⟨(R u82 Z906 82),Z1850,Z2932,(R u82 Z906 82)⟩,⟨(R u82 Z1119 82),Z2097,Z3491,(R u82 Z1119 82)⟩⟩,⟨⟨Z300,Z1397,(R u62 Z2339 62),Z4075⟩,⟨Z614,(R u95 (R (R Z1600 u79 79) u87 87) 95),(R Z2699 u114 114),Z614⟩,⟨(R (R Z966 u81 81) u87 87),Z1905,Z2969,(R (R Z966 u81 81) u87 87)⟩,⟨(R u23 Z1191 23),(R u98 Z2148 98),Z3637,(R u23 Z1191 23)⟩⟩⟩,⟨⟨⟨Z88,(R Z1260 u17 17),(R (R Z2217 u111 111) u123 123),Z3854⟩,⟨(R u65 Z443 65),Z1432,Z2488,(R u65 Z443 65)⟩,⟨(R Z670 u79 79),(R u39 Z1751 39),(R u62 Z2762 62),(R Z670 u79 79)⟩,⟨(R u23 Z1025 23),(R u39 Z1971 39),(R (R Z3118 u123 123) u128 128),(R u23 Z1025 23)⟩⟩,⟨⟨(R u72 Z172 72),(R u18 Z1299 18),(R u48 Z2242 48),Z3958⟩,⟨Z528,(R u95 Z1474 95),Z2624,Z528⟩,⟨Z722,(R u34 Z1810 34),(R (R (R Z2883 u55 55) u64 64) u184 184),Z722⟩,⟨(R u18 Z1081 18),Z2064,Z3323,(R u18 Z1081 18)⟩⟩,⟨⟨(R u65 Z232 65),Z1349,Z2320,Z4048⟩,⟨Z594,(R u62 Z1519 62),(R Z2673 u50 50),Z594⟩,⟨Z917,(R u39 Z1866 39),(R (R (R Z2938 u59 59) u61 61) u185 185),Z917⟩,⟨(R u23 Z1130 23),Z2109,Z3498,(R u23 Z1130 23)⟩⟩,⟨⟨(R u72 Z391 72),Z1401,(R u48 Z2344 48),Z4128⟩,⟨Z618,Z1623,(R (R (R Z2721 u55 55) u61 61) u181 181),Z618⟩,⟨(R u18 Z974 18),(R u34 Z1916 34),(R Z2989 u50 50),(R u18 Z974 18)⟩,⟨Z1223,(R u98 Z2157 98),Z3661,Z1223⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1268,(R (R Z2222 u111 111) u123 123),Z3923⟩,⟨(R u65 Z450 65),Z1438,(R (R (R Z2513 u17 17) u33 33) u50 50),(R u65 Z450 65)⟩,⟨Z701,(R u39 Z1765 39),(R Z2776 u50 50),Z701⟩,⟨(R u23 Z1038 23),(R (R (R (R u39 Z1984 39) u47 47) u55 55) u167 167),(R (R Z3122 u123 123) u128 128),(R u23 Z1038 23)⟩⟩,⟨⟨(R u72 Z186 72),(R u82 Z1319 82),Z2258,(R (R Z3970 u15 15) u79 79)⟩,⟨Z542,(R Z1498 u125 125),(R (R Z2645 u119 119) u123 123),Z542⟩,⟨(R u48 Z793 48),(R u98 Z1827 98),(R (R Z2907 u119 119) u128 128),(R u48 Z793 48)⟩,⟨(R u18 Z1094 18),Z2077,Z3328,(R u18 Z1094 18)⟩⟩,⟨⟨(R u65 Z239 65),(R (R (R Z1367 u31 31) u59 59) u155 155),(R (R Z2326 u111 111) u125 125),Z4060⟩,⟨Z600,Z1534,Z2681,Z600⟩,⟨(R u23 Z935 23),Z1886,Z2958,(R u23 Z935 23)⟩,⟨(R (R (R (R u23 Z1153 23) u31 31) u55 55) u151 151),(R Z2115 u97 97),Z3553,(R (R (R (R u23 Z1153 23) u31 31) u55 55) u151 151)⟩⟩,⟨⟨(R u72 Z401 72),Z1406,(R (R Z2376 u112 112) u126 126),Z4153⟩,⟨(R Z639 u15 15),(R (R (R Z1631 u31 31) u64 64) u160 160),Z2732,(R Z639 u15 15)⟩,⟨(R u82 Z997 82),(R u98 Z1936 98),Z3007,(R u82 Z997 82)⟩,⟨(R u72 Z1227 72),(R u98 Z2163 98),Z3756,(R u72 Z1227 72)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z1282 u81 81),(R u48 Z2229 48),Z3936⟩,⟨Z489,Z1442,(R (R (R Z2539 u81 81) u97 97) u114 114),Z489⟩,⟨Z713,Z1782,Z2795,Z713⟩,⟨Z1057,(R u48 (R u39 Z2016 39) 48),(R (R (R u62 (R Z3198 u61 61) 62) u64 64) u190 190),Z1057⟩⟩,⟨⟨(R u1 Z205 1),(R u82 Z1328 82),(R Z2270 u112 112),(R (R Z3977 u15 15) u79 79)⟩,⟨Z554,Z1503,Z2653,Z554⟩,⟨Z815,(R u98 Z1837 98),(R Z2911 u128 128),Z815⟩,⟨(R u82 Z1109 82),Z2091,Z3471,(R u82 Z1109 82)⟩⟩,⟨⟨Z281,(R u95 Z1384 95),(R u48 Z2331 48),Z4068⟩,⟨Z607,(R Z1551 u126 126),Z2692,Z607⟩,⟨Z952,(R (R Z1899 u97 97) u103 103),(R (R Z2964 u123 123) u125 125),Z952⟩,⟨(R u23 Z1184 23),(R u34 Z2128 34),Z3582,(R u23 Z1184 23)⟩⟩,⟨⟨(R u72 Z405 72),Z1413,(R u48 Z2446 48),Z4163⟩,⟨Z652,(R u34 Z1719 34),(R (R Z2748 u119 119) u125 125),Z652⟩,⟨(R u82 Z1007 82),(R u98 Z1943 98),Z3071,(R u82 Z1007 82)⟩,⟨Z1236,Z2179,Z3794,Z1236⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1251,Z2198,Z3823⟩,⟨(R u1 Z424 1),Z1428,(R (R (R u48 (R Z2458 u47 47) 48) u64 64) u176 176),(R u1 Z424 1)⟩,⟨(R Z665 u79 79),(R u98 Z1739 98),(R u62 Z2755 62),(R Z665 u79 79)⟩,⟨(R u82 Z1012 82),Z1955,(R (R (R Z3093 u59 59) u64 64) u188 188),(R u82 Z1012 82)⟩⟩,⟨⟨(R u65 Z129 65),(R u18 Z1290 18),(R u48 Z2236 48),Z3946⟩,⟨Z512,(R (R (R Z1470 u31 31) u61 61) u157 157),(R (R (R Z2619 u55 55) u59 59) u179 179),Z512⟩,⟨Z719,(R u34 Z1800 34),Z2872,Z719⟩,⟨(R (R Z1072 u81 81) u87 87),(R u72 Z2053 72),Z3318,(R (R Z1072 u81 81) u87 87)⟩⟩,⟨⟨(R u65 Z226 65),Z1337,(R (R (R Z2299 u47 47) u61 61) u173 173),Z4039⟩,⟨Z572,(R u62 Z1513 62),Z2665,Z572⟩,⟨(R u82 Z907 82),Z1852,(R (R (R Z2933 u59 59) u61 61) u185 185),(R u82 Z907 82)⟩,⟨(R u82 Z1120 82),Z2102,Z3493,(R u82 Z1120 82)⟩⟩,⟨⟨(R u39 (R u23 Z316 23) 39),Z1398,(R u62 (R u48 Z2341 48) 62),Z4076⟩,⟨Z615,Z1606,Z2700,Z615⟩,⟨(R (R Z969 u81 81) u87 87),(R u34 Z1906 34),(R u62 Z2972 62),(R (R Z969 u81 81) u87 87)⟩,⟨Z1197,(R u98 Z2151 98),Z3639,Z1197⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1264,(R (R Z2219 u111 111) u123 123),Z3866⟩,⟨(R u65 Z446 65),Z1433,Z2499,(R u65 Z446 65)⟩,⟨Z671,(R u39 Z1752 39),(R u62 Z2767 62),Z671⟩,⟨(R u23 Z1027 23),(R (R (R (R u39 Z1979 39) u47 47) u55 55) u167 167),(R (R Z3119 u123 123) u128 128),(R u23 Z1027 23)⟩⟩,⟨⟨Z175,(R u18 Z1303 18),Z2252,(R (R Z3964 u15 15) u79 79)⟩,⟨Z532,(R u95 Z1475 95),(R (R Z2641 u119 119) u123 123),Z532⟩,⟨Z723,(R u34 Z1811 34),(R (R (R Z2884 u55 55) u64 64) u184 184),Z723⟩,⟨(R u18 Z1083 18),Z2065,Z3324,(R u18 Z1083 18)⟩⟩,⟨⟨(R u65 Z233 65),(R (R (R Z1363 u31 31) u59 59) u155 155),(R (R Z2323 u111 111) u125 125),Z4050⟩,⟨Z595,Z1528,Z2678,Z595⟩,⟨(R u23 Z922 23),(R u39 Z1867 39),Z2946,(R u23 Z922 23)⟩,⟨(R u23 Z1132 23),(R Z2111 u97 97),Z3505,(R u23 Z1132 23)⟩⟩,⟨⟨(R u72 Z392 72),Z1402,(R u62 (R u48 Z2345 48) 62),Z4129⟩,⟨Z628,(R (R (R Z1628 u31 31) u64 64) u160 160),(R (R (R Z2722 u55 55) u61 61) u181 181),Z628⟩,⟨(R u18 Z981 18),(R u34 Z1917 34),Z2994,(R u18 Z981 18)⟩,⟨(R u72 Z1224 72),(R u98 Z2158 98),Z3670,(R u72 Z1224 72)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1274,Z2223,Z3924⟩,⟨(R u65 Z452 65),Z1439,Z2525,(R u65 Z452 65)⟩,⟨Z703,(R Z1770 u33 33),Z2782,Z703⟩,⟨(R u23 Z1039 23),Z2011,(R u62 Z3194 62),(R u23 Z1039 23)⟩⟩,⟨⟨Z187,(R u82 Z1322 82),Z2259,(R (R Z3971 u15 15) u79 79)⟩,⟨Z546,Z1500,(R (R Z2646 u119 119) u123 123),Z546⟩,⟨(R u48 Z796 48),(R u98 Z1828 98),(R Z2908 u119 119),(R u48 Z796 48)⟩,⟨(R u82 Z1103 82),Z2080,Z3424,(R u82 Z1103 82)⟩⟩,⟨⟨Z244,(R u95 Z1368 95),(R (R Z2328 u111 111) u125 125),Z4061⟩,⟨Z601,Z1538,Z2682,Z601⟩,⟨(R u23 Z936 23),Z1887,(R (R Z2959 u123 123) u125 125),(R u23 Z936 23)⟩,⟨(R (R (R (R u23 Z1154 23) u31 31) u55 55) u151 151),Z2117,Z3559,(R (R (R (R u23 Z1154 23) u31 31) u55 55) u151 151)⟩⟩,⟨⟨(R u72 Z402 72),Z1407,(R (R Z2378 u112 112) u126 126),Z4154⟩,⟨(R Z640 u15 15),(R u95 Z1633 95),Z2733,(R Z640 u15 15)⟩,⟨(R u82 Z998 82),(R u98 Z1937 98),(R (R Z3012 u114 114) u126 126),(R u82 Z998 82)⟩,⟨(R u72 Z1228 72),Z2166,Z3765,(R u72 Z1228 72)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z1285 u81 81),(R u48 Z2230 48),Z3937⟩,⟨Z497,Z1447,Z2594,Z497⟩,⟨Z714,Z1792,(R (R Z2801 u114 114) u126 126),Z714⟩,⟨Z1058,(R u39 Z2017 39),(R (R (R u62 (R Z3199 u61 61) 62) u64 64) u190 190),Z1058⟩⟩,⟨⟨(R u1 Z206 1),(R u82 Z1329 82),(R Z2275 u112 112),(R (R Z3978 u15 15) u79 79)⟩,⟨(R Z559 u79 79),(R u62 Z1504 62),Z2654,(R Z559 u79 79)⟩,⟨(R u72 Z817 72),(R u98 Z1838 98),Z2912,(R u72 Z817 72)⟩,⟨(R u82 Z1113 82),Z2093,Z3473,(R u82 Z1113 82)⟩⟩,⟨⟨Z282,(R Z1391 u123 123),(R u62 (R u48 Z2332 48) 62),Z4069⟩,⟨Z611,(R u127 (R u95 Z1583 95) 127),Z2693,Z611⟩,⟨Z953,(R (R Z1900 u97 97) u103 103),Z2965,Z953⟩,⟨(R u23 Z1186 23),(R u34 Z2131 34),Z3585,(R u23 Z1186 23)⟩⟩,⟨⟨Z406,Z1420,(R u48 Z2448 48),Z4165⟩,⟨Z653,(R u34 Z1723 34),(R Z2749 u119 119),Z653⟩,⟨(R u82 Z1008 82),(R u98 Z1944 98),Z3085,(R u82 Z1008 82)⟩,⟨Z1239,(R (R (R Z2191 u47 47) u59 59) u171 171),Z3799,Z1239⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1254,Z2205,Z3848⟩,⟨(R u65 Z437 65),Z1429,(R (R (R u48 (R Z2459 u47 47) 48) u64 64) u176 176),(R u65 Z437 65)⟩,⟨(R Z667 u79 79),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2757,(R Z667 u79 79)⟩,⟨Z1021,(R u39 Z1959 39),(R (R (R Z3094 u59 59) u64 64) u188 188),Z1021⟩⟩,⟨⟨(R u65 Z130 65),(R u18 Z1293 18),(R u48 Z2240 48),Z3951⟩,⟨Z515,(R (R (R Z1471 u31 31) u61 61) u157 157),(R (R (R Z2620 u55 55) u59 59) u179 179),Z515⟩,⟨Z720,(R u34 Z1801 34),(R (R (R Z2880 u55 55) u64 64) u184 184),Z720⟩,⟨Z1076,(R u72 Z2056 72),Z3319,Z1076⟩⟩,⟨⟨(R u65 Z227 65),Z1341,(R (R (R Z2300 u47 47) u61 61) u173 173),Z4044⟩,⟨Z575,(R u62 Z1515 62),(R Z2670 u50 50),Z575⟩,⟨(R u82 Z910 82),(R u39 Z1854 39),(R (R (R Z2934 u59 59) u61 61) u185 185),(R u82 Z910 82)⟩,⟨(R u82 Z1121 82),Z2103,Z3495,(R u82 Z1121 82)⟩⟩,⟨⟨(R u39 (R u23 Z319 23) 39),Z1399,(R u48 Z2342 48),Z4077⟩,⟨Z616,Z1618,Z2706,Z616⟩,⟨Z970,(R u34 Z1910 34),(R u62 Z2977 62),Z970⟩,⟨Z1200,(R u98 Z2152 98),Z3641,Z1200⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1265,(R Z2220 u123 123),Z3868⟩,⟨(R u65 Z447 65),Z1436,(R (R (R Z2511 u17 17) u33 33) u50 50),(R u65 Z447 65)⟩,⟨Z674,(R u39 Z1763 39),(R u62 Z2768 62),Z674⟩,⟨Z1032,(R (R (R (R u39 Z1982 39) u47 47) u55 55) u167 167),(R (R Z3120 u123 123) u128 128),Z1032⟩⟩,⟨⟨(R u72 Z184 72),(R u18 Z1306 18),Z2253,(R (R Z3965 u15 15) u79 79)⟩,⟨(R Z533 u15 15),(R u95 Z1484 95),(R (R Z2642 u119 119) u123 123),(R Z533 u15 15)⟩,⟨Z777,(R u34 Z1813 34),Z2898,Z777⟩,⟨(R u18 Z1087 18),Z2067,Z3325,(R u18 Z1087 18)⟩⟩,⟨⟨(R u65 Z237 65),(R (R (R Z1364 u31 31) u59 59) u155 155),(R Z2324 u111 111),Z4055⟩,⟨Z597,Z1529,Z2679,Z597⟩,⟨(R u23 Z924 23),(R u39 Z1868 39),Z2947,(R u23 Z924 23)⟩,⟨(R u23 Z1141 23),(R Z2112 u97 97),Z3517,(R u23 Z1141 23)⟩⟩,⟨⟨(R u72 Z398 72),Z1403,Z2362,Z4130⟩,⟨Z637,(R (R (R Z1629 u31 31) u64 64) u160 160),(R (R (R Z2724 u55 55) u61 61) u181 181),Z637⟩,⟨(R u18 Z983 18),(R u34 Z1922 34),Z2995,(R u18 Z983 18)⟩,⟨(R u72 Z1225 72),(R u98 Z2160 98),Z3697,(R u72 Z1225 72)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1277,(R u48 Z2224 48),Z3925⟩,⟨Z455,Z1440,(R (R (R Z2537 u81 81) u97 97) u114 114),Z455⟩,⟨Z707,Z1780,Z2783,Z707⟩,⟨Z1043,(R u48 (R u39 Z2013 39) 48),(R u62 Z3195 62),Z1043⟩⟩,⟨⟨(R Z191 u66 66),(R u82 Z1323 82),Z2265,(R (R Z3975 u15 15) u79 79)⟩,⟨Z547,Z1501,Z2647,Z547⟩,⟨(R (R Z798 u8 8) u15 15),(R u98 Z1829 98),(R (R Z2909 u119 119) u128 128),(R (R Z798 u8 8) u15 15)⟩,⟨(R u82 Z1107 82),(R Z2088 u33 33),Z3427,(R u82 Z1107 82)⟩⟩,⟨⟨(R u72 Z275 72),Z1370,Z2329,Z4062⟩,⟨Z605,Z1540,Z2690,Z605⟩,⟨Z937,Z1888,(R (R Z2960 u123 123) u125 125),Z937⟩,⟨(R (R (R (R u23 Z1155 23) u31 31) u55 55) u151 151),(R u34 Z2119 34),Z3560,(R (R (R (R u23 Z1155 23) u31 31) u55 55) u151 151)⟩⟩,⟨⟨(R u72 Z403 72),Z1411,(R (R Z2379 u112 112) u126 126),Z4155⟩,⟨Z650,(R u95 Z1637 95),Z2736,Z650⟩,⟨(R u82 Z999 82),(R u98 Z1938 98),(R (R Z3016 u114 114) u126 126),(R u82 Z999 82)⟩,⟨(R Z1230 u87 87),Z2170,Z3773,(R Z1230 u87 87)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z1286 u81 81),Z2231,Z3938⟩,⟨Z498,Z1453,Z2597,Z498⟩,⟨Z716,(R (R Z1794 u97 97) u103 103),(R (R Z2804 u114 114) u126 126),Z716⟩,⟨Z1059,(R u48 (R u39 Z2019 39) 48),(R (R (R u62 (R Z3200 u61 61) 62) u64 64) u190 190),Z1059⟩⟩,⟨⟨(R u1 Z207 1),(R u82 Z1331 82),Z2276,(R (R Z3979 u15 15) u79 79)⟩,⟨(R Z564 u79 79),(R u62 Z1507 62),Z2655,(R Z564 u79 79)⟩,⟨(R u72 Z820 72),(R u98 Z1839 98),Z2920,(R u72 Z820 72)⟩,⟨(R u82 Z1114 82),Z2094,Z3488,(R u82 Z1114 82)⟩⟩,⟨⟨(R u72 Z287 72),Z1394,(R u48 Z2333 48),Z4073⟩,⟨Z612,(R u127 (R u95 Z1586 95) 127),(R Z2696 u114 114),Z612⟩,⟨Z963,(R (R Z1901 u97 97) u103 103),(R u62 Z2966 62),Z963⟩,⟨(R u23 Z1187 23),(R u34 Z2134 34),Z3613,(R u23 Z1187 23)⟩⟩,⟨⟨(R u1 Z420 1),Z1423,(R u48 Z2450 48),(R u1 Z420 1)⟩,⟨Z654,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z2750 u119 119) u125 125),Z654⟩,⟨(R u82 Z1009 82),(R u98 Z1948 98),Z3087,(R u82 Z1009 82)⟩,⟨Z1242,(R (R (R Z2193 u47 47) u59 59) u171 171),Z3800,Z1242⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
