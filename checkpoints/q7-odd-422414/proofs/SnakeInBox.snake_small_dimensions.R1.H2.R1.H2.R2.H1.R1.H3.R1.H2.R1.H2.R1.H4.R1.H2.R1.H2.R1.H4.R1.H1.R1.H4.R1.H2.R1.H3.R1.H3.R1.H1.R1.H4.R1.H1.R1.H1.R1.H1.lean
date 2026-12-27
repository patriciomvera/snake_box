import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 15436374118) (lf 548871) (lf 548871)) (lf 1482925) (lf 15906480331) (lf 136905641320661)) (node (node (lf 43433863553039) (lf 123159127523406) (lf 43433863553039) (lf 43433863553039)) (lf 15906349229) (lf 1089988771796639890) (lf 3244303)) (node (lf 30238650343447) (lf 12416622741) (lf 14765670602) (lf 3244369)) (node (lf 990895282853224588) (lf 1441187618913452080) (lf 1908841) (lf 9664692240))) (node (node (node (lf 4764852231) (lf 131953073193006) (lf 4764852231) (lf 4764852231)) (lf 127005875364007) (lf 8781650092566125297862) (lf 141303956185305)) (node (node (lf 96217938911371) (lf 14362312790) (lf 96217938911371) (lf 96217938911371)) (lf 1071953480082833550) (lf 14832803989) (lf 3522847)) (node (lf 118209782161559) (lf 100617260679318) (lf 1008927826794610844) (lf 3539297)) (node (lf 18144022470673) (lf 47834058006599) (lf 9150666052578913616040) (lf 86871887822876))) (node (node (node (lf 92919001391241) (lf 12214829110) (lf 92919001391241) (lf 92919001391241)) (lf 11342766217) (lf 53331750363153) (lf 8389500989)) (node (node (lf 114910844690577) (lf 1876092) (lf 114910844690577) (lf 114910844690577)) (lf 97318524493969) (lf 53332287348821) (lf 3277107)) (node (lf 84628054252200188107210772) (lf 136901614280857) (lf 141302345474257) (lf 3252619)) (node (lf 53328528744465) (lf 5973286983) (lf 16040714415) (lf 136349911810076))) (node (node (node (lf 13624500363) (lf 15033172032) (lf 13624500363) (lf 13624500363)) (lf 102816082649227) (lf 123709085524113) (lf 3260675)) (node (lf 12013707411) (lf 133602945163411) (lf 119311441666201) (lf 3473729)) (node (lf 17044376608787) (lf 12550815914) (lf 1941733) (lf 10939924496)) (node (lf 1335331) (lf 15638012041) (lf 9445818463007429755056) (lf 12214255651)))) (node (node (node (node (lf 1204359) (lf 16107462768) (lf 1204359) (lf 1204359)) (lf 1368103) (lf 14027432077) (lf 1117027413064843444)) (node (node (lf 43432789794823) (lf 13825294414) (lf 43432789794823) (lf 43432789794823)) (lf 1360113478899417126) (lf 6241853525) (lf 3375385)) (node (lf 47830836371475) (lf 1499191) (lf 53332555767837) (lf 3424599)) (node (lf 1288047087694594070) (lf 581699) (lf 108807751456828358694338600) (lf 100065759117336))) (node (node (node (lf 10134610055) (lf 12214337590) (lf 10134610055) (lf 10134610055)) (lf 8486285992611741450374) (lf 8781650092566125265038) (lf 1153058410180837560)) (node (node (lf 113810124955783) (lf 131956428636256) (lf 113810124955783) (lf 113810124955783)) (lf 35737416622121) (lf 48934106488855) (lf 3309861)) (node (lf 100615985488007) (lf 35737953558553) (lf 15101321375) (lf 3211625)) (node (lf 35736342749209) (lf 127007486189767) (lf 62129722712141) (lf 100066027552796))) (node (node (node (lf 900812294115631238) (lf 117660227125306) (lf 900812294115631238) (lf 900812294115631238)) (lf 15637815465) (lf 132505178595533) (lf 2105583)) (node (node (lf 7674638256168252850316) (lf 15436054630) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 797232803100295312) (lf 66526426882073) (lf 3424567)) (node (lf 119307817394327) (lf 1116994424494424216) (lf 9445746397716005191840) (lf 3506553)) (node (lf 88521357631633) (lf 7047159881) (lf 62129454063665) (lf 102265185058846))) (node (node (node (lf 95118293049483) (lf 16107044928) (lf 95118293049483) (lf 95118293049483)) (lf 4094009387) (lf 8855378520966094717072) (lf 3350935)) (node (lf 14161436819) (lf 8929061900174174208146) (lf 136903762026649) (lf 3178821)) (node (lf 33537051025429) (lf 68723839311931) (lf 1612345848116297766) (lf 9664200720)) (node (lf 811043) (lf 13893214411) (lf 134706483716275) (lf 524323)))) (node (node (node (node (lf 1335443) (lf 16644333688) (lf 1335443) (lf 1335443)) (lf 88859811084653856798556166) (lf 8707854109071898132620) (lf 1693419988130136120)) (node (node (lf 96216999387275) (lf 13825441870) (lf 96216999387275) (lf 96216999387275)) (lf 97318524510375) (lf 14564368595) (lf 3162395)) (node (lf 87421443301523) (lf 1396146674501730326) (lf 12839492372788570325020) (lf 3211609)) (node (lf 122606352326807) (lf 11953940565911115726914) (lf 136904835915977) (lf 117657945423896))) (node (node (node (lf 13355901063) (lf 123157516910646) (lf 13355901063) (lf 13355901063)) (lf 2751782921) (lf 62127843434573) (lf 1024107)) (node (node (lf 7600842263877932630150) (lf 1876074) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 35737416605713) (lf 1540278906820018198) (lf 3162411)) (node (lf 6715326495144419672198) (lf 66524816023593) (lf 14967038159) (lf 3375473)) (node (lf 53330676293663) (lf 127008023109831) (lf 110016382146554406048989228) (lf 113260167282716))) (node (node (node (lf 2885804043) (lf 126456320278586) (lf 2885804043) (lf 2885804043)) (lf 8560118009301034123400) (lf 114912858284177) (lf 17249018097)) (node (node (lf 1812111379) (lf 1015914) (lf 1812111379) (lf 1812111379)) (lf 92487031319405306755432466) (lf 103972048106303450790821912) (lf 3178809)) (node (lf 119307280490633) (lf 4094124059) (lf 1859683) (lf 3375485)) (node (lf 123705863954577) (lf 14564270279) (lf 1657386792259289136) (lf 123155906297886))) (node (node (node (lf 112711552966797) (lf 13825065027) (lf 112711552966797) (lf 112711552966797)) (lf 11879686315) (lf 14430150867) (lf 3547567)) (node (lf 86321931657363) (lf 4094107701) (lf 136903761928345) (lf 3293509)) (node (lf 51131384569869) (lf 68723839311917) (lf 128108608643239) (lf 123154966773776)) (node (lf 1859747) (lf 113263389532298) (lf 134156727894194) (lf 13825761358)))) (node (node (node (node (lf 2617319431) (lf 11677466670) (lf 2617319431) (lf 2617319431)) (lf 127005338443943) (lf 1504246261309063182) (lf 141303956283577)) (node (node (lf 113809185431687) (lf 14362165334) (lf 113809185431687) (lf 113809185431687)) (lf 131403384971407) (lf 14832836821) (lf 3408159)) (node (lf 100615985504407) (lf 101717107859607) (lf 14832803997) (lf 3440993)) (node (lf 999887088878010510) (lf 1745101) (lf 136904835670185) (lf 10201415704))) (node (node (node (lf 84122371432583) (lf 12214681654) (lf 84122371432583) (lf 84122371432583)) (lf 7046897705) (lf 53331750412305) (lf 876603)) (node (node (lf 82209907429036952849072140) (lf 16242221170) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 62126769446929) (lf 999917878962176150) (lf 3506479)) (node (lf 7896026205551489900678) (lf 136901614297269) (lf 53332555800657) (lf 3539313)) (node (lf 35736342732817) (lf 963883583378350214) (lf 16175194319) (lf 15369207836))) (node (node (node (lf 11476770955) (lf 136351925076026) (lf 11476770955) (lf 11476770955)) (lf 58827026554891) (lf 132506252353741) (lf 3162371)) (node (node (lf 3422773267) (lf 136355683172466) (lf 3422773267) (lf 3422773267)) (lf 102816485367955) (lf 123709622509769) (lf 3350935)) (node (lf 7969822190145161576596) (lf 103366643826858) (lf 893029) (lf 83572547584016)) (node (lf 123705863905425) (lf 15638077641) (lf 9445818464107210014896) (lf 131951999451166))) (node (node (node (lf 17043571204107) (lf 16241279043) (lf 17043571204107) (lf 17043571204107)) (lf 12685025453) (lf 16309215443) (lf 3260681)) (node (lf 954862087250813074) (lf 12685058227) (lf 122060556353738) (lf 3440975)) (node (lf 121508719730837) (lf 103916399599773) (lf 1071984270166999238) (lf 9664544784)) (node (lf 1482915) (lf 7315628109) (lf 68727597867123) (lf 1876003))))) (node (node (node (node (node (lf 286739) (lf 868387) (lf 286739) (lf 286739)) (lf 1876141) (lf 13758980237) (lf 136905641320629)) (node (node (lf 25840603750411) (lf 13825253454) (lf 25840603750411) (lf 25840603750411)) (lf 1433647) (lf 5973385299) (lf 3457297)) (node (lf 47830836387863) (lf 16443187381) (lf 14899888330) (lf 3162451)) (node (lf 990895282651824268) (lf 1441187618913452064) (lf 66528037642343) (lf 85772107743256))) (node (node (node (lf 2617434119) (lf 136351119769646) (lf 2617434119) (lf 2617434119)) (lf 127005338427527) (lf 8191291231262545068174) (lf 141303956185273)) (node (node (lf 113810124955787) (lf 15369764960) (lf 113810124955787) (lf 113810124955787)) (lf 1071952929991475342) (lf 16443416725) (lf 3178789)) (node (lf 100615985488019) (lf 1515577) (lf 1843423) (lf 3424615)) (node (lf 35736342749213) (lf 56630687948871) (lf 7315742763) (lf 10469269532))) (node (node (node (lf 110511187435657) (lf 12482773050) (lf 110511187435657) (lf 110511187435657)) (lf 15637749927) (lf 62128917192721) (lf 8389369917)) (node (node (lf 6493974569610265067656) (lf 15435907174) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 132503030849705) (lf 53332287348809) (lf 3309875)) (node (lf 84628054252200188107210760) (lf 136901614182553) (lf 141302345474209) (lf 3375481)) (node (lf 53330676293657) (lf 4899528713) (lf 1080995317645164718) (lf 10469998620))) (node (node (node (lf 909820592747806859) (lf 1876032) (lf 909820592747806859) (lf 909820592747806859)) (lf 783720904639398026) (lf 132505178546321) (lf 3285391)) (node (lf 14161191059) (lf 133603213598867) (lf 136903762043033) (lf 3506497)) (node (lf 17044376608779) (lf 1548349) (lf 2007269) (lf 95667175669776)) (node (lf 319523) (lf 8560262142083443769480) (lf 1990771) (lf 12215148598)))) (node (node (node (node (lf 1335431) (lf 16241279011) (lf 1335431) (lf 1335431)) (lf 30239724216359) (lf 15906611405) (lf 2039929)) (node (node (lf 43433863667727) (lf 131955220676686) (lf 43433863667727) (lf 43433863667727)) (lf 1360113478899417102) (lf 7852499029) (lf 3424537)) (node (lf 30238650327047) (lf 31339772698647) (lf 68725987057741) (lf 3473751)) (node (lf 1288047087694594062) (lf 680003) (lf 136905372803303) (lf 102264782405656))) (node (node (node (lf 11208351879) (lf 12214362166) (lf 11208351879) (lf 11208351879)) (lf 8486322021408760414342) (lf 8781650092016033906830) (lf 1121530463204868280)) (node (node (lf 113811198697607) (lf 136354475212896) (lf 113811198697607) (lf 113811198697607)) (lf 35737416622097) (lf 1540279456911474758) (lf 3326245)) (node (lf 118208171532423) (lf 66524816023607) (lf 1827031) (lf 3342697)) (node (lf 53328528793625) (lf 113812943986823) (lf 62129722712109) (lf 102265050841116))) (node (node (node (lf 1138699) (lf 123157785346106) (lf 1138699) (lf 1138699)) (lf 12416524425) (lf 114912858316945) (lf 2105567)) (node (node (lf 7674638256168252850312) (lf 16107044970) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1080961229026328744) (lf 66526963769429) (lf 3473719)) (node (lf 101715631349909) (lf 1531963) (lf 9445746397716005126304) (lf 3539321)) (node (lf 123705863954589) (lf 5973286921) (lf 1657386792527921232) (lf 10603724830))) (node (node (node (lf 112710479093899) (lf 16241279040) (lf 112710479093899) (lf 112710479093899)) (lf 7315267629) (lf 8855446076609772716176) (lf 3449251)) (node (lf 945853788350218387) (lf 1482805) (lf 136904298930377) (lf 3195205)) (node (lf 51129237069845) (lf 35738221977629) (lf 1612345848116068390) (lf 9664225296)) (node (lf 1368227) (lf 113813212455051) (lf 134706483585203) (lf 1335360)))) (node (node (node (node (lf 89070240874630) (lf 1015843) (lf 89070240874630) (lf 89070240874630)) (lf 88859811120682653817520134) (lf 1695823) (lf 1693419987324829752)) (node (node (lf 113809185431691) (lf 123159664394326) (lf 113809185431691) (lf 113809185431691)) (lf 131403519221931) (lf 14832804051) (lf 3244315)) (node (lf 100615582834835) (lf 1396146124410372118) (lf 15101305045) (lf 3244381)) (node (lf 999887088878010510) (lf 1679561) (lf 136904835915945) (lf 123155503644696))) (node (node (node (lf 13356032135) (lf 12214640694) (lf 13356032135) (lf 13356032135)) (lf 3825606697) (lf 53331750412361) (lf 1024059)) (node (node (lf 7600842271574514024582) (lf 16107044965) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 62126769446957) (lf 119311441748119) (lf 3359023)) (node (lf 7895918115861830975622) (lf 66524816023577) (lf 14967038111) (lf 3457393)) (node (lf 18143888220177) (lf 118211393151111) (lf 132507057627309) (lf 117658213859356))) (node (node (node (lf 5033287691) (lf 12483117114) (lf 5033287691) (lf 5033287691)) (lf 1400875) (lf 132506252353743) (lf 17249018081)) (node (node (lf 3422724115) (lf 133057014022256) (lf 3422724115) (lf 3422724115)) (lf 102816619602099) (lf 123709622509781) (lf 3211577)) (node (lf 119307817394313) (lf 3959775259) (lf 126459139874978) (lf 3391869)) (node (lf 88521223381137) (lf 15638012103) (lf 141303419314385) (lf 15369224222))) (node (node (node (lf 918828891648401546) (lf 14362001475) (lf 918828891648401546) (lf 918828891648401546)) (lf 12684992683) (lf 133605092925651) (lf 3383707)) (node (lf 99516071190675) (lf 7852236853) (lf 8265118743802991411352) (lf 3342661)) (node (lf 121506840682645) (lf 68723839311901) (lf 128108608413863) (lf 9664503824)) (node (lf 10773348927599370633250) (lf 6241755211) (lf 134156727763122) (lf 14362001443)))) (node (node (node (node (lf 4764803079) (lf 117659421818926) (lf 4764803079) (lf 4764803079)) (lf 100616656707719) (lf 1504246261309030414) (lf 136905641238745)) (node (node (lf 96217938927759) (lf 131955757547606) (lf 96217938927759) (lf 96217938927759)) (lf 792729753094504590) (lf 16443449557) (lf 3440927)) (node (lf 118208171548823) (lf 101167352135846) (lf 14832738461) (lf 3473761)) (node (lf 122056462221454) (lf 1876173) (lf 9150666052579048063144) (lf 131951596797976))) (node (node (node (lf 92918464454791) (lf 131953610063926) (lf 92918464454791) (lf 92918464454791)) (lf 7046766601) (lf 62127843434513) (lf 8389566557)) (node (node (lf 82209907429036952849072136) (lf 16643981413) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 91882494582086001678942224) (lf 999917878962077846) (lf 3522863)) (node (lf 7896026205551422750854) (lf 101717107875993) (lf 1585320401323098144) (lf 3277173)) (node (lf 53328528777233) (lf 1035941177416278150) (lf 16175194287) (lf 10469851164))) (node (node (node (lf 13624254603) (lf 12483264570) (lf 13624254603) (lf 13624254603)) (lf 90068884532266470469812234) (lf 123709085556881) (lf 3187075)) (node (node (lf 5570256915) (lf 16241361010) (lf 5570256915) (lf 5570256915)) (lf 133603213615283) (lf 136904298930391) (lf 3375425)) (node (lf 7969822186296669536392) (lf 12617998514) (lf 958565) (lf 85771570872336)) (node (lf 725166411895472272) (lf 14027399305) (lf 8892402629997261095088) (lf 133051511095326))) (node (node (node (lf 17043571204103) (lf 16643981379) (lf 17043571204103) (lf 17043571204103)) (lf 11879686285) (lf 14430134419) (lf 3326217)) (node (lf 954862087519248530) (lf 12148170901) (lf 122060556353738) (lf 3457359)) (node (lf 846764701413179532) (lf 103916332548268) (lf 1071984270166999206) (lf 131951059927056)) (node (lf 1417385) (lf 6241755149) (lf 68727597867061) (lf 1335397))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 1335402) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1876149) (lf 14832771277) (lf 136905641074869)) (node (node (lf 43432789794827) (lf 15369617486) (lf 43432789794827) (lf 43432789794827)) (lf 26941189316623) (lf 6241820755) (lf 3490065)) (node (lf 47832447000599) (lf 12685058197) (lf 1810525) (lf 3342675)) (node (lf 1302559) (lf 1441187618913386528) (lf 66528037642313) (lf 86871619387416))) (node (node (node (lf 10134560903) (lf 11677958190) (lf 10134560903) (lf 10134560903)) (lf 127005875298439) (lf 8781587041621250719886) (lf 1153058410180968664)) (node (node (lf 113811198697611) (lf 126458870415456) (lf 113811198697611) (lf 113811198697611)) (lf 1450033) (lf 9003002018649834406036) (lf 3195173)) (node (lf 118208171532435) (lf 35737953558581) (lf 15101321431) (lf 3457383)) (node (lf 53328528793629) (lf 98531217821732469624815622) (lf 1941613) (lf 10940022812))) (node (node (node (lf 110512261177481) (lf 12482797626) (lf 110512261177481) (lf 110512261177481)) (lf 12416589993) (lf 101553901283135817486237712) (lf 68727329235005)) (node (node (lf 7674566190327676371080) (lf 131956831289446) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 132503030849681) (lf 66526963769431) (lf 3326259)) (node (lf 119307280507029) (lf 833265998702641304) (lf 9445746397716005191888) (lf 3424633)) (node (lf 53330676293649) (lf 7047094345) (lf 1974385) (lf 10940039198))) (node (node (node (lf 9887797121271134789642) (lf 15435874368) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 837764100167843978) (lf 132506252353681) (lf 3293443)) (node (lf 12013723795) (lf 6863008549520194945170) (lf 136904298930389) (lf 3522881)) (node (lf 10404224881745549475850) (lf 35738222026805) (lf 1892455) (lf 100065222246416)) (node (lf 352291) (lf 1663051) (lf 7852679251) (lf 12482723875)))) (node (node (node (node (lf 1204363) (lf 16241680498) (lf 1204363) (lf 1204363)) (lf 30239724199943) (lf 14832738445) (lf 1693419988130267224)) (node (node (lf 81605370723237347941498886) (lf 133054732320846) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 1360113478899384334) (lf 6241820693) (lf 3490073)) (node (lf 47830836371463) (lf 1396146674501828646) (lf 53332555702301) (lf 3490135)) (node (lf 1288047087694561294) (lf 598083) (lf 132506789404873) (lf 10201071640))) (node (node (node (lf 13355835527) (lf 113261912113206) (lf 13355835527) (lf 13355835527)) (lf 1384489) (lf 1712209) (lf 1153058409375531192)) (node (node (lf 113811198828687) (lf 15033401440) (lf 113811198828687) (lf 113811198828687)) (lf 62126769446959) (lf 1540279456911474710) (lf 3162407)) (node (lf 118209782210711) (lf 66524279136281) (lf 1827023) (lf 3309933)) (node (lf 35736342749201) (lf 127008023060679) (lf 68727060930637) (lf 10469507100))) (node (node (node (lf 1812045835) (lf 12483076154) (lf 1812045835) (lf 1812045835)) (lf 15637881001) (lf 123709085573321) (lf 1958111)) (node (node (lf 7674638256168252833928) (lf 16241279082) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1080961228892078224) (lf 66526963769417) (lf 3506487)) (node (lf 119307817394325) (lf 4094124083) (lf 9445746397715736690848) (lf 3187075)) (node (lf 88521357598865) (lf 7047028745) (lf 1657386792527921200) (lf 113260301500446))) (node (node (node (lf 95118293082253) (lf 16643981376) (lf 95118293082253) (lf 95118293082253)) (lf 4094009357) (lf 1728595) (lf 3482023)) (node (lf 29139004497941) (lf 3825639475) (lf 123709622395033) (lf 3227973)) (node (lf 51129237069837) (lf 68723839311925) (lf 1612345298024710182) (lf 113259361976336)) (node (lf 1400995) (lf 13758980235) (lf 133605898215603) (lf 1335363)))) (node (node (node (node (lf 1105927) (lf 1335420) (lf 1105927) (lf 1105927)) (lf 100617059377319) (lf 44535523106831) (lf 141303956283625)) (node (node (lf 87420906365063) (lf 14362124374) (lf 87420906365063) (lf 87420906365063)) (lf 96218744414351) (lf 16443416787) (lf 3326235)) (node (lf 118207768879251) (lf 101717107957927) (lf 15101305037) (lf 3318163)) (node (lf 122056529404054) (lf 1745097) (lf 136905372803273) (lf 15369175064))) (node (node (node (lf 7305658333200028598407) (lf 15369420854) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 7046832169) (lf 62127843434569) (lf 942187)) (node (node (lf 1187857) (lf 16108003440) (lf 1187857) (lf 1187857)) (lf 35737416572945) (lf 118211661586583) (lf 3440943)) (node (lf 7896026205551489900690) (lf 94300641405253634983526424) (lf 14966972575) (lf 3482023)) (node (lf 35736342732825) (lf 127007486173319) (lf 130307430383788) (lf 123155772080156))) (node (node (node (lf 2885902347) (lf 131953878499386) (lf 2885902347) (lf 2885902347)) (lf 58827026571307) (lf 123709085573265) (lf 17248952545)) (node (node (lf 1812127763) (lf 136355548954736) (lf 1812127763) (lf 1812127763)) (lf 100617462112403) (lf 136903762043093) (lf 3277113)) (node (lf 6789122479188201341064) (lf 103916399648939) (lf 133056209641634) (lf 3416479)) (node (lf 123705863938201) (lf 13490512009) (lf 141303419117745) (lf 126454441230366))) (node (node (node (lf 918828892453707914) (lf 1876035) (lf 918828892453707914) (lf 918828892453707914)) (lf 11611234445) (lf 118211795902611) (lf 3211529)) (node (lf 99516339658901) (lf 7852171285) (lf 14967087315) (lf 3211591)) (node (lf 103914654638221) (lf 95509714816837451367415836) (lf 131407143526567) (lf 15369109520)) (node (lf 1384611) (lf 6241787981) (lf 133605831098546) (lf 14362632278)))) (node (node (node (node (lf 1543626759) (lf 123156980039726) (lf 1543626759) (lf 1543626759)) (lf 127005875314855) (lf 1504245711217672206) (lf 136905641238713)) (node (node (lf 113810124972175) (lf 133055269191766) (lf 113810124972175) (lf 113810124972175)) (lf 1071953480082866342) (lf 14564368533) (lf 3473695)) (node (lf 100615582834823) (lf 101167352135830) (lf 123709890928797) (lf 3490145)) (node (lf 1318945) (lf 125358554317000) (lf 8855486620552901755048) (lf 136349643374616))) (node (node (node (lf 110510650499207) (lf 133053121708086) (lf 110510650499207) (lf 110510650499207)) (lf 11879653543) (lf 62128917192781) (lf 8389566525)) (node (node (lf 114908697059465) (lf 16644874360) (lf 114908697059465) (lf 114908697059465)) (lf 97318524526737) (lf 999917328870719638) (lf 3211569)) (node (lf 1253401) (lf 136901614297257) (lf 1585320401323032608) (lf 3309941)) (node (lf 53330676293661) (lf 1035945575462789254) (lf 16040911055) (lf 131951865233436))) (node (node (node (lf 11476787339) (lf 13825065024) (lf 11476787339) (lf 11476787339)) (lf 102816082665643) (lf 132505178579089) (lf 3195139)) (node (node (lf 5570453523) (lf 16644014200) (lf 5570453523) (lf 5570453523)) (lf 102816619585683) (lf 123709622509721) (lf 3408193)) (node (lf 7969822190145161576584) (lf 12617998506) (lf 1876195) (lf 86871082516496)) (node (lf 1008894837821505680) (lf 15638143177) (lf 9445818464107209818288) (lf 136350046027806))) (node (node (node (lf 25840603766799) (lf 1015875) (lf 25840603766799) (lf 25840603766799)) (lf 15906250925) (lf 133605092909203) (lf 3244301)) (node (lf 1237015) (lf 16443154611) (lf 14899970258) (lf 3490127)) (node (lf 990879889489035404) (lf 103915929829532) (lf 1071984270166769830) (lf 133050571571216)) (node (lf 1482921) (lf 14027432139) (lf 112434528969722038816768052) (lf 1876131))))) (node (node (node (node (node (lf 1138823) (lf 16107044899) (lf 1138823) (lf 1138823)) (lf 1026919682631073954) (lf 15906513101) (lf 1103514964915290292)) (node (node (lf 25840603750407) (lf 126457662455886) (lf 25840603750407) (lf 25840603750407)) (lf 11142049619144025096206) (lf 7852433491) (lf 3522833)) (node (lf 30238650327059) (lf 16443220149) (lf 68725987057749) (lf 3359063)) (node (lf 17044242358287) (lf 1441187618644951072) (lf 108807456308923179341512744) (lf 10939990040))) (node (node (node (lf 11208302727) (lf 102266795671606) (lf 11208302727) (lf 11208302727)) (lf 6715398561535624495238) (lf 8781650092566125297806) (lf 1153058410180968632)) (node (node (lf 96217938911367) (lf 15033253984) (lf 96217938911367) (lf 96217938911367)) (lf 35737416622125) (lf 1761367) (lf 3260709)) (node (lf 118209782145171) (lf 35737953558569) (lf 15101321423) (lf 3539303)) (node (lf 18144022437905) (lf 118211393167559) (lf 68727060930667) (lf 95667980976156))) (node (node (node (lf 110512261243017) (lf 113262180548666) (lf 110512261243017) (lf 110512261243017)) (lf 11879653513) (lf 123709085573325) (lf 14020088509751603462204)) (node (node (lf 7674638247921714299016) (lf 136354877866086) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 132503030833297) (lf 53332287348761) (lf 3359031)) (node (lf 101715631349911) (lf 1116994424628740264) (lf 8302034753247350751392) (lf 3449251)) (node (lf 88521357631641) (lf 5436416009) (lf 62129722499121) (lf 100066161770526))) (node (node (node (lf 86321394720907) (lf 868416) (lf 86321394720907) (lf 86321394720907)) (lf 1417261) (lf 8855446076609906966728) (lf 3326211)) (node (lf 14161207443) (lf 8929043885775664726162) (lf 123709622493337) (lf 3547567)) (node (lf 1286173) (lf 35738222026781) (lf 57731273252903) (lf 102264245534736)) (node (lf 417827) (lf 58829174300683) (lf 7852679219) (lf 12483584058)))) (node (node (node (node (lf 1335435) (lf 16643981347) (lf 1335435) (lf 1335435)) (lf 56628540203047) (lf 15906480269) (lf 1693419988130267192)) (node (node (lf 87420906365067) (lf 136353267253326) (lf 87420906365067) (lf 87420906365067)) (lf 1360112928808026126) (lf 7852433429) (lf 3522841)) (node (lf 47832447049751) (lf 1396146674501828630) (lf 68725987057693) (lf 3539287)) (node (lf 88521357582479) (lf 630851) (lf 132506789404841) (lf 113259898847256))) (node (node (node (lf 11208417415) (lf 117659958689846) (lf 11208417415) (lf 11208417415)) (lf 3825541159) (lf 53331750412365) (lf 1024115)) (node (node (lf 6420178585566483398790) (lf 868453) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 62125695688721) (lf 1540279456911376406) (lf 3309863)) (node (lf 118209782145159) (lf 66524816023605) (lf 1826975) (lf 3285391)) (node (lf 53328528793617) (lf 127007083520135) (lf 68727060930605) (lf 10469531676))) (node (node (node (lf 1812062219) (lf 15369453626) (lf 1812062219) (lf 1812062219)) (lf 15637749897) (lf 132505178595529) (lf 17181819102)) (node (node (lf 1204243) (lf 16643981418) (lf 1204243) (lf 1204243)) (lf 1466419) (lf 66526963769369) (lf 3522871)) (node (lf 101715094446217) (lf 4094124075) (lf 9445746396616225063072) (lf 3219847)) (node (lf 123705863954585) (lf 14027399367) (lf 1657386792527724592) (lf 117658348077086))) (node (node (node (lf 112710479126669) (lf 1015872) (lf 112710479126669) (lf 112710479126669)) (lf 7315234829) (lf 12470512450370236071954) (lf 3514795)) (node (lf 46731190542357) (lf 7852171315) (lf 136904298930329) (lf 3260741)) (node (lf 51131384569883) (lf 35738221912093) (lf 128108608643271) (lf 117657408552976)) (node (lf 1466531) (lf 13893197963) (lf 134156727894226) (lf 13825064995)))) (node (node (node (node (lf 1006706695) (lf 100067235512366) (lf 1006706695) (lf 1006706695)) (lf 96218610196615) (lf 1504246261309063238) (lf 141303956283609)) (node (node (lf 96216999387271) (lf 15369683030) (lf 96216999387271) (lf 96216999387271)) (lf 131403384971431) (lf 14295916693) (lf 3359007)) (node (lf 87421443301511) (lf 101717107957911) (lf 15101304989) (lf 3375457)) (node (lf 122056529404046) (lf 1876169) (lf 136905372803241) (lf 126454038577176))) (node (node (node (lf 9740205152083657170950) (lf 126456051843126) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 3825541129) (lf 62128917192783) (lf 942139)) (node (node (lf 44533509398543) (lf 16241279077) (lf 44533509398543) (lf 44533509398543)) (lf 62126769446953) (lf 999917878962176198) (lf 3457327)) (node (lf 7896026202252887867526) (lf 101717107974297) (lf 1843297) (lf 3506545)) (node (lf 53328528777241) (lf 1035945575865450695) (lf 16175194343) (lf 10469810204))) (node (node (node (lf 5033385995) (lf 133053390143546) (lf 5033385995) (lf 5033385995)) (lf 58827831894059) (lf 132505178595473) (lf 141303889133792)) (node (node (lf 5570224147) (lf 16107143280) (lf 5570224147) (lf 5570224147)) (lf 133602945179827) (lf 119311441764505) (lf 3277117)) (node (lf 7969714099905612644488) (lf 103366643826858) (lf 860261) (lf 3383707)) (node (lf 123705863938193) (lf 14564335817) (lf 9445818464107210014928) (lf 10604068894))) (node (node (node (lf 1171471) (lf 868419) (lf 1171471) (lf 1171471)) (lf 15906218155) (lf 16309199059) (lf 3227913)) (node (lf 117108525703317) (lf 12416622771) (lf 14832787659) (lf 3359055)) (node (lf 121508719763613) (lf 103916399665309) (lf 127008828350631) (lf 126453501706256)) (node (lf 1417379) (lf 7315529805) (lf 2007157) (lf 15033720928)))) (node (node (node (node (lf 2617368583) (lf 11677810734) (lf 2617368583) (lf 2617368583)) (lf 100617059360903) (lf 131405532684431) (lf 136905641107641)) (node (node (lf 113811198713999) (lf 136353804124246) (lf 113811198713999) (lf 113811198713999)) (lf 1071953480082866318) (lf 16443482325) (lf 3490079)) (node (lf 118207768879239) (lf 101167352037526) (lf 123709890863261) (lf 3514795)) (node (lf 18144022470681) (lf 1630279) (lf 9150634525732254580904) (lf 10201563160))) (node (node (node (lf 110511187370119) (lf 136351656640566) (lf 110511187370119) (lf 110511187370119)) (lf 12416524455) (lf 53331750395921) (lf 8389501021)) (node (node (lf 114908697043081) (lf 1015909) (lf 114908697043081) (lf 114908697043081)) (lf 132503030849709) (lf 1777753) (lf 3227955)) (node (lf 48929945346057) (lf 136901614297241) (lf 1585320401054597152) (lf 3342709)) (node (lf 35736342700049) (lf 5436416071) (lf 16040911023) (lf 133051376877596))) (node (node (node (lf 13624270987) (lf 14362001472) (lf 13624270987) (lf 13624270987)) (lf 102815948431499) (lf 132506252353737) (lf 3227907)) (node (lf 10134659219) (lf 133603213631667) (lf 136903762043081) (lf 3440961)) (node (lf 7969822190145161560200) (lf 103366643826858) (lf 1908965) (lf 9663963152)) (node (lf 1008894837687255184) (lf 14564270217) (lf 9445818464106941382832) (lf 10604216350))) (node (node (node (lf 43432789811215) (lf 117661569302606) (lf 43432789811215) (lf 43432789811215)) (lf 12684992653) (lf 16309182611) (lf 3326221)) (node (lf 17044108140563) (lf 12685090997) (lf 14899970250) (lf 3539279)) (node (lf 990895282853224596) (lf 35738222010417) (lf 1071983720075411622) (lf 136349106503696)) (node (lf 1876137) (lf 14832738507) (lf 112434676543674628493180980) (lf 15435874339))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x207246fc479096d 0x2062470c771055e 0x1da2471c2af0572 0x238e4718763055a) (w 0xe72472c437082d 0xf3c21348e787ae 0x23a632586490856 0x1a5a475c07d0515)) (q (w 0x23b636d86978eae 0x1d1c35a48ef8312 0x22942c188aa91e3 0x23d63ab86da91e7) (w 0x1b8a372c6710dc9 0x23de34f83870cde 0x1b7c47cc7470e89 0x23f6270839c91f7))) (q (q (w 0x1c6247fc7570d65 0x14fc3a2c7450e8e 0x6c429f49018c22 0x24162c1860c9207) (w 0x634483c6970e2d 0x242e3ab87429213 0x1d72486c7570e2d 0x1aa2487c7d90886)) (q (w 0xe440f986f10e2a 0x1c9633687249223 0x1b1a489c8f50d65 0x90c2d0490b9216) (w 0x245e23c84f8922b 0x10a448cc3fd11cd 0x112c228839c9237 0x1046208839c8897)))) (q (q (q (w 0x1d2248ec7450c21 0x19c435047498cde 0x1a1248fc18b0d43 0x248639b86858e3e) (w 0xd72491c20f0511 0x1acc145892584a6 0xb7c18e46b38ce6 0x47410f831e924f)) (q (w 0x24ae15683869253 0x24b635b87350d39 0x10aa497c39f0955 0xfbc27f491b9236) (w 0xc6a499c64b1263 0x192410e857d049a 0x24de12b828a926b 0x24e60d881ad0ee1))) (q (q (w 0x24ee32482230af9 0x24f60f782e30025 0xc3249fc12d0335 0xc0c30449418656) (w 0x2516496818a9287 0x251e0d581010319 0x15242a584911231 0x252629184ff09fa)) (q (w 0x252e1c288ed0319 0x6624a6c4ed0a99 0x46c0ca494f8236 0x254e056819692a3) (w 0x1c724aac7f50025 0x256637189578e3e 0x1cd437d495b8a7a 0x257622f854c8df7))))) (q (q (q (q (w 0x1bf24afc4f102bd 0x1b2237ec6b90e3e 0x241c29e466b8cd6 0x258e40a801292c3) (w 0x4a3f5c7eb0025 0x1f9c00947f78fee 0x2596226839c8fcf 0x25924b3c3b10841)) (q (w 0x135c47e49658a2a 0x1ade33686b691fb 0x20624b4c6e1051a 0xe7240cc85d0b82) (w 0x1ff4009496b888e 0x25b63ab86c68ffb 0x18423a4c7490c21 0x25b436d496f91f6))) (q (q (w 0x1b324b9c31112e3 0x1d1c38449758cde 0x12bc4bbc69b0e13 0x25ee3ab870692f3) (w 0x19ac34d497d8e86 0x1a7c4ba831292ff 0x260e3f180129303 0x1c32338c6710d75)) (q (w 0xcac44f46bb8e92 0xc823a4c85f105e 0x131441f49858442 0x1c5a4c3c831105e) (w 0x1d543a9498992f6 0x19be337869e8ea7 0x22aa34fc8f50e0d 0x1c1e41888610656)))) (q (q (q (w 0x7cc369874f0d49 0x1d5605181968da7 0x1a9c16886630d81 0x225c3fa82068cc7) (w 0x23d637483908feb 0x20564608815040d 0x19a60f986690d55 0x652355c0a1032d)) (q (w 0x158c2f8498b8222 0x1c5a4c7c55d131b 0x262c009499191fe 0x25641c247e38fc6) (w 0x265623d84b89327 0x265e0f581ef0641 0x66a4ccc0a10335 0xe124cdc0ad0a6a))) (q (q (w 0x149c327496992d2 0x1bde3ab86f6933b 0x267e20d87578e2e 0x2686464858b11ad) (w 0x15f24d1c6fb0d39 0x1b224d2c2190b1e 0x5e407d46c991e2 0x2ba250c3050942)) (q (w 0x2be214842100be 0x23c611085bf0af9 0x18cc3ed82df0f91 0x1f0a4d3c7df0c5e) (w 0x23421b3c36906ce 0x6324d4c7bb06e6 0x1b4c19a48f791ee 0x26ae130835c8da7)))))) (q (q (q (q (q (w 0x4a4cbc9970025 0xbec07d47f18fe2 0x26b628d817c85f7 0x26be2ae85630bdd) (w 0x2944d8c261053d 0xa34496818c9367 0x135c23a84b8936b 0x8a60f5822888eb)) (q (w 0x17742ec83d90b3d 0x157c2b1862689af 0x44c16e831c936f 0x26ee33687329373) (w 0x206e40d84c51045 0x11ae1ca839908d5 0xe1a411c3b50851 0x17406149bd8556))) (q (q (w 0x71c0ca49bf80b2 0xd1a4e1c11b1383 0xfc24e2c1fb0402 0x271e27e850307fe) (w 0x15842da49c9815a 0xbdc17f835a9397 0x1b26364828e939b 0x1a8c4e7c74d0cb1)) (q (w 0x9644e8c1f3000a 0x127407d49d384aa 0x275e1ef804893ab 0x2766467832b10cd) (w 0xe124edc32b10dd 0x124eec28b1226 0xef232cc65b0cb2 0x1b1c187465b879e)))) (q (q (q (w 0xc421446738ce6 0xc44485861293bf 0x10ac32d84269217 0x278613882648cb7) (w 0xe0a4f1c4930a41 0xd6c36d89e586c6 0xca4195879c93cf 0x27ae1b1892493d3)) (q (w 0x18424f6c44f0739 0x83c2b649ef865a 0x27ce054819893e3 0x27d61c389711281) (w 0x1b824fbc32b070d 0x1f2a336c7330cda 0x39c0ca47338656 0x27ee4b8830e93f3))) (q (q (w 0x9e414f49fd8706 0x8f414f49ff84e6 0x280e22784289403 0x2592381c74d0e05) (w 0x27941ad49658a26 0xf541e9825093cb 0x2084155877a940b 0x281e14182ad1043)) (q (w 0x21b2410c8e31041 0xbc0cd4a09865a 0xe9c25d4a0b8152 0x140a507c4d9141b) (w 0x169c2e74a1188f2 0x1c8e3a387229427 0x28562de83b10855 0xe724b3c5bd12cd))))) (q (q (q (q (w 0x12641ce4a178a2a 0x286e10082cc9433 0x175c2ee82490b3d 0x134c26c839c943b) (w 0x28861d984bc943f 0x285a511c4eb0739 0x13243084a258a26 0x28a61678360944f)) (q (w 0x18b2515c543032d 0x11344b54a2d8b02 0x28be35b828a92d7 0x28c62dc84530841) (w 0xc8418e823f0451 0x28d609181949467 0x1ba23c3c7870025 0x1ba61c88005139e))) (q (q (w 0x18224e7c5bf0aa5 0x7d40094a37860e 0x117e22f839c83eb 0x65a51cc3d90739) (w 0x15442f84a3b811e 0x28fe16f8320947b 0x29062a684050a91 0x24662a589190a91)) (q (w 0x65a521c2df06c1 0xdf2522c08f03a2 0x15742a94a47860e 0x7fc022839c8aa7) (w 0x29261e883b8808b 0x14fa4c9c9930a75 0x1c7c39b4a4b8886 0x293e23c84b8949b)))) (q (q (q (w 0x13f4528c49f0bdd 0x73c4c54a5388ee 0x145c27e4a558a52 0x2966263853a94af) (w 0x296e312824d0c51 0x25c61878971070d 0xbbc2f3866303e5 0x101420680c68bcf)) (q (w 0x6244bb84ac8cc7 0x140c1ff84fc94bb 0x2986081818894bf 0xc72531c2df0be9) (w 0xf3c2be42d585aa 0x25fc0c64a6587b2 0xdcc1c14a67861e 0x25be4b7838294d3))) (q (q (w 0x15142a481d708d1 0x16d2535c399072a 0x149c51845b58816 0x29b62c585de9463) (w 0x14fa537c64d0c96 0x29ce2578a719312 0x2466324864d1231 0x29d627684e70739)) (q (w 0x184c15285810bbd 0x288a53bc333070e 0x116422f4a2389ca 0x175c13e85b488b3) (w 0xc1c1ac445f8bbe 0x241c29f4a7985fa 0x1fc21c818b14f7 0x14c41d884bc94fb))))))) (q (q (q (q (q (q (w 0x280650082a294ff 0x293438e4a818b82 0x293616f85f08e3b 0x25d618789750e19) (w 0xb3c1874a83895e 0x2a1e4bf830e950b 0x29ec0c44a898312 0x43c4bc81889517)) (q (w 0x2a36219853e92f3 0x2a3e10d833b063d 0x1b1a379c6f30721 0xc3c29d86c7921a) (w 0x2a4603b818c921b 0x2a4e08281c314e5 0x4da386c71f0e19 0x1b945344a95839e))) (q (q (w 0x5240cb4a978e42 0x1b9c3674a998336 0x2a6e02f81968d9f 0x2a7625b80310971) (w 0x2a7e213802d0841 0x31a54bca970a75 0x1b3c1894aa18076 0x2a741dd84b69547)) (q (w 0x108454f83bc8777 0x2a9621b85ce953f 0x1512553c4bf0a75 0x8a2554c65309b6) (w 0xc6c18e8aab805e 0xc740fe8aaa955b 0x43c0c44aab8636 0x1bc438a873c955f)))) (q (q (q (w 0x12b2558c3910bfe 0x18b2559c7190e12 0x2ad62c9857b047e 0xee2376c6ed0721) (w 0x2ade2bc857b0066 0x24562bc89150afd 0x2ae62c586510c49 0x1822378c6f10721)) (q (w 0x2aee2f785f505fa 0x183255ec66d0709 0x136c1dd4abf8e8a 0x10643ab853c9583) (w 0x2b164cf853e9587 0x29ca563c4e90c51 0xc3a564c1030356 0x3dc2524acb821e))) (q (q (w 0x2b3621685d0894b 0x12da567c52309f9 0x162c2eb4ad18762 0x2b56199896e95a7) (w 0xc6a56bc329070d 0xbea56cc31d005e 0x7c42a942fb81c2 0xba60f782e88aa7)) (q (w 0x181a113c1eb044d 0x7c42aa46078ac6 0xb9e0f782e68aab 0x98a132c1ed04c9) (w 0x7ac115426383da 0xb960f782e48457 0x18224a1c5631285 0x157c2cd46098ac6))))) (q (q (q (q (w 0x16762af859c8b37 0x167a2d0c55f0b41 0x14ac508459f8abe 0x259e29889669423) (w 0x273a4f0c1ed13c1 0x127c51b49cf83e2 0x2aa62928aa8946f 0x17fa2c3c5570b0d)) (q (w 0xe241d245ff8ab6 0x96e0f2825a874b 0x17f22c4c5570b11 0x79c16845fd8ab6) (w 0x16c62ac85b085a3 0x84a237c38b08dd 0x78c108421383c6 0x11d608a84748423))) (q (q (w 0x28824d9c5c11365 0x14945074a218a62 0x282e29a8a0a941f 0x2912515c64b1455) (w 0x4745474a458a52 0x29ae28e8a6a951f 0x274a2f3c55b0bcd 0x131c54949d383ca)) (q (w 0x199633280049527 0x12333c6670009 0x197c002465d8cba 0x1633080048cbf) (w 0x7ca330c6a303e5 0x1a9c0f946a38d4a 0x7ce35481f28d4b 0xe42353c6eb0721)))) (q (q (q (w 0x1d1c34543918dde 0x1a0e39a86828d17 0x1a1a346c71f0d19 0x1b9c34746878dce) (w 0x1a463a686908d1f 0x1ac2354c74d0d59 0x1d3c32e46ad8e9a 0x1a8e3a786a28cbb)) (q (w 0x1afa353c74f0d4d 0x1d0433b46b18e82 0x197e3a0865e8cef 0x19e235fc7410dd9) (w 0x1cbc00246798e5e 0x1a9639786a4800b 0x19921c8c72f0721 0x1c5437846658e2a))) (q (q (w 0x19ee36c867a8dcf 0x1a5233fc6d90cfd 0x1b6436246958db2 0x199e36c86668d8b) (w 0x4a0f5c1eb0025 0x7c400941f983f2 0x7860f0801283e3 0x4a0f6c1ed0025)) (q (w 0x7dc00941ef83de 0x1b663f6801283ef 0x4a375c7fb0025 0x200400946ed8f8a) (w 0x1bc640680128ddf 0x4a38ac8090025 0x2044009471f8f4a 0x1cd640280128e5f)))))) (q (q (q (q (q (w 0x81a009c7610025 0x3c103400b8016 0x460088206801f 0x273a103c55d0aa9) (w 0x158c51b45558aba 0x179e0f385e68e83 0x13fa3a3c1af14f9 0x167c2ef474d8a46)) (q (w 0x167e4e5827d03f6 0x1d3e40f86311049 0x7ba3b0c0270451 0x4da3d2c00f0016) (w 0x39c51947c58052 0x9cc1be47ed8012 0xd6c13982628ff7 0x34402c3611003))) (q (q (w 0xe1433685ce9013 0x1b0e33286c2901b 0x184a408c3e9153d 0x294240fc69b11f2) (w 0x12542fa49cf8926 0x16dc3274a338be2 0x177c13e89ca946f 0x4243334a518bae)) (q (w 0x19a253ec18d021a 0x180455c4adb86e2 0x2af61b48abc95bb 0x147c22d81d70a95) (w 0x2b8602e826295bf 0x184a497c46d125d 0x28f247dc38711f6 0x8f418d4a3d859e)))) (q (q (q (w 0xb7c4008a4295c7 0x11e41fe84f89003 0x2b9628a85231552 0x12c2573c4e515b9) (w 0x23b41c14ae981fa 0x2bb607b817e95d7 0x7aa577c1050959 0x1b9c3964af18056)) (q (w 0x1ca42c345b18b62 0x2540cc45878d46 0x23e436d8a768e53 0x253a396c69b0d2e) (w 0x16b4488494f839e 0x148c2a445ad8b5e 0x2bce1918a688b5f 0x19b61c3866d0ba1))) (q (q (w 0xd6a3f6c0e90fd9 0xb425e4af5859e 0xe9601083a495ef 0xe0a57cc0db0ccd) (w 0xbf41ad4afb8386 0x17741ec85d895fb 0x10641d2841695ff 0xfd41f98416874b)) (q (w 0x14c00e86669603 0x11ba00ec41b082e 0x14e25584af01ae 0x35c237801d0e09) (w 0x144200ec4ab095e 0x13f206bc6bf0e26 0x1c4e295851188f2 0x14ea395c6690e55))))) (q (q (q (q (w 0x1962581c38312b2 0x18f41c14b058096 0x15fc1e9857a960f 0x2c2e08789fc9613) (w 0x2aaa559cab30a75 0x298a555c6091286 0xc1c3044b0d8aa6 0x2c4631d853a961f)) (q (w 0xd841ae82f905cd 0x25864b081889627 0x2c5632a84590a95 0x202258bc3a30955) (w 0x19544ae480981d2 0x16dc2c68a5092bb 0xb7c18d4b198726 0x2ba62368ae89637))) (q (q (w 0x2c7628d85190739 0x15ec2bc8033044d 0x2c862ca839c963f 0x2c8e26f84d50739) (w 0x2c962bc83d1156d 0x2c9e27884e90739 0x239e24c840511cd 0x632594c17902bd)) (q (w 0xc82595c0bb027e 0xce43144b2d85ba 0xddc169835a965f 0x2af655e85d09663) (w 0x2cba599c42d0bbd 0x11fc2fa4b2f8c06 0x2cde4ac853e966b 0xe7259cc71d0a79)))) (q (q (q (w 0xb7c1ad4b3b880a 0x180c16d85f2967b 0x2d062978196967f 0x65a5a1c2df1559) (w 0x2a7a5a2c09d0392 0xe7254fc42107a2 0x162c1144b47892a 0x131c5774b498b2e)) (q (w 0x2d2e1ec862495df 0x29f25a6c3230c55 0xd6a53ec18b02c6 0x2c7427f4b4f860e) (w 0x2d4e02e842696a3 0x14ea5aac0fd0319 0xadc33447458e8a 0x43c0c642b38566))) (q (q (w 0x1b9c39e85fc96af 0x2d6623c85ee8e7b 0x12e25adc3ff1431 0x17ba5aec47d024e) (w 0x11fc2814b5f8c02 0x2d8e20085d696c3 0x2942224c44913d9 0x16e41ce844f0b2a)) (q (w 0x10042cf49ed8ca2 0x2d8e5b18a508b3f 0xd822cfc59f1439 0x131429f4a1d85c6) (w 0x2d9e23f84fc96cb 0x14c425d80e715a1 0xf7448a4b698762 0x2afc29f49158af2)))))))) (q (q (q (q (q (q (q (w 0x164c1a1862c957f 0x2db638e85d096d7 0x25ba5b7c4431496 0x127c1ce4b718bf2) (w 0x2dd60808a6696e7 0x189c5bbc49b0c0d 0x2dee201807296f3 0x2df601780e703d5)) (q (w 0x2dfe15082230aa5 0x21045c0c6311071 0x2e1607389c69707 0x2e1e32584dd0975) (w 0x264a54bc50f152d 0x20fa5c4c3730a1e 0x1c8429e4b8b8666 0x2e3e15c883a971b))) (q (q (w 0xecc25d84911235 0x255c5254a219442 0x2e4e1f784269723 0x2e5626783331605) (w 0xe0a5cbc377001d 0x19825ccc32f06da 0xe725cdc2a70552 0x7ca5cec51f0a3a)) (q (w 0xd825cfc2a70552 0x260a5d0c35d05f2 0x2c41a8011001e 0x2e9604b82a09747) (w 0x29ca5d3c1a50f51 0x4440cd4187830e 0x2a0411582a29753 0x2eb60e288289757)))) (q (q (q (w 0xa8a50bc499142d 0x2b4a4f0c2a113c2 0x8642bd4ad38ca2 0x14a40e58196975f) (w 0x2ece282853a9763 0x2e8a3abc7570831 0xb8c1ad4ba3906a 0xab42c188fa976b)) (q (w 0x2ede121822a91f7 0x2ee616d86030be1 0xe725ddc2190539 0x2642144bbd8752) (w 0x8241464bbf8766 0x12dc5be84ba9783 0x1604104890a9787 0x7ba5e2c5790afe))) (q (q (w 0x135a5e3c0e50052 0x66a5e4c1fb057e 0xbe41be4bcb824a 0xe1a5e7c279179b) (w 0x3940f7497392e6 0x13fc2498b3a97a3 0x4940ca4b3b8a06 0x2f5623c85f497a7)) (q (w 0x11e42f782fd0be9 0x2f6613489d097af 0x11e45eb82e50be9 0x2f6e110831e85cb) (w 0xd8c1b4835b1091 0x7b40f582a297bb 0x25ce194897297bf 0x15e42bf8243044d))))) (q (q (q (q (w 0x22a422b877097c3 0x208a5f1c2ad0556 0x4943c348238b7a 0xec42bf4be58f22) (w 0x109c1e78b3a97cf 0xeb41ce4be98856 0x2fae1d88be0875b 0x28a25f6c2af0ecd)) (q (w 0xa24514c31304a6 0x2fc64db88bc97df 0x2b5a5f9c6ad0cc1 0x244c1444ad7855a) (w 0x1b6c4b6830c9227 0x296c17f8344861b 0xb42bf4bf58c52 0xd8c4ee4bf78056))) (q (q (w 0x2fee25f84ba97f3 0x4da5fec0e70335 0x17c25ffc007001a 0x16f42408a470aa6) (w 0x2fa427f8493038e 0x341f7850317fe 0x66c1b0827304c6 0x300e10788a49803)) (q (w 0x280a602c0e70be5 0x10a2501c5b90756 0x16e42278a5107a6 0x30260548822980f) (w 0xef2605c3711221 0x17dc4b74c0d87a2 0x215431988d6981f 0x304e31988909823)))) (q (q (q (w 0x1e0260ac63310dd 0x22c3ae4c178c66 0x1f43b64c198102 0x106a60ccc190f9a) (w 0x10ec2e84c1b8746 0x307e0be837c983b 0x14fa601cc031061 0x43c25647578eae)) (q (w 0x308e10789729843 0x6bc3b44c25855a 0x22b2613c8610f96 0x14ea614c84b0c66) (w 0x43c5334c2b8a1e 0x30be21b8418985b 0x30c61eb83d90c55 0x22e4007800b0de1))) (q (q (w 0x3c00587e69867 0x29c0cc4c35909e 0x16fc1154c37822e 0xa7261cc29f0536) (w 0x3c00581ed03d6 0x30d60088c349877 0x30ea4f9c53513e5 0x9741ae4c3b8022)) (q (w 0x2c00786ec987b 0x30fe3e980110fa6 0x2c00780110fd5 0x4741904c4190c6) (w 0x28cc4a14c43843e 0x29c3f549438be2 0x311e2dd829c988b 0x17642ef84071395)))))) (q (q (q (q (q (w 0x31160508c44880f 0xd1a3a2c7450c21 0x312611f82f7062a 0xa72625cb090771) (w 0x1ca2626c245047e 0x16ec5e44c4f839a 0x9744ff835c9793 0x10e4221888a93ff)) (q (w 0x314e2aa85f098a3 0x4a5e9c53317a5 0x3156053809b0142 0x4ac62bc0a70335) (w 0x27245e54c598a66 0x14cc62c81ed08f6 0x87c19049c984c2 0x23c04a89969797))) (q (q (w 0x17e43be4997825a 0x1741ae4c5b8f02 0x16dc2a94c5d832e 0x65c5e3835a98bf) (w 0x31861d1882c978f 0x28425e3cc5d178d 0x27540aa4c5d80be 0x103403949d582ba)) (q (w 0x21aa631c17b02fe 0x27e44e34c658be6 0x250a633c00d0a5e 0x31a60068009127a) (w 0x4c2635c5bb080d 0xa82636c4b9153a 0x85c5d24c6f8446 0x116c230839c98e3)))) (q (q (q (w 0xa401782a088b7 0x2f4463ac64d18e7 0x1f5a63bc31f0636 0x6401b4c798c62) (w 0x10dc29e40198796 0xa8402e826498f7 0x91411f81fb189a 0xf2c00d803684cb)) (q (w 0x10e405d853f0836 0x162c2db85d898fb 0x320631a87d698ff 0x1f6a641c4590a89) (w 0x118c1ce47db9902 0x2b062928ac09903 0xa32642c5930af5 0x18cc3ef46fd8dfa))) (q (q (w 0x19342124c878f92 0x16e42ef44238846 0x206e40d881c884b 0x2fc240ec3d90b41) (w 0x1e4a451c8a3098a 0x22aa644c4c50992 0x1e76644879d098e 0x322e44984cf0f21)) (q (w 0x29042a483d916e5 0x227a520c5290a9a 0x21fa3cec79d1916 0x31a5b9c78f098e) (w 0xfb427d4c8d87c2 0xf4c1dd44fb8a2a 0x131c3cc4c8f896e 0x17414e4c91914e))))) (q (q (q (q (w 0xc6c07282e89927 0xf6c02442e9863e 0x324e64982a0992b 0x25761c98a7512b9) (w 0x325e12482430541 0x101a603c393180d 0xf4c3164c998b2e 0xb641ad4c9b896e)) (q (w 0x154c10c8c3a993b 0x9845e84c9f8aba 0x193a650c35b06ba 0x141427e4ca38b7e) (w 0x329e1ea8048994b 0x24e43ae81c50fa1 0x32a620181809273 0xe72655c05b00e9))) (q (q (w 0x145c4a446058c0a 0x32be50f854c995b 0x14fa658c0f502bd 0xd046584cb3886e) (w 0x136450b4cb1964e 0x285e02d8b7a89b3 0x237a2dac5610b69 0x16dc56948df8a56)) (q (w 0x24fe299893e95a7 0x309a50ac5311429 0x14d460449399272 0x30266448c8a96f7) (w 0x2b4200cc2310031 0x14cc4a742318a62 0x26962db89a4929f 0x2d12568c52f1751)))) (q (q (q (w 0x14c45df4b458a6a 0x1e9600887a49753 0x2eea5dfc52f17f9 0x45c6274bbb8b7e) (w 0x309e297898a97fb 0x2f9a27dc52309f5 0x4bc5e54be78b7a 0x313e26f8c9a9797)) (q (w 0x1cf255dc9af1575 0x131c564455b8ab6 0x2b262e08baa8e7b 0x29025d5c5bd17d5) (w 0x19546414a418abe 0x2e260de8b8897d7 0x32c2641c1fb1931 0xe4c4084c89840a))) (q (q (w 0x16b62ac85ac9023 0x2fa25bfc55516fd 0x14b46004be98a5a 0x4d400481389803) (w 0x4e61018bc8826b 0x20425e4c6511905 0x70c5ca48118a5a 0x28862988a20972b)) (q (w 0x23632f86810119 0x17c2340c84f1869 0x2bda61aca330c12 0x325c61d4af78052) (w 0xcc2b98bb69907 0x224421c87808ae7 0x1d6c21c87b09917 0x1dc10482a09937))))))) (q (q (q (q (q (q (w 0x157c2b085d89963 0x22441d188c88bb3 0x6de0db87ac996b 0x2c262bd8b090b41) (w 0x2372478c39f11e1 0x193a65bc8c90b06 0x4640ca4cb98a5e 0x162639585889977)) (q (w 0x280a395c5750be1 0xc1c3134a038152 0x1dc421d8880997b 0x170405589de997f) (w 0x330e0088bde9983 0x2c00780110e5d 0x312c2bf4cc5917a 0x81c2f685029897))) (q (q (w 0x332620089ca998f 0x250a665c1210639 0x8742a9494385be 0x333616f8b1b186a) (w 0x2302667c51f143d 0x334645e88b90bf2 0x1cbc4b185f91865 0x3344005800f0022)) (q (w 0x248649080ba99a3 0x2c007801103e1 0xb4c3d24cd38aba 0x335e00881ea99ab) (w 0x1a9436b4cd9801e 0x26762e0899c8daf 0x199a54ec4791539 0x12c266dc16302c2)))) (q (q (q (w 0x24a43764cdd8e1a 0xb1414f4cdf9372 0xde466a4ce18b76 0xd5a671c36106ba) (w 0xd621abc37705a6 0xbc18e4ce585be 0xc72673c2df1636 0x86e017821b19aa)) (q (w 0x12e425e83d11431 0x33a608e815a87a3 0xc7a675c3a30961 0x18b2676c02b0052) (w 0x4ca677c3d907ae 0x181a678c4db09de 0x1d72303c2df05a6 0x88418d4cf3855e))) (q (q (w 0x32962368ca499eb 0xc7418f821d19a9 0x33e61d187cc99ef 0x18b200ec3a30039) (w 0x4144854aa7954e 0x334a485c32d0992 0x293267dc339067a 0x14b41dc4b4f969e)) (q (w 0x1845084cfd8a56 0x129c0958be499ff 0x3c008878697cb 0x1e563ca800b0f2a) (w 0x8dc1e584c11221 0x240c29e83fb04da 0x2e405d8385070e 0x1a5c34186db0e2e))))) (q (q (q (q (w 0x2c39a42378d3a 0x9b64588011001e 0xfee19d8215063d 0x2446008800b03d9) (w 0xc8418e82ff047e 0x3c00587f09a03 0xe72681c8850022 0x4043c84d0588ba)) (q (w 0x40c4174791821e 0x1dc23c8c7910f12 0xa2a683c1a70356 0x83c4da49919322) (w 0x20fc10788c69a13 0x109622b84249a17 0x11e452f83d109f9 0xf7446f4d0d8a56))) (q (q (w 0xf5c46f4d0f87a6 0xfbc6474d11879e 0x17cc2b780e503de 0x127c4e78a9d11be) (w 0x2844687839d16b6 0x14ac27e8a5f1a1a 0x22c4844c8f88f2 0xaac1c24d0f98f6)) (q (w 0x3456045841c9a27 0x43c1884d178746 0xa240288bd89a33 0x18c44564d1b851a) (w 0x17dc51e4d1d914e 0x1c8c30789410ad2 0x29322b4c8f90cd6 0x652307c9430c32)))) (q (q (q (w 0x192c391c1970052 0x347e1568384947b 0x348619481a90705 0x348e1708c050639) (w 0x31fa602cbd11809 0x1f447b4c7f8ca2 0x43c4494d258556 0x349e297852b0fa2)) (q (w 0x18b2362c6c50e7d 0x290627786291482 0x34a62b1855f0c49 0x238e50388e310d1) (w 0xa72503c2450595 0x17ca1acc359062a 0x27ec56b4d2b85be 0x39425c49fb8652))) (q (q (w 0x34b62aa826295af 0x6024a6c1cf1299 0x85c1504d2f8a0a 0x212631988489a63) (w 0x1b9a44ec62f1139 0xccc57d4d338a0e 0x2b6e1b68ada95f7 0x65204dc09b032d)) (q (w 0x25c49e4bc7978e 0x228269acc930542 0xb8c59a4d378c62 0x146028825a966b) (w 0x34e628585070de5 0x14614480510519 0x34ca546c4cd1519 0x3dc2404d338a16)))))) (q (q (q (q (q (w 0x15ec64b8b089a77 0x34fe13083609a7b 0x26ec2e7863f0a79 0x350637189570dc2) (w 0x56204cc0991045 0x21244504d43823a 0x34de69b88989093 0x312a4d8c0911361)) (q (w 0x2ac4f04c4b97ee 0x2e4e0498b9293c3 0x18a26a2c58b0c4d 0x8646424d4789de) (w 0x177c2b78428990b 0x11542a64d4988a6 0x11dc27e4d4b8a4e 0x152428e845a9a9b))) (q (q (w 0x147656f8a750a9a 0xc4a60ec2b91839 0x2b9c22c4d4f8412 0x354603b82a095cf) (w 0x19626a9c4471021 0x2b741ce4d558216 0x29bc22e8463164e 0x111e2238a7494df)) (q (w 0x62a56ec02b176d 0x139c22d4bb78d2e 0x193a6abc5490a96 0xc2c0c64d598b76) (w 0x35560838d548617 0x288a6adca230a99 0x35762a5854d0a3e 0x17fa6afc48b0bfd)))) (q (q (q (w 0x20c3324d618e76 0x1e443e74d63810e 0x359e496828a9acb 0x1346353871109a1) (w 0x17742ef85b31641 0x1c4622e8c808b67 0x2f0418f4b218b66 0x252c36d80fd11fe)) (q (w 0xb5c5564bc1870a 0x324c6398bd09903 0x35a61108bdb0636 0x28b263bcc9318ed) (w 0x8242b54a2d897e 0x163423185de8ad7 0x2bb6576839c8b1b 0xcfc2c884f10c59))) (q (q (w 0xbe417f831a9ad7 0x35be53a85449adb 0x355a6b8ca230a91 0x3d41bd4d5783b2) (w 0xaac040828a9ae7 0x35de43788911aeb 0x233c6bcc63111b9 0x210419583829af7)) (q (w 0xcac41d4d7d90de 0x1b944c983830572 0x7726bfc53b0e42 0x320c2034d818a5e) (w 0xd8c1bb8d7f0bb2 0x320e14f825d0c96 0x2502361c6c305a1 0xa841048c8315ea))))) (q (q (q (q (w 0x2bd629d87210d9e 0x1f2c42e807f16ad 0x14ec39086a115ea 0x320e31d896e95eb) (w 0x18426bfc35b06c6 0x1b6c3a183830c8a 0x35fc167894112da 0x250615082090656)) (q (w 0x25046bfc63110cd 0x14fc3638d189283 0x21bc64587df0656 0xa841048af51282) (w 0x6746bd852d1706 0x13146bd46c7838e 0x1b1e6c086c71283 0x30b434b82cf13cd))) (q (q (w 0x2bd619589e796ae 0x1f641ae825d080d 0x184c15c83630b02 0x192c19583870706) (w 0x23e45c08b570f96 0x1c8438c86e50d42 0x2d5c2c0881e9b07 0x20b43e685df0656)) (q (w 0x10b421c8c5110ba 0x192c2968d830a7e 0x2bd43ef481f80ee 0x1dc40f886f1082) (w 0x2bd6296888e903f 0x1c5c29f8d838872 0x20fc3ee8b570d2e 0x207e03b881f1b0b)))) (q (q (q (w 0xc9419382b103e5 0x8da6c3c383070a 0xdc41b68669056a 0x14f469c8d331b0e) (w 0x2d5c34b87170db6 0x23743ee8d831b13 0x21ec45d880f10da 0x207c26284c3130e)) (q (w 0x67425386c700ee 0x27da363cd81038e 0x27ac145481f8556 0x1b9433889eb870a) (w 0x20b421c853f0e42 0x1f1c155807d0a5a 0x10e43e64d839052 0x1a5c4ab8b570a7e))) (q (q (w 0x29ea6c5c6db0dc6 0x1f2c42e8b570872 0x14b460c8d8b103e 0x1f46c24d839b06) (w 0x302a6c1cd830fba 0x252c21f8325064e 0x10fe0878d8911ee 0x23743ee82ab00fa)) (q (w 0x21ec45d880f10da 0x131426184c1130e 0x129c363874f1b06 0x1b1e6c081c7033a) (w 0x1ec5578af91841 0x1fbc3e686f300f2 0x142c21c844110e2 0x14ec29f85570916))))))))) (q (q (q (q (q (q (q (q (w 0x23e44ab86130c22 0x1b8c6c5869712f6 0xcac1c386db0dbe 0x1fc484853e8883) (w 0x1f2c42e810f0872 0xa945c0852d0882 0x21c629688908883 0xcac08788f700fe)) (q (w 0x110443788410fbe 0x1fc57a4441854a 0x11043ee8d8515f3 0x1f7457c843e8883) (w 0x22ec407886d11ba 0x130c260898710f6 0x1b1c1528441098a 0x36040e3819d094e))) (q (q (w 0x338c12e8cd4887f 0xc7c1fd821f0ffa 0x26e40c680fd063a 0x94c10482868883) (w 0xd8c07e835d063e 0x19c43508385031a 0x18ec30642878dca 0x197a363c5df0b02)) (q (w 0x338c34987f910ea 0x12c13083fb02ca 0x110407e810d0212 0x59c1a5818b031a) (w 0x338c13087f08ff3 0x221463b8215043e 0x1a5c38b853f0872 0x1fe629689b90ff2)))) (q (q (q (w 0x14fc21686c718a1 0xa1c390874b0a76 0x192c3fc874f0556 0x1ff663c86c78a5a) (w 0x9843f8807f19bd 0x1d3c150829f043e 0x14b43fe80771832 0xa1a3fecd7f1372)) (q (w 0x1c843a788758556 0x10e403f853f0ff2 0x21b43ee852d111e 0x87c63b47f98ffa) (w 0x324c10a8ce28ffb 0x1ff44b18af984c2 0x14b46454c0b9182 0x361614387210a7e))) (q (q (w 0x302c3a7807d0556 0x26e43fc886f0fbe 0x9841ab8d028ff3 0x222c3f882bf0586) (w 0x292c29f84390a5a 0x1fc21abc9291372 0x337c220807f0a5a 0x110649489b91356)) (q (w 0x98407e8a910545 0x1f2c3f5823d07f6 0xddc13c83851882 0x1b94350844106c6) (w 0xa944dc83570e42 0x1dc4a543579252 0x8f41fd82a301fa 0x9844d58ce306c6))))) (q (q (q (q (w 0xb241388ce28883 0x2c6c317888c9523 0x14b44428a91047a 0xa1c390853f0872) (w 0x302e3a782a500fa 0x2a4411e89a70635 0x1fe41ab8c0b0fa6 0x1f7c03e8d848fa7)) (q (w 0xd5c3a782a50fa6 0x18bc43547d38ff2 0x2a4411e8b1b10d7 0xd5c3e9886310de) (w 0x98467143578ff2 0x1ff463b872f042a 0x12a4321894a8fa7 0x223c21c853d0836))) (q (q (w 0xa1c37f87210a5a 0x1f4c3a782ab00fa 0x13143ee864b1146 0x24a4220872e8fa7) (w 0x15f23fcc2a51372 0x306c20d88c7073e 0x223c124823d0872 0xa1c37f852d1522)) (q (w 0xa943fc874f00fa 0x21b446e87dd0fa6 0x26e41ab84c51146 0x6746c081c7087e) (w 0x191429d47f98c96 0x1c5c322c6110706 0x1a6c34b88f90db6 0x1b6c3a186449147)))) (q (q (q (w 0x1916366896d12ae 0x302e5ab8cb11a31 0x2dc44b785fb05a1 0xd6c00283630d82) (w 0x13c00f82cf01b2 0x2d5c5578d19061e 0x1914297875d021e 0xd2c3b2832b1146)) (q (w 0x1e043af876b033a 0x4a002c4c50ed2 0x1b063ba87fd15f2 0x18bc07e89270ef9) (w 0x1ff639086a1031a 0x2c6c3bec62f0ef9 0x4c5cb835a924f 0x338c13b821b19aa))) (q (q (w 0x17742ef89270486 0x14fc21684370ef6 0x30643ba864b0ffa 0x1b043b1852d0eda) (w 0x1104009421b8eba 0xa944dc87751252 0x2a4411e89268883 0x1d740ee821b0882)) (q (w 0x26e43b48775033a 0xc7416f877c8883 0x131400284410322 0x6463fc87810efe) (w 0xd1a360c97f1a31 0x1dfa3b1c245139a 0x10fe21f8005800a 0xa7415080ab03d9)))))) (q (q (q (q (q (w 0x22e23fcc9b3165a 0x2dc46698bdf18d2 0xde414a89279a02 0x87c1ad836106c6) (w 0xc8c4d987f9062a 0x340c21c89008ff3 0xa7451f825d19a2 0xa54130892695f3)) (q (w 0xd6c1b0836306f2 0x1fe457c8315043e 0xafc46947f98646 0x249e5968a3f1866) (w 0x249c18a829106c1 0x255c3088a4b0bf2 0xe1c36f86e311f2 0x6743fc8323054a))) (q (q (w 0x255c58886108523 0xe1c36f86e311f2 0x674148874f0556 0xd62148c1dd0646) (w 0xc5661d825d06f2 0x2c00781eb0641 0x1b8a1acccd50022 0xafc1c388d71722)) (q (w 0x23041918315054a 0x10b454885de862b 0x292c29f858111ae 0x1b8c47c89570c26) (w 0x1d3c15583870dbe 0xa444608359062a 0xc8c325819d098a 0x9d40c1429183ba)))) (q (q (q (w 0x17e61bc8ce3062b 0x77414888bd198a 0x218c2fc8c408ff3 0x24023fcc1dd0ff2) (w 0x13144a1843919a2 0xc8c6628cd31a06 0x131421c888e90c7 0x1fe2493c53b0a7a)) (q (w 0xcec0a581470a5e 0x1fe60c8843f066e 0xd6429785f903b9 0xcec19b87f90eea) (w 0x6440a3814b087e 0xd6604889828323 0x2abc29d816f0705 0x25b433789570db6))) (q (q (w 0x18bc41e443f8d9a 0x2a46296882c8ff3 0x1eea57cc32b1701 0xa945c48b118c62) (w 0x19144518b811816 0x2be454b87a1098a 0x1fec1b04af9898a 0x177c46b47fb86b6)) (q (w 0xe1c2c085c9054a 0x10b447c86db0c26 0x624545869b0d2e 0x12bc20a853e8b93) (w 0x1a5c4bd895716ae 0x35f444886db0dc6 0xb3c1ad83630a5a 0xcac087843f061e))))) (q (q (q (q (w 0x2be442087c30fbe 0x74c6bd8af9898a 0x2cb60ce8191039a 0x19925b8cd7f10dd) (w 0x62c086810902c6 0x20b40458b91831a 0x1c840f986a10a5a 0x14ec15482a7065e)) (q (w 0x1ea42878b89152e 0x131441987e11056 0x197c3498164972f 0x20c63bc0d918d3) (w 0x6243d787a3041a 0x2a5c68c830f031a 0xcac08788a30c8a 0x2a5a3d7c4c5172e))) (q (q (w 0x1ebc3e387a10656 0x22c47b4b97898a 0x14b41758891173e 0x83416786650ff6) (w 0x3464187816302c2 0xcac087843f0b92 0x210440987c30fbe 0x13145cb887d117e)) (q (w 0x358a106c64b0696 0x1a845ab8aaf02c2 0x14ec1928721173e 0x17262878b89152e) (w 0x2bd65ab808b15e9 0xfdc323862f0bf9 0x2e7c33486e70e7e 0x29a41538327064a)))) (q (q (q (w 0x1b6c38b83850a7a 0x2bd434c86970ea6 0xdcc2e484c30982 0x1f0441f87dd0a1e) (w 0x21ec45d880f11ba 0x2dc4596874f041a 0x6440e681d3033a 0xaf466a83608b93)) (q (w 0x244151829f042a 0x1ee438f85fd84c2 0x2c6c64986f08e7f 0x1bc404889fe8f73) (w 0x21ee3fd82df1866 0xc1c2a98a4d0de1 0xb4c1b0835b04c2 0x1ee410a822110f6))) (q (q (w 0x1cfc5c482a50c5e 0x258a39fc9291372 0x131439f88c10bfa 0x1cba39fc9291372) (w 0x24a439f88bd0bfa 0x18bc3df45fd9372 0x1ee63fd873f85be 0x1efe0c6892d051d)) (q (w 0xd8410480fd04a6 0x1cfc43dc31b063a 0x1d3c29687b10116 0x274239fc5fd0f42) (w 0xe2c2f9880b116e 0x20c043816108da 0xc1c0c68189095a 0xc743fd835b01fa))))))) (q (q (q (q (q (q (w 0x22f616f88cc8107 0x18c445e80830fad 0x1c5c350897b0c5e 0xaa4153832f0e42) (w 0x143c5c48a970a76 0x13142fe874f0e7e 0x1cfe2368d2a8107 0x22f6140827706b9)) (q (w 0x24b646d863511a1 0xe845468433133d 0x274616f892c933f 0x14b4448808b10f6) (w 0x20c3ef85fd0e9e 0x17f631788d88107 0x74c0e680831af5 0x11b46324b2d833a))) (q (q (w 0x3f418384ad0c5e 0x21bc18e87fb06b6 0x319416f886a98cb 0x131429d871712f6) (w 0x21b443787ad0a1e 0x6742e48c65965a 0x302a2e4c19103a6 0x2e5c3d487a70ec6)) (q (w 0x1e8445186450696 0x191619184c5152e 0x191419b8a970f71 0x19165b884c50646) (w 0xb3c3d3c9cd0ff5 0xc8c087843f061e 0x10fe3e1886f098a 0x210419b89d10ff5)))) (q (q (q (w 0x10fe32287df087e 0x2bd43b18c0b1035 0x191619184a7107e 0xcdc2fe82df0ff5) (w 0x1b6c34b896d0c8a 0x1f043ee8a69152e 0xc8c21f886d11ba 0x6440e981cd0b92)) (q (w 0x2ac1504191833a 0x191603e89b48b93 0x34723b1c8ed0315 0x165c41d41918322) (w 0x1a5438247b99746 0x1a5606d846f02ca 0x206e3b284391521 0x27463b282b90f71))) (q (q (w 0xe261c4838b0961 0x79c1c5c1e30625 0x197c168838a9523 0x840b286930d62) (w 0xe24257804f01b6 0xc945ab8aaf1842 0x25ec1c18839021e 0x1c8438b86e50d9e)) (q (w 0xe121c5c34b0a76 0x206c4e887b91a82 0xa14150874e8cbf 0x1a4e15280770412) (w 0x1ac60f380d90d85 0x1b0e3a78c9704d9 0x1afc380844500fa 0x15642d6841507ee))))) (q (q (q (q (w 0x1d4c4ab86470a7a 0x1a4c1c286dd0dc6 0xc94358831303c6 0x13c03b834b064e) (w 0x78c63b44458042 0x842228d19061e 0x25b44bd83890962 0xd2c0278695021e)) (q (w 0x16942ee877a888b 0xa9421680b70b8e 0x1d441c2853d0c8e 0x2abc22286db0e2e) (w 0x18b42fb865f16ae 0x12fc26184c10c52 0x18bc318864b0716 0x14b4044876c8717))) (q (q (w 0x2dc189876b0d62 0xe0c29f8693064a 0x1b943678717070a 0x43c610870f12f6) (w 0x14b460c4089809e 0x12fc31686c3088b 0x1dc02786950112 0xe2c2838b57155e)) (q (w 0x20e4317864b0696 0x361c3bc40898c62 0x23d4381846f0006 0x142c28383bf1a66) (w 0x14ec61084af0a7e 0xe457810f0712 0x9ac2e383f70b61 0x1de2135c6470a7a)))) (q (q (q (w 0x2a44334438b8562 0x17dc1358d390716 0x12fc26184c10c52 0x8cc19288af0006) (w 0x1c5c1c483850706 0x1d4c33587090db6 0x22434c869b0d2e 0x18c43178839021e)) (q (w 0xd6c1b1837706f2 0xa1c5c1670c96 0x3622001c62f0c62 0x22bc3bc88cb0886) (w 0x12fc261862d0b2e 0xe140f186930006 0x1b6c38b83130712 0x1a6c34b866b0e12))) (q (q (w 0x22408786310c96 0xb3c32589b70f4a 0x1114155894a8007 0xd7412e874f0ef2) (w 0x59c087800306f2 0x18c41c588390c62 0x13a424085008007 0xb640c18629142e)) (q (w 0xddc07a82db05fa 0x3142044c64b0402 0x165c2e6877b0a5a 0xdfc25f862d0b02) (w 0x1c5c187853d0a76 0x1a7434b866b1376 0x222217ec64b0d36 0xfde3bc807f0a5a)))))) (q (q (q (q (q (w 0x20e408782fd16ad 0xaac6b38b5685fb 0x9743a787791072 0x94c1fb82fd0f4a) (w 0xd8c321864106ba 0x129c31880890006 0xe2c167864b136e 0xe2e0558c6e8113)) (q (w 0x71c0e9819d0111 0xad41c3446f8322 0x71c2378c788b4b 0x43c5438aae88df) (w 0x1b6c08786728b5b 0xd8c1bc83831746 0x1e941cd80728b63 0xd740c1827500b2))) (q (q (w 0x31da039c2cf0b62 0xe2400f8aaf009e 0x25b44bd8b571a32 0x79c36d810f0d2e) (w 0xde42d883831746 0xd2c039835b06c6 0xd7200fc167033a 0x7c61f8379062a)) (q (w 0xc8c1a083430296 0x74c0e3819108de 0xc5636b8374803f 0x18b42c08c1d1341) (w 0x1c5c60d853f097e 0x1a7434b89bb0df6 0x2244645807f16ae 0x644325819d0a5a)))) (q (q (q (w 0x71c3ef81d30f02 0xd6a1bac01f1082 0x52c039881506f2 0xdd419183410686) (w 0x6440ce801f0fbe 0x335200fc1c703a6 0x53418f82430bf2 0x26dc31486270292)) (q (w 0x2a039c64b067e 0x60a0a5ca8f0bf2 0x252a0a6c35d00b2 0xa743a78821088a) (w 0x9242cb831f01fa 0xde41aa8cd50486 0x52c0f7814d06c6 0x181c5bb80f70c5a))) (q (q (w 0x67416f82d300e6 0x192c4db81d3038e 0x7b2039c33f1372 0x4743168243001e) (w 0xc6c1bb83790292 0x1cc1b0835b063a 0xcfc4dc864b136e 0x269a039c01f0322)) (q (w 0x90c316414b838e 0xddc1bc8149187e 0x52c1ad831d0636 0xcfc0e3864b00e6) (w 0x252a00fc191003e 0x18bc466407380fa 0x1564135414b8c62 0x1ee4203414d8c8e))))) (q (q (q (q (w 0xdd615282ad1076 0x18b21cdc3a313e1 0x14ec63d84bf1342 0x12fc55944458c96) (w 0x180c59f862908da 0x1a4c551446f8c96 0x12fc29d89930e42 0x171e4ff874e8b63)) (q (w 0x28ba2fcc0770116 0x9aa323c69d06fe 0x10cc21784c10ab6 0x1c5c1c2853d0a76) (w 0x1a6434b87530db6 0x18a42fb814c84d7 0x14ec25f84c30982 0x1b6c38b8389070a))) (q (q (w 0x1a6c34b87530e12 0x22220a6c64b0d32 0x27fc3a7855b8116 0x184131465f80ee) (w 0xdf43d2835d192e 0x18b42f585010cbe 0x14b432589b70c52 0x2d5c2d880770ff6)) (q (w 0x18c45888373029a 0x43c23787fb059e 0x143c58845b18296 0x64400f819d0b62) (w 0x19ce0a6818c8cbf 0x2c4232fc65f1701 0xc3c4b686db14d2 0x2e0434cc2cf021e)))) (q (q (q (w 0x197c19183410ff6 0x197e00f8191033a 0x31e235fc5990c59 0x197c00f8d81039a) (w 0x30b42fc88708cbf 0x299c3238b568d87 0x31c2323c10f0116 0x98440a89630582)) (q (w 0xb8c323882504ba 0x2344129863511b6 0x1b5e167836306ba 0x111463d820f0575) (w 0x1a5c33587170626 0x2d5c4a586bd0d36 0x22fc13385f90d46 0x258a15dc10f1026))) (q (q (w 0x18d446d82e318e2 0x111613082c111a2 0x1a5c2cb8717154d 0x22c6878b5711ae) (w 0xdf41ae84450e9e 0xc9c19282bb102a 0x1fec16786d713fa 0xaee05a810f0c96)) (q (w 0x224415d846f1259 0x29ca15dc10f0a5a 0xe861d084c30866 0x1d3c0458b9f1295) (w 0xdf41ae84450d47 0xc940f98267102a 0xb3c36b89fd064e 0x43c40988bf0ff6)))))))) (q (q (q (q (q (q (q (w 0xb3c19385ac84cf 0xdbc0b7835b03e6 0xb6c496416f86c6 0x297400a8cda888b) (w 0x2ee4236847f03e2 0x234431a88db167e 0x1a8c409887d04c2 0xd6c1838629097e)) (q (w 0xbac0b7844506c2 0xe8437386f304ce 0x1424286852d1122 0x22fc43e864b0576) (w 0x5be08787c31026 0x1fec40a82cf0d85 0x5bc19183410686 0x21040ce818503ba))) (q (q (w 0x99e0c8801f0cbe 0x197c133852f0fbd 0xc740a48b2e84cf 0xcfc32582df0ff6) (w 0x7bc01c8ce8888b 0x192c31486070946 0x18a2251c33f1372 0xd6c18e83070292)) (q (w 0x197e19f864b0ff6 0x1a8e1048055051d 0x18c431784451199 0xb1e1638b208d7b) (w 0x99c35e84451259 0x2d5a00fc191003e 0x10e403f853d120e 0x99e2fc8c408323)))) (q (q (q (w 0xa8a00fc01f16e1 0x19ac6a744458156 0x1ce15580728bf3 0x1a6a00fc01f1a39) (w 0x1dc5ab45f98bf2 0x1b76262853a8daf 0x14ec380c4c50efd 0x326c5b24703924e)) (q (w 0x322c5b247518f82 0x1c0c3a8850f11ba 0x1d4e15284068ea3 0x31443b684370ef5) (w 0x1bc631786f08f73 0x14ec22184c511a9 0x186c59248f58a7a 0x26865ab8838920f))) (q (q (w 0xa2c35c86310cde 0x9743a7807d0556 0x164c2be49d184a6 0xc32082fc93e3) (w 0x192c4db82cf0f4a 0x223217ec63107ee 0xb6c41e852d0322 0x14144e8862f05fa)) (q (w 0x20f6318877885fb 0x64443842fd85fa 0x2dc417e88410f02 0x5dc1ae8505033a) (w 0x24320c8c01f03ba 0x237408784c50656 0x249a438c86f1082 0x1a844d0488d8a5a))))) (q (q (q (q (w 0x18c41fb888d0e42 0x1414167819110e2 0x644002819d003e 0x9846988734800b) (w 0x2f343d2835d0582 0xdcc339807713fe 0x26dc16d82e31622 0x233408786310c96)) (q (w 0x19ca0c8c62f0c62 0x141458883730ab6 0x1d3c08786310a5a 0x18c443385050322) (w 0x67431888390323 0xfde00f800503a6 0xaee43782bb1081 0x74c282819d07ee))) (q (q (w 0x1d3a1fbc01f000a 0x2dc41a587af15f2 0xfdc4388d7b0ab7 0x14140ce800503a6) (w 0x1f7a002c2cf003e 0x1600283f798f2 0x21aa339c17706b5 0x1dc33182a51326)) (q (w 0x14ec39086a116ae 0xaec3fc8505033a 0x12fc24c81530a42 0x192c0ce8b3f0c52) (w 0xd8c27a81dd0a0a 0x1fec100835b148e 0x7c29780050ce6 0xaee2ad85fc82a7)))) (q (q (q (w 0x237457c820d0e9d 0x6740a98b710576 0x8041ad8a470be6 0x1433984f50ff6) (w 0x17cc3ed801f0a5e 0x1fec1ad8201148e 0x14bc002867309ea 0x17744104005803e)) (q (w 0x1dd43d2825d04ee 0xe1c21682a5016e 0x25b44ab86db0a7a 0x43c616830f0d9a) (w 0x5dc1ae8b83059e 0x192c0ce81dd16e2 0xc8c00f852f0a0a 0x2de00283430682))) (q (q (w 0x1a64616826710b9 0x99e5c08153859e 0x99c42086c31029 0xb3c05b81d30a5a) (w 0xd0c1a08323033a 0x19cc3fd40b7800a 0x1400f8341016e 0x14ec03e8700816f)) (q (w 0x1b3415089570e9e 0x43c616830f00ee 0x31ac5c783868577 0x360c390874f0dca) (w 0x20a43b289870a76 0x67425381d30576 0x7c29785050c96 0x312416789c50646)))))) (q (q (q (q (q (w 0xbdc1a3824d048a 0x35ea126c005016e 0x14bc0ce824d087e 0x1e9a05bc0b7000a) (w 0x2dc1fb424d8ce6 0x7c2978005049a 0x2de24f8606800b 0x18c403e887510cd)) (q (w 0xaee29d87210436 0x9c412e874f125a 0x52418f824319aa 0x2fc43148627097e) (w 0x192c0ce860b067e 0xb7416f852f0a0a 0xd740e98005016e 0x1dfa05bc01f02ee))) (q (q (w 0x1d3c15d84c50fa6 0xd5a15dc27104ba 0x4c39782f7898a 0x1c0a2adc9291356) (w 0xaac14387210a5a 0x181e262877f00fa 0x14bc0ce83570881 0x21b21abc1d3000a)) (q (w 0x14141ab84c50c0e 0x5dc0e9855b0e9e 0x67400f852f000a 0x1e0417b88dc86af) (w 0x14bc0ce835705ef 0x17f21abc1d3000a 0x316c48e444185be 0x110426282910a76)))) (q (q (q (w 0xb4c2978505033a 0x51c191801f03a6 0x2dc16f83570676 0x11066bf800505ba) (w 0x21bc3c0829111b9 0xd5c0a3833b0882 0xb7429781d3016e 0x1205bc00505a6)) (q (w 0x1416f892d0d7a 0x6746324291816e 0x14bc05b81dd000a 0x17f446e43578522) (w 0x6741ab843f887e 0x14bc05b800505be 0x197c63240b78522 0x2dc339824d03ba))) (q (q (w 0x1400f852f033a 0x14bc4d38004816f 0x1af45964291816e 0xa44339824d03ba) (w 0x1405b87df0f96 0x1668e801f0a5e 0x7e194810513f9 0x2de12e82bd053d)) (q (w 0x9363258cef1919 0x1e22148c10513f5 0x1e321abc9e91716 0x1e12220c9e91412) (w 0x156e2538791020a 0x40c303c08b0319 0x198e00789108cbf 0x20ea339c64b1a51))))) (q (q (q (q (w 0xdbc0f946bd855a 0xa1c19189bc8d87 0x234a380c2ab0dca 0x264429e472f8c6a) (w 0xaac04089dc8f4f 0x1dfc19587648f5f 0x1f6e2c08b328fa7 0x14fa3fcc2ad1549)) (q (w 0x26ec4ab85d1145a 0x10dc1c286e10dc6 0x7ac18d486b855a 0x21d6005800f10e3) (w 0x1243dc08b10f5 0x2db463d40058c9a 0x14ac69b488d886e 0x2232002c005119b))) (q (q (w 0x2c8444d490d855a 0x238c3d34911855a 0x235a3d3c74f0f72 0x24aa3dec7bd06e6) (w 0x2bf248ecc7b12b2 0x198c1b0492786ee 0xc2c14649598f4a 0x1b9433886a1137a)) (q (w 0xf04268430b8556 0x14fc1f9850709a3 0x1c8420c841b0a7a 0xfce21c830b0dfe) (w 0x2e7a492c9250f4d 0x10bc37449918dce 0x14f40b081630216 0x1a5c4ab818b031a)))) (q (q (q (w 0x1b6c37184cb099a 0x22c534850f152e 0x1f3c44f87490f66 0x217c43f882f1142) (w 0x132e43988950fe6 0x13363db87a31321 0x1d2621c830b1719 0x1ace1c386b30db5)) (q (w 0x1e8e28685090de5 0xda43dbc10f00e5 0x20c43b8884b0f9f 0xd3c5174991915a) (w 0x1f3c44849a18d3a 0x1f3e41688470eda 0x43c21c83a11b11 0x21343b3885b134f))) (q (q (w 0x274641387e5108a 0x1e046bb834f00e5 0x2d5c34e86330d6e 0x27a60c28c19021e) (w 0x27a4504c6331081 0x264460c87cf13a2 0x306a3e7c849030a 0x2bca37ec20f0dfa)) (q (w 0x18c434b814d0db6 0x22c2878373031a 0x1f2442d87ab021e 0x23424c8c827108e) (w 0x27a631989d18c72 0x2642476c8ed14d1 0xd34323499193d2 0x3742f3434d869e))))))) (q (q (q (q (q (q (w 0x1c243088c2101bb 0x1a6c15382a911f2 0xcac5ab88f7185a 0x211c42c808b098a) (w 0x305442145e7821e 0x216c3188852945b 0x8bc3694005800a 0xe1c146836b06de)) (q (w 0x28be35c86e3070a 0x2f04543c08b1825 0x320440a4a9186ce 0x27a40024aa38b2e) (w 0x2a9612482c8800b 0x277436d8353176d 0x1a845c84353870a 0x2426484853a954f))) (q (q (w 0x2a9e29d8aa70e41 0x2684579c3510315 0x2bd631988dc9343 0xc7a33bc6770cf9) (w 0xa341c382090646 0x1b4e41986d28cfb 0xaac57cc1b11781 0x180c40a4afd80fa)) (q (w 0x18a42068b26965b 0x192c493817f02f6 0x249e07a834106ee 0x2222597c6431905) (w 0x1fea599c8910c62 0xc8c23785b10322 0x143c08781b10c9a 0x11be2968b328323)))) (q (q (q (w 0xd722d8c2df1139 0x20c467425f84be 0xbea44ec64d1132 0xbee0ae8155093a) (w 0x338c03682710185 0xe45478ced0016 0x33bc2d9449d9662 0x141428c8b1d124a)) (q (w 0xd7413a82710302 0x1934493800b06f2 0x258a2d9c64b136e 0x7843758955134e) (w 0x6c400989830db2 0x1b66087884083c3 0x1934471894b0006 0x1d3c04581b1030a))) (q (q (w 0x252c04486d88007 0x101c27882a5163a 0x193400185970c5a 0x26dc3a7808b030a) (w 0xe0d881fb0c96 0x191c42082fd0111 0xd6c1ae82cf04a6 0x614326800306c6)) (q (w 0x104c3a7808b0b66 0x192c4db89270362 0x13444814089800a 0xfcc45044d18836) (w 0x21cc44a876f105e 0x5ea1f9c08b0362 0x1bae1bc835d04ea 0x4463183630005))))) (q (q (q (q (w 0x78407889270dd6 0xfcc32589b70116 0x269e09e874f0c16 0x210212fc37904bd) (w 0x164323818105fa 0xd6c1ae82cf04a6 0x97c007800306c6 0xfcc04489a7124e)) (q (w 0x1934325860b136e 0x1d3c0d88005027a 0x2492001c18508de 0x6042828b1d15fe) (w 0x22f41ae827504e2 0x1934325820306f2 0x20fc3db877e8113 0xcac45142fd8362))) (q (q (w 0x360c3b2878116ae 0x1ede0d88185098a 0x237417e86430e91 0x6c43db883f0efe) (w 0xc17ecd370116 0x1dd2001c46f0e9e 0x2c3dbc10f1a4a 0x6c43a780891746)) (q (w 0x43c03987749147 0x318c5d1801106c6 0x6c40f080f10112 0x7863a7808b0826) (w 0x97c5d187b7001d 0xd0c1f988a303c2 0x104c0d8813d0c16 0x2734191874f0116)))) (q (q (q (w 0x1d3c002800305fa 0x33bc066400388de 0xd740c08271163a 0xe4005837900da) (w 0x1cd20f0c64b136e 0xfce4b182fd8c62 0x1ede375825f01e2 0x192c4db81e112b2)) (q (w 0x192c4db89269147 0x164c2cb88c4924b 0x2566104820f04a2 0xab44ac8a29051d) (w 0x1adc36d89eb054a 0x1a6c34e86970cd6 0x25660d8810f16ae 0xdd6325864d06e9))) (q (q (w 0x277417883710da5 0x6c41ae82530d66 0x15463449a78fc2 0x28a636d86970316) (w 0xdd44d34b6d8212 0x2db24d3c8410c16 0x27744a58385021a 0xd8c1ba8b6d8362)) (q (w 0x25643f0882b134e 0x228c0fd822d0082 0x22c1a5813d124a 0x7843db437582ce) (w 0x192c4db89270fea 0xab464c889a83c3 0x7ec325864d054a 0x1c131835c9057)))))) (q (q (q (q (q (w 0xe140838a289147 0x228c1b189dd1296 0x22c1a581b1002a 0x3c44aa48a38e9e) (w 0x3f46aa81550096 0x1ae4330866f031a 0xc944ee828b06e2 0x6c41ae86b304a6)) (q (w 0x24963f9889510e6 0xe14083810b1451 0x24941b189dd1296 0x8b4020882b1146) (w 0x20bc45081e103f6 0x6c41ba88730fe6 0x59c3a7808b0696 0x2c84616883a820f))) (q (q (w 0x3dc1678271055a 0x1bac1ad835d0d66 0x1934325820306f2 0x17c445c410b8362) (w 0x158c61682cf0c5e 0x334c5d188150016 0x42e04581b10216 0x42c3db89e71745)) (q (w 0x2442085c08b0362 0xd7435980f704e2 0x225c3fa83790dd6 0xc8c4e683430216) (w 0x6c4326864b020e 0x1d12083c74f0116 0x42e1bf86430c7a 0x35463480571a2d)))) (q (q (q (w 0xa3c0c5818d0426 0x1c5c33886a10dee 0x34cc354853b0e42 0x22c0d88b9f1736) (w 0xcbc2fd896e83c3 0x18c4699826a8427 0x203c46e8b9f0c5e 0xe0c19583251176)) (q (w 0x1a5c38486db0712 0x2d5c1d0894b0d36 0x9ae04581b1021e 0x96c3908055123d) (w 0x78469986ad0a76 0x22c0d88b9f1736 0xdfc61641e1854e 0x1b6c1ad89eb059e))) (q (q (w 0x1a7434b83630d6e 0x22c0d88b5704d6 0x34cc086890884b7 0x22c0d88b9f03c2) (w 0x1d3c12d8b8283c3 0x2c745764107820e 0x226c2ef846308ba 0x193432586b3055a)) (q (w 0x41c69b425b8362 0xe23780050006 0x335412f86f112c5 0x182c5f881b10b66) (w 0xb7c19f89b90c96 0x1d7c5828012820f 0x31f406a810d0ed6 0x19bc33c818b031a))))) (q (q (q (q (w 0x1ae436886d50d0a 0x1bfc39082f1066a 0xa1c35989dd0516 0xdd6184808b0362) (w 0xdd41528bc91041 0x94c083822d151e 0x104c09e864d06ba 0x21ec4dc860b0116)) (q (w 0x41e0d8874f067e 0x1dec5b685970ea5 0x21ac66a876b0ebe 0x41c1b1837915fa) (w 0x59c045834b0c9a 0x21ec325860b17e2 0x41e0d8874f067e 0x240c0f983c11a65))) (q (q (w 0xdb4116841b0a7a 0xdc466a86ff0e42 0x22421c870115fa 0x22543f9876f1142) (w 0x2fc4045810710e6 0x1d3c43d864b0c16 0x41e209833f0362 0x128c05981510185)) (q (w 0x1b4375825f04e2 0x2fc424e8ce319aa 0x546325833f0c16 0x12c02b8d170ddd) (w 0x35407e816519ee 0x1b440c5818d0d22 0x1ae417883350cde 0x277414586b30dfe)))) (q (q (q (w 0x22c1a581b1050e 0x12e3258bf10612 0x1c54251859716f1 0x12c15282ad137e) (w 0x4f4325835d04a6 0x21ec16f89b90c16 0x8b40fd81b1067e 0x22c57c404b8082)) (q (w 0x307c69d850080af 0x33402f8cef163a 0xa940fa80670186 0x26e4598836300ae) (w 0x12740d8887b05be 0x192c19f860b17e2 0x2c720b2c04103f6 0x1740c080c519de))) (q (w 0xd74025895500ce 0x12740a8804102ca 0x2fc44dc887b020e 0x614325860b067e) (w 0x59c3a784130362 0x4b9662 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,304930057332442067561836011380732699615263),(2,123160268906649),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(12,1188999232510689289),(14,465561775529117575319551556915063255744546),(15,26296534923593984359268377),(34,954875282531164297),(37,22747106055364593329861732539665096483729280868383),(40,747805852612901954708832616486),(41,103375628089503363965288518),(43,3732416482445651811172275261399071),(57,19647258389713345988182033),(65,1520413689654244782451234264100963106795171926325772951584),(68,303566102707610022301536468055352055955470),(70,1582191371073917348503010435743750),(76,8523395675534191108231),(77,999895335282401425),(87,4827763193918320733557128191672454),(91,8781492448434943303822),(107,307039356319737415769300418588),(110,4316911943906366947368),(133,309521583406453114062399479840),(154,963870386419859607),(156,77380403125894095123636397),(165,1982589),(166,26218462365962734230803553422813230802520282234902),(169,21742134086613751280197835402949271208282927923231),(183,186345663063685099838889312008449745528694768438345759),(195,1967611635298214628990811881299983),(200,186346119782946761093530109381352056097575473237975069),(219,702614872478982169),(240,3451230433831107143175007117928778748411052616819627829510566401510989852),(245,91819019944070),(246,94018043199622),(247,98416089710726),(248,124804368777350),(250,92918531571846),(251,95117554827398),(252,99515601338502),(259,1982691),(262,2654092241570833822208637923432732830864891936),(264,10847144907794660253702),(265,37783396371375504784531488),(269,1459102640398622390307866674644840410387007337403473199120),(275,819750800968704134),(276,1035923583082487942),(277,1035927981128999046),(280,1040450275608510671),(283,214768032062890090241803503869556212477074084810858510),(294,5050896938772603786163274483089548),(301,781932258306797315597950820305858631769593631630203439979867035394062),(303,102815948316811),(305,95669055742090),(306,1071958978312134825),(307,21742134086614083607506429544354774080328883765279),(309,5030277768370287083861044227334175),(310,98967590600810),(323,71948258538071699694848073926311141390),(328,279800745413397015364444094489),(345,123616834470152191827386402),(349,56093364441817429725978655047904176699947565100154356090863457916858937901087),(355,633900564638788337012349182097),(360,11289920815357093109778),(362,828762948898046099),(370,8966135551548611543186),(371,1089971177462849682),(372,8929061902373466046630),(379,185597374225371677545316682629814329447859217471561760),(381,55617192357313042611093640),(382,80273610948733),(389,1072075721095061590671534202894),(390,1445686270402904102),(394,2515266397298923014271456770277404),(422,1764765249691197754224179316785183),(425,160950341171325654495018606606),(427,1116992773347090489),(428,55012581810496695578968118),(435,85766269542459),(452,188022327369750),(453,8781690624410935222407),(456,14794739153262386675778),(461,108202661326189092844003375),(464,3579060206902842753046),(466,827042477460455760500823244872),(470,8523422700980582056135),(477,69521425955105635693084872),(488,68916963067816319242567830),(505,9799024774),(507,1294366),(509,824254950418882710),(515,9445818464106941120684),(520,584376615431939793531317059724),(529,936862535504150670),(530,9445818460806728515729),(543,2765621837498033052971416495584363423587819552),(544,136349642858551),(546,8781582520427289559175),(547,8412728726838752960665),(548,1085492868750647503),(549,1026937277300465809),(556,1085492869623087313),(557,1026944424327389329),(559,77380144857964065150705872),(565,1080987070167130256),(567,1826894),(570,999917329071677587),(590,4624852434824613520148967608950919),(592,121508719665298),(594,73752592536779443454320793),(613,41210408815073881657731624632528003104),(614,25921649828401215333333694650417274908),(616,2158003660973545644900336477847534169485744897660329066510),(619,5192910949640875522083311016345768),(620,1026944424931434711),(637,123709152665739),(648,133605562745047),(654,633894217187867454869351899281),(681,1884387),(682,16040878255),(685,6715326495140123959319),(692,8539496118570289373311757392994342),(693,1612380482799722566),(697,128106460790951),(707,2271889873848535090615370251567138),(708,2434149150677748454006948261855266),(710,77380144857963513582583953),(717,1117024664621465768),(718,1080992019110232232),(719,5192910949640875495060612398538952),(720,1117024664621220008),(722,11806208971938969419793),(726,26296202859679909463449626),(727,1153045214430691488),(728,7896048737295333826646),(730,15906611372),(739,1071959527262371886),(740,8781582520977380917383),(748,1153054011731779760),(755,337594339379230790282761860818420357136415),(764,1292624905967648790),(766,136355683213432),(767,13724936101522781667380),(770,9187582055974079889589),(771,10551893420373096783894),(772,136355885252788),(775,9482720952853525373111),(802,14508844000472858901004305),(803,14456956925470291855008006375962050591),(812,14351864145614343323654),(813,589328980125787104889837568134),(814,14499438098204019736582),(815,86441406191725022686732313),(816,14315123789751604543522),(817,1026919682631098536),(818,14942159955973048975366),(819,15089733908562725388294),(820,15089887040847405711394),(821,3449143),(822,34155991687204313848217632),(823,3514655),(824,3547439),(825,136904567415000),(827,2203913),(829,3350793),(830,6491118844266153468700924303376398),(831,3350797),(832,837768498281513018),(833,3481873),(834,3514641),(835,3547409),(837,3449113),(838,3514649),(839,3547417),(841,130845172359183),(842,34457485285851971472023562),(843,3383583),(844,3630937594128047933723079474413599),(847,2810177),(848,3547423),(849,11142585547498675355659),(850,14794739135668052885538),(851,14499591248083033849922),(853,999895335282401419),(856,282270278373146871828672757766),(857,465521974451698924828796125198),(859,3481903),(861,1544801200426909752),(862,8855256846250518388783),(863,9445854480807251869865),(864,10588822942266880737311),(865,1000285777286429105597358293021),(866,3055923),(867,802150159618474440937681235452545726326080878001126490643930089136142),(868,1400645325454360590),(871,3547447),(873,3691695670703217920504174458716184),(875,10552181672741024563231),(876,819723307741077527),(878,12987052816778924843040),(882,3547457),(883,14942313105852063088706),(884,2028448957264014187361744988487686),(885,842268248812789908),(886,711649014735487006),(887,1035908187906162790),(888,1089951383434608765),(889,15052993570294320398402),(891,3383631),(893,3481935),(894,255041945181199821217651351566),(896,8782746403266620561577615816794126),(897,871584748658430950584980529184),(899,1117015865104793657),(900,3449175),(902,3514711),(904,1085492868750647441),(905,16309256407),(906,1080944184179867760),(910,3023201),(911,702641815480746012),(913,122056529404039),(914,3481959),(916,8191075032088662122631),(917,9003105614086855344295),(918,47691247242401429464263490322118737945),(919,133057014005867),(921,711635265403674654),(922,80273610948714),(926,3579060207452397232153),(927,1099011912292032595),(928,136355885326525),(930,36574286124867380446691360),(931,3579064710499651502097),(932,16118755626189814193650019795971743758),(934,15101296842),(935,1425454),(936,871584748658485019619367772192),(938,999912927468445835),(939,29319698112943136232964110),(944,1035923583082487945),(945,1445673074652561422),(958,133050571661328),(963,684627416971264024),(968,963870386016215063),(970,810742502202212376),(974,1117015867252736089),(977,123314123386407213708361757),(978,1026919683100868776),(979,4868288388766172730849940407058446),(983,23878683284360327426474001),(988,1080977169931051089),(990,1080949679992610877),(991,14206428078128464511811598),(994,7896026202252887867535),(999,37222724827720343850229472828588294175),(1001,9150404794861318774800),(1005,9445818464103182442577),(1009,549700389471175567732370358326),(1011,837749804301860922),(1013,80273610948672),(1014,1035943925054292115),(1016,927821796849270862),(1018,963869287847886934),(1019,1008886590141939808),(1020,111225344855148633803726895),(1021,102816418250908),(1022,58655978580222543880742335894519939086),(1024,1094477526070575242),(1026,102816284000394),(1028,116011027513491),(1030,34156139261156903793066016),(1032,8781686124661746294989),(1034,98967590600828),(1036,131396874534958),(1037,8228067591177988874294),(1038,1117024664621293736),(1039,96718529974000387191210001),(1040,1080959577744744497),(1041,8523395675534191083655),(1054,9664700432),(1060,14362820694),(1073,2765572828362597223233869361408299230866702353),(1077,42540346640704707389305613639974510624),(1080,6789226075723257692294),(1082,564556275254154755074738684050),(1085,463045192032744510899540459551),(1094,34155991763780352463994912),(1102,185596003967233326430443062538070694255200709986754592),(1118,15906332845),(1126,1826902),(1135,133605160050886),(1136,8264925050529462878257),(1137,1080959577744613423),(1138,12322934001327489499206),(1139,125359158403281),(1140,1157538917245329550),(1141,11142049619144025038865),(1142,10588994084000590200861),(1143,1445673074652561430),(1144,1044962119425318983),(1145,9150621011627119288416),(1146,871584749912597875665628561425),(1147,19647110820264355939139598),(1148,3449209),(1149,299615645461891771489036132384),(1150,1026940026482163865),(1151,3383599),(1152,36574286124865180886564896),(1153,12986944725439260139551),(1154,13872496542763753201752),(1155,616568195052261407795762086094),(1157,4464580488031405129753),(1158,279805884528888647386187292704),(1159,8855148803293056737310),(1161,1445681871819456550),(1162,614090803816416130059611087046),(1163,1094496770007425226),(1164,72241730450702581410390176),(1165,589328375662890811123247399054),(1166,279803768724178326555694850080),(1168,111526358554691710335696904),(1169,11142297321521979711530),(1172,828762948495417479),(1173,11806425149669892284448),(1174,1982588),(1175,1540347084392824919),(1176,122060556329099),(1177,141302009815179),(1178,9482666894264565645481),(1179,11142315338119512449038),(1180,123155906691105),(1181,9482671416007141482631),(1182,1094477525801844870),(1183,118209782210702),(1184,136345952133207),(1185,9150679559526753444023),(1186,1364608281359892494),(1187,10551974489564368805902),(1188,1153046864033710240),(1189,19647258394216945615552526),(1190,77379554490082916455145625),(1191,1013428124329910414),(1192,999917325514956953),(1193,999912928475087007),(1195,3514721),(1197,1445708812874547232),(1198,72846193360510994770821273),(1199,75263048690878600000471176),(1200,29319845686869884500394006),(1201,80273610948732),(1202,1026944424931369167),(1203,1040449725382910154),(1204,19647258394225192422604814),(1205,1026944424327389391),(1206,3383607),(1207,36574286084320138514333728),(1208,19647110851799450076315670),(1209,19647073926779507122053142),(1210,1544765462205054998),(1211,2810143),(1212,26599578080272879938953242),(1213,3383639),(1214,3088727),(1215,2547999),(1216,1292563332980850710),(1217,819735405792378934),(1218,1040432131183337622),(1219,9150593984536427307062),(1220,2892119),(1221,999887088878035091),(1222,133606032556210),(1223,16309330098),(1224,2776746343319749928536401818640682045732675616),(1225,29319845722916825407553568),(1226,999917878961684627),(1227,7932924197847889485967),(1228,999895335215218827),(1229,113811198828694),(1230,140752589545647),(1231,36573585103549435377614862),(1232,18438295681122415426134030),(1233,2744607),(1234,1085494517078286505),(1236,85769021038653),(1237,103366643802251),(1238,923325895078477964),(1239,16309330130),(1240,8781492448984833335435),(1241,932347939015483531),(1242,14508844000472858901004302),(1243,140754200338616),(1244,842274297670213779),(1245,3481969),(1246,11806208971939372072977),(1247,6494024117452704669832),(1248,999886538988003478),(1249,999917325447831705),(1250,136351858475181),(1251,122059885232266),(1252,968376735967305887),(1253,15906472108),(1254,12550873269),(1255,133605831188693),(1256,1015867),(1257,2170465435547780508135207559380998),(1258,455616342022563348727372857480),(1259,977373487780929670),(1260,136346555850807),(1261,68177841561655),(1262,19647258394225192691040270),(1263,71939277558301695017074823),(1264,71938724056882700748931207),(1265,1008927826727501980),(1266,11806758478165328724000),(1268,59),(1270,9187564041576107335884),(1271,13872496542762075086873),(1272,9187550532425552830630),(1273,932333094467453063),(1274,299601136617913825975664427040),(1275,11806461178466844147744),(1276,999915126491701395),(1277,279794095952431733781381193750),(1278,19647258430258388293386262),(1279,1071959527396843662),(1280,1071952929991499918),(1281,8892330556458223788167),(1282,7416487435123968778406),(1283,1080965627274182828),(1284,12214296630),(1285,113810661957767),(1286,8191327264457946112150),(1287,1013428127551529110),(1288,16309215434),(1289,13577366650333239574576),(1290,1040449725315760270),(1291,111611974123661),(1292,1026942225639637192),(1293,1080963428250878096),(1294,133603213525139),(1295,1026944424662982860),(1296,71939498950755776856178823),(1297,1121521666642092236),(1298,125359426871496),(1299,13872496542762007986201),(1301,1157548814124703886),(1302,1523776),(1303,4772522824638343840398824986836989585221943310),(1304,1085491219147604166),(1305,133605831123122),(1306,999899733328912531),(1307,140753663484126),(1308,1049464071731683532),(1309,999887088877969547),(1310,141297982890119),(1311,1094477526070509718),(1312,77380439947296056504737945),(1313,133603213631658),(1314,123705729622155),(1315,134702859387036),(1316,977398780709625990),(1317,12987016787981636993041),(1318,1099011914909311159),(1319,1094496769738989718),(1320,9445818464106941382860),(1321,133605831196885),(1322,123705729687699),(1323,123709958013085),(1324,12986944727638752886809),(1325,1153058410180837545),(1326,26599578134303431016529942),(1327,14899888333),(1328,10551929440923711389721),(1329,1094498968359362743),(1330,1071983718934585510),(1331,16926990841650492131688462),(1332,11806479192865420607517),(1333,633897843965326329546960126109),(1334,77380440019383342121746608),(1335,5050921703014662684863250532868241),(1336,1544788004408262688),(1337,29319698144468883111936022),(1338,1026944424662892697),(1339,511837854161816463256355401271825165189145),(1340,134702725243050),(1341,1292586425275514912),(1342,8296213655892576140887563882962958),(1343,1040449725517127830),(1344,932341341543014542),(1345,26599578080273431238426646),(1346,1396214294534086678),(1347,927773961985712143),(1348,16926990841650492131721238),(1349,29319698112917294823981078),(1350,12987052816778052313120),(1351,100616656593031),(1352,34231353307961860518387657599038521375),(1353,29319661219450040407744537),(1354,557137701925110516157045162118),(1355,37782510927659966457446429),(1356,999918424959426702),(1357,999910728445190283),(1358,1094496769738989703),(1359,589328980125800619537413562570),(1360,62870636635062723996123271),(1361,41377150591096721250920895438914945148),(1362,1049436031634735248),(1363,551273553167568790195065428607495573839886),(1364,1121520017039089872),(1365,74962440756647601322213550),(1366,8486331036855090659496),(1367,10551929453568162258970),(1368,2515308503280075497729613917339700),(1369,29319845722928921511723030),(1370,77380440005868694613459113),(1371,71939646596776410226475208),(1372,1121530463808970968),(1373,1117026313418997970),(1374,309519165813032273038830600224),(1375,36574286156395326617550880),(1376,75264118786712700272099528),(1377,29319845686895725909377038),(1378,29319698112943135964528654),(1379,9445854496201219965081),(1380,69520872399639044158505094),(1381,11437373169657520209951),(1382,1657439569421598768),(1383,15101296850),(1384,87421443268750),(1385,1121528814205984976),(1386,36574286084320138514137113),(1387,8191327264458147258515),(1388,101167352135815),(1389,123617277192009961460531234),(1390,1049465169229701263),(1391,9445746397714998075537),(1392,95669055742095),(1393,828762948696940713),(1394,1121529912979284173),(1395,75264598474125008059506897),(1396,1540347081171591238),(1397,1292568831210225696),(1399,12618009843415447429145),(1400,91819019985034),(1401,10551812362176873881614),(1402,16643981371),(1403,999917328870269063),(1405,11806461196059701379097),(1406,455617246392228427711555821585),(1407,9445818464107209760944),(1408,1504253408134668358),(1409,29319845722916825407619104),(1411,11806479221453327106080),(1412,74962256325246109491724454),(1413,215421214094086426220741001247),(1414,1094501167382618295),(1415,136355885252797),(1416,10470006812),(1417,1089973926376063122),(1418,72846193360510996046315680),(1419,12618036865563303231567),(1420,1153054011261845705),(1421,1094477526137757862),(1422,125359158263965),(1423,71939646596776408078729384),(1424,5192913425520954056805164701294737),(1425,1121521666105204940),(1426,71939646596776410427867342),(1427,1121521666105114777),(1428,547234786332095281645961289864),(1429,47525417885100442990887960881211252750),(1430,9187582064218269352060),(1431,37783396393906147640672288),(1432,102816619602077),(1433,1687630),(1434,133605830910099),(1435,1445708812606111776),(1436,1661881594988331040),(1437,1026942774858563784),(1438,133603280773303),(1439,1121529911972421813),(1440,10738720910),(1441,73450729886136926427529384),(1442,113810125070481),(1443,1103507267192979656),(1444,9187564044322335940742),(1445,9445854496201421496521),(1446,1121530463204868153),(1447,8966135536155247419570),(1448,1026942774388785309),(1449,71939277558301698439864459),(1450,1288112508703596558),(1451,10551929453568162258958),(1452,134156727894231),(1453,1026942225639629000),(1454,8966117537701804040339),(1455,1121529913046376658),(1456,133605562597523),(1457,9445818464106941382859),(1458,12987052816778589241376),(1459,133605562744979),(1460,1040450275608486035),(1461,9445854489054595588249),(1462,1081704571359873179369896810349960670333861902),(1463,34155991763778151360233489),(1464,64),(1465,7896134288640320413774),(1466,16926990841650492131713038),(1469,1040445877024710791),(1470,116009685147786),(1471,1022413884181561479),(1472,12214837302),(1473,1490998),(1474,999912377108553866),(1475,9482639882013656686742),(1476,4612122915974116933661),(1481,8781650092566124830859),(1482,4464548965583463874585),(1484,11806479223652350337056),(1486,1026944424931295389),(1487,122105197422654854925770786),(1488,12550840490),(1490,8781442908838572466311),(1491,6715317457702084681759),(1492,8781618567368733237383),(1493,69823804979453883109982342),(1494,819708462119526417),(1495,8781695141208057569449),(1496,123705729720462),(1497,1585388571379564576),(1498,133603280773267),(1500,1121529913046163637),(1501,1040428282691272873),(1502,8523422699330979070151),(1503,116009148244110),(1505,8191327264457341853834),(1506,4827785482278861670450123736801302),(1507,999902483919929503),(1508,1121528814339752105),(1509,968374537145409671),(1510,103915862720668),(1511,103915862761628),(1512,98416425255046),(1513,118208238706835),(1514,133605831139506),(1515,133605831139509),(1516,16616688737389691836617105506075492358),(1517,1040432681274695830),(1518,7896008173006608670781),(1519,8781438389294415822982),(1520,71939609680754869359984774),(1521,67707557569739948162424879),(1522,7932816107608877383704),(1523,1040455773166624934),(1524,1071982069532934286),(1525,72846193360510996046348500),(1526,6862837375892594237487),(1527,767614105155646682878458511382),(1529,11031603344631304355874),(1530,77380440032882043557167256),(1531,1071983720074961031),(1532,57124143269719434202447886),(1533,999917328065019993),(1534,999886538719502471),(1535,963870386017198219),(1536,310373079679709910992940953880774176923790),(1537,8486511180284925698087),(1538,9003105565702706249862),(1539,9445818455309170581646),(1540,1008923974476701785),(1542,1035947225669755014),(1543,74051170959814380025741344),(1544,16107651184),(1545,13825065019),(1547,9664159760),(1549,12322888959833724805134),(1551,66497893758806968484659340),(1552,12617969311018801094687),(1553,255035295166715121084143968278),(1554,279805581116675472230868787222),(1555,87971601784979),(1556,15033909344),(1557,12987070831177165439005),(1558,26296202859679909463449614),(1559,12322934001327489499150),(1560,1121530461661241528),(1561,8929034874177625145458),(1562,1117026313418735794),(1563,8191142586633432539271),(1564,55012618834602977764950150),(1565,71939498793112749145948328),(1566,103366643802285),(1569,824256600088977543),(1570,788217355763310656),(1571,1085464278964977830),(1573,71939609680763667063554191),(1574,1071958427885191337),(1575,77380439933802303408644280),(1577,1099011915781652655),(1578,788217355763310608),(1579,999895335215218823),(1580,118209245339783),(1582,133605092352139),(1583,16175194339),(1584,7600878270131204579382),(1587,113260436381843),(1588,163425615864559321056148537350),(1590,549710667370013839713662861458),(1592,8781442908838773792903),(1593,1071953480082710663),(1594,1004399485672153223),(1597,12987016787981905813536),(1599,1121528814205984944),(1602,9187550532427431927977),(1603,12483543070),(1604,75263159357832243644145800),(1605,927820696397815889),(1607,133606301008087),(1608,1008889886528970839),(1609,1071953480082833547),(1610,941344690761965702),(1611,1071984816164249742),(1614,103366643851411),(1615,71939461899624601726845095),(1616,846779546028138630),(1617,140752992321711),(1618,14898929747),(1619,896308694488260742),(1620,8117490741968861659293),(1621,918845935957803149),(1622,1153046864033218717),(1623,633894217187867485109344632992),(1625,12987016787981637378080),(1626,1035941172315086919),(1627,1117019159747502185),(1628,17181819039),(1629,999899733328912537),(1630,9445854489602539585717),(1631,8265069165717538734161),(1632,8191291231260732743815),(1633,4827778040735130712100415426609286),(1634,1116991675178483832),(1635,124809469575347),(1636,15906463916),(1637,968375087236792473),(1638,74962366776001129344303273),(1639,8412728729038313152669),(1640,9150675030637351862389),(1641,124806650757288),(1642,8412557571359201657000),(1643,68915413320611904489603206),(1644,8412526040113757872262),(1645,123615100178952994481725446),(1646,1932092074401251350),(1648,1085463728873414798),(1649,8412557571358597644445),(1650,1094478076094898346),(1651,1094477526137757831),(1653,12618036865013211848726),(1655,1153058407831904440),(1656,75263934283211826116313222),(1657,5829819707764255350814),(1658,1040432681274720431),(1660,7600770183740147687454),(1661,1121521114201645228),(1662,122608969900166),(1663,133605092581515),(1665,927840490828922958),(1666,8892357580805304287377),(1667,1008885483583037465),(1668,255032272593907155633241767950),(1669,9150620988537844391975),(1670,133605965357206),(1671,279803768724178316658479456278),(1672,133605092892873),(1673,11806208974138395328529),(1674,12322780866295170981919),(1676,11437373169657520111647),(1677,3367548648892260790728930442054176270729756678),(1678,1835104),(1679,11806425149670160719904),(1680,11806208974138932191257),(1681,1099011912090706067),(1682,19647110815760756311769105),(1683,1008928918520389655),(1684,140754200338648),(1685,1099011913835569335),(1686,1076485117055426698),(1687,846764701413113949),(1688,8781442908838773768327),(1690,601710797078850408706309669009),(1691,1753174),(1692,123315045737123898500644930),(1694,614090803816416128956676489358),(1695,102816284008587),(1696,97020909219052508233990176),(1697,65288783485255803557019783),(1698,9445854496203099398328),(1699,9445854496202025271449),(1700,42540184515161070527252994343331823758),(1701,9445746394416597434513),(1702,133605562745045),(1704,1071953480082833423),(1705,8781686130709462900941),(1707,77379665184065855450980497),(1708,140753663410351),(1709,633900564159114441001941958816),(1710,633900564159114441001941598365),(1711,13724936101522781741108),(1712,14757953769650516557876),(1714,7896026205551489368087),(1715,1292559484488859662),(1716,8781690611767021273263),(1717,9445854489053589069977),(1718,103916131229862),(1719,633894217187867487858123702425),(1720,633900564159114441002747265184),(1721,6973707023961438757013),(1722,11142189240628413808657),(1724,16643981419),(1725,2031736),(1726,11806735930484136050720),(1727,1024064)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb2426286c70ee9 0x6c43268cc519aa 0x34bc15d41079662 0x193417b810704ea) (w 0xd740d88185000a 0x1e020a8c35b05ba 0xc8c35982ab0efa 0x1d3c1ad82df02a2)) (q (w 0x41c43d41518362 0x20543a7808b0362 0x250c3be41079662 0x334c40a810710c6) (w 0x104c0d8815106f2 0x41e598874f0116 0xaac3bf84c50435 0x1c0a0a8c64d054a))) (q (q (w 0xa1c02b87210c86 0xcec4dc82f702a2 0x6c40c2864d020e 0x41e3a7808b0826) (w 0x14f457e8adb1a71 0x1c84116833b151a 0x22421c87010fea 0x1fcc3b7889f1142)) (q (w 0x6c40838873112a 0x12c598874f0116 0x11bc20980050006 0x190c36e88d88113) (w 0xa1c02b87210c5e 0xbf2083c08b0362 0x26e4101825f093a 0x33542ec88b482a3)))) (q (q (q (w 0x41c15282ad02a2 0x21ec16f864d0c96 0x97c4b141518362 0x2cc44608815093a) (w 0x234a0a8c1511372 0x2fdc26b81658c5e 0x53c10380c30166 0x1b445e86eb04be)) (q (w 0x614326864b0406 0x18bc61941f38826 0x2c740c041f383e6 0x235c03688bd15fe) (w 0xab40f988c1102a 0x1acc16f82dd054a 0x6c4326864b06b6 0x5441918b310116))) (q (q (w 0x33444b741f38e9e 0x331466984c51286 0xc8c0f9836306f2 0x2cc40d8874f02a2) (w 0xa944df86f082a3 0xb7c1ae892d020e 0x2e62083c1b110f6 0x21e445b81e10dca)) (q (w 0x18bc31887211016 0x19c066842d1206 0x17f44cf84c50de2 0xa940b3808b0362) (w 0xe7407b8c1e83e7 0x33422e8463163a 0x7cc4b188d700ce 0xd8c02b82a5055a))))) (q (q (q (q (w 0x26e443d82df020e 0x8b4020833b151e 0x6c40a881fb03fe 0x2cc4184874f0696) (w 0x6c42d8887a820f 0x96c1ec8b1c82a3 0x9c40c0814f019a 0x338c1bc806d0dd6)) (q (w 0x544191833b0fea 0x22408388971142 0x140018b310096 0xe237874f0116) (w 0x8bc36987490eb5 0x79413483730c86 0xa2c1c2828d05e2 0x12e04581b10d66))) (q (q (w 0x43c28783730299 0x2260d887650eb6 0xaac1c283630095 0x182c0d886310112) (w 0x1a5c36d869d0d6e 0x8dc17883848097 0x204c45f82ab137a 0x6c43c08c8b10fa)) (q (w 0x1a5c36d808b0826 0x14f44ab8a2e8113 0x1d9440d850f0556 0x2d5c41987e10f52) (w 0x182c04581b10096 0x2e40b8853c8097 0x255c3d487651036 0x277435c86470d0a)))) (q (q (q (w 0x41e04581b10516 0x41c0a8c2ab0f01 0xd6c1ae82cf04a6 0x1b644a541078e9e) (w 0x5440b8c3630362 0x1d3c025808b020e 0x143c4ad404b827a 0x54c3d4881b14d2)) (q (w 0x41e0d8864d0ff6 0xb3c1558c2d0ec9 0x5460d8835b0d66 0x1b6c3b2869716ad) (w 0xd8c0b883830556 0xd041a1810702a2 0x104c0d8804b0646 0x1342025c74f0116))) (q (q (w 0x1bfc390850d0a12 0x1ecc21c830b0e92 0x21cc44a876f105e 0x22c0d8813d0096) (w 0x182c001846f0e9e 0x18c40c887ba8097 0x2e040a581b10d32 0xc94266410786b6)) (q (w 0xe0c287850b0a0e 0x1c2436d814d0712 0x252c34d86970c62 0x6c40878b570742) (w 0x41c1b18b810116 0x6c4326816e820f 0x11bc3a781071082 0x1fea025c04b0006)))))) (q (q (q (q (q (w 0x41e0d8864d04ce 0xd6c1678c2d1081 0x2d5c420414d8116 0xd8c1c186db0d2e) (w 0xd0c083814d0362 0x6c402583230682 0x11bc209874f0116 0x2372025c8cd0006)) (q (w 0x83413587c106e6 0x1d3c0d881850c9a 0x41c106883e820f 0x11bc3a781b10c9a) (w 0x132c0258003030a 0x104c0d881850096 0x12e001874f08de 0x2b6418f802705f5))) (q (q (w 0xdcc57e4107823a 0x52e0a5892c829b 0xcfc43d815185be 0x12c237874f0362) (w 0x1c043fe878082a7 0x5be0d887510e42 0x5bc0418d791139 0x1d3c04581b10c9a)) (q (w 0x104c001804b02a6 0x10fa041c18508de 0x20c19b87fb05be 0x12c0a981b10c9a) (w 0x572001c1850006 0xc69b404b897e 0x20e60988468007 0x18a20a9c0030a5a)))) (q (q (q (w 0x322459380430c0a 0xa409d416f8c96 0x5f20b8c15d018a 0x1654316419180de) (w 0x7ce3258b27073a 0x213a103c5970c59 0x2d5c35e420d93d2 0x6c437286a1070a)) (q (w 0xa402589028437 0xe406680c3085a 0x10c02f84108073 0x572025c0cd0192) (w 0xff425f8063017a 0x10b467784671206 0xe409d81f70096 0x9cc07b821b0e42))) (q (q (w 0x5f41b1828104f2 0x1b40c2864b0302 0x10c67781708073 0x192c28d8b1d164e) (w 0x9e407b8b208097 0x12c0c0817d0072 0x1b40c2864d0c96 0x2c74126862c8073)) (q (w 0x5ec0be8b2704f2 0x3407880b3135a 0x61432580390012 0x12a40c6403980da) (w 0x1bdc4ab841b1206 0x1b6c371842d0d2e 0x9e40a78383019a 0x6c40c0817d06c6))))) (q (q (q (q (w 0x3042025c32300da 0x141428c891d058e 0x192c01c83230096 0x104c04581b10c9a) (w 0x5f201cc74f041a 0x1a02025c1811ae6 0x10dc1568815157a 0x7cc1ce8c110b32)) (q (w 0x18b40bf858101ee 0x1bc0b78b2706f6 0x2ce0d8864b0096 0x18b460885811219) (w 0x146c28c8b2703e6 0x6c432580b30a0a 0xd0c4f486808167 0x83401c80b30682))) (q (q (w 0x1d3c0d880050f9e 0xc42481530826 0x3dc024815e8073 0x26dc59381f3072a) (w 0x2c9c10380b38c96 0x2f6325833f136e 0x7cc05980f71a85 0x192c19f89b7164e)) (q (w 0x175a059c0bd151e 0x193432585dd154a 0x16643d28aac817b 0x192c19f89b71ad6) (w 0x3dc24f817e829f 0x18b4314814f073a 0x26dc0b78b2706f6 0x5f20a7c64b067e)))) (q (q (q (w 0x5520b7c51901ee 0x1e9443a417181ea 0xf8408e815c840f 0x3dc034839d03ee) (w 0x2152034c17f0302 0x104c3d3890d069e 0x3c403440f78e9e 0xd8c07b850502fe)) (q (w 0x18b4471858100ae 0x26dc0d88b270166 0x1d3c045864b067e 0x2bf460b876680d3) (w 0x602106c74f06c6 0x834034851b00e2 0x24dc4654069867e 0x1a7448686b710aa))) (q (q (w 0x3f40c0818d0a0a 0x3340ae82a504f2 0x7cc1ce804319de 0x6c4593862d0b02) (w 0x22c325833f136e 0x3042038c06d0e9e 0xd8c13c886b1642 0x5bc038851b0302)) (q (w 0xcfc4db81b10c9a 0x1a4036874f0c96 0x2c013817080d3 0x9e08e8a8f063e) (w 0x190c42d808915e5 0x238c2c0805701ee 0x6c459380b30c5a 0x1d3c045864b136e))))))) (q (q (q (q (q (q (w 0x7bc438406d867e 0x3c40fa820680e3 0x15c1b1817f01ea 0x103c20480bd11c6) (w 0x1b428d804b00d6 0x26dc03480270e9e 0x12a013c33f0c96 0x9c0a7806f0a36)) (q (w 0x1401c815300d2 0x2642013c0031092 0x6c43a781850a5a 0xe601380031092) (w 0x216c3b3814d0f55 0xd9c57e8c168097 0xba2025c74f0096 0x18b43148b490c02))) (q (q (w 0x19341008b2109d2 0x1a6325833f136e 0x2ab416b862f10ad 0x101c2cb858b0d02) (w 0x15c42a82a500d2 0x216c3d5837310d6 0x1d3c32581b10c9a 0x29bc5514057867e)) (q (w 0x235c03488db080e 0x21ac15286370c66 0x20c02b83671522 0x1d3c326852d0096) (w 0x192c19f89b70362 0x9c01c833f020e 0x209a002c003000a 0x35f2013c1b10bce)))) (q (q (q (w 0x1b6c46e8891069a 0x2a1c5ab86970c66 0x14b40138a090362 0x19f2013c8490e9e) (w 0x1b9433886a116aa 0x2db4321853b0e42 0xe604581b11712 0x12e26281b10215)) (q (w 0x7845cf850f154d 0x84c154808b0362 0xc2401c804b0c62 0x6c4045899f098a) (w 0x1f94422884d10b6 0xc7c35186648073 0x63407e810d0212 0x12e33886a10316))) (q (q (w 0x1b9c2c0848b0c19 0x240c216842f0bbe 0x12c390874b0a76 0x192c191832f173e) (w 0x22c4cf84c50c9a 0x240a025c2a50362 0x23e44ab86130fb6 0x12c1c186df0dc6)) (q (w 0x211c01c88588097 0x15e0d889a08073 0x1a63a78af50071 0x304c045805706a5) (w 0x14ea02bc1b10e9e 0x23e438b86111abe 0xd440c5869b0d2e 0x22fc352873b0c6e))))) (q (q (q (q (w 0xda41bf84c51026 0xaa415381b106ca 0x12c46b406b8116 0x192c40988bf10fa) (w 0xa9426281b10c9a 0x304c0358633055a 0x14b401c806900ae 0xc4248005004e)) (q (w 0xb5c66540038e9e 0x14ac0014005866e 0x1b2418940039a3a 0xe603380c4804f) (w 0xe001852f07ed 0x1d6a025c64d1895 0x7202bc1bd038a 0x232a00ec6f712f6))) (q (q (w 0x1ae46b80698c62 0x1b619584c50c25 0x2a5a044c3a30ad9 0x169c44540b3837a) (w 0xcac44740bd9112 0x131458140cd905a 0x2c008871481ef 0x6f43d84011801e)) (q (w 0x42e1208760820f 0x5361bd827f02f9 0x11b40a7ccdd0d99 0xc5b841538626) (w 0x5c60d287ac8007 0x1f620d2c2710cc5 0xc1c2f841e199e6 0x18cc42941f385f2)))) (q (q (q (w 0x18e4318885a840f 0x215412b88ca841b 0x86e5f688548427 0x8b60d881ab0f19) (w 0x8de0d881c30f09 0x42126c7171765 0x10dc53d4011916a 0x1e3c267888e84b7)) (q (w 0x1a843438b2a84bf 0x1ec4287889084cf 0x1e7c26388a084d7 0x6bc0e08784850f) (w 0x1d740d58758835f 0x2f444841af835e 0x81e1068206817b 0x2342154c029147d))) (q (q (w 0x230a103c20d040e 0x235a106c8510c72 0x2074214416582ca 0xb1e2af85788577) (w 0x335a164c3b10975 0x246a174c00f0016 0x101a17bc3b10b7a 0x154c4a142f98b1e)) (q (w 0xb5608982d485f7 0xa2a17ec4431425 0x354634430b928a 0xfbc038431f80aa) (w 0x10b421487b8866b 0xd366488898867f 0x6621a7c1290e51 0x34321a9c997025a)))))) (q (q (q (q (q (w 0x66a1b2c479135e 0x14ac54e43678146 0xdb629a8a0286d3 0x2f921bac28311c5) (w 0x157c647437b8236 0xf062918d2686ff 0x35121f0c3771939 0xc242ad44098ca2)) (q (w 0x1046294894c881f 0x351a217c5b70b19 0x1704222443f8ca6 0x11760e48a3a888b) (w 0xd6a231c52f1475 0xb4c5a7446f81ca 0x128e0048c04893b 0xbda254c5bf1ad1))) (q (q (w 0x14cc1a942f78a62 0x12ee2ab858886a7 0x3572265c555193d 0x74c28e44cd8ca6) (w 0x1ce0d6807289a3 0x352226bc1ad1a49 0x7f466645078b72 0x99e0d382668a13)) (q (w 0x141a1cbc39712b9 0x194420345078caa 0x4a409181ec880f 0xcd619a84fe8a1b) (w 0x1f52138c27104c5 0x20f43c0451d99f2 0x1e6431c878a8ab7 0x162637d8c1a8adb)))) (q (q (q (w 0x95c10982af0ef1 0x95e22e87f68427 0x139e2a484e71629 0x21ca2c6c43b1835) (w 0x13243cc43898712 0x131445045b19132 0x2b8c55645b3915a 0x179e21b8a728bb3)) (q (w 0xa7a2fdc25d0cc5 0x23ea2feccff18ba 0x8dc3e546058666 0x7043b4460d845a) (w 0x32c0ba80c68383 0x31140e28c5482eb 0x210c0e1878a8c6f 0x2c6c14b8a788c8f))) (q (q (w 0x15546298943186a 0x127461a467985be 0x52c16f85530cfb 0x7344c54681840e) (w 0x18f431d89928d23 0x7c44a180708d33 0xd6c1298bf88d47 0xb740f646a586c2)) (q (w 0xe12354c35d06b6 0x141455946ad9226 0x1ace28184ff08da 0x1f2a0e0c1c10f19) (w 0x1704215417182e2 0xb7616e83608d7b 0x5c40de81b10f41 0x5644eb815482e3))))) (q (q (q (q (w 0x1fac0d886ec8d8f 0x1b46050893e8d93 0x52a369c1231335 0x1845a946d59486) (w 0x1b760488ce08db3 0x17d2198c3310b49 0x1aa2170c2e10fda 0x266c1f845a59356)) (q (w 0x112421046a99332 0x21bc28787ac8dcf 0x1cd431c87e68dd7 0x7140e187588de3) (w 0x1c0e1ea83bc8e03 0x15c3d681bb0ed1 0x3240218d0480af 0x19c04889bf02de))) (q (q (w 0x2e4a064c2c50dba 0x288a0b7c5b908ae 0x250c673473b87d2 0xa8c12285fa8e93) (w 0x2b45ef45fb8542 0x17c21447518b82 0x167c2af8b628ea7 0x157c2b085d68b3f)) (q (w 0x175e1f684fe8ac3 0x2f9a163c2c71229 0xec45b48bc303e2 0x1d8615685cc8ebf) (w 0x35923b3c3e9143d 0x6e43ac476b881e 0x1ca609587288edf 0x1dd60da81bf0eb5)))) (q (q (q (w 0x66a3b7c76f0f05 0x45c4f9477b97fe 0x7ac0fa8b088efb 0x1e9e13d80748f17) (w 0x4a3d4c4f70a89 0xeb446f47ab837e 0x1ece1308ac8875b 0xfc23dbc3cf096d)) (q (w 0x38c07c47c187fa 0x1dbe3ba876e8f9f 0x1d6a3edc4411051 0x1e023adc1ad0346) (w 0x341c3e847e780fe 0x219a0d7c1af0f26 0x1db23f6c8a70362 0x1fce440885d038a))) (q (q (w 0x1f5a3fac1c50ef1 0x67c3e547fd8fda 0x1e0a0cfc7ad0f1a 0x70c3cc480b8352) (w 0x4ac5e8481b90ce 0x209e1968bc4903b 0x20ae690810111dd 0x1dc23fac7f5114d)) (q (w 0x1c063808793037e 0x30d2417ca3d12c5 0x17ba423c2050aba 0x202a2b7c6250ade) (w 0x7642a6480b8346 0x6b43b641d988c2 0x2c7a3b6c85d0f9a 0x213e2ae81ff0abe)))))))) (q (q (q (q (q (q (q (w 0x1f4240dc81b114d 0x5c443087b50346 0x214616282a082e3 0x55a217c2c5085d) (w 0x1982429c0f1022a 0xab41c0432f865e 0x1c040e088608703 0x41e083885c8383)) (q (w 0x1d62330c357070d 0x6d40dc8787148a 0x1c7c522877490af 0x1e823bac8570f06) (w 0x1dba42bc785036a 0x1dd40958199012a 0x215a0cccbd30a4a 0x21ba0cfc19f1016))) (q (q (w 0x1d923bac7c30346 0x1e92405c777041e 0x31b242bc2db04ba 0x7ec17c486395ae) (w 0x215c1ad42f98b6e 0x88c5d2485786ba 0x21c649e880490d7 0xd7a439c5331385)) (q (w 0x1e1a43ac36304a6 0x8644f8487988ba 0x16fc642487b8b7e 0x225e0808606912b) (w 0x15a244ec26103d9 0x83c41d45698656 0x7442a6489f918a 0x1a2c36f48a388c2)))) (q (q (q (w 0x1e840dc875c8d17 0x49c0f6475b8eb6 0x1d3a3d0c3211796 0xa7c3a748b78bf6) (w 0x1e443b587c69173 0x2a7c2b0873a8ed7 0x148c26d85b908a6 0x22ee4bb84b08f23)) (q (w 0x1512115c02b0455 0x2b7414f48bd944a 0x1fc0c648c5988e 0x236603e818c919b) (w 0x252a46dc3e912cd 0x1d3a471c07f0572 0xe0c19182a50952 0x10a2477c3851a3e))) (q (q (w 0x16545a348fb8126 0x2426328862d0c52 0x632486c9a3185d 0x244e03e89119ace) (w 0x2456003800d0265 0x10a212dc25b0c0d 0x344374491b8a5a 0x1a2c0a046e9891a)) (q (w 0x8bc5ec468b9256 0xa2c06a80550046 0x19c40c6818b051a 0x29b202ac2f10d42) (w 0x2b4c13e86510b6e 0x9f629882c8845f 0xe1211cc2390975 0x156372838700aa))))) (q (q (q (q (w 0x3fc0a080d10311 0x3fe049803881a3 0x632164c437166d 0x10f455842f18d42) (w 0x161434c848b05ea 0x184c308853f0a76 0x1b7c37188f912ae 0xab4199892b0d16)) (q (w 0x10f621b8ac485eb 0xb462ff86c505a1 0x23aa1b9c3731a3d 0x72c0ca448b855e) (w 0x155418185fa8977 0x12b2181ca631a56 0x2940f7458592f6 0x25f45134445888a))) (q (q (w 0x155430c864e8bff 0x1fea345c5f50be6 0x16fc2bf4699967e 0x27fc500800e8aff) (w 0x5dc27f46c584c2 0x1cfa475cb3d06fa 0x4943f5473f8bee 0x7ec61c491f8256)) (q (w 0x22da492cbcd179e 0x22de32680770116 0x249e007800b1985 0xbfc52d82730cc5) (w 0xd04331492d8c52 0xd5c3ed43418686 0x74422d854a86af 0x24de26386b28fb7)))) (q (q (q (w 0x15e2415c1a91055 0xe121e7cab7079e 0x33442e493f8572 0x132408184ac819b) (w 0x251615c85ce9287 0x25360d486e513c9 0x177622b85b90bb9 0x139a0c8c51f0321)) (q (w 0x28e228fc397173a 0x30e061825100de 0xb2a4aac2ff1979 0x1dea165c1fd0402) (w 0x13ca3bdc26315c2 0x168c24549598006 0xd6a4b3c5cf12bb 0x34c45ef41f383e6))) (q (q (w 0xa7c115829c9323 0xa7e13c88568457 0x264e33886cf17dd 0x109c21483e91779) (w 0x110c29e49978896 0x76627681d8933f 0xbf2276c957133d 0x8d42c342fd8572)) (q (w 0x147e0ea851e846b 0x161e04e85350851 0x2ee233dc67b0f45 0x317c0f9499f8aa6) (w 0xddc61d41f385b6 0x2e9c3e349a186f2 0x1d94225809d0a32 0x20d44b28831175a)))))) (q (q (q (q (q (w 0xa341048a64934f 0xabc29e87210ce2 0x14144d3883b1062 0x2cec27f844f089a) (w 0x29404988170eca 0x1dc210842d106a 0x113629685bd0856 0x140c532847f15e1)) (q (w 0x1084215884f1676 0x1f2a40bc52d0b7a 0xdd42078969136a 0xd8c250815b1272) (w 0x2d5c643440f86be 0x86a41ac6b90cde 0x84e146828f0426 0x20d40ce815d035d))) (q (q (w 0x89c11f840f0426 0x113c1ed8a650412 0x331c3a78d370276 0x239c4b28a111676) (w 0x28c049844d17c2 0x205c003800d00ba 0x10ac03b8421109e 0x1bca109c52d0b7a)) (q (w 0x29da10dc4c10986 0x14a1edc6db0e86 0x1c1425584870bca 0x10d421886f280a7) (w 0x11ec23c82e6881f 0x1086263853e85cf 0xe0c15882b5065d 0xbfc18e42b1870a)))) (q (q (q (w 0x85445a8cd50022 0xcbe5218164856b 0x169215ac2b504e6 0x59210fc2b5043e) (w 0x420b2c21f147e 0x1c5210fc3370676 0x59409181291a7e 0x226c2ff8942856b)) (q (w 0x17c45ea846d0bee 0x155431a88d30bea 0x1f6446588d50646 0x10c60b28317056a) (w 0x32840c6836315d5 0x10c42fd8c7300ee 0x6a419180fd116a 0x1e6c12282b50fb2))) (q (q (w 0x59418c831710d2 0x87e4e6821f0022 0x87c19c833d0021 0x59418b83608023) (w 0x2c32008c01104ba 0x98458d822116fa 0x594008872f043f 0x281a008c32f1196)) (q (w 0x81a0b2c15f04f6 0x8b443042b586ba 0xc5e14085b4845b 0xa22197c22b0e9d) (w 0xb0c5dd4431855a 0x11363b18384886b 0x113e0068809138d 0x1d3a233ca6b08cd))))) (q (q (q (q (w 0x2cdc57d447b8546 0x17fe19589f48b4b 0x18d619481a916e9 0x5540ac83df1431) (w 0xf7e15686a482ab 0x14fc1e1867b0031 0xa3420d80bb0a7a 0x23fc37b868312ae)) (q (w 0x10e436d86e10dc6 0x19ee4bd8aee8787 0xc72341c10113f5 0x2d5a169c33705a6) (w 0x140a19bc10f1176 0x24fa352c4ff13c6 0x6b4471470586c6 0x1d8e15f87a48e5f))) (q (q (w 0x1e4c3e881a90459 0x131c3ac422d8c1a 0x1e6e1568a128c1b 0x2e7456f81d71ae1) (w 0x100c65548098ca6 0x31c13a82628807 0x2c8c5938132902f 0x213e29784fc906b)) (q (w 0x226e001852b0265 0x1ef643487bd0709 0x22d646b82ad10dd 0x22ee30389a31a29) (w 0x234e3dc8cbf1151 0x219a19ac0070669 0x172c45a82ad0b4e 0x87458d45a78ba2)))) (q (q (q (w 0x2b9c11748d5867a 0x10ec20d48e38406 0xf161e28238927f 0x268e11f89cd0cc5) (w 0x131c4d3c105095d 0x9ac59c8a12935b 0x23ac0cb426b9122 0xff421449af80c2)) (q (w 0x26d43e849b98856 0x30d2470c8a911c2 0x69430ec5e10c3a 0x17c432a8ce504ee) (w 0x9de16f81fb155a 0x9dc14082790c39 0x17c432a81fb155a 0xcf461a427785be))) (q (q (w 0x2fac0e58cf08c3b 0x17842da850906fa 0x2c6c18e85d90486 0xd6c681861d19ce) (w 0x28dc17081f304ee 0x317c51984591ab2 0x193c2dc888505be 0x13343a042778caa)) (q (w 0x30d2170c35b148e 0xb840fd8aad0c3e 0x116413b8b150a9a 0x7cc44285f11466) (w 0x356451b85b918be 0x9de16f86550c9e 0xb8632785b91665 0x1aca2ecc2df0cf9))))))) (q (q (q (q (q (q (w 0x3f4038810700c2 0xb4c17f82d506ee 0x9dc440887f098a 0x290c1708651111e) (w 0xcec2844107967a 0x2cf4139810719a6 0xb8432885d91486 0xc8411282fa820f)) (q (w 0xb7c0838ce7023a 0x2cf2083c2e10ca2 0x2cc66987b106f2 0xb4e42e83230676) (w 0x24d44bd892f1a55 0x25bc68186db0bee 0xd8c1bc837715f6 0x70c16f8681167a))) (q (q (w 0x1e3c19980b30f62 0x220443f84c5020e 0x2244328888f04ee 0xd22083c85d05c2) (w 0x141428842d5939a 0x217459e8363172a 0xb4c2bb8bfa85f7 0x332c0908c350642)) (q (w 0x1a0417d878f000a 0x2204448888f020e 0xb84328827705be 0x11243a986e6800b) (w 0x41e1d8823108e6 0x211c5ae86a30d02 0x154c30742d385be 0xb4c4a08d3685f7)))) (q (q (q (w 0xb4e3288649097e 0xcec3c6870114e5 0x2c6c6b680fd001e 0xe7c2bb8d37147e) (w 0x11242158a151466 0x174030842d08ae 0x211c32486d904e6 0xd8459e865105be)) (q (w 0x8dc607450985be 0x44c25183230f1a 0x8844c286d31636 0x201459e836305be) (w 0x49c25e451185be 0x35ea093c3b108fa 0x194428486a30a22 0x3474328868105a6))) (q (q (w 0x12f636c836085a7 0x112424d84911a55 0x49c35184bd020e 0x1692083c2df108e) (w 0x2cf425e8363085a 0x49e26781c305be 0x128c69189a30641 0xd8c4b785f70947)) (q (w 0x1a8c5218b3d04e6 0x19242678333024e 0x49e0e182df108e 0x290c13982df0945) (w 0x1d045b344a3967a 0x1a8c59e84a30a13 0x344a288c2df108e 0x26cc390874f0dca))))) (q (q (q (q (w 0x115c2ea853f0efe 0x2cf425e8363085a 0xb7c0e181270a22 0x1e745b886490ca2) (w 0x4f43288649020e 0x28ca083cd1d05a6 0x144425e84490aa6 0xb7c4238649020e)) (q (w 0x174c41141078ca2 0xed451f857d0052 0x28fa093c649044a 0x1d22019c0330062) (w 0x41c32881270aa6 0x1613b82e1000a 0xb52015c02b0551 0x154c49a857d0c46))) (q (q (w 0x47432482df0c1e 0xce6738033147e 0x339c019822505f5 0xb74139846e8067) (w 0x49e264896e820f 0x2932112ccff1229 0xef213bc61919f6 0x48466985a10af6)) (q (w 0x7fc5f441218676 0x23a413b81210692 0x9cc02e80610856 0x2cf46b68b1b0c92) (w 0x298a090c2df06c2 0x10ac32d8553096a 0x12742b18cd884ef 0x9dc10e85770be2)))) (q (q (q (w 0x9cc02e80610856 0x192416f81211486 0x334c4c64121967a 0x290c13989a304ef) (w 0xc7417f823f05be 0x2cf409082a98642 0xb7c154412185be 0x11bc0f642a9967a)) (q (w 0x2df458d42d399ca 0x98a16aca630c1e 0x7c408382dd043e 0xb8609082a905aa) (w 0x128c17086190a11 0xb4c16a855d03e2 0xcc59981210552 0x34b45314033800a))) (q (q (w 0x3416e80e7020e 0xde43fd41218552 0x8a2169c2df0402 0xc1c6b68c530e56) (w 0x1744d7422983fa 0x48452181ed1486 0xaa4094822905a6 0x4a616f80330c9e)) (q (w 0x82458d833d0d01 0x244c3b442d58d5a 0xdd40d782d50f96 0x12d4211844b12d6) (w 0x57a0d7c0fd0266 0x291c250851b106a 0x2c6c19a810b0e82 0x198c0d7833b11d6)))))) (q (q (q (q (q (w 0x298c2f88a330ac6 0x9842a9874f0b86 0x94c0f6805d00c2 0xb4c1b181211486) (w 0x8a409480050552 0x1616f80330c9e 0x2c6c19d82251485 0x16f468187f1043a)) (q (w 0x48416f8229000a 0xcc32782a905a6 0x1c40040058252 0x6a4093888e8243) (w 0x1e3c43f85f7067a 0x314c40c8d030f9a 0xbfc09082830b82 0x339c08e812f0646))) (q (q (w 0xd8c1698129000a 0xaa4019864f05be 0xce19e8678800b 0x1e62002c0051679) (w 0x68c0da87d71976 0x13144824121833a 0xecc1f486bc824f 0x168c14441298156)) (q (w 0x6be186892a825f 0x160410d83f90b95 0xc8c192862d0566 0x16ec2ef421b897e) (w 0xa260a8831a844b 0x892169c0a90335 0x7340ca42258b2e 0x16e437342d58236)))) (q (q (q (w 0xbee59e814a85c3 0xab446587110bb5 0x1ebc3568779054a 0x22c427f81210b6a) (w 0x14bc291889a8243 0x1845f488890242 0x1d3c521825315c2 0x7c411482210ae2)) (q (w 0x1eec23b855308fe 0x34ac673831d0412 0x35b41bb8867149a 0xbec1b1830705fe) (w 0x486458814b0402 0x13fc100c1771681 0xdf423c81330a5e 0x16c425642298296))) (q (q (w 0xcec11442fb9132 0x9cc136821d1636 0x34003814b0552 0x14bc44d430d80c2) (w 0x257a18dc74d09fe 0x5dc114833d008e 0x291c3a08179163a 0xc342a985f10636)) (q (w 0x9b40a582a91162 0x1c1398ae10242 0x11e4028061001a 0x154c46a87410a01) (w 0x52c0238d2b14c6 0x9cc136880500c2 0x11e0a58a430242 0x25ec695846d05f5))))) (q (q (q (q (w 0xe0c4b786db0bee 0x233c3cc81a90b62 0xcec3eb87a110ce 0x143419189a3067a) (w 0x974130821f04da 0x11c1548a4301fa 0x484458814b06c6 0x98a023c14b167a)) (q (w 0x7c411082dd020e 0x52c5be8a630aa6 0x68c04587be820f 0x22b414386b28243) (w 0x65c08c8a2b033a 0x13d432781210fbe 0x33fc18d88911142 0x21bc3e18d2b17d2))) (q (q (w 0x334c2ba830706ee 0x3407e82090aba 0x52c59e827304a6 0x9843a7806100ba) (w 0x198a090c21d020e 0x4842f8849d0ac6 0x2c6c0238631043a 0x339c18e8b3d04e6)) (q (w 0x13c459441218296 0x8a418d8177163a 0x9cc006837d1556 0x1274531810b00ba) (w 0x17c45198b4303fe 0x98403081210aa6 0x339c59e8b1b020e 0x52c521814b063a)))) (q (q (q (w 0x42e1c1886e820f 0x98c40a80331a61 0x17ea019c02b000e 0xcc149824504ee) (w 0x2cf44e6880504e6 0x18c40a580070056 0x1b540838319008e 0xce13b86628057)) (q (w 0x140a090c5850db5 0x14bc02e80610452 0x2cf413981230a1a 0x11e409941238296) (w 0x184280413388fe 0x34ac1818741100a 0x1a5c0c680770266 0xfdc0d483830db6))) (q (q (w 0xcec3cf886f0246 0x9cc01981ff067a 0xac59e836305fe 0x52c07e83190daa) (w 0x41c19180470c62 0x31a2015c14b0552 0x5c0b487e5108a 0x50c0a08351009e)) (q (w 0x1a3c1c1818d01a2 0x12b438786e50d42 0x5e08181a914ba 0xa019c8fb015d) (w 0x81a023c52319ea 0x118c378402b8056 0x1f2c0d08768815f 0x2012083c75b0f5a))))))))) (q (q (q (q (q (q (q (q (w 0x1e04291809b08c6 0x68c0dc88ad0fbe 0x7d204dc19d037a 0x2b402e802918ce) (w 0x14bc5a0819515c2 0x154c160886a8247 0x18461a880503ea 0x4ce27f86490ca6)) (q (w 0x148c28b84d116ce 0x6b4456879f0f02 0x48c1fb81b10352 0xddc1bc8361102a) (w 0x2304437809b0f86 0x26e103819d0296 0x1de45b381331291 0x1fb40d685230a2e))) (q (q (w 0xd84136812307ee 0x6740a5837706f2 0x18c443388b1040e 0x118c39a41238136) (w 0x148c6138bfd0267 0x229c1fb87990ef2 0x6f40d181b50372 0x18c443381230f76)) (q (w 0x22b204dc19d0136 0x1fb4318886f0362 0x5be296816e8247 0x13fa0bcc52b122d) (w 0x14d44a941a18a5e 0x87e2968366843b 0x21aa114c5291145 0x14bc5e342778b7e)))) (q (q (q (w 0x6460eb819085bb 0x140a181c5bd0715 0x14b4094430d8a5e 0xb4e29a82d28253) (w 0xb5218cc5bf175d 0x149c28342d58a5e 0xcd629689308643 0x147a19dc6510f21)) (q (w 0x158422f43678caa 0x10ae298875e8717 0x23120ccc19d0331 0x14a43ed445f8b76) (w 0x12762928cae88df 0xca11ac5570469 0xe542334033800e 0x3260e980c888cf))) (q (q (w 0xbd21e1c0810785 0x14b427f42f5899e 0x1346600835a8947 0x24b210dc5390435) (w 0x28436244f19a52 0x119e1cc846689eb 0xd6a0ddc1bb0785 0x113204dc2070136)) (q (w 0xda21e1c07d0556 0x14b4411444d89c6 0x12b406e86108a0f 0x25bc56785b281bb) (w 0x17dc46e83630e82 0x17cc437832b06b6 0x2e0c103809b0296 0x1fea284c8dd0056))))) (q (q (q (q (w 0x31a4358816705d6 0x2d5c06c804f0042 0x27f436d8697155e 0xcac1ad83630706) (w 0x21f4087834b10de 0x8608784b11026 0x1446437832b13c9 0x21c1f982611049)) (q (w 0x144228fc207002a 0x11b4010870f0dca 0x52c2f188dd0a12 0x2e0c25382070136) (w 0xf9447240218056 0x1acc65a806b1122 0x19342df85bb0b82 0xc4c1428693104a))) (q (q (w 0x21bc1c283250d62 0x43c1a5814b0bc6 0x2abc5ab804f10fa 0x2e0c1ad83630136) (w 0x32b2284c2070056 0x10fc30187fb03aa 0x81c28488ad0ca6 0xc8c0a580211182)) (q (w 0x1e7c194886e8a13 0x12b438586fb0a12 0xac5c18631021e 0x30c0ba45098d9e) (w 0x20543c0824f03a6 0x224430188cd0ff6 0x19242e08c530c5a 0x8241428693104a)))) (q (q (q (w 0xc9415286b10626 0x178c143886f070a 0x21f408784a70696 0x2d5c02780771182) (w 0xd6c1398363155e 0x30e25f832306c2 0x28943a683fd0a89 0x180c40a8599073a)) (q (w 0x148c329862d0c52 0x142425f80c3115a 0x84460809b0d9e 0x52c23b846d0c62) (w 0x2e0c1b0835b04e6 0xa1619182070056 0x2c7465a83e90945 0x23042cc8593073a))) (q (q (w 0x209413089908947 0x18b43248651116a 0x9cc40a87fb0946 0x128e152836106b6) (w 0x194415088b50e9d 0x18ac2a985710c92 0x128c3018bb90c52 0x12fc4378385054a)) (q (w 0xa143878c210962 0x18c4010810f0646 0x11b404d8b5700ee 0xd8c0a5847708fe) (w 0x81c0158b8306b6 0xd8c04d86310216 0x2d5a085c20706b6 0x1a5c142cc69009e)))))) (q (q (q (q (q (w 0xe0c4fe86db01b2 0x2b342144509821e 0x15f44648cb50ace 0x824349839f1376) (w 0x30c18984b10dc2 0x192c087896d12f6 0xa1c1a0862d0c92 0xd6c13988c1094e)) (q (w 0x2d5c03b84bf06c2 0x1b342518cdc8a23 0x144436d80c3070a 0x31a434a86b1019e) (w 0x178c5ab8077009e 0x204c43e810f0696 0x1fec0b384c106c6 0x23041a0862b0c06))) (q (q (w 0xc941b0835b04e6 0x12fc253828710de 0x31cc06f813a8187 0x74c020815d02be) (w 0x1c1415288250f02 0x1061b183851a3e 0x1a5c55780c30a11 0x1fec0b380410db6)) (q (w 0x1944301806b102a 0x18b4315886f0c92 0xd2c04d82870682 0x230443e84a7030a) (w 0x12fc0a580211026 0xd841ad827306c6 0x106103802b1706 0x1fec41581670a11)))) (q (q (q (w 0xc8c1a0879f10de 0x22b432989550c5a 0x21f41a5809b0082 0x12fc01088131182) (w 0xd841ad827306c6 0x106103802b1706 0x81c402827707e5 0x22442de8be88187)) (q (w 0x1ac43783df0116 0x1d3c27f831718fe 0x30c130805d00c2 0xd6c01088c10136) (w 0x94206fc20706c2 0x334c3008615008a 0x297c3458ca30996 0x21c42fa8b3f0be6))) (q (q (w 0x37c004800d08fe 0xd6c139814b0042 0x15f2022c20706c2 0x180430a839d140a) (w 0x328c2df84cb19a6 0x2cfc2f98a5f0d16 0x3423f88710bea 0xd6c139814b0012)) (q (w 0xa8206fc20706c2 0x132c43d83f3005a 0x81c13085bf112a 0x1d3c039886e830b) (w 0x7e21efc815030a 0x209444882610606 0x21bc03580730e5e 0xf7c17f86030812))))) (q (q (q (q (w 0x52c022878101be 0xd8c01088c1021e 0x2e0c1b0835b04e6 0x31ea022c2070056) (w 0x336c261808d0f46 0x2abc610804f02c2 0x22b434b897b12ae 0x1b6c371851f0ca6)) (q (w 0x252c1418ca3016a 0x1ac16582cd070a 0x1024437846d0f86 0xbfc3018b3f06ee) (w 0x43c103814b03fa 0xd8c45f881310fa 0x2242046c2a504e6 0x1e041da806b0e5e))) (q (q (w 0x21ec16183f310de 0x2d610382610582 0x124c2de844b0979 0x22c27f85031122) (w 0x244c48880610f02 0x43c04d874f100a 0x2e0c1b082531182 0x11415282070056)) (q (w 0x23405a881481bf 0x2361398363021e 0xe74165c3a910f5 0x271c34c851919a6) (w 0x13f459a8b3f14be 0x37c130808d08fe 0x230404d814b008a 0xd841ad82730042)))) (q (q (q (w 0x116103802b1706 0x541c280410241 0x26c13083f310de 0x11b45298363021e) (w 0x92415285f508fe 0x1142a98bb9102a 0xd6c139814b0042 0x81c0158b8306c2)) (q (w 0x83c356886e811b 0x26c152808d0e9e 0x114464825306c6 0xac5c1836106b6) (w 0x1c0c063408d840e 0x22443c0844b0846 0x1843df808b00fa 0x2b84107800700b2))) (q (q (w 0x129c04d874f100a 0xd6c13988c1021e 0x2324103836104a6 0x2e0c022855314a6) (w 0x166046814b0056 0x23637286a10215 0x1042e080ab192d 0x1c3c2588c21196a)) (q (w 0x9841f98015011a 0x11b423f881500b2 0x154c2fa8a531772 0x84468810f008a) (w 0xd841ad82730296 0x106103802b1706 0x12fc43d8b2d09e1 0x12c4610839f196a))))))) (q (q (q (q (q (q (w 0x612022c273021e 0x2cfc2a98cd3016a 0x166103814b0bea 0x11b4046870f0089) (w 0x2400a880500b2 0x2344087814b000e 0xd6c13983630042 0x81c0158b8306c2)) (q (w 0x116020852d0c96 0x1e7c34d870915dd 0x9843a780030c0e 0x52c236847f07e6) (w 0x148c456810f040e 0x140202cc52d1122 0x1841438697049a 0x1d3c40280030c0e))) (q (q (w 0x148c456810f094e 0x11402c852d1122 0x2e0c10383610082 0x10f2046c09b0056) (w 0x18b40358287116e 0x29245328b1916d6 0x86443d839f0772 0x154c6698593011a)) (q (w 0x11402c85f5167e 0x148c29688ad1122 0x9cc020864b0c9a 0x81c04d835b06c2) (w 0x23040158b83094e 0x244a010c14b0042 0x21d448840418556 0x16f446140459296)))) (q (q (q (w 0x1843568be9041e 0xd84402836304a6 0x1dc045888906b6 0x43c103809b008a) (w 0x18c4458802b1706 0x101a022c2830042 0xcac2db88cf0b16 0x1b6c10783831186)) (q (w 0x181c04586970f7e 0x94c139816f1112 0xd6c1b0880506c6 0x2e0c08782070136) (w 0xa0c01086310056 0x114156806b054a 0x16614089ca808b 0x84318804510cd))) (q (q (w 0x1de40208866808b 0x43c0108631008a 0x10604d802b1706 0xd7c1b1807310cd) (w 0x1143bc804104a6 0xac5c1810f040e 0x267a020c0210c62 0x2f242038c3b0b16)) (q (w 0xe0c2dd832b119e 0xa9415c86db00d6 0x52c0c6894b0d2e 0x2aba022c2071162) (w 0x27f436d86b10d2e 0x233c3dd832b14d2 0x178c1758bb906ee 0x21dc087834b0296))))) (q (q (q (q (w 0x1742039c3630c62 0x26ec18984b10ace 0x1b6c370896d12f6 0x347403583850886) (w 0x193c48482a50ca6 0xfcc2fa8b271a62 0x36406d88cf0f32 0xc8c1958329019e)) (q (w 0xd2c0a5850918d2 0x14b413088771006 0x1dc2e08be907d2 0x1cc331807f1112) (w 0xd8c022807900f6 0xd6c139809b021e 0x2e0c020874f06c2 0x18c445882070056))) (q (q (w 0x2f24035408d8042 0xcac15282b9119e 0x1a5c36d8383070a 0x198c0b3808d155e) (w 0x154c46180730ff6 0x170403d80791162 0x219c022807f1112 0xd6c1b1836104e6)) (q (w 0xac5c1810f040e 0x1d3c01086310136 0x2c746a640798082 0x1fec2be83a9073a) (w 0x14b40fe8c970432 0x1ee2e08be907d2 0xe741118a651045 0x17cc23f847707e6)))) (q (q (q (w 0x1e403d826d060e 0x14b42e08be907d2 0x11403b807f1112 0x22c4087809b0296) (w 0x9841ad827306c6 0x81c0158b8306c2 0x18c443380410e9e 0xc9c10840458042)) (q (w 0x19944fe83130d5e 0x2abc02781610d62 0xe1436d869712da 0x30c00a82a51296) (w 0x17cc3dd847f07e6 0x178c175830706ee 0x200c087834b0136 0x9841ad836310ee))) (q (q (w 0x81c0158b8306c2 0x1de443380410e9e 0x15940108631008a 0xacc69c40798296) (w 0x1ac1d08c7b064a 0x1c5c17c88a70706 0x1a5c32585230db6 0x6344a58889138e)) (q (w 0x30c03b809f08fe 0x198c10c82c10542 0x26c0a585bf00f2 0x22bc40188b1021e) (w 0xd6c139836310ee 0xac5c1836104c2 0x219c020874f040e 0x8431880450ef2)))))) (q (q (q (q (q (w 0xe1410d853c80f3 0x1b944dd87170706 0x29cc387870b12f6 0x1ac45383a30962) (w 0x10b422d8c351112 0x5d432485c10b76 0xb043fd803b1a62 0xac5c1809b03fa)) (q (w 0x21dc45788031162 0x11b4433835b06c6 0x11fc1f9809708ee 0xd84130814b0bea) (w 0xcac476403b840e 0x1eec0b188cf155e 0x9b41bb80731772 0x11fc1f980150076))) (q (q (w 0x1e42a988c30bea 0x52c43380450ef2 0x84318810f0136 0xd84130835b04e6) (w 0x1d3c103802b1706 0x1fc19b40218082 0x2ac698403b8746 0x1d1445340418b82)) (q (w 0x2c8c50f88cf0882 0x127c1d684bf11fa 0x26c52f84fd0a0a 0x154c4c7852b1706) (w 0x11e42f985f717aa 0x52c01580211a6e 0x11043a288ac808b 0x23f45918a1f11ba)))) (q (q (q (w 0x141424f83ad097e 0x2e0c04d8a5f09fa 0x2f542a9898f0a56 0x34dc23c85f30bee) (w 0x18c40a5802b0042 0x33fc4024021808a 0xfdc1b0814b1392 0x942022c2070042)) (q (w 0x2efc33183f3004a 0x186c30f85f50336 0xa641498297060e 0x9cc2978c530aaa) (w 0x9840a5898f06b6 0x81c01083f706c2 0xca4090838280e7 0x1e63cf810510de))) (q (q (w 0xfcc27983af1275 0x17cc2a9847f08ee 0x185c31086530be2 0x1dec13080731972) (w 0xd6c139852f0056 0x81c01083f706c2 0x315a039c14b008a 0x9841f9807b822e)) (q (w 0x2a62046c2070a5e 0x297c23f808d15c2 0x9cc2978073164e 0x841fb836106b6) (w 0x1ce0a5898f040e 0xcfc446826b1111 0x34742c0806b06ea 0x18ac1dc86490ca2))))) (q (q (q (q (w 0x1a94523839309e2 0x7340e384d10a0a 0x66c0cb831b039e 0x2014570800700c2) (w 0x26c015808d0e9e 0xd0403980450a5e 0xd6c139814b131e 0x81c01083f706c2)) (q (w 0x201452f86a880e7 0x3423f811116c2 0xfdc297814b00e6 0x198a039c2070042) (w 0x127c2a9839d0596 0x17cc52f8b3f138e 0x52c4c7884f0bea 0xac039877b04c2))) (q (q (w 0x1141ad82730a5e 0x81c01083f706c2 0x30e1438078816b 0x25cc549856716dd) (w 0x219c3bc88c3069a 0x33e06186310f32 0x1eec1a683290165 0x30c318879910ce)) (q (w 0x194c00583771a3a 0xd8c2a98ca310f6 0x29c0cd803104e6 0x2ce1fb852f040e) (w 0xb04035833f019d 0x32e46398651054a 0x29c0cd803101fa 0x36668e83f70a5e)))) (q (q (q (w 0x219c3bc82b9019d 0x30c0e486310f72 0x347407e81970ff6 0x3642dd806b0b82) (w 0x2cc2bf8bb90cc6 0x66c5be8031131e 0x52c23f83f3014e 0x34dc05a846d04c2)) (q (w 0x1dec04d8b8306c6 0x9cc297802b00e6 0xfdc022836106b6 0x1fea061c2070042) (w 0x2cc5dc80c31762 0x11b423f83f3014e 0x1cc3bd8261016a 0x2e0c04d814b131e))) (q (q (w 0xd841ad82730a5e 0x34dc103802107ee 0x2372039c02b008a 0x1e63cf80790992) (w 0x4141c1869f05f5 0x18c43cc8867119e 0x17ca03cc44100f2 0xd6c0a5884f0e82)) (q (w 0x1cc01083f7040e 0x1e604680788167 0xd845c1809b100a 0x841fb835b06c6) (w 0xac0228d37040e 0x2cc23f846d00e6 0x73c0cb408d8296 0x234130805d0ef6)))))))) (q (q (q (q (q (q (w 0xd6c139852f0056 0x81c01083f706c2 0x3f4359408d808a 0x201457080610336) (w 0xd6c139852f0136 0x81c01083f706c2 0x34dc0398d7b098a 0x1e40468d1d008a)) (q (w 0x1cc059846d08fe 0xd841b180451a6e 0x2e0c01083f706b6 0x26c015814b040e) (w 0x123c06982d08043 0x27bc0a0830f05de 0x1a3c2648105065a 0x25ec3a1870f0d9e))) (q (q (w 0x11629789c08057 0x1ce45786391099 0x5a03cc4c50e89 0x2ac15d40178992) (w 0xed449d83030492 0x632046c6490c96 0x1ccc3e3409b921a 0x1f2c07b87d08167)) (q (w 0x30e0878cea816b 0x3542067c9a50e9d 0xbdc5e140d3854a 0x2f9c5fb83b1000e) (w 0x1f9c3ef40d99756 0x3de323884a81bf 0x5fa085c6010add 0x9245dd4111829a)))) (q (q (q (w 0xb8c2fa41218632 0xbb4358414d88fa 0x2ce05987dc82c7 0x18220bac64d1a69) (w 0x30bc65f41858936 0x193463842118832 0x23f4429421b8582 0x1b8c31f84ec849b)) (q (w 0x94615c8385101a 0x1e3c447825f0c09 0x275212fc8871116 0x23343b8426b83ba) (w 0x1d8a14ccd07052f 0xcac4fe42b98586 0xb2e22282a28577 0x2f2168c5c10e9d))) (q (q (w 0x2f62e885cd086e 0x52a175c64b0a9d 0xfbc5f442ef88ee 0x53e0a7831285f3) (w 0xbee41b810f0fa9 0x1e5a10bc2170e9d 0x2c5c2568837020a 0x21840dc87708607)) (q (w 0x89202bc0570f6a 0x16042b542258586 0x308463082fa860f 0x12ac28e84ad0956) (w 0x32cc4c48b1685f7 0x133423088088633 0xd7e512854a869b 0x119a0bdc0f102f5))))) (q (q (q (q (w 0x287c22a845b08ca 0x22f21d0cadf093a 0x193a1d7c6510676 0x27dc46743df8ca6) (w 0x55a203c8671072 0x82180c15d0602 0x13241ed4409859e 0x10666a0838687b7)) (q (w 0x14f448184c30f45 0x52c16d8020888b 0xf2c49085d088ab 0x6f43c643cb8792) (w 0x1ed20dec7830f26 0x162434e4461836a 0x1196466843900fe 0x119e295847915ed))) (q (q (w 0x24e224dc1d91449 0x230a24ec19d1682 0x1884163449f8c62 0x192c4fc42c78af2) (w 0xba4638893c8947 0xa84010814b08aa 0x60205bc9b1016e 0x3403380f9060a)) (q (w 0x12f62978722860b 0x14b4002c0050295 0xaac03e80548983 0x130620984c08997) (w 0x942138c271102d 0x130410342518886 0x133601489de8983 0x1d3a23cc4790295)))) (q (q (q (w 0xfc1f144ed9502 0xb7c103403f8756 0x193a1f1c14b0042 0x302456a44f18cae) (w 0x1c05287b289e7 0x12541f582e08a13 0x19444db84b71212 0x19242ed43eb8a62)) (q (w 0x101420584958bc2 0x1446050874e8817 0x1d3a28ecb110f85 0x7f450d451f98e6) (w 0x11fc5298aba83fb 0x88c69e45258c96 0x1b94583452797ee 0x27340ac45398e42))) (q (q (w 0x1fea2a7c0e30ff6 0x3ae2a780eb01e6 0x1522079c2c91255 0x64a164c54b088e) (w 0x11cc1dd4193811e 0x111e295839509aa 0x29fa1ddc7b70775 0x28c0f8847d024a)) (q (w 0x4962ae82f70152 0x12da0c9c1c90325 0x14ac591839d0216 0x1e4c48588aa8217) (w 0x75c1d044739062 0x11f632e86748743 0x148c1cb8a2509cd 0xe8c26284ae872f)))))) (q (q (q (q (q (w 0xf942828ac289ab 0xc7a273c50309fa 0x252c1e189dd0046 0x14f4287864312d2) (w 0x1f415584cb0e42 0xf0e2dd8850863f 0x269a265c65514a1 0x162c1e7454b8992)) (q (w 0x15cc214422f845e 0x194c6ad43cf8542 0x12a416b82b88abb 0x131c12d44a999ea) (w 0x1f2c3c68861045a 0xa1614281888ad7 0x15be3cc86310f3d 0x2c4a2bac5bb0e9d))) (q (q (w 0x33fc0a545779422 0x15fe6888a248af3 0x16163c9852f046d 0x11743948bd30f0d) (w 0x64e5ff81928b13 0xd3e1a78a3510f1 0x1e4c11b8b450379 0x2e143c345998e02)) (q (w 0xd3c0c984bd0b32 0x8dc0ce81950e02 0x16240de85850f26 0x1c0411b81bd0b0a) (w 0xeb20dec793033a 0x8de28d85191646 0x1e321a7cbd50295 0x1fc416451b837a)))) (q (q (q (w 0x23d445545858eca 0x160c23945898efe 0x22ac60188a51152 0xe8c21c8a7288e7) (w 0x43c03e88e08b33 0x16864188c030ee2 0x82c68c82330519 0x1a7435b869b0cd6)) (q (w 0x8ce4b686888417 0x235c46482af1a11 0x114c21345a580fa 0x17d40a545b18b72) (w 0x154623685510b6b 0x52a2c6c07f0b19 0x260446645cb943a 0x17661aa80208bab))) (q (q (w 0x842f0c93d0295 0x1dd22fac00d0012 0xfdc28e81a31afe 0xc4c104804a8347) (w 0x1e944ac86cf13fe 0x157c2c985910e1e 0x193425f8b251842 0x2dc22afc10f059e)) (q (w 0x215c1b1812313fa 0x14ac69b810f059e 0x180e01082df1706 0x2bbc30180030add) (w 0xc8c56586cd0e1a 0x157c3398629156a 0x192c2f7846d08ee 0x148c68e82cf0c9a))))) (q (q (w 0x14ac69b852f07ee 0xb7c22a852d1706 0x21722afc021040e 0x15bc0d586830ad6) (w 0x3474167874f0006 0x845c183f7021e 0x12c2fc8b568ad7 0x27fa025c10f00ee)) (q (w 0x48c02545f98c9a 0x8bc035856b0bf2 0x19343258ab50f4a 0x148c2958d37059e) (w 0x14b45c1852f07ee 0x8410382df08aa 0x157c483855f0ac6 0x12e295864d0a5a)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,123160269013145),(2,122058341539918),(5,1026919682631073927),(7,1026919682631073931),(8,1080966727188471920),(9,657604719695413264),(11,460550267830307604527801688089),(12,1188999232510689289),(14,68623707732133345900019043124610875426),(15,26296534923593984359268377),(16,178),(19,16624574905800796888285198),(21,6957173539756478022558477596229657),(25,589326561757607511420547874955),(28,62870046285209169762017416),(29,255041945254986797511415685137),(31,70125667467950870095929479),(32,932341891634372743),(34,87421711753366),(35,8523400165938068603033),(37,1121529913382027487),(40,747805852612901954708832616486),(41,15054083459546891345990),(42,71946493676246668789299004826024402958),(43,123155772473377),(44,15906472125),(52,16107151472),(53,1966192),(54,113643491624268673533354039),(56,828762946549137542),(57,1523813),(60,36574286124867380379582496),(61,999895335215243399),(65,13825949774),(68,13208332681419566997542),(70,77682634576291402467369095),(76,8523395675534191108231),(77,279803768244540444497489870862),(87,6862909458781305970822),(89,1116992773749678110),(90,4543650976843788991229304192106526),(91,71939498824637946537320590),(94,111230030769504917283151920),(97,103366957998188231465033759),(100,72846193135295276053045387),(102,1117005969499996217),(103,1085494517078237230),(104,708186330525489717430808944659),(105,1071952929722081295),(107,307039356319737415769300418588),(108,39549218675788661169020582969810010286),(110,511841506800300719987525046715560516452374),(111,711647914283884559),(117,534846620821112814623494684819),(121,279803768576604373966018437152),(123,1008908581313396769),(127,62871780292669494613074056),(131,86871888756769),(133,5192913426125158712197098904322248),(136,8117405160929678827668),(144,1040455770481967273),(145,15032655903),(146,601708682934576767230818246815),(147,113643491678320666228826199),(148,968387733096882311),(151,11142324371707046256678),(153,5903674256201889136746),(154,963870386419859607),(156,77380403125894095123636397),(165,242),(166,1094498968694907027),(167,26297162157928486757777430),(168,12550856883),(169,63774047033422728269185046),(170,564567458592767445992035500180),(177,282270278373169389826809610246),(178,4868313148474759891571151587090568),(183,132505043869835),(184,123155906789409),(186,601706263607026853846904520849),(188,133605428486346),(189,6936696433977102327948),(194,136355885293748),(195,1967611635298214628990811881299983),(200,1013422626637512849),(201,549710061689389226208951148683),(204,68010010169432699044372513),(207,86871888822305),(208,14765605023),(209,10604478497),(210,1026919682966642856),(215,279794095989347741577211330592),(219,702614872478982169),(221,53337301812014360908795231627752177681),(222,1008889883777048600),(224,123155504037921),(236,9445746397714729607313),(240,8855148803289835233310),(245,91819019944070),(246,94018043199622),(247,98416089710726),(248,124804368777350),(249,1094507216642728117),(250,92918531571846),(251,95117554827398),(252,99515601338502),(254,131953543487632),(256,995399432169300110),(259,186),(261,86743637538542289527496718),(262,15436562534),(264,827011653689239581708784320526),(265,601708682713170795202264613038),(267,92919940833326),(269,1004398935513636999),(270,113811198836895),(271,113810125013131),(274,9445854494551616905385),(275,819750800968704134),(276,9445746394416194773137),(277,71939572589096243238879400),(278,123155906756641),(280,1040450275608510671),(281,2547993),(282,277330306866150144393750085666),(283,75264598429087362048516253),(284,297137347494716231541116469282),(294,564565645203929936007949082760),(296,37783101264002722077868049),(299,554664238849610735929219137632),(301,279803768576604364068803043350),(303,41210936217151951820151936521968410656),(305,95669055742090),(306,1071958978312134825),(307,1072082975572320985181528924174),(309,37222116291050888817349565011710836872),(310,98967590600810),(312,62870562857093628412641416),(315,1040428282691068039),(318,1040450275608486038),(322,3189124992620875076991142087282901425968005126),(323,963853891463290969),(324,102816686727334),(328,279800745413397015364444094489),(331,708169407630230618701518069782),(332,708169407630230618701450911766),(335,73450656099156782761746600),(340,133603213631638),(344,7870367244415686452791706793541649),(345,123616834470152191827386402),(346,1540266),(348,8892357563211104788655),(349,36572404390318332344270870),(355,77682339419379025135214790),(356,633894217187867487858056233113),(357,71938724025357503626002578),(360,16040714286),(361,113810125013127),(362,118208171548817),(366,103366643679391),(368,72846193346994698733568198),(370,8966135551548611543186),(371,968389930576674995),(372,1026919682631073959),(373,8302039256846978121888),(375,1745107),(376,1950076232918024206),(378,164715609380834053906844411840907626881046),(379,69823878775441777262977166),(380,1071982069532442763),(381,846820507706706249576388157522),(382,111225787599529899735916561),(384,7969808679346279465096),(385,846820506821127387566534443087),(386,544757696257672148603311890571),(387,1612416770911297606),(389,14508844018487257410519054),(390,14094516383),(394,2515266397298923014271456770277404),(395,15906611389),(396,279805582297415733729571758112),(397,8117477215224577802374),(399,1393932703973444526819497204749006124823601169),(400,72846304049984285953097870),(407,71939572589096242903318574),(408,11806461178465904492561),(410,14765645963),(411,26297162157928485549760526),(413,9187564042676491460815),(415,594283158134495763015102373969),(416,9187505471138766872729),(422,75264044999740250368745617),(423,15168364722),(425,7932924198398517723281),(427,136351656902713),(428,55012581810496695578968118),(431,77379665184065854646059168),(434,16309215382),(435,8892357587953001930905),(436,133605160050823),(438,1085481323139948679),(441,96718677764131256539545629),(442,131951059410991),(445,968361341193633816),(447,16309362903),(448,11806425149670160793647),(452,188030850195478),(453,9445818464106941489360),(456,14794739153262386675778),(459,9445818458608913088665),(461,108202661326189092844003375),(464,77379665184065855115468945),(466,827042477460455760500823244872),(470,73450766964290252902662348),(471,5050916747929848845426131958620360),(477,69521425955105635693109454),(480,122601989398551),(481,1085463728604979342),(482,297137347494756763937762803746),(485,279801350429790208583092281358),(487,4827790432830462314599321404039310),(488,68916963067816319242567830),(493,68460434676540739978385475089243308057),(495,136905171411166),(496,102816485187731),(497,183),(501,5050926654774266365506549070626955),(505,9799024774),(507,1294366),(509,824254950418882710),(513,111611974221965),(515,11807033199944372977696),(516,51),(517,1085495068377850032),(519,123314603015258981840576578),(520,9445746390018148262041),(524,309519165554777856006695551008),(528,12986944724889504055321),(529,936862535504150670),(530,9445818460806728515729),(533,8523368657784717525126),(535,9445818460256570040465),(536,11142342363015744405542),(538,1085494515534741673),(542,34155733468823776454246414),(543,1121530462734844057),(544,136349642858551),(546,555399310875267255700511885950643375169565),(547,9187573049875075080398),(548,1085492868750647503),(549,1026937277300465809),(550,1121529912307687559),(551,999912379524694163),(554,1532085),(556,1085492869623087313),(557,1026944424327389329),(558,999886538987937931),(559,72846377850447738093035690),(560,8264843959344669401113),(561,87971601719435),(562,255044967754003262176997064721),(563,133605092352135),(565,1080987070167130256),(567,77379665184064755402530961),(569,5030631862445970836595770831593519),(570,999917329071677587),(572,1761491),(573,1071950180943773742),(574,9777071615334374522886),(581,11142342353119804121105),(586,1085497268139327664),(589,77379665184065855518089361),(590,123154967150625),(591,15436062822),(592,121508719665298),(593,1157541113449668755),(594,73752592536779443454320793),(596,73451135912689120964960431),(605,1013431972620640406),(606,10738720903),(608,1695927),(613,8892402627797768077516),(614,8781650092566124880007),(616,37887338828088984096860222884186153102),(618,103367622153040725921095702),(619,2398328957001978265617),(620,1026944424931434711),(627,67103131058016026829783054),(630,932338592696614958),(632,1117024664956960990),(633,4543789635498434097596882393235481),(634,71939498824640145560690827),(637,123709152665739),(643,1040445877024571527),(644,8486434621845811880075),(646,824252750724522122),(648,87420772114478),(653,123155503128600),(654,1277980),(655,1071953478471966766),(658,1157561459985367187),(659,74962256325246109491781767),(668,13023964330318157512736),(677,12618117929805699014681),(679,4381522941609189070584480781222035),(680,11946188883),(681,1884387),(682,16040878255),(685,1179664),(686,75264044999740253590356128),(688,1153054011731779792),(692,1042418959786412277015595376678),(694,12483493912),(695,1245208),(697,128106460790951),(698,16175194158),(699,7933009781636388438162),(700,14429806731),(703,8966144564247773503697),(706,7600878292668978028559),(707,8781587041620981964945),(708,7140022271288687504652877993533472),(710,100949475365900790123454481),(716,255044967790932804960025493521),(717,1117024664621465768),(718,1080992019110232232),(719,633900262407333434454298943688),(720,2676402520823317751747073096962196836840636447),(722,4868347794773201938262183125368849),(723,13577884564290185855023),(726,26296202859679909463449626),(727,1153045214430691488),(728,8892344075503846113422),(729,1008923972597653593),(730,15168323762),(739,1071959527262371886),(740,8781582520977380917383),(741,12550750355),(746,195611150781955346336275677201),(747,122060556312715),(748,12685107371),(750,9445818463005751771281),(752,102816350814342),(755,279803768576640410460558196758),(762,1532051),(764,1004405532986286222),(765,589328374371474593181169139854),(766,8966189594743468843147),(767,36572404367797585294180384),(771,10551893420373096783894),(772,136355885252788),(774,5608458770086332391440),(794,2398324455051618361358),(795,6457076578413041164321),(802,14508844000472858901004305),(812,14351864145614343323654),(815,86441406191725022686732313),(816,96723215973969593341706272),(817,1026919682631098536),(818,14942159955973048975366),(819,15089733908562725388294),(820,15089887040847405711394),(821,3449143),(822,34155991687204313848217632),(823,3514655),(824,3547439),(825,136904567415000),(827,2203913),(829,15237447501882203758617),(831,3350797),(834,3514641),(835,3547409),(838,3514649),(840,999886538719518865),(842,34457485285851971472023562),(843,3383583),(848,3547423),(850,1008928376013537436),(851,14499591248083033849922),(853,999895335282401419),(856,282270278373146871828672757766),(857,67102835910115246060339222),(859,3481903),(861,1544801200426909752),(863,9445854480807251869865),(864,10588822942266880737311),(865,1000285777286429105597358293021),(867,455612715245090992391564951686),(868,5829828728713110102049),(871,3547447),(872,968374536943952011),(874,12550856874),(875,10552181672741024563231),(878,1085463728873414795),(882,3547457),(884,16617236399593237087901235419493253126),(885,85768417288256),(886,711649014735487006),(887,1035908187906162790),(888,102264380407942),(889,15052993570294320398402),(891,3383631),(893,3481935),(894,255041945181199821217651351566),(899,1117015865104793657),(900,3449175),(902,3514711),(905,16309256407),(906,1080944184179867760),(910,3023201),(911,702641815480746012),(914,3481959),(916,8191322730618527293575),(918,47691247242401429464263490322118737945),(925,9187505493132019622091),(926,3579060207452397232153),(927,1094477526070108243),(928,136355885326525),(931,3579064710499651502097),(934,15101296842),(935,1425454),(936,7637740263871517638790),(938,999912927468445835),(939,29319698112943136232964110),(944,13577312604388730609711),(947,8412728726839155613899),(949,963870386419859479),(950,927828394321231905),(951,702645114417717281),(958,932333094467477639),(963,684627416971264024),(965,614090803816416128954730102918),(970,810742502202212376),(973,111225787599529898595065903),(974,1117015867252736089),(978,1026919683100868776),(979,918831641232777354),(980,77379554490087315173146827),(981,44131105699797613446176793),(990,11806997156854105505824),(992,114912791191690),(994,7896026202252887867535),(999,954879131560116373),(1001,9150404794861318774800),(1009,549700389471175567732370358326),(1013,80273610948672),(1016,927821796849270862),(1017,1008919575892967457),(1018,1008885488482263073),(1019,1008886590141939808),(1020,111225344855148633803726895),(1021,102816418250908),(1022,123155906379809),(1026,102816284000394),(1029,8486322008206566809616),(1030,34156139261156903793066016),(1032,8781686124661746294989),(1034,98967590600828),(1037,123155503726625),(1038,968372336846889098),(1039,96718529974000387191210001),(1040,1080959577744744497),(1043,4827785482278861670450123669446678),(1047,9482347117248062242940),(1054,9664700432),(1060,14362820694),(1063,14765670559),(1065,65289927079803932852248712),(1067,8966144543904526360744),(1073,549710667370013839715072196760),(1080,1094477525466300550),(1081,118208171581593),(1085,1121523314097250473),(1098,1121523315976298665),(1099,86441110935733452277014553),(1102,842269349062525062),(1103,8855473083357954695207),(1114,131949717233711),(1116,1071953479747092526),(1117,23879015370789649801011222),(1126,10551893412126692392977),(1129,1080987069696835665),(1132,10551749296938616537105),(1133,1040449725382910157),(1135,133605160050886),(1137,9187573055923462873261),(1138,12322934001327489499206),(1139,125359158403281),(1143,96722588789153246367678496),(1144,1044962119425318983),(1145,9150621011627119288416),(1147,19647110820264355939139598),(1148,3449209),(1150,1026940026482163865),(1151,3383599),(1152,36574286124865180886564896),(1159,8855148803293056737310),(1160,14508844018487257410486286),(1164,72241730450702581410390176),(1165,1071971074416623758),(1166,279803768724178326555694850080),(1167,968361341193633856),(1169,11142297321521979711530),(1170,467996347579388811331085910150),(1171,71939498793112199188775054),(1172,828762948495417479),(1173,11806425149669892284448),(1177,141302009815179),(1179,67102835910114692613480470),(1180,123155906691105),(1183,12322933991431280402446),(1184,136345952133207),(1185,12618117929806504124441),(1186,13577312604387119996945),(1187,10551974489564368805902),(1189,19647258394216945615552526),(1190,130873119857243647092449305),(1191,1013428124329910414),(1192,999917325514956953),(1195,3514721),(1196,67708074123674889355853998),(1197,1445708812874547232),(1198,91278068836016347458822161),(1200,29319845686869884500394006),(1201,80273610948732),(1202,1026944424931369167),(1203,7464674484083645453358037196857361),(1204,19647258394225192422604814),(1205,1026944424327389391),(1206,3383607),(1208,19647110851799450076315670),(1210,1544765462205054998),(1211,2810143),(1212,26599578080272879938953242),(1213,3383639),(1214,3088727),(1215,2547999),(1216,1292563332980850710),(1217,819735405792378934),(1218,1040432131183337622),(1219,9150593984536427307062),(1221,999887088878035091),(1225,130873119303291546473119766),(1226,999917878961684627),(1227,589329282578638968977779466382),(1228,999895335215218827),(1229,113811198828694),(1230,140752589545647),(1232,589328374445270574476238848157),(1236,85769021038653),(1237,103366643802251),(1238,12618009843414642122777),(1240,8781492448984833335435),(1242,14508844000472858901004302),(1244,8781650092016235233422),(1245,3481969),(1250,136351858475181),(1251,122059885232266),(1253,15906472108),(1255,133605831188693),(1256,1015867),(1257,2170465435547780508135207559380998),(1260,136346555850807),(1261,68177841561655),(1264,71938724056882700748931207),(1268,59),(1270,9187564041576107335884),(1271,13872496542762075086873),(1277,279794095952431733781381193750),(1278,19647258430258388293386262),(1279,1071959527396843662),(1285,113810661957767),(1286,8191327264457946112150),(1287,1013428127551529110),(1288,16309215434),(1289,13577366650333239574576),(1291,111611974123661),(1295,1026944424662982860),(1296,71939498950755776856178823),(1297,1121521666642092236),(1298,125359426871496),(1299,13872496542762007986201),(1301,1157548814124703886),(1302,1523776),(1304,1085491219147604166),(1307,140753663484126),(1312,77380439947296056504737945),(1314,123705729622155),(1316,977398780709625990),(1317,12987016787981636993041),(1319,1094496769738989718),(1321,133605831196885),(1322,123705729687699),(1323,123709958013085),(1324,12986944727638752886809),(1325,1153058410180837545),(1327,14899888333),(1328,10551929440923711389721),(1330,1071983718934585510),(1331,16926990841650492131688462),(1336,1544788004408262688),(1337,29319698144468883111936022),(1338,1026944424662892697),(1341,1292586425275514912),(1342,8296213655892576140887563882962958),(1343,1040449725517127830),(1345,26599578080273431238426646),(1346,1396214294534086678),(1348,16926990841650492131721238),(1349,29319698112917294823981078),(1354,557137701925110516157045162118),(1357,999910728445190283),(1360,62870636635062723996123271),(1364,1121520017039089872),(1367,10551929453568162258970),(1371,71939646596776410226475208),(1372,1121530463808970968),(1373,1117026313418997970),(1375,36574286156395326617550880),(1376,75264118786712700272099528),(1379,9445854496201219965081),(1381,11437373169657520209951),(1383,15101296850),(1384,87421443268750),(1392,95669055742095),(1394,1121529912979284173),(1396,1540347081171591238),(1399,12618009843415447429145),(1408,1504253408134668358),(1413,215421214094086426220741001247),(1415,136355885252797),(1419,12618036865563303231567),(1422,125359158263965),(1425,1121521666105204940),(1427,1121521666105114777),(1431,37783396393906147640672288),(1433,1687630),(1434,133605830910099),(1437,1026942774858563784),(1440,10738720910),(1442,113810125070481),(1445,9445854496201421496521),(1446,1121530463204868153),(1448,1026942774388785309),(1451,10551929453568162258958),(1452,134156727894231),(1453,1026942225639629000),(1455,1121529913046376658),(1458,12987052816778589241376),(1459,133605562744979),(1461,9445854489054595588249),(1464,64),(1465,7896134288640320413774),(1466,16926990841650492131713038),(1469,1040445877024710791),(1471,1022413884181561479),(1473,1490998),(1475,9482639882013656686742),(1476,4612122915974116933661),(1482,4464548965583463874585),(1486,1026944424931295389),(1488,12550840490),(1492,8781618567368733237383),(1498,133603280773267),(1500,1121529913046163637),(1501,1040428282691272873),(1506,4827785482278861670450123736801302),(1510,103915862720668),(1511,103915862761628),(1512,98416425255046),(1513,118208238706835),(1515,133605831139509),(1517,1040432681274695830),(1518,7896008173006608670781),(1521,67707557569739948162424879),(1523,1040455773166624934),(1524,1071982069532934286),(1529,11031603344631304355874),(1530,77380440032882043557167256),(1531,1071983720074961031),(1534,999886538719502471),(1535,963870386017198219),(1537,8486511180284925698087),(1539,9445818455309170581646),(1542,1035947225669755014),(1544,16107651184),(1552,12617969311018801094687),(1553,255035295166715121084143968278),(1554,279805581116675472230868787222),(1555,87971601784979),(1556,15033909344),(1557,12987070831177165439005),(1558,26296202859679909463449614),(1560,1121530461661241528),(1562,1117026313418735794),(1563,8191142586633432539271),(1566,103366643802285),(1569,824256600088977543),(1571,1085464278964977830),(1574,1071958427885191337),(1575,77380439933802303408644280),(1577,1099011915781652655),(1580,118209245339783),(1587,113260436381843),(1588,163425615864559321056148537350),(1590,549710667370013839713662861458),(1592,8781442908838773792903),(1594,1004399485672153223),(1603,12483543070),(1605,927820696397815889),(1609,1071953480082833547),(1610,941344690761965702),(1611,1071984816164249742),(1617,140752992321711),(1618,14898929747),(1619,896308694488260742),(1620,8117490741968861659293),(1622,1153046864033218717),(1625,12987016787981637378080),(1626,1035941172315086919),(1627,1117019159747502185),(1632,8191291231260732743815),(1635,124809469575347),(1636,15906463916),(1639,8412728729038313152669),(1641,124806650757288),(1642,8412557571359201657000),(1662,122608969900166),(1669,9150620988537844391975),(1670,133605965357206),(1671,279803768724178316658479456278),(1672,133605092892873),(1674,12322780866295170981919),(1676,11437373169657520111647),(1677,3367548648892260790728930442054176270729756678),(1678,1835104),(1679,11806425149670160719904),(1688,8781442908838773768327),(1691,1753174),(1695,102816284008587),(1701,9445746394416597434513),(1705,8781686130709462900941),(1707,77379665184065855450980497),(1708,140753663410351),(1712,14757953769650516557876),(1719,633894217187867487858123702425),(1722,11142189240628413808657),(1725,2031736)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568065 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17e403b812316ad 0x8be29783f70a46 0x1fbc448850b0dd1 0x14fc02783c71106) (w 0x50c530889714b2 0x540d58b750282 0x1d3c00182270ade 0x15f411f8cd3045e)) (q (w 0x255c1c484af073e 0x1b34346866f0e1a 0x34745c1810f1596 0xb3c22a864d07ee) (w 0x148c2978d370042 0x192c31383230a5a 0x17a410382df0a56 0x89e25f80210096))) (q (q (w 0x1a7415289bb0179 0x193412e822f053a 0x1ac2918d1d0a5a 0x6ac12d8b32817b) (w 0x2f43a780030ade 0x34745c1806b021e 0x164c2c58cd307ee 0x12fc11385810ae2)) (q (w 0x81c16f8d3708aa 0x14bc010804b0a56 0x1a52113c52d0a46 0x13c246816b82d6) (w 0x5040c48c210a76 0x255c0d584c716ea 0x15bc346866f0e1a 0x2f456580030d9a)))) (q (q (q (w 0xfdc68e8b83021e 0xc8c2c0857119a6 0x18a455c862514b6 0x178c2978523044e) (w 0xd2c16784550c96 0x14ac10382df1a6e 0x12e010804b0bd2 0x5d415089390dad)) (q (w 0x189c1ee824912b2 0xc3c18983230412 0xbec38786a10d9e 0x296c2368477097e) (w 0xb3c326864b0bde 0x43c29685230a5e 0x2f629582df1a6e 0x1c8415086a10dad))) (q (q (w 0x193412d8cb30e9e 0x5cc2804175821e 0x56c0ae826b07ca 0x1dc04b8c750136) (w 0xc64982a107e6 0x48c0ba84c70ade 0x165c30d824300d6 0x1154326824f0492)) (q (w 0x43c2918d1d040e 0x14b4599852f07ee 0xe8c24f8cb482b7 0x8943a741739666) (w 0x10b421b806b0c0e 0x12bc38786a114e6 0xd0c0ad862c82eb 0x5d425f84c70ade))))) (q (q (q (q (w 0x192c05e85eb0246 0x43c2918d1d05c6 0x2ccc29783f71706 0x12c2a9852d02e6) (w 0x8410382df1a6e 0xa7c11540bd8a56 0x15bc3d2800304ba 0x193425f84c70ce6)) (q (w 0x34dc2918d1d017a 0x81c22a852b05be 0x1e920adc04b0042 0x158403b874f13fe) (w 0x1a840358b570c0e 0x29cc387842d086e 0x1934325815b095e 0x2e0c08785231a3a))) (q (q (w 0x5cc599852f07ee 0x34dc025852d08aa 0x14ac010820705be 0x148c1fb8123017a) (w 0xaf4493404b8a5e 0x1d3a05ec64d0582 0x6a43ac415b8122 0x6b43c241758eba)) (q (w 0x9a0bac175037e 0x9e0f281e703c6 0x1d2c4a1873f144d 0x52c16f894d0e1e) (w 0x89616b814a83cf 0x52a113c2db0295 0x17bc0a5422f8be2 0x9ae2f9814a8487)))) (q (q (q (w 0x52a14fc5e90295 0x178c24042bd8bda 0xb6e23f814a85af 0x52a16fc5eb0295) (w 0xb8c0a543898c02 0xf1e508814a85c7 0x52a1eeca530295 0x2b940a544779576)) (q (w 0x12064e7814a88ff 0x52a246c8df0295 0xb940a5450196ce 0x142e5eb814a85cb) (w 0x52a2afcbb90295 0x314c0a54561976a 0x15ae61a814a8ac7 0x52a1b4c3690295))) (q (q (w 0xdfc0a5458b96b2 0x165e688814a86ff 0x52a2f4cd0d0295 0xd940a545eb966a) (w 0x17b62fe814a86cb 0x52a0bcc1790295 0xeb40a545ef90ae 0x15a62b4814a875b)) (q (w 0x52a2f8c8710295 0x7cc0a542138426 0x17ce471814a83e7 0x52a154c2a90295) (w 0x11340a545e38bc6 0x17e65af814a889b 0x52a2fec7130295 0x4940a5414d829a)))))) (q (q (q (q (q (w 0x42e085814a824b 0x52a300ca4f0295 0x14940a54447888e 0x119e233814a8a4b) (w 0x52a254c4a90295 0x8dc0a5457f8afe 0x12e025814a846f 0x355a0a5c7d30ed1)) (q (w 0xbac2a3449b8936 0x158444e835c85d7 0x180e23c89c68a8f 0x316429985f50ea2) (w 0x213c0bb89248c0b 0x1aac0508c5908f2 0xd741b086d10a66 0x502302c60504c2))) (q (q (w 0x243c2e742338466 0x1732307c7d90fa2 0x95a1e2c5cf078a 0x73c1ab42578e52) (w 0x18560e58cac8b9b 0x185e32f84c714f5 0xd1a30cc51705d5 0x29d417542ff85fe)) (q (w 0x10c5ce806f017e 0xd1e23c84fc817f 0x1004211461b8a2e 0x10942ee85731396) (w 0x33242ed440188ae 0x10043258427079e 0x170404f82a108ae 0xf3e15586fc813f)))) (q (q (q (w 0x4a200c52b096d 0x97411544258372 0x1faa115c1fb0b76 0x14cc5e9845d0e52) (w 0x11860e1846088bb 0x146c23081b710c1 0x742438b16836f 0x17a200ec97b086e)) (q (w 0x396172834f01ca 0x28405386370fed 0x1fdc0e287ea85cb 0x88c15144618026) (w 0x2dcc4404487814e 0x15ce30687708a67 0x12ea2ddc6050e9d 0x148c52b44bb8a52))) (q (q (w 0x205431888b08a53 0x7fe101820503fe 0x25120cdc52f0335 0xd8437842038886) (w 0x28c102cbd103da 0x1fda2eec0e70052 0x24e404985e98d92 0x12b44be86128c1b)) (q (w 0x24c22584228c3b 0x2994177839c8c3f 0x16f429684cd1372 0xb22310c1ff0052) (w 0x7fc29685171266 0x187e0ff861e8593 0x25aa31bc8210709 0x14b4266863f85de))))) (q (q (q (q (w 0x7fc26080e70276 0x18fe0ff863e8c87 0x108c27b83e91add 0x4d432186490c7e) (w 0x4ec01480310a5a 0x190e0ff84c101ce 0x191e3eb88d90ef1 0x1e0232dc6310f01)) (q (w 0x16965c186310b4a 0x200c468831f0ef1 0x16944338877115e 0x81c1a583f70b42) (w 0x30c218fc9390e9e 0x81c22a82df0bf6 0x112c224831f0042 0x34dc07e82ef073a))) (q (q (w 0x10b44dc8643005e 0x4ec0148031099a 0x7fc260852d01ce 0x16ce2d988dc8bf7) (w 0x1334177844909e1 0x1304073813b0a5a 0x13c60ff86430bf6 0x13c22fdc2ef0895)) (q (w 0x4ec018802f0c42 0x17ea278c4c101ce 0x48c1fb465d83fe 0x2c124803e8ce7) (w 0x19d632186728017 0x9ec1ce80f50015 0x31406583e90f4e 0x125c0a2844b0846)))) (q (q (q (w 0xa40128031000e 0x594065400b83fe 0x18c420340f5818a 0x1c3c372838510de) (w 0x2c9c0bf84ad06c6 0xfa43d382a5097e 0x31406580f509ee 0x3f4005865d0846)) (q (w 0x1c09a8d3708da 0x4ec0148031004a 0x13c42dc85c101ce 0x2e0ff86750982) (w 0x166c1ae81fb1799 0xe74314803f040e 0x7fc01082ef05be 0x31613f80c6807f))) (q (q (w 0x108c13883e9007d 0x17042dc8649000e 0x51c0e985fb0b7a 0x9409a800b0292) (w 0x39c09d80290062 0x2e0ff84c109e2 0x230c10782af0c89 0x196c012c8390ef2)) (q (w 0x168418f806b0886 0x17042de874f007f 0x232a065cd370b72 0x4bc3074025804a) (w 0xc4c36589bb0d6e 0x7841078021059e 0x32c3e387d70faa 0x16e43a786750016))))))) (q (q (q (q (q (q (w 0x190c27885c10b7a 0x2e23c84c101fa 0x7fc2dc84490999 0x3d60d687ea8197) (w 0x1ea2097cbd10041 0x25ac21484230c92 0x5160ff853108e2 0x15aa0b2c5350ea9)) (q (w 0x39c5e881f903e2 0x65c25a8a9482ff 0x13340bf80a30852 0x14d407386490ca6) (w 0xd7a0bfc63f0016 0x39c09b81cf0822 0x63c0a241ad83fe 0x14d425984b50a9a))) (q (q (w 0x5160bf863f0016 0x21b20c7c7a90845 0x18e43c688290056 0xdd420386610c62) (w 0x2464387819d0dca 0x12b427b846f05ae 0x63c25f84910e76 0x1334211874f0b72)) (q (w 0x2a401881171982 0x3f40a28d37035a 0x2c29a80e708da 0x13040ff817f0c7e) (w 0x5160ff82f88057 0x5fe2018b45142d 0x29c20c7c02b1a39 0x133425681ad885a)))) (q (q (q (w 0x34dc577856e83c3 0x12d4246427188da 0x1b3438682710966 0x3f401082cf061e) (w 0xfbc4c14271831e 0x130400580e70256 0x4dc26381e084f7 0x9c43c4827b1a6e)) (q (w 0x14d4073846d01fa 0x16e40c784c10016 0x4dc17780ca83c3 0x1304005853501ce) (w 0x260c19487868197 0x12cc25a862907d6 0xd5c32880cb0256 0x2c07381e10646))) (q (q (w 0xfbc48f40cb8982 0x13320f0c0cb0016 0x4dc2638aef035a 0x1e3441481e11a6e) (w 0x14d4073846d0196 0x16e40c784c10016 0x1bbc612874e8197 0x10ac1bd87511306)) (q (w 0x39c07e8715123e 0x12cc005812b0982 0x18820d6c0cb07de 0x130409b8031005e) (w 0x1e7a0f0c1ad01ce 0x2104464886f1846 0x219c194841884e3 0x1a431888390f32))))) (q (q (q (q (w 0xbbc225837504e2 0x60a034c1ff085a 0x11ac0ef87cf0bb2 0x27fc06081fd02fe) (w 0x2784151821d0b92 0x3f421480690e9e 0x13dc0c7802b0a6a 0xc400580a9005e)) (q (w 0x32c0f080e7026e 0xbe26081ad17fe 0x15bc16789fb10cd 0x840358b830c62) (w 0x1a445a827080d3 0xbc2e0874f0183 0x130406581e101fa 0x45c1f7812e805f))) (q (q (w 0x1bc2017c00b005e 0x32e00580e7022e 0x15b2097c0e70de1 0x4ac69b8c29126e) (w 0xac07e80cb025e 0x32e017800b0a6a 0x18943ce86b308e5 0x108c59d88e707b2)) (q (w 0xb7c69b8031022e 0x32c40284790be2 0x14d427f802b01fa 0x1d3c2dc86490016) (w 0xbc5f485bd0b82 0x1c82065c1ff0982 0x131468585891326 0x13fc28286b3130e)))) (q (q (q (w 0x6bc430412f9a6e 0x20c460187071152 0xb7c1ba8629025e 0x7340a48147059e) (w 0x39c07e813709a2 0x2c29a81970056 0x17043a785b90c92 0x13040178be90b7a)) (q (w 0x11e40ff80cb000e 0xae00585dd040e 0x812017c1c70d55 0x2a40cb40cb81ce) (w 0x67400585350196 0x14d40cb40cb8056 0x2c051802b033a 0x1154103400b8196))) (q (q (w 0x32e0ff839c8057 0x25aa097c1ff11f9 0x7fc50f414983fe 0x60e0ff845882ff) (w 0x3a0c7c1ff1445 0x7fc4f6400f83fe 0x7860ff8b22835b 0x2c720fec1ff11cd)) (q (w 0x7fc593420583fe 0x9fe0ff8a2084f7 0x1e9216bc1ff17d1 0x7fc22d42f983fe) (w 0xd760ff8964863f 0x2d6a1afc1ff0891 0x7fc66a439d83fe 0xf460ff83d087d7)))))) (q (q (q (q (q (w 0xbda201c1ff0cc5 0x7fc5a842f783fe 0xb860ff82e0880f 0x322208c1ff0ecd) (w 0x7fc2f740c983fe 0xeb60ff83ac8833 0x333a214c1ff1449 0x7fc5ce442b83fe)) (q (w 0xd060ff83408893 0x11ba22cc1ff124d 0x7fc27a445b83fe 0x11be0ff89a088d7) (w 0x6921b3c1ff06cd 0x7fc0aa41a583fe 0x112e0ff844a82ab 0x362174c1ff05d1))) (q (q (w 0x7fc65640d983fe 0xebe0ff83ae88e7 0xae21a6c1ff0699 0x7fc4cb42b983fe) (w 0xe860ff83a08923 0xe5a085c1ff0215 0x7fc05b439783fe 0x126e0ff849a816f)) (q (w 0x2f211bc1ff046d 0x7fc2ae40bd83fe 0x12d60ff857e8967 0x2fa254c1ff0951) (w 0x7fc30a40bf83fe 0x9360ff824c899b 0x1362072c1ff01c9 0x5b403241ff83fe)))) (q (q (q (w 0x1a1433780b90316 0x19435c895c80cb 0x16ac2d486f30cfe 0xf2c24485cf0ab2) (w 0x11f400c416d855e 0x2ec0f1802301aa 0x99c146818d0316 0x1ce433886a10d0e)) (q (w 0xabc525853d02da 0x3562d185ce8047 0x1c6c33889bb12cd 0x8e15780230e42) (w 0x13435c86850171 0xabc12c830b0916 0x19433b8036809b 0x1744137823b027e))) (q (q (w 0x634525853d0b9e 0x255c39880b90176 0x1ae447f86850cde 0x19dc0324037855e) (w 0x292c29e813f0032 0x663378957031a 0x2ea032c73701a9 0x95403286850032)) (q (w 0xe3401b828d0916 0xabc011838f0002 0x9f2000c077009a 0x21f200cc2310016) (w 0x78400c40238c62 0x8e0118876806f 0xf1a026c1510041 0xb0c150406587de))))) (q (q (q (q (w 0x2ee03b8b408173 0x1a841c380d30319 0x179455f40d38dca 0x35621b85830632) (w 0x2e209fc52109f9 0x215205cc5bf0432 0x6ac45640118022 0x62e0d8886e82db)) (q (w 0x8b40cf83a102e9 0x16e422b8ba88463 0x7245e983528477 0x3464027816284b3) (w 0x1b3c5578b570626 0x1f2a0b1c0230d42 0x5d43c68769034e 0x22b40e1886e82eb))) (q (q (w 0x99e160874e834f 0x13f423984a3105d 0x1e043ef85170326 0x6fc0d487c3115a) (w 0x67409e81b50386 0x1f7a0c9c30910de 0x5b6297852302da 0x21bc0da8a570f85)) (q (w 0x64c0d3816d08f2 0x17d4103416d82da 0x19ac204830e8327 0x7a404487fe834f) (w 0x14ac4ca408983c6 0x9be08a84e303d3 0x8d213ec2db0b69 0x92c0ac423585e6)))) (q (q (q (w 0x3c426e81d510a6 0x56608a83d081e3 0x274a125c54f0971 0x8c332428d8046) (w 0xb060118666855f 0xe4206bc02301ad 0x8c37943098046 0xc6601186a68617)) (q (w 0x346a1a9c0230cb1 0x8c634438d8046 0xe4601186b0871f 0x1521d0c02314f9) (w 0x8c17a40558046 0xf2e011840e85eb 0x11120ddc0230375 0x8c14243d18046))) (q (q (w 0x76011801c850b 0xe5a011c52b0c01 0x192416343978caa 0x103e291849a858f) (w 0xb2a0d5c1ab0c2d 0x104c10842cb8b82 0x11162df85268423 0x36223ec52b0c05)) (q (w 0x17142d340d98a62 0xebe29683ae8917 0x10a21d4c3a90065 0x2d43ee449b941e) (w 0x170416b40b38166 0x13fa05ac3ef014a 0x128e1f7852d0a26 0xb3c03e880b029d)))))))) (q (q (q (q (q (q (q (w 0x2e0c0108337021e 0x126c0838d3707ee 0x11b40058517043e 0xe7c2de850309fe) (w 0x128c0a48423084e 0x1d3c26083ef0a5a 0xfc1fb4427816a 0x2d43a784c10b7a)) (q (w 0xfc08783f6807f 0x109c26081451706 0xfc1e38d36807f 0xfe213849d07de) (w 0xfc10f800b0a05 0xb5a01fc3ef0a5a 0xfe1f7803f0b72 0x51660681fd0845))) (q (q (w 0x19246a580ff0d49 0xe4c22584ff028a 0xf1c00383bd07aa 0xbbc30f82d70b7a) (w 0xfbc01f852d0a06 0xa94034827081ff 0x19c0e980c70ed6 0x1dac0604069833a)) (q (w 0x674034852103b2 0x2d40b7874f01fe 0x87c27f84c10c92 0xf541c9844b0016) (w 0x16f41e38007077a 0x140c177861f05ae 0xfe1f7803f0a5a 0x28c00680070c19)))) (q (q (q (w 0xb240ba400d807e 0x67401f80a30126 0x28c0498107001a 0xd741d4400d807e) (w 0x16f405a852d0852 0x3062d2802480d3 0x1d3c060810f1705 0x28c4060c3f71a6e)) (q (w 0x24c05a84c107de 0x28c19a8069001a 0x24c06040c7807e 0xfc051800d00d2) (w 0x132c19a84c1016a 0x10a4063841f07a6 0xfc19a851506ba 0x140c005849a80d3))) (q (q (w 0xfbc296833500d2 0x20e4221800080d3 0x80a000c7651076 0x2dc4405889f1376) (w 0x24444da869d0b46 0x1dc0878b57004a 0x2e0a000c00106ea 0x3061cf8025866e)) (q (w 0x24c03b800105c2 0x19469b800d007e 0x140c27f849308da 0x1d3c26083ef0a5a) (w 0x60348d1d016a 0x2d400080c10425 0x34dc006803f00ee 0x13fc23680650982))))) (q (q (q (q (w 0xfdc1f7852d0a06 0x12ba000c03f0146 0xf6c0c6897b082a 0x10b408188dd0e5a) (w 0x2dc01580bc801b 0x96c00688d6807f 0xc3cf81030356 0x2284326864b0e9e)) (q (w 0x19645681b10b66 0x1c84034c22101a5 0x6c439e8421196a 0x42049c10310de) (w 0xccc0498437001a 0x1934325879f13d2 0x6c446e88911142 0x23c4029400d90de))) (q (q (w 0xbcc1598581196e 0x24041c183870c26 0x21bc46e8813117e 0x26ac1a8885a8023) (w 0xd8c07e8bd11516 0x24a44778bdb008e 0x1c6447c80110646 0x1c84372871712f6)) (q (w 0x22840d884371966 0x22444378065001a 0x148c456804b0b66 0x14ac296852f0fbe) (w 0x49c06a801c8023 0x1c6447c80111192 0x22844098cb30e2e 0x16cc46e852d1122)))) (q (q (q (w 0x21bc0d8852b0096 0x148c456852f0fbe 0x17dc2a982428023 0xa0461e401d88da) (w 0xc7442d83eb0272 0x235c325832313a2 0x16cc00683fb0022 0x12c4378065115a)) (q (w 0x14bc3ef852d1122 0xb02023c52b0a46 0xc2c06b83a1010a 0x240458084850866) (w 0x42400e804700f2 0x135458b80fd021a 0x22fc34b86f712f6 0x21bc0d888dd1026))) (q (q (w 0x22b402585b31122 0x232429787df0a46 0x14ac450852d196a 0x44c4d88070803b) (w 0x2744023892910b6 0x177c2c086130646 0x14fc2168c8b058a 0x193432587170e86)) (q (w 0x19400681b111ba 0x12c2d9889110de 0x14bc3ef8523115a 0x14ac296801111ae) (w 0xb14649401d803a 0x47446689630f02 0x81a023c0fd0226 0x14fa029c98502a2)))))) (q (q (q (q (q (w 0x324c38b82c51916 0x47402389630d2e 0x21bc0d888910226 0x235c00e822100a6) (w 0x21bc032800d0022 0x224429787df0c9a 0x12c2d988ad0a5a 0x1d2a006c5230a56)) (q (w 0x2f14036857101a6 0x9dc2ef8cfd0b02 0x10b464582c5085e 0x16cc296864d0c96) (w 0x6c429588a1021e 0x148c456852f0fbe 0x237400688410656 0x69c38c40118096))) (q (q (w 0xcac008801d8a7e 0x16cc46e88ad0362 0x210408785230096 0x228429787df001a) (w 0x43c00e40118a56 0x21ba00ec8a11082 0x69c34d40118022 0x22c3cf8947065a)) (q (w 0x43c456874f0006 0x22b40c587de808f 0x10dc4ed801c80a7 0x2284023801111ae) (w 0x22b429688910fbe 0x14ac02585b311ba 0x148c029800d1082 0xc1c2ef40118a5e)))) (q (q (q (w 0x1d3c03b82c50786 0x1c9446b860716ae 0x1e0421684370d42 0x1194539870f0e16) (w 0x444648cb509aa 0x34420810f00a6 0x22b402588dd0b66 0x148c45087df1122)) (q (w 0x1934295852f0a5a 0x534072400d8c96 0x2ac2e0827e8023 0x11e0408756803b) (w 0x1361a5804d10b5 0x41445082870b31 0x65a029c8a10f3e 0x1aac4b1406580ee))) (q (q (w 0x1d3a038c98b186e 0x340328071079e 0x232402988a110de 0x1c604083ce80cb) (w 0x1962b2843900c9 0x10344b1889d00c5 0x2b440d0807b0d4a 0x14dc20b83e5040e)) (q (w 0x1d3c0e383a3001a 0x14c032886f00e2 0x213a029c8a10872 0x14f4282819b15d2) (w 0x1be437b87090e2e 0x22841d1843900a6 0x29c0c9896280a7 0x1c43a780530142))))) (q (q (q (q (w 0x14e450843910de 0x14c3ef810f08c9 0xaa410340539142 0x14c026884080c7) (w 0x73c1cb404d840e 0x1f2c2c6876880a7 0x14ea032c86510d2 0x25ec4ab84ad194a)) (q (w 0xa12038c6db0dc6 0x50c06884af0036 0x1b34346866f0e1a 0x1f2200dc1011596) (w 0x57a042c8430362 0x139a049c34304f6 0x3f418940a1886e 0x2d62628a7a8147))) (q (q (w 0x2a22060c13b02b9 0x1cb2063c32d0202 0x2343a740d1885a 0x2f4c2958256811b) (w 0x3561f6840681a7 0x35e0f881ef0ad5 0x21bc3c081c51159 0x14ac095819481cb)) (q (w 0x71445240ff833a 0x8b2080c8650eee 0x17f4215820509c2 0x3fe07f81a306d2) (w 0x692042c0851095 0x47615082a3048a 0x1532093c52b0329 0x14ac095c549096a)))) (q (q (q (w 0x1dbc3f54139833a 0x5fc0ff845b09f6 0x2f4c07f813909a6 0x674093811b0a52) (w 0x247c02f8a2a8273 0x14742818acf036a 0x46c2b785290272 0x49e0ce852b024e)) (q (w 0x1c7c0da837b0329 0x6745e980ff0a56 0x51629589508273 0x4e40a284630edd) (w 0x118c3b44139833a 0x1fac0a2856f0366 0x2f4c07f81390f5a 0x2a6c3a64139833a))) (q (q (w 0x4420a2c5170a56 0x7e4439851701f2 0x49c2388139028a 0x3e60ce8bd301fe) (w 0x45442980f11929 0x44626e80ff033a 0x3d637680f50025 0x12da093c29b0e9d)) (q (w 0xc140be41398016 0x57e36e874e828b 0x17f20b7c2c50e9d 0x8b40cf818b8a2e) (w 0x2e0a07cc0f9034b 0x3dc12c863302da 0x3e428d81c1036e 0x46c1b240f7834a))))))) (q (q (q (q (q (q (w 0x68a07bc0f701f3 0x1ff20b6c0f70316 0x3dc0b680850c72 0x165c02f8038810b) (w 0x56410285e90086 0x11e41a383c714be 0x8b407f819d0a56 0x7e201cc93902e2)) (q (w 0x67403780bf049a 0x7e2037c03901fe 0x6741bb806f02f6 0x92a037c08501fe) (w 0x1bc0fc811505b2 0x21407f819d0a56 0x1122037c03909ba 0xbac0ab80eb0086))) (q (q (w 0x12e418f80e901c6 0x2140ce811508ea 0x9b2021c4dd0a56 0x10c0fb89630c62) (w 0x1be037803901fe 0x3fc037804303e9 0x329c5c340438072 0x44442980f10a9a)) (q (w 0x10c08380f5022a 0x3fc0ce852b09ba 0x39c29440438072 0xe4021819f03d2) (w 0x1bb40d487ea80df 0x38c070826a817f 0x1bc0bf81850322 0x15bc1a680bf07c2)))) (q (q (q (w 0x14ac021819f02ea 0xe404280ff033a 0x134c21581448087 0x125c18f406f80ce) (w 0x14a428b82eb02fa 0x1be033806f017f 0x10c0ce8067017d 0x4aa033c03909ba)) (q (w 0x674295823109ba 0x17f205fcb710072 0x186401c80bf0a82 0xe40ce817509ba) (w 0x2fc033806e817f 0x68c01c8043033a 0x4b45e985768073 0x6742958085032a))) (q (q (w 0x65c02f805d0072 0x10e01c819d0a56 0x7dc0df894f0f29 0x4c05881f903ea) (w 0xe45e987eb0c0a 0x4e07f819d010a 0x662033c2d50071 0x1fac00980670c36)) (q (w 0x2f4c07f852b0086 0xdea009c039033a 0x1fac25d8b450f56 0xe45e9801302ca) (w 0x1092021c0ff033a 0x10c0cc871f00ce 0x3fc00981650fd6 0x4e0ce803917a6))))) (q (q (q (q (w 0x6742958951036d 0x1172021c0130072 0x146c0e080d30386 0xe4009804310e6) (w 0x82414d4013833a 0x309c25e80ae8073 0xb8c25e81328087 0x1ff440d87f50086)) (q (w 0x67429b802110ce 0x8f4124857c8087 0x1be07e836480cf 0x17dc3678a8504d5) (w 0x21629d80790e42 0x78408583950759 0xfd41848d60815f 0x184c07780ed079a))) (q (q (w 0x14fc29d8c2b13de 0x255c3a181410286 0xc3c366896d0d1a 0xcb401085e3059e) (w 0x9743a740bf899e 0x386317800c81a7 0x1e72071c52f0459 0x1d3a073c52b0096)) (q (w 0xb3c2a840e990f6 0x3ae107839b0626 0x79a073c52301cd 0x11143a740ed8666) (w 0x2164319800c81df 0x13cc31d8b9481e3 0x21240a8800d17ba 0x3d66bd852b10be)))) (q (q (q (w 0x2cbc5ca863d00f1 0x9941a440f78666 0x544112864d0952 0x197c06881aa81ff) (w 0x193432580ff0e9e 0x1a43a740d181ce 0x304465982f50e42 0xccc073864d01a2)) (q (w 0x40c010815100e6 0x13542fb86ba80d3 0x1a42a9820d0486 0x20c081801708da) (w 0xccc0108151190e 0x2dc4297852d01ce 0x5e0708d7b01ea 0x14bc3e880ed1851))) (q (q (w 0x2184455852b1126 0x19ea00bc0e3002e 0x14ec042871708da 0xb3c4ba89ac80d3) (w 0x20e07b800c80e7 0x14ac69b80e701e2 0x39c0414085945a 0x20a441f852b1a6e)) (q (w 0x2f405b4083802e 0x6c0b48232817b 0x21b400f85ad061e 0x203c01082cf06ae) (w 0x5aa00dc34b1a6e 0x50457789ef091e 0x25b4346870d0e86 0x299c187804f0d9a)))))) (q (q (q (q (q (w 0x1a401082cf018e 0x384073801b065a 0x14ac297876b1a6e 0x20c042834b002e) (w 0x69a00dc52f07ee 0xfc6144069865a 0x2d5c30380770e9e 0x1934034869b0532)) (q (w 0x14bc3e8852d1102 0x1dac00d88311156 0x14ac00b8d370a5e 0x151a00bc52301c6) (w 0x1d3c3ac84190436 0x27f4045807f06c6 0x1e241ab876b14ce 0x15b401082cf02a2))) (q (q (w 0x148c0de852b0f0a 0x6e29780170f1a 0x5c00d852d0f1d 0x6e17785f8802f) (w 0xc3a00bc04b002d 0xafc115403f8652 0x7940f1828e80d3 0x2160ee86c68107)) (q (w 0xaa2063c1ed0da9 0x34fc62180c70226 0x31e00b800302a2 0x233205ec64d0179) (w 0x3205ac439016a 0x35ec05a87790c62 0xd62006c52b1a6e 0x178205ac0bd012e)))) (q (q (q (w 0x24605e80970122 0x115400b8003001a 0x14b459982070042 0xac41b586c2801b) (w 0xd4c1c782af0662 0x1d5c39083e70dca 0x161421c874716ca 0x20fc41c80b50eca)) (q (w 0x20b441987e1130e 0x424087810d1052 0x115401082e3001a 0xd2c29680170006) (w 0x81c29580c71a6e 0xa5a006c52f07ee 0x1154010869b0122 0x20c438383c1034e))) (q (q (w 0xc00687d11102 0x31c297852d002e 0x14bc339804b040e 0x363608b568007) (w 0x2f9a001c5230005 0x195451b401783d6 0x16fc3a7404b8006 0x2d60018ca28123)) (q (w 0x2f60f18431100d 0x144c28a81ff0759 0x31c2088178818f 0xe43a740d18032) (w 0x13602687808073 0x10f2070c00306cd 0x38e2628437030e 0x13f200ec01d0e9d))))) (q (q (q (q (w 0xc05040e78006 0x25e04b874e8143 0x16e432a859f0b61 0x19542298c070006) (w 0x283406540ed8006 0xc35940f1825e 0x19c4041805481eb 0xc9c15b838680ab)) (q (w 0xe5426f83ac8107 0xc06a40ff8726 0xc3288d5881ab 0x41e1f28d148207) (w 0x32a084c2b30795 0x11fc057410b8b22 0x7c400b40af88f2 0x4361c48ac6802f))) (q (q (w 0xbdc390807705e1 0xd1c28284990a76 0x29fc07e8019097e 0x229a088c00308f2) (w 0xbb41c840438086 0x83c04383130622 0xc078404f809e 0x32c1d3812f0272)) (q (w 0x13c0c640f18006 0x44e35086cf0312 0x236c1f4840502f1 0x4ae2168420822b) (w 0x1532096c0030d55 0xc2a2412f8006 0x4e6001864e8267 0x140a0a0c00309fd)))) (q (q (q (w 0xc27c41438006 0x5460018194828b 0x297a0abc0030fc5 0xc1ee41598006) (w 0x5ae0018a3682d3 0x31b20b6c0030a01 0xc5fe417b8006 0x5fe00189c682fb)) (q (w 0x33020c2c003189d 0xc66341878006 0x26600180988317 0x1a420c6c003067d) (w 0xc2eb41918006 0x65e0018998832b 0x113a0ccc00310c5 0xc352419f8006))) (q (q (w 0x160018004834b 0x26e2019c0030065 0xc03d41ab8006 0x6c600183de80f7) (w 0xeea0d9c0030921 0xc25941b58006 0xbe001802e836f 0x1c209fc003027d)) (q (w 0xc0c3c740038006 0x16541c5407195de 0x114c19d83af0266 0x7c43c541bd8b72) (w 0x70e10a874e837f 0x1d3a055c0ab0e9d 0x29c3a741c58446 0x2c614180b0814f))))))))) (q (q (q (q (q (q (q (q (w 0x1d3a0e9c29d0e9d 0xa0c13141d98586 0x7a6130874e83cf 0x1d3a0fbc2210e9d) (w 0x2943a741f9852a 0x2b6056874e814b 0x170a0ffc2190e9d 0xa4c3a742038506)) (q (w 0x84e2aa874e841b 0x1d3a10acb7f0e9d 0x31343a742199776 0x87e623874e8437) (w 0x1d3a110c5630e9d 0x61c3a742239336 0x89664b874e830f 0x2b82115cd310e9d))) (q (q (w 0x4b43a742318506 0x8ce2f6874e825b 0x1d3a064c0c90e9d 0x10643a74197832e) (w 0x92e44a874e8493 0x17c2126c2831009 0x117c3a742578506 0x97622c874e84b3)) (q (w 0x1d3a130c9250e9d 0x11bc3a7426388d6 0x87610e874e84cb 0x1d3a0cfc283033d) (w 0x34fc3a7426b886a 0x2d605a874e84db 0x362019c2830065 0x4a43a740d98506)))) (q (q (q (w 0x9c6141831a8253 0x1d3a03dc07b0e9d 0xb2c3a740418082 0x9fe15c874e84ef) (w 0x1d3a140cc710e9d 0x14243a741218242 0x2de05b874e850f 0x1d3a147c89d0e9d)) (q (w 0xa0c31b402f805e 0x1a6034874e8507 0x1d3a04fc09f0e9d 0x26743a742938a8e) (w 0xa5e243874e852b 0x1d3a14cc7510e9d 0x2e43a7429b85ca 0x47608e874e8173))) (q (q (w 0x34da081c1030e9d 0x1654065429d8026 0x5443e28b408543 0x18b2151c013033a) (w 0x9ec328810d0542 0x1f0c0dc8780821b 0xaa622b85868543 0xba2157c1cd17fd)) (q (w 0x57418089c5047e 0xac62368142847f 0x4a400581e10801 0x36200ec01d0766) (w 0xdc00c8399024a 0x138c00c40d98b7a 0x13a417784a4824b 0x16f40d983890a32))))) (q (q (q (q (w 0x1de40dc87ba8253 0x6e63298a408367 0x6b2154c5b90551 0x6b62dc835f1022) (w 0x7c60f881ef045d 0x136c23c81b51551 0x9c402f80b0836b 0x145c5a084bd02a2)) (q (w 0x10a42d741cb8396 0x116a114c1d10452 0x8a427284eb0852 0x13446442298ca6) (w 0x9c632b8138809b 0x81a113c227040d 0xd6c10342b38bc2 0xae61b08206856f))) (q (q (w 0x81a069c0d3040d 0xb8c10341e983d2 0xb061aa8206857f 0x81a161c379040d) (w 0x157c10342c58b96 0xb2e16e82068593 0x81a16ac5c7040d 0x27a402842898512)) (q (w 0xb662f5820680a3 0x81a16ec9e90629 0x1fec10342498492 0x936126820685c3) (w 0x81a12bc257040d 0x98c10342e38daa 0x996132820684c7 0x81a0cfc19f040d)))) (q (q (q (w 0x27a406e41f383e6 0x16002820681bb 0x81a136c26d040d 0xa1c103414d829a) (w 0x2de05b8206850f 0x81a142c9e90509 0xa3c10342e59742 0x1a60348206851f)) (q (w 0x81a149c293040d 0x27a40b142e98b76 0x81e2b0820682c7 0x44a027c9e9009d) (w 0x14140a0411393d2 0x13b412e42ed87ca 0x9f2178c2d505a2 0x276a13ec28f0566))) (q (q (w 0xb4413842f38c62 0x232417e877684e3 0x12c42b388651186 0x78c2e8828501b6) (w 0x1a840b1897b1376 0x59c39087170e36 0x1414290853d12c2 0xd40c6800b01ce)) (q (w 0xb5c1f480cb0756 0x1ac68e83f7021e 0xa9412382671706 0x7402082171a6e) (w 0xb640f680150156 0x9c4164801b0806 0x34c2f1855305a2 0x99c140401d83d2)))))) (q (q (q (q (q (w 0x1314071897881b7 0x2ccc1fb8d7b02e6 0x34dc5c1806b1a3a 0x38e0f4801d08fa) (w 0x18ac03b86490449 0xb7c1a0833714b6 0x5fc2b784bf08da 0x10dc087873d14e6)) (q (w 0x2ccc1fb802102e6 0x100c5c1806b1a3a 0x11f469b80e30592 0x154c06981e9003a) (w 0xfcc05582f0803b 0x4071c1930056 0xe20b1c01d05a2 0x1204073403980ee))) (q (q (w 0x142c2c584790c12 0xbe41ea8092831b 0x32c1618177091a 0x4c4250813f03c2) (w 0xd942fe8159000e 0x24e23c82b508fa 0xd3c285818d0036 0x58c00e85530022)) (q (w 0x2d5c01c83128023 0xe636786a1021e 0xd8c152838516e1 0x4c616786e50072) (w 0x239425883e50561 0xad409886ff0e1e 0xfdc0108173021e 0x2e0c0358d1d1666)))) (q (q (q (w 0x740b180111a6e 0xa22008c3e30ce6 0x10200ec33d0386 0x30c447404183b2) (w 0x261c26287dd118e 0xfda061cd3705f6 0x1c3c3508b8316ae 0x220401d87708263)) (q (w 0x30c41887d1114a 0x1dc2368d370262 0x104115817f08fa 0x89c124827f01b6) (w 0x7a401082c10566 0x1e4a01dc0110aea 0x250c06183d7047e 0x2cc09885db02ee))) (q (q (w 0x102c18b80cb0a42 0x50423682ef0a0a 0x17c69b813b0286 0x1dc0fa82870466) (w 0x85c1208d7b06c6 0x87c15a88b904b2 0x89c15f827f05f2 0x1a42ba803b0042)) (q (w 0x5bc04f403b8022 0x17a404b80b68083 0x5bc020817f05b6 0x8b40b889390192) (w 0x4403485750076 0x22b402688908077 0xec08180108083 0xb44071401187c6))))) (q (q (q (q (w 0xb0458782208077 0x100c19c828880d3 0x7600e80d303f2 0x1e7433080031a39) (w 0xacc28f807b054a 0x3f40058b710b6a 0x34dc16880010446 0xe008855305d2)) (q (w 0xd5c03880fd12e9 0x11b4053807b0336 0xba469b817f0566 0x1ac2ba8263059e) (w 0x12ac4bd87171966 0x11dc5c1817308da 0x8401589411666 0x154c1748d3702d2))) (q (q (w 0xe68e80030022 0x8745a08c670535 0x44001819d00e3 0x64c14c400387c6) (w 0x15ba04fc0110002 0x841678b71007e 0x1c84367822301fa 0x1ec0c3842d0a7a)) (q (w 0x2c0738505013e 0xfe00882231706 0x14445ff802f04c1 0xacc149828f032e) (w 0x4417480210326 0x1ac26385e6805f 0x3f40b98b330ade 0x29c03d819b0206)))) (q (q (q (w 0x34dc001803f005e 0xbe68e801105d2 0xbc0ce80710021 0x74286819a805f) (w 0xc01782e303d2 0xeac48d40038022 0x2b3a008c1490196 0x42017c51305de)) (q (w 0x63413e8d530156 0xb44000803b0aa6 0x11da008c003005e 0xc01784790aa6) (w 0xfe0f4827c8077 0x22e423d823d04b9 0xcba038c2e505aa 0x145c1be8bcf03f6))) (q (q (w 0xb94038805f0282 0x1bec032407b8572 0xc3c59982bb0d96 0x7540eb83570ed6) (w 0x34dc1308b8308e6 0x35ec1b180110076 0x1ec2ba8649059e 0xfc15c82c503de)) (q (w 0x27e00182930aa6 0x1dc1fb81730049 0xec69b846d013e 0xa4c58782430022) (w 0x962a98003005e 0x27e3a687c10265 0xcdc03f883d01bd 0xfdc59981731706))))))) (q (q (q (q (q (q (w 0x84113840301b6 0x1c069817f08da 0x4401d8d37004a 0x1104207814a8157) (w 0x1fc38786cf1596 0x2e0c08783370962 0xb3c1fb8b3302e6 0x2ac3248069056e)) (q (w 0xec69b8003005e 0x94003817f08da 0xaec5b840258022 0xd8c1fb8b83021e) (w 0x35ec15c82b5059e 0x9601d8d37004a 0xee1608b0f045d 0x1a6123824103a5))) (q (q (w 0xfc203fc2f313b1 0xee0f4803b1952 0x1c2c37d81730839 0x1db417584bf05f6) (w 0xfc403b809707fa 0xad403d807101ae 0x11b41f2803b05ca 0x14a40a086490a4a)) (q (w 0xc01784730a2e 0x68c2a9829d033a 0x2b02012c0250022 0xee3298479030a) (w 0x3f43b584db0045 0x2ae127859c80f7 0x12fc26d82fb1a6d 0x6dc0a381988167)))) (q (q (q (w 0xd941a7803b096a 0x6d426d847f08f2 0x11a416f8b4a816f 0x1d3404f83fd04da) (w 0x194c14a8103159e 0x17c1308292813f 0x50c0bf800703d2 0xb841ec862505be)) (q (w 0xc7c04f85170852 0x6c1648653052a 0x2a8204fc1b10426 0xfc106840300ea) (w 0xfe10980d303d2 0xdf45e7803d0189 0xb8401f82b504c2 0x56c04b82b2807b))) (q (q (w 0x100a01ec2e1007a 0xfe06983410d7e 0x1c104815302fd 0x2f3c1678261024e) (w 0xc940844007856a 0x106c4a587730906 0x12bc2588089185a 0x1c9c03b8065127e)) (q (w 0xe400386ff0e1e 0x1ac5c18173021e 0x2f3c1b182cf1666 0x76c01f83f7056a) (w 0x145421482e1007a 0x27c099812f0a2e 0x2dc69b82c90206 0x194c14a81b10426))))) (q (q (q (q (w 0xd2003c003004a 0xc8c10486270156 0xb3c16f8acb0626 0xfdc0108b8307e6) (w 0x1c3c09886cf00ee 0x6540b6846d0166 0xedc03d813502b2 0x13ac277818f0852)) (q (w 0x40c05b8d37000e 0x6c41098653052a 0x68a003c003004a 0xd60ce865308e6) (w 0x1e01280070006 0x2d0463380a707e5 0x4144ba4025825a 0x2e0c0b9856f0a96))) (q (q (w 0x173401082cf1af6 0x34dc0018025039e 0x46003801105d2 0x66c0cb80a70f0d) (w 0x6c201cc0fd020a 0xf6008800305a2 0x1c00181cf0049 0x296c5fa8248804b)) (q (w 0x66c07e84ad097e 0xacc23682df014e 0xfe1748d3702fe 0x1961748bff032d) (w 0x1b3c187832916e1 0x2e0c2b7870f0072 0x64c01082cf007e 0xba469b802500ca)))) (q (q (q (w 0xc0088653000e 0xb0c1664003807a 0xf8c001400784ca 0x3bc15e817e8007) (w 0x7a405a82b3011a 0x15ba008c0210006 0xd5c1fb8b8316ea 0x3ec09d854302aa)) (q (w 0xbc1e381410a2a 0x8411382cf0cae 0x2d416189c500ee 0x7140f5807100be) (w 0xb14001809103a6 0x9600882b504f2 0xb40f8805f0315 0x8640908067053e))) (q (q (w 0x89c162802505f2 0x24400880710042 0x292406040258006 0x99c0338175005a) (w 0x86410d806904ee 0x68c16182f903fe 0x1c4012819d0026 0x441628227056a)) (q (w 0x4600180910042 0x33a012c32b0019 0x176a01cc0b9005a 0xe4124403d80b2) (w 0x7a400182c10566 0x187201fc0110042 0x16041ab876b0f3a 0x11b4250840b010a)))))) (q (q (q (q (q (w 0x5040d28d370276 0x17c17f82330286 0x87c0e282b302be 0xbe413f8d7b0586) (w 0xad417282b900e2 0x195401f826b058a 0xc0488011016a 0x64c147401187c6)) (q (w 0x5fc15e8020807f 0x92c074803f076a 0x4406981e90806 0xf1c52440598006) (w 0x164c10d829f0c56 0xad4003824b01d2 0xacc052815b00be 0xc04880710572))) (q (q (w 0x14cc2ea8572800f 0x5741fb8c210ed6 0x12416386230262 0xe4c5c183b9156e) (w 0x62c0a181a508da 0xf1c09d8d37059e 0x2f3c0fd81d30412 0x17c00381dd06fa)) (q (w 0x2d415980a502b6 0xae416280110362 0x1640388077056a 0x334a003c0030122) (w 0x2fdc0e980e904f2 0x1c400381c5005a 0x440488059056a 0x17443de40078006)))) (q (q (q (w 0x1a7434b89bb0db6 0x6c43398006805b 0xac00180110122 0xb8a003c0110206) (w 0xa2419c811d003a 0xc048801103ee 0xc40334007800e 0x29c077819b042a)) (q (w 0x34c201803f0122 0x6fa008c0070006 0x4414b82c504c6 0xac00380030122) (w 0x29c018819a8023 0x4420180e9007e 0xac06980070006 0xae413181ee8023))) (q (q (w 0x4414b82e5058a 0x4600380030122 0xe4c532803d040d 0xe405683b9051e) (w 0x2e42c781d9019e 0x244069840303fe 0x44003800305d2 0xa5c16280d6803b)) (q (w 0x1c0488263003a 0xac00881030006 0x1e216891a8007 0x461348bf300a1) (w 0x1dc2dc84571235 0xe607584b0803b 0x20c21880111a3d 0x2f43f44011855a))))) (q (q (q (q (w 0x25dc26a403d83ca 0x1d84459403f8c0e 0x1e02024c5570ab2 0x2c2028c79f081e) (w 0x1665a081510052 0x23c0cd82af1681 0xd8c12982b480cb 0x1b943388d1f0516)) (q (w 0x1e04645804680cf 0xe2023c5b31122 0x71c61340398746 0x27402b81c108c2) (w 0x5940a88b410052 0x11c4564029833a 0x74404a8b40808f 0x2a45bd80ec80af))) (q (q (w 0x10244fd406988a6 0x15bc167863480e3 0x2ccc0458b830042 0x15ba03acb710006) (w 0x1d41fb407b8652 0xb3c051407587c6 0x95a042c34f06ca 0x70403282a30012)) (q (w 0x14140d040098006 0x22ac47985688113 0xc4188c03114a 0xe245a6891c811b) (w 0x5640658505073a 0xf1c07f85fd06fe 0x1ac009800308f2 0x23e5998b711a3a)))) (q (q (q (w 0x17c09f82010569 0x17f423e815900c2 0x1862238479078e 0x1c2047c075011e) (w 0x1e4c4188091820a 0x20e45098840812b 0x3cc38d83291376 0x10dc15684c70842)) (q (w 0x1ac68e8b330ade 0xc5b880750012 0x682047c08f1a6e 0xc6437a83a507ca) (w 0x14141fc84890792 0x24743fc8cb30cda 0x1bdc15684a7086e 0x12437189570db6))) (q (q (w 0x4c49586e11376 0x1be0378070812f 0xc00987931062 0x1e3c037882c813b) (w 0x1d42b2809d012e 0x23c1ab800316e2 0x25a04fc06b0026 0x97c5c18085041e)) (q (w 0x25b404f8553011a 0x1ac49586db0dbe 0xc5b880750026 0x20b2042c08f06ae) (w 0x254079878f0122 0x34dc004879d00d6 0xc0478357010a 0x182042cb7100ea)))))))) (q (q (q (q (q (q (w 0x1ca030c65102d6 0xca4082802102e6 0x18469b8b830ade 0x214328816b16e2) (w 0xad2030cd1d00ea 0x3f44fe857906c6 0x841b282cf103a 0x15e423e40738026)) (q (w 0x1cc5c14085856a 0x2dc4030835700e7 0x1d04427408d80ea 0xac173858b010a) (w 0x3dc420408f8042 0x2463c48831107e 0xb2c3e181c9008d 0x3d41b180bf07ca))) (q (q (w 0x3dc082801f117e 0x34746bd856f059e 0x2dc4001879d0042 0x23400480611a6e) (w 0x34dc5b8809100ea 0x23400480610f3a 0x4dc0a8400980ea 0xa42023c1d100ae)) (q (w 0x84035856f059e 0x2dc410180af1a6e 0x6c4001819f0546 0x15e00480750ca6) (w 0xc5c1a282450929 0x6d401d808506fe 0x6c40f9865302d6 0x1e0435b8d748077)))) (q (q (q (w 0xad431886cb04a6 0x4141b189a9061e 0x7e599856f003e 0xb3c01d8d3700f6) (w 0x15c0c181f305c2 0x67c151802f16e2 0x133411481b10006 0xbe00480750ca6)) (q (w 0x10ec39c879b1081 0xaac41c883b00ce 0x20b411487650102 0xbc5c1403b8006) (w 0x15e06385fc805f 0xa8c5b88409003d 0x72c69b802f06ae 0xc03a819f008e))) (q (q (w 0x1aa030cb830012 0x1842b78b8300de 0xc0cf82a316e2 0xb3c00f406180ea) (w 0x34dc02380211706 0x5ac2668553031a 0xbc1ab80610caa 0x2dc403a819f0546)) (q (w 0x261f180030012 0xadc5a082730461 0x444430401f8572 0x119c00b402f8f96) (w 0x1414019891b02da 0x255c29f853b085a 0xbc495809d0dc6 0xec400185bd00d6))))) (q (q (q (q (w 0x141ab8019097e 0x8200bc0090826 0x4443b8823b0566 0x3f4000800309ae) (w 0x4e200cc47914fe 0x45401b402f8b72 0x1c403540338012 0x11e2b78003006f)) (q (w 0x18a431683890215 0x1be0238b8280c3 0x1dac5b88413000a 0x2420980050066) (w 0x1d6328816a8067 0x7f40bc40338066 0xecc23383e90846 0xd3c0bd82b303c2))) (q (q (w 0x104c0028479029a 0x1bc5b8407b8002 0x142a9807b0ed6 0xce01980090826) (w 0xcc017c651005d 0x6400b40338012 0x14019835701a2 0x5e5b880090826)) (q (w 0xc842168b6517c5 0x1dc41382a50a0e 0x1c6431a83b50cc2 0x69c16782b30dbe) (w 0x35ec2b780210992 0x104c0028003008e 0x34dc3b58b830b7a 0xcc1ab8001002e)))) (q (q (q (w 0x2dc40048413000a 0x154c0c6401787ee 0x37200cc033002e 0xa9c47c87090992) (w 0x23dc34d820b1a16 0x365ab8c2d001a 0x34744ab812b1235 0x2a0c07686cd073e)) (q (w 0x132416780771596 0x15bc010800d0b72 0x1400180471af6 0x34dc3b58b830826) (w 0x5c5b883570032 0x2420980050066 0x6a42b7400d87ee 0x361fb8b71001a))) (q (q (w 0x15bc0018105006d 0x36469b865116e2 0x16f409c8b830006 0x242098005001a) (w 0x104c0028072802f 0x1ac2e9857c8033 0x1c45bd83b51416 0x64c000810501ae)) (q (w 0x34dc001856f0056 0x4e45c18b710032 0x3400b83570b7a 0x5e0048413000a) (w 0x2e0c2b789fb00d5 0xb4c16780fd0033 0x140008257049a 0x2dc401780030826)))))) (q (q (q (q (q (w 0x77a017c009001a 0xaa41b68069040a 0x2c0188019109e 0x2a416981051682) (w 0x63416782b31a6e 0xc2b780210002 0x104c002802f001a 0x5c2a98b710012)) (q (w 0x2420980051706 0x140c982a28017 0x2c00680090826 0x2604580a0800b) (w 0x2322005c0390005 0x1bac687400d893e 0x2e24448401790ba 0x5c12d82ad0f62))) (q (q (w 0x14ec29c8078802f 0x8e200cc4c5165e 0x13c557402f84d2 0xc34b896d0063) (w 0xdca019c10f0bc6 0xc201bc50f12b6 0x1ad435c866b0cde 0xc608785e30006)) (q (w 0x1c3c303897f0015 0xc08781130e4e 0xcac685400b8bc6 0x11e11b85fc8073) (w 0x3f408783651a6d 0x260048002809f 0x49423c806b1666 0xc940174069800a)))) (q (q (q (w 0x30b44a58911005a 0x22c21b8607004e 0x43c00b8b330986 0x1ac1568021059e) (w 0x10b404c8778802f 0x1eec4d4803704a2 0x1ce41e2402791a2 0xc9413485a3005b)) (q (w 0x30b44a5891100aa 0xf42017c2ad021e 0xc942d589570cd2 0x27f440686e3064e) (w 0x122a01bc10f070a 0x19a42c083d10e3a 0x25c419183270c56 0xe2401b836b06de))) (q (q (w 0x10b4228827b0196 0x1f428381ab0f02 0x204c3e1802f00ee 0xed40138631117e) (w 0x5c2de80010566 0x8403582cf055a 0xc2b2860b000a 0x34740348d37021e)) (q (w 0xbb404d401780ea 0x1e02013c08b1a1e 0xbc03b807d0252 0x1446888bf1026) (w 0x1ac00185650c16 0xb2017c021059e 0x252c02a83710c82 0x4a43bc402d855a))))) (q (q (q (w 0x22bc016807700fa 0x2ccc01786311006 0xab44b88325004e 0x14010806b059e) (w 0x347400185650c16 0x5c0238d37009e 0xffc290401780ea 0x6c23c80e70286)) (q (w 0x2abc0b082dc804f 0x347c1c682550c62 0xf449180110cde 0xc436680490db6) (w 0xc4c39c80870066 0x34dc0878113136a 0x6bc1938325004e 0x1ac167820f055a))) (q (q (w 0x154c2f18021001a 0x2cca013c0170006 0xe7c1f280f11176 0x11e424683c702b2) (w 0x6c001800509c6 0x18c416e402d8aa6 0x248c0088d1f04aa 0xc402486db007a)) (q (w 0x1ce419383250066 0x44c15681af136a 0x3403582cf041e 0x4600185e30042) (w 0x59c027802d1a6e 0x13c017004e 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1695883),(1,46),(2,152),(3,1071970524056371281),(4,7748141471047520354335),(5,3800421135786149412895),(6,1884262),(7,98967590600843),(8,4868347783591007077737134469382166),(9,1761313),(11,75264155675614774288449567),(12,37783396411919996394340384),(13,16711958741),(14,1085481322938507279),(15,97867273592879),(16,178),(17,14497276054),(18,299607786041963093164753674254),(19,75264487717008101060378655),(20,123159195148321),(21,181),(26,136904298446881),(28,614087779435084065673339854887),(29,5050914270537801149718624280690720),(31,2454426607009606124568040807063574),(32,69521499733069779044368416),(33,15033253921),(34,87421711753366),(36,1657456611046203439),(37,16175128801),(38,69521130482891247806177312),(40,1153045207986667536),(41,132506251944089),(43,15503990999),(44,7600779221729553760303),(48,9445854489054595875000),(49,1499286),(50,963870386486911115),(51,130870389230204633733136398),(53,1966192),(54,113643491624268673533354039),(58,16712081639),(63,136347562483767),(65,11806425149669825126432),(68,13557293149),(71,9150602992287049236639),(73,338958460198379700882123693727528644755602),(87,1153058409308496087),(91,616563661137688967521511063710),(93,10738720783),(102,1117005969499996217),(106,112713364906123),(112,132506251927705),(114,123154967003169),(118,9150670554529072275598),(120,968390482010407065),(124,14429708441),(128,1035951069262037025),(131,12323339315397743992863),(134,1121528812058116249),(136,8523364149779660800031),(137,1072090532207275337998464704534),(145,15032655903),(153,1153045214430691536),(160,1802442),(162,14765670602),(167,26297162157928486757777430),(168,10738720918),(171,55012028466725677159202870),(178,113810192195723),(181,17181843687),(190,87421443252359),(197,15235367091),(198,16644849879),(200,87421443268753),(201,147),(209,10604478497),(211,231450956193814),(214,9187564042675753222351),(215,279794095989347741577211330592),(216,16712057057),(217,702640713821069345),(220,9187491959789323542681),(221,6510901100099409209559073666826257),(222,9445854494553093710031),(229,68009678128039921626251311),(243,94569476735023),(257,1080995317645164591),(264,100953570727747032017616910),(282,2373319253934111589751169952874530),(299,9262121007),(311,136903627317395),(321,96722920654879799057440800),(326,264949393471234821048244518918),(334,704545),(336,702640715029028897),(345,12013617286),(346,1540266),(348,1458346),(353,12684992669),(356,16711958709),(357,12617777311),(361,113810125013127),(367,16443400371),(380,98968060395688),(390,14094516383),(423,15168364722),(434,1761430),(442,131951059410991),(447,1908951),(448,11806425149670160793647),(497,183),(505,9799024774),(507,1294366),(519,140752589103249),(543,1121530462734844057),(550,136903627317383),(561,87971601719435),(572,1761491),(575,136904298913997),(619,2398328957001978265617),(681,1884387),(685,1179664),(700,14429806731),(753,115),(761,1121528813870391469),(767,36572404367797585294180384),(771,10551893420373096783894),(803,86444025922149901821804566),(821,3449143),(823,3514655),(859,3481903),(887,1035908187906162790),(893,3481935),(894,255041945181199821217651351566),(958,932333094467477639),(1016,927821796849270862),(1017,1008919575892967457),(1019,1008886590141939808),(1039,96718529974000387191210001),(1129,1080987069696835665),(1169,11142297321521979711530),(1204,19647258394225192422604814),(1206,3383607),(1208,19647110851799450076315670),(1216,1292563332980850710),(1236,85769021038653),(1278,19647258430258388293386262),(1314,123705729622155),(1322,123705729687699),(1331,16926990841650492131688462),(1345,26599578080273431238426646),(1413,215421214094086426220741001247),(1433,1687630),(1440,10738720910),(1458,12987052816778589241376),(1461,9445854489054595588249),(1464,64),(1473,1490998),(1555,87971601784979),(1558,26296202859679909463449614),(1678,1835104),(1691,1753174),(1725,2031736)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568065 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0xacc00085790125 0x14226826f069e 0xb62a9801b0592 0x6b4006800b1665) (w 0x6c013802d1a6e 0x2e0c5b880170aa6 0x4066401787ee 0x47c00489710566)) (q (w 0xd9423c82ad01fa 0xb3c002800300d6 0x265b880211a3a 0xcac16782ad12e1) (w 0x9e6bd802100d6 0x2dc40048d37021e 0x2600b8b830006 0x15ec1cf81070315))) (q (q (w 0x1bec18982090afa 0x181c34d869d0cd6 0x444599837f059e 0x84001836501fa) (w 0xbe03f8d7a805b 0xe7c599800716c9 0x2a0c03b808b0e32 0x13140178c2d034e)) (q (w 0xb3c0168d37021e 0xc6bd80211a3a 0x2e0c00485b7002e 0x264c08606800f) (w 0x22c004803914cd 0x1e041cf801c8013 0x135c5418c2d1122 0x1314167803f0032)))) (q (q (q (w 0x3474006802f004e 0x2dc40878d7b0042 0x63469b8b830006 0x1e00b80070aa6) (w 0x1b430883bf0469 0xa9c38c874316ca 0x69c541896d055a 0xc187897113fa)) (q (w 0xfda00bc4c50aca 0xfdc09183e3000e 0x5141fe8132800f 0x10fc03082df0a2a) (w 0x17cc1ba89710646 0x103c69b82f9021e 0x13bc32980af16d6 0x7616780050006))) (q (q (w 0x195402886311351 0x2c2c01384d701c2 0xbc02b8d37021e 0x1409e8003003a) (w 0x84167802b000e 0x2da00ecb711706 0x6c002847f01e2 0x54146401b8aa6)) (q (w 0xa0c041836b02c2 0xfcc49181890c8e 0x1b6c035801106ea 0x402486b70cde) (w 0x1b2c366896d037a 0x44c1898b330e72 0x6c69b810f0016 0x142f18653081e))))) (q (q (q (q (w 0x841678193000e 0x74006820f16e2 0x2cca005c0031706 0x94004807701da) (w 0x6bc69b806b021e 0x2c6bd802f031a 0x742a9800d041e 0x1c0018b8316e2)) (q (w 0x261fb8021059e 0x2e0048035000d 0xad402d827503cd 0x1b7c1c083630302) (w 0xbc0358b71034e 0x2e0c28b81410006 0x240d180e1033a 0x43c0058007000a))) (q (q (w 0xfdc004829d1706 0xf94044400787c6 0x1bfc39082110a7a 0x110c04082ad00ce) (w 0x2e08b82d28013 0x156a008c00107e6 0xfca004cd1d0012 0x240e6817d08c6)) (q (w 0x2dc403580111666 0x64c00380050006 0x1200ac0750013 0x3f44b8401b81f2) (w 0xaac0dd881e803b 0x5443e181cd0ab6 0x204c00b80fd008a 0x6c69b8019117e)))) (q (q (q (w 0x446bd8b33005e 0xb3c68e8b8316e2 0xc00a80210326 0x460038005027a) (w 0xc000800b04ad 0x5f41f94001800a 0x4c31880e500ca 0x1c021819d184e)) (q (w 0x1bf2005c011000a 0x1fc40ab8077086e 0xc0328b410dde 0x140c8817d039a) (w 0x5f403287f71a6e 0x1ac5b882ad000a 0xa4009800b0006 0x14004819d184e))) (q (q (w 0x2ec37e4011800e 0x4041ba87f311a6 0xa745c180290022 0x1c0018009033a) (w 0x118c12b40098016 0x140be81cd0006 0x8a009c0070023 0x1c002811b09c6)) (q (w 0x26a41558968802b 0x2e0c2ad820f0102 0x2dc40068b330c62 0x2c00a80410006) (w 0xe4c06a40158026 0xb0c0078343021a 0x540e382cb00b2 0x2400380050592)))))) (q (q (q (q (w 0x2c2a980030026 0x13400c8d368013 0x2dc40478b83005e 0x154c6bd8b331a3a) (w 0x4c00580070012 0xc32000c0070002 0xae4167814f08da 0xe8c07e805f00ba)) (q (w 0x1fcc0a880591682 0xa745c18029041e 0x4c0008101033a 0x600380030016) (w 0x5441ba82cf0039 0xc008801f0076 0x1c00281cf16e2 0x6e40b583230002))) (q (q (w 0x1c00081cf0ca6 0x9c5c14009800a 0x73c001815101fa 0x1c0008b710012) (w 0x26000804b000a 0x83c16782ad0bfd 0x840358b831af6 0x80c5b881b1001a)) (q (w 0x14c00480010006 0x2600280070002 0x2e3be816507e5 0x40e78a550012) (w 0x6ca004c005000e 0xc0e582a10c62 0xfca001c00514aa 0x1452a817d148a)))) (q (w 0x340018b70801b 0x2c00380010012 0x140008a55039e 0x4640314001800e) (w 0x280070002 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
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
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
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
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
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
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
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
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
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
  intro h59 h61 h77 h95 h96 h97 h109 h117 h123 h126
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z4006,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u82 Z910 82),(R u98 Z1937 98),Z2994⟩,⟨⟨Z310,Z4105,Z310,Z310⟩,(R u82 Z1120 82),(R Z2114 u97 97),Z3385⟩,⟨Z518,(R u82 Z1328 82),(R (R u109 (R Z2327 u77 77) 109) u125 125),Z3691⟩,⟨(R Z721 u77 77),(R (R Z1628 u31 31) u64 64),Z2647,(R Z3917 u126 126)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4030,(R u1 Z101 1),(R u1 Z101 1)⟩,Z961,Z2005,Z3114⟩,⟨⟨Z340,(R Z4123 u126 126),Z340,Z340⟩,(R Z1180 u95 95),(R u98 Z2161 98),Z3467⟩,⟨Z548,(R (R Z1393 u95 95) u123 123),(R Z2381 u126 126),Z3764⟩,⟨Z779,Z1751,Z2699,Z3940⟩⟩,⟨⟨⟨Z184,(R Z4049 u126 126),Z184,Z184⟩,(R u82 Z999 82),Z2029,(R u61 Z3186 61)⟩,⟨⟨Z399,(R Z4152 u126 126),Z399,Z399⟩,Z1214,Z2224,Z3559⟩,⟨Z588,Z1436,Z2475,Z3854⟩,⟨Z795,(R u34 Z1801 34),(R u127 Z2852 127),Z3959⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4070 u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1063,Z2055,Z3323⟩,⟨(R u65 Z440 65),Z1277,Z2258,Z3617⟩,⟨Z619,(R (R (R Z1499 u77 77) u95 95) u125 125),(R u98 (R u82 Z2586 82) 98),Z3899⟩,⟨Z830,(R u98 Z1841 98),Z2911,Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4010,(R u65 Z25 65),(R u65 Z25 65)⟩,Z917,(R u98 Z1944 98),(R Z3017 u126 126)⟩,⟨⟨Z318,(R Z4109 u117 117),Z318,Z318⟩,(R (R Z1151 u31 31) u55 55),(R u34 Z2128 34),Z3432⟩,⟨Z525,Z1341,Z2342,Z3719⟩,⟨(R (R Z747 u31 31) u47 47),(R u34 (R u1 Z1663 1) 34),Z2671,Z3923⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4035 u96 96),(R u65 Z125 65),(R u65 Z125 65)⟩,Z966,Z2009,(R Z3120 u123 123)⟩,⟨⟨Z344,Z4137,Z344,Z344⟩,Z1187,Z2179,Z3495⟩,⟨Z555,Z1400,(R u127 Z2418 127),Z3794⟩,⟨Z783,Z1778,Z2756,Z3944⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4054,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z1009 82),Z2040,(R u127 Z3250 127)⟩,⟨⟨Z403,(R Z4157 u126 126),Z403,Z403⟩,(R Z1229 u96 96),Z2233,Z3575⟩,⟨Z598,(R Z1446 u96 96),Z2484,Z3863⟩,⟨Z805,(R u34 Z1813 34),Z2878,Z3965⟩⟩,⟨⟨⟨Z281,(R Z4075 u96 96),Z281,Z281⟩,(R u18 Z1081 18),Z2060,Z3328⟩,⟨(R u65 Z452 65),Z1286,Z2265,Z3632⟩,⟨Z677,Z1504,(R (R Z2616 u55 55) u59 59),(R Z3903 u96 96)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u109 Z1880 109),Z2947,(R Z3987 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4014,(R u65 Z31 65),(R u65 Z31 65)⟩,Z940,Z1955,(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z329,(R Z4113 u126 126),Z329,Z329⟩,Z1156,(R u98 Z2145 98),Z3441⟩,⟨Z539,(R (R Z1366 u31 31) u59 59),(R Z2354 u45 45),Z3726⟩,⟨Z757,(R u34 (R Z1729 u2 2) 34),Z2681,Z3929⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4041,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z973 18),Z2014,(R u63 (R u61 Z3126 61) 63)⟩,⟨⟨Z349,(R Z4144 u117 117),Z349,Z349⟩,Z1196,(R (R Z2196 u47 47) u59 59),Z3517⟩,⟨Z559,Z1412,(R u127 Z2425 127),Z3826⟩,⟨Z787,Z1789,Z2776,Z3949⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4059,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1021,Z2044,(R u127 Z3295 127)⟩,⟨⟨(R u1 Z411 1),(R (R Z4161 u117 117) u126 126),(R u1 Z411 1),(R u1 Z411 1)⟩,Z1260,Z2247,Z3581⟩,⟨Z606,(R u61 Z1457 61),Z2488,Z3873⟩,⟨Z812,(R u98 Z1827 98),(R (R Z2884 u55 55) u64 64),Z3972⟩⟩,⟨⟨⟨Z293,Z4079,Z293,Z293⟩,(R u82 Z1103 82),(R u109 Z2091 109),Z3339⟩,⟨Z486,(R u18 Z1299 18),Z2269,Z3639⟩,⟨Z691,Z1515,Z2624,Z3909⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z1901 u97 97) u117 117),(R (R Z2960 u123 123) u125 125),Z3994⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R Z4019 u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,Z950,(R (R Z1982 u47 47) u55 55),Z3110⟩,⟨⟨Z333,(R Z4119 u117 117),Z333,Z333⟩,Z1171,(R u98 Z2154 98),Z3462⟩,⟨Z544,Z1375,(R u109 Z2362 109),Z3760⟩,⟨(R Z775 u95 95),(R u98 Z1739 98),Z2693,(R Z3935 u117 117)⟩⟩,⟨⟨⟨Z172,(R Z4045 u117 117),Z172,Z172⟩,(R u18 Z985 18),Z2020,(R u63 (R u61 Z3139 61) 63)⟩,⟨⟨Z377,Z4148,Z377,Z377⟩,Z1202,(R Z2219 u123 123),Z3542⟩,⟨Z563,Z1424,Z2446,Z3832⟩,⟨Z791,(R Z1794 u97 97),(R u127 Z2840 127),Z3954⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4063,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1039,Z2051,Z3317⟩,⟨⟨(R u1 Z423 1),Z4165,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1267,Z2254,Z3613⟩,⟨Z614,(R (R Z1495 u95 95) u125 125),(R u34 (R u18 Z2560 18) 34),Z3895⟩,⟨Z821,(R u98 Z1837 98),Z2907,Z3977⟩⟩,⟨⟨⟨Z302,Z4097,Z302,Z302⟩,(R u82 Z1113 82),(R u109 Z2102 109),Z3355⟩,⟨(R Z509 u66 66),(R u82 Z1319 82),(R (R u109 Z2323 109) u125 125),Z3683⟩,⟨Z716,Z1534,(R Z2641 u123 123),(R Z3913 u117 117)⟩,⟨(R u82 Z903 82),(R u34 Z1922 34),Z2966,Z4002⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4007 u117 117),(R u1 Z15 1),(R u1 Z15 1)⟩,(R u82 Z912 82),(R u98 Z1938 98),Z2995⟩,⟨⟨Z314,Z4106,Z314,Z314⟩,Z1129,(R u34 Z2119 34),Z3395⟩,⟨Z519,(R u82 Z1329 82),(R (R u109 (R Z2328 u77 77) 109) u125 125),Z3697⟩,⟨(R Z722 u77 77),(R (R Z1629 u31 31) u64 64),Z2652,Z3918⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4032,(R u1 Z102 1),(R u1 Z102 1)⟩,Z962,Z2006,Z3115⟩,⟨⟨Z341,Z4134,Z341,Z341⟩,(R Z1181 u95 95),(R u98 Z2163 98),Z3488⟩,⟨Z550,Z1394,(R u127 (R u109 Z2411 109) 127),Z3787⟩,⟨Z780,Z1763,(R u61 Z2709 61),Z3941⟩⟩,⟨⟨⟨Z185,(R Z4050 u96 96),Z185,Z185⟩,(R u82 Z1000 82),Z2031,(R u61 Z3187 61)⟩,⟨⟨Z400,(R Z4153 u117 117),Z400,Z400⟩,Z1215,Z2228,Z3560⟩,⟨Z590,Z1440,Z2477,Z3858⟩,⟨Z796,(R u34 Z1803 34),(R Z2855 u117 117),(R Z3960 u126 126)⟩⟩,⟨⟨⟨(R Z244 u77 77),(R Z4072 u96 96),(R Z244 u77 77),(R Z244 u77 77)⟩,(R Z1072 u117 117),Z2056,Z3324⟩,⟨(R u65 Z441 65),Z1280,Z2259,Z3618⟩,⟨Z620,Z1500,(R u98 (R u82 Z2587 82) 98),Z3900⟩,⟨(R u18 (R u1 Z833 1) 18),Z1850,Z2912,Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4011,(R u65 Z26 65),(R u65 Z26 65)⟩,Z922,(R u98 Z1948 98),Z3071⟩,⟨⟨Z320,Z4110,Z320,Z320⟩,(R (R Z1153 u31 31) u55 55),(R u34 Z2134 34),Z3434⟩,⟨Z529,Z1349,Z2343,Z3721⟩,⟨(R (R Z748 u31 31) u47 47),(R u34 (R u1 Z1668 1) 34),Z2678,Z3924⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4036,(R u65 Z126 65),(R u65 Z126 65)⟩,Z967,Z2010,(R Z3121 u123 123)⟩,⟨⟨Z345,Z4139,Z345,Z345⟩,Z1190,(R (R Z2191 u47 47) u59 59),Z3496⟩,⟨Z556,Z1401,(R u127 (R u109 Z2420 109) 127),Z3800⟩,⟨Z784,Z1779,Z2757,Z3945⟩⟩,⟨⟨⟨Z194,Z4056,Z194,Z194⟩,(R u82 Z1010 82),Z2041,(R u127 Z3251 127)⟩,⟨⟨Z404,(R Z4158 u117 117),Z404,Z404⟩,(R Z1230 u96 96),Z2235,Z3577⟩,⟨Z603,Z1447,Z2485,Z3864⟩,⟨Z807,(R u34 Z1814 34),(R (R Z2880 u55 55) u64 64),(R Z3966 u96 96)⟩⟩,⟨⟨⟨Z282,(R Z4076 u96 96),Z282,Z282⟩,(R u18 Z1089 18),Z2063,Z3333⟩,⟨(R Z455 u77 77),Z1288,Z2266,Z3633⟩,⟨Z678,Z1512,(R (R Z2619 u55 55) u59 59),Z3904⟩,⟨(R u82 (R u65 Z859 65) 82),Z1882,Z2948,(R Z3988 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z4015 u126 126),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z941,Z1958,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z330,Z4115,Z330,Z330⟩,Z1159,(R u98 Z2148 98),Z3445⟩,⟨Z541,(R (R Z1367 u31 31) u59 59),(R u109 Z2356 109),Z3745⟩,⟨(R Z772 u77 77),(R u98 Z1735 98),Z2682,Z3931⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4042,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z981 18),Z2016,(R u63 (R u61 Z3128 61) 63)⟩,⟨⟨Z352,Z4145,Z352,Z352⟩,Z1197,Z2200,Z3536⟩,⟨Z560,Z1413,(R u127 Z2427 127),Z3829⟩,⟨Z788,Z1790,Z2795,Z3950⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4060 u117 117),(R u1 Z207 1),(R u1 Z207 1)⟩,Z1023,Z2045,(R u127 Z3296 127)⟩,⟨⟨(R u1 Z414 1),Z4162,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1262,Z2250,Z3582⟩,⟨Z609,(R u61 Z1467 61),(R (R Z2537 u97 97) u117 117),Z3874⟩,⟨Z814,(R u98 Z1828 98),Z2902,Z3974⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4081,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u82 Z1107 82),Z2093,Z3341⟩,⟨Z488,(R u18 Z1306 18),Z2271,Z3641⟩,⟨Z710,Z1516,Z2630,Z3910⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1910 34),(R (R Z2961 u123 123) u125 125),Z3995⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4023,(R u1 Z92 1),(R u1 Z92 1)⟩,Z951,(R (R Z1983 u47 47) u55 55),Z3111⟩,⟨⟨Z334,Z4120,Z334,Z334⟩,(R Z1176 u95 95),(R u98 Z2157 98),Z3463⟩,⟨Z545,(R (R Z1389 u95 95) u123 123),(R u109 Z2364 109),Z3761⟩,⟨(R (R Z776 u77 77) u95 95),(R u98 Z1740 98),Z2695,Z3936⟩⟩,⟨⟨⟨Z173,Z4046,Z173,Z173⟩,(R u18 Z986 18),Z2021,(R u61 Z3183 61)⟩,⟨⟨Z378,Z4149,Z378,Z378⟩,Z1205,(R Z2221 u123 123),Z3543⟩,⟨Z564,Z1428,(R (R Z2458 u47 47) u64 64),Z3847⟩,⟨Z792,(R Z1795 u97 97),(R u127 Z2841 127),(R Z3956 u117 117)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4064 u126 126),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1048,Z2052,Z3318⟩,⟨⟨(R u1 Z424 1),(R Z4166 u126 126),(R u1 Z424 1),(R u1 Z424 1)⟩,Z1268,Z2255,Z3614⟩,⟨Z615,(R (R (R Z1496 u77 77) u95 95) u125 125),(R u34 (R u18 Z2561 18) 34),Z3896⟩,⟨(R Z824 u96 96),(R u98 Z1838 98),Z2908,Z3978⟩⟩,⟨⟨⟨Z305,Z4099,Z305,Z305⟩,(R u82 Z1114 82),(R u109 Z2103 109),Z3359⟩,⟨(R Z510 u66 66),(R u82 Z1322 82),(R u109 (R Z2324 u77 77) 109),Z3684⟩,⟨(R Z718 u77 77),(R (R Z1548 u96 96) u126 126),(R Z2642 u123 123),Z3914⟩,⟨(R u82 Z906 82),(R u34 Z1923 34),Z2978,Z4003⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4008 u117 117),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z914 82),(R u98 Z1942 98),Z3007⟩,⟨⟨Z315,Z4107,Z315,Z315⟩,Z1135,(R u34 Z2122 34),Z3397⟩,⟨Z522,(R u82 Z1331 82),Z2329,Z3706⟩,⟨Z724,(R (R Z1630 u31 31) u64 64),Z2664,Z3919⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4033 u126 126),(R u65 Z116 65),(R u65 Z116 65)⟩,Z963,Z2007,(R Z3118 u123 123)⟩,⟨⟨Z342,Z4135,Z342,Z342⟩,Z1182,Z2166,Z3489⟩,⟨Z551,Z1395,(R u127 Z2414 127),Z3789⟩,⟨Z781,Z1770,Z2753,Z3942⟩⟩,⟨⟨⟨Z186,Z4051,Z186,Z186⟩,(R u82 Z1007 82),Z2034,Z3196⟩,⟨⟨Z401,Z4154,Z401,Z401⟩,Z1218,Z2229,Z3561⟩,⟨Z595,(R Z1441 u96 96),Z2482,Z3860⟩,⟨Z797,(R u34 Z1811 34),Z2859,Z3962⟩⟩,⟨⟨⟨(R Z272 u2 2),(R Z4073 u96 96),(R Z272 u2 2),(R Z272 u2 2)⟩,(R Z1074 u117 117),Z2057,Z3325⟩,⟨(R u65 Z446 65),Z1282,Z2261,Z3619⟩,⟨(R Z643 u45 45),Z1501,Z2594,Z3901⟩,⟨(R u18 (R u1 Z836 1) 18),Z1852,(R u61 Z2918 61),Z3985⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4012,(R u65 Z28 65),(R u65 Z28 65)⟩,Z934,(R u98 Z1949 98),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z323,Z4111,Z323,Z323⟩,(R (R Z1154 u31 31) u55 55),(R u34 Z2135 34),Z3437⟩,⟨Z530,(R (R Z1363 u31 31) u59 59),Z2344,Z3722⟩,⟨(R (R Z749 u31 31) u47 47),(R u34 Z1714 34),Z2679,(R Z3925 u96 96)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4038,(R u65 Z127 65),(R u65 Z127 65)⟩,Z970,Z2011,(R Z3122 u123 123)⟩,⟨⟨Z346,(R Z4140 u126 126),Z346,Z346⟩,Z1191,(R (R Z2193 u47 47) u59 59),Z3498⟩,⟨Z557,Z1404,(R u127 (R u109 Z2422 109) 127),Z3816⟩,⟨Z785,Z1780,Z2767,(R Z3946 u96 96)⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4057,(R u1 Z199 1),(R u1 Z199 1)⟩,(R u82 Z1011 82),Z2042,(R u127 Z3260 127)⟩,⟨⟨Z405,(R Z4159 u117 117),Z405,Z405⟩,(R Z1234 u96 96),Z2240,Z3578⟩,⟨Z604,(R u61 Z1454 61),Z2486,Z3866⟩,⟨Z808,(R u34 Z1815 34),(R (R Z2881 u55 55) u64 64),Z3969⟩⟩,⟨⟨⟨Z287,(R Z4077 u96 96),Z287,Z287⟩,(R u18 Z1093 18),Z2064,Z3335⟩,⟨Z471,(R u18 Z1290 18),Z2267,Z3635⟩,⟨Z680,Z1513,(R (R Z2620 u55 55) u59 59),Z3906⟩,⟨(R u82 (R u65 Z862 65) 82),(R u109 Z1887 109),Z2958,Z3991⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4016 u126 126),Z88,Z88⟩,Z948,Z1965,Z3108⟩,⟨⟨Z331,Z4116,Z331,Z331⟩,Z1167,(R u98 Z2151 98),Z3449⟩,⟨Z542,Z1369,(R u109 Z2357 109),Z3756⟩,⟨(R (R Z773 u77 77) u95 95),(R u98 Z1736 98),Z2690,Z3933⟩⟩,⟨⟨⟨Z139,Z4043,Z139,Z139⟩,(R u18 Z983 18),Z2017,(R u63 (R u61 Z3135 61) 63)⟩,⟨⟨Z353,Z4146,Z353,Z353⟩,Z1199,Z2211,Z3539⟩,⟨Z561,Z1418,(R u127 Z2428 127),Z3830⟩,⟨Z789,Z1791,(R (R Z2804 u117 117) u126 126),Z3952⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4061,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1027,Z2046,(R u127 Z3298 127)⟩,⟨⟨(R u1 Z417 1),Z4163,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1264,Z2252,Z3585⟩,⟨Z612,Z1478,(R (R Z2539 u97 97) u117 117),Z3875⟩,⟨Z816,(R u98 Z1829 98),Z2905,Z3975⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4088,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u82 Z1108 82),Z2094,Z3352⟩,⟨Z497,(R u18 Z1308 18),(R u109 Z2303 109),Z3644⟩,⟨Z711,Z1525,Z2633,Z3911⟩,⟨(R u82 Z901 82),(R u34 Z1916 34),(R (R Z2964 u123 123) u125 125),Z3996⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4025,(R u1 Z99 1),(R u1 Z99 1)⟩,Z952,(R (R Z1984 u47 47) u55 55),Z3112⟩,⟨⟨Z335,Z4121,Z335,Z335⟩,(R Z1177 u95 95),(R u98 Z2158 98),Z3464⟩,⟨Z546,(R (R Z1390 u95 95) u123 123),Z2368,Z3762⟩,⟨Z777,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2696,Z3938⟩⟩,⟨⟨⟨Z174,Z4047,Z174,Z174⟩,(R u82 Z997 82),Z2025,(R u61 Z3184 61)⟩,⟨⟨Z386,Z4150,Z386,Z386⟩,Z1211,(R Z2222 u123 123),Z3546⟩,⟨Z565,Z1429,(R (R Z2459 u47 47) u64 64),Z3848⟩,⟨Z793,(R Z1796 u97 97),(R u127 Z2849 127),Z3957⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4067 u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1051,Z2053,Z3319⟩,⟨⟨(R u1 Z426 1),(R Z4167 u126 126),(R u1 Z426 1),(R u1 Z426 1)⟩,Z1273,Z2256,Z3615⟩,⟨Z616,(R (R (R Z1497 u77 77) u95 95) u125 125),(R u98 (R u82 Z2577 82) 98),Z3897⟩,⟨(R Z827 u96 96),(R u98 Z1839 98),Z2909,Z3979⟩⟩,⟨⟨⟨Z308,(R Z4101 u126 126),Z308,Z308⟩,(R u82 Z1115 82),Z2106,Z3375⟩,⟨Z512,(R u82 Z1323 82),(R (R u109 (R Z2325 u77 77) 109) u125 125),Z3686⟩,⟨(R Z719 u77 77),(R (R Z1552 u96 96) u126 126),(R Z2645 u123 123),Z3915⟩,⟨(R u82 Z907 82),(R u98 Z1932 98),Z2989,Z4004⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4009,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 (R Z916 u66 66) 82),(R u98 Z1943 98),(R Z3016 u126 126)⟩,⟨⟨Z317,Z4108,Z317,Z317⟩,(R Z1150 u31 31),(R u34 Z2125 34),Z3399⟩,⟨Z524,(R u82 Z1332 82),Z2341,Z3716⟩,⟨Z735,(R (R Z1631 u31 31) u64 64),Z2670,Z3921⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4034,(R u65 Z117 65),(R u65 Z117 65)⟩,Z964,Z2008,(R Z3119 u123 123)⟩,⟨⟨Z343,(R Z4136 u117 117),Z343,Z343⟩,Z1184,Z2170,Z3493⟩,⟨Z554,Z1399,(R u127 Z2416 127),Z3792⟩,⟨Z782,Z1777,Z2755,Z3943⟩⟩,⟨⟨⟨Z187,Z4053,Z187,Z187⟩,(R u82 Z1008 82),Z2039,(R Z3203 u64 64)⟩,⟨⟨Z402,Z4156,Z402,Z402⟩,Z1224,Z2230,Z3572⟩,⟨Z597,(R Z1442 u96 96),Z2483,Z3861⟩,⟨Z804,(R u34 Z1812 34),Z2875,Z3964⟩⟩,⟨⟨⟨Z275,(R (R Z4074 u96 96) u117 117),Z275,Z275⟩,Z1076,Z2058,Z3327⟩,⟨(R u65 Z447 65),Z1285,Z2262,Z3620⟩,⟨Z671,Z1503,Z2604,Z3902⟩,⟨(R u18 (R u1 Z838 1) 18),Z1868,(R u61 Z2919 61),Z3986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4013,(R u65 Z29 65),(R u65 Z29 65)⟩,Z935,(R u98 Z1950 98),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z328,Z4112,Z328,Z328⟩,(R (R Z1155 u31 31) u55 55),(R u34 Z2137 34),Z3439⟩,⟨Z531,(R (R Z1364 u31 31) u59 59),Z2345,Z3724⟩,⟨Z755,(R u34 Z1715 34),Z2680,Z3928⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4039,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z972 18),Z2013,(R u63 (R u61 Z3125 61) 63)⟩,⟨⟨Z347,(R Z4143 u117 117),Z347,Z347⟩,Z1192,(R (R Z2195 u47 47) u59 59),Z3505⟩,⟨Z558,Z1407,(R u127 (R u109 Z2424 109) 127),Z3823⟩,⟨Z786,Z1782,Z2768,Z3947⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4058,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1012 82),Z2043,(R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127)⟩,⟨⟨Z406,(R Z4160 u117 117),Z406,Z406⟩,Z1235,Z2242,Z3579⟩,⟨Z605,(R u61 Z1456 61),Z2487,Z3868⟩,⟨Z810,(R u98 Z1826 98),(R (R Z2883 u55 55) u64 64),Z3970⟩⟩,⟨⟨⟨Z288,(R (R Z4078 u96 96) u126 126),Z288,Z288⟩,(R u18 Z1095 18),(R Z2089 u45 45),Z3337⟩,⟨Z472,(R u18 Z1297 18),Z2268,Z3637⟩,⟨Z681,Z1514,Z2623,Z3907⟩,⟨(R u82 (R u65 Z864 65) 82),(R u109 Z1893 109),(R (R Z2959 u123 123) u125 125),Z3993⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4017,(R u1 Z89 1),(R u1 Z89 1)⟩,Z949,(R (R Z1979 u47 47) u55 55),Z3109⟩,⟨⟨Z332,Z4117,Z332,Z332⟩,Z1168,(R u98 Z2152 98),Z3460⟩,⟨Z543,Z1370,(R u109 Z2359 109),Z3758⟩,⟨(R (R Z774 u77 77) u95 95),(R u98 Z1737 98),Z2691,Z3934⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4044,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u18 Z984 18),Z2019,(R u63 (R u61 Z3137 61) 63)⟩,⟨⟨Z363,Z4147,Z363,Z363⟩,Z1200,(R Z2217 u123 123),Z3540⟩,⟨Z562,Z1423,Z2435,Z3831⟩,⟨Z790,(R Z1793 u97 97),(R u127 Z2837 127),Z3953⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4062,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1038,Z2047,(R (R Z3316 u96 96) u126 126)⟩,⟨⟨(R u1 Z421 1),(R Z4164 u126 126),(R u1 Z421 1),(R u1 Z421 1)⟩,Z1265,Z2253,Z3602⟩,⟨Z613,(R (R Z1494 u77 77) u95 95),(R u34 (R u18 Z2557 18) 34),Z3881⟩,⟨Z818,(R u98 Z1836 98),Z2906,(R Z3976 u117 117)⟩⟩,⟨⟨⟨Z300,(R Z4093 u117 117),Z300,Z300⟩,(R u82 Z1109 82),(R u109 Z2096 109),Z3353⟩,⟨Z498,(R u82 Z1316 82),(R u109 Z2307 109),Z3680⟩,⟨Z713,Z1532,Z2636,Z3912⟩,⟨(R u82 Z902 82),(R u34 Z1917 34),Z2965,Z4000⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z4029 u117 117),(R u1 Z100 1),(R u1 Z100 1)⟩,Z960,Z2003,Z3113⟩,⟨⟨Z336,Z4122,Z336,Z336⟩,(R Z1179 u95 95),(R u98 Z2160 98),Z3465⟩,⟨Z547,(R (R Z1392 u95 95) u123 123),Z2370,Z3763⟩,⟨Z778,Z1746,Z2697,(R Z3939 u126 126)⟩⟩,⟨⟨⟨Z176,Z4048,Z176,Z176⟩,(R u82 Z998 82),Z2026,(R u61 Z3185 61)⟩,⟨⟨Z392,(R Z4151 u126 126),Z392,Z392⟩,Z1212,Z2223,Z3557⟩,⟨Z574,Z1430,(R (R Z2460 u47 47) u64 64),Z3849⟩,⟨Z794,(R u34 Z1800 34),(R u127 Z2850 127),Z3958⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4068 u96 96),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1057,Z2054,Z3321⟩,⟨(R u65 Z434 65),Z1274,Z2257,Z3616⟩,⟨Z617,(R (R Z1498 u77 77) u125 125),(R u98 (R u82 Z2583 82) 98),Z3898⟩,⟨(R Z829 u96 96),(R u98 Z1840 98),Z2910,(R Z3980 u126 126)⟩⟩,⟨⟨⟨Z309,Z4103,Z309,Z309⟩,(R u82 Z1119 82),(R u109 Z2109 109),Z3380⟩,⟨Z513,(R u82 Z1325 82),(R (R u109 (R Z2326 u77 77) 109) u125 125),Z3688⟩,⟨(R Z720 u77 77),Z1617,(R Z2646 u123 123),Z3916⟩,⟨(R u82 Z909 82),(R u98 Z1936 98),Z2990,Z4005⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
