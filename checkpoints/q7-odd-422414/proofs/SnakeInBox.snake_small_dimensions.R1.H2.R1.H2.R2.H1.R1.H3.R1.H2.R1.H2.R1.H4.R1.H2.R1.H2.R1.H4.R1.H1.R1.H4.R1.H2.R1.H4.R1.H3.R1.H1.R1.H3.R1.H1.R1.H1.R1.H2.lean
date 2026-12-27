import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s2574519 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 83572547584016) (lf 155655) (lf 155655)) (lf 1324083581899038726) (lf 15638012103) (lf 139104127639725)) (node (node (lf 25840603766799) (lf 119859250413626) (lf 25840603766799) (lf 25840603766799)) (lf 15906349229) (lf 7583965201) (lf 13872528070710125199416)) (node (lf 17044108140563) (lf 1482805) (lf 12691900401952093700120) (lf 3490079)) (node (lf 86322065875085) (lf 106115557187741) (lf 57731273482279) (lf 3342675))) (node (node (node (lf 13355786375) (lf 105563317338136) (lf 13355786375) (lf 13355786375)) (lf 11879653543) (lf 129207314784459) (lf 132507057856689)) (node (node (lf 113811198713999) (lf 119860592590926) (lf 113811198713999) (lf 113811198713999)) (lf 11745452199) (lf 133605361361107) (lf 139104664395965)) (node (lf 1253401) (lf 16443220149) (lf 120410617757850) (lf 3457327)) (node (lf 1302559) (lf 1581215) (lf 62129454243881) (lf 3309923))) (node (node (node (lf 1138699) (lf 128653330300956) (lf 1138699) (lf 1138699)) (lf 58827026554891) (lf 7315529805) (lf 134156727894226)) (node (node (lf 720655664502898824) (lf 136355146301546) (lf 720655664502898824) (lf 720655664502898824)) (lf 91882494582086001678942224) (lf 958549) (lf 1056833)) (node (lf 32437673631771) (lf 136901614182553) (lf 121510733455517) (lf 3309885)) (node (lf 2214846493) (lf 178126521466952) (lf 1117020816129196200) (lf 3285391))) (node (node (node (lf 13624500363) (lf 105564793733166) (lf 13624500363) (lf 13624500363)) (lf 1417261) (lf 12322848423588720590862) (lf 136905641320629)) (node (lf 14161191059) (lf 7084346957107568115856) (lf 14430126278) (lf 3326221)) (node (lf 120407060603027) (lf 12550758555) (lf 6376087583) (lf 3162439)) (node (lf 88521357598865) (lf 127008023060679) (lf 129207784521898) (lf 3449251)))) (node (node (node (node (lf 1204363) (lf 1179664) (lf 1204363) (lf 1204363)) (lf 127005338427527) (lf 1663051) (lf 132507057627309)) (node (node (lf 43432789794827) (lf 136351925076026) (lf 43432789794827) (lf 43432789794827)) (lf 26941189349415) (lf 63228026200147) (lf 16712106168)) (node (lf 47830836371463) (lf 4094107701) (lf 12765570287955625001034) (lf 3227941)) (node (lf 121506572230797) (lf 139100906021037) (lf 1612345848116297766) (lf 3359067))) (node (node (node (lf 11208417415) (lf 126454038577176) (lf 11208417415) (lf 11208417415)) (lf 11879653513) (lf 120410416439435) (lf 16175136944)) (node (node (lf 113811198697607) (lf 136353267253326) (lf 113811198697607) (lf 113811198697607)) (lf 35737416622125) (lf 133605092909203) (lf 139104060407996)) (node (lf 101715094462613) (lf 35737953542169) (lf 8389369947) (lf 3211569)) (node (lf 10551960966121102983182) (lf 105565599940766) (lf 13282196226605859799080) (lf 3457383))) (node (node (node (lf 2885804043) (lf 1294366) (lf 2885804043) (lf 2885804043)) (lf 10994736881380184383498) (lf 14832738507) (lf 2007157)) (node (node (lf 792721505079361672) (lf 138555109113976) (lf 792721505079361672) (lf 792721505079361672)) (lf 132503030849709) (lf 14832804051) (lf 3227907)) (node (lf 50029859659795) (lf 33539064487979) (lf 139103053717661) (lf 3408193)) (node (lf 35736342749201) (lf 14228750536) (lf 1630362445917470794) (lf 3482023))) (node (node (node (lf 86321394720907) (lf 1572928) (lf 86321394720907) (lf 86321394720907)) (lf 7315234859) (lf 113813011087502) (lf 139104933028021)) (node (lf 12013756563) (lf 32439150206995) (lf 14430027926) (lf 3490065)) (node (lf 120407194820755) (lf 35738222026797) (lf 761937) (lf 3195211)) (node (lf 106113677861009) (lf 127007486173319) (lf 62129722712109) (lf 3391869)))) (node (node (node (node (lf 2617368583) (lf 119856431841296) (lf 2617368583) (lf 2617368583)) (lf 126455515504774) (lf 58829174300683) (lf 1135039063399170220)) (node (node (lf 81605370723237347941498886) (lf 119859653066816) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 1360113478899417126) (lf 63227757748243) (lf 2072701)) (node (lf 87421443301511) (lf 93091568025198314593337364) (lf 121510733439179) (lf 3162407)) (node (lf 121506572181645) (lf 106115557073053) (lf 128108608413863) (lf 3539291))) (node (node (node (lf 9740205152083657170950) (lf 138548666662936) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 15637749897) (lf 981897982156300426) (lf 1666395641519816786)) (node (node (lf 1187857) (lf 128657491050586) (lf 1187857) (lf 1187857)) (lf 35737416622097) (lf 1089988771796639890) (lf 8658067569)) (node (lf 6789122479188201341064) (lf 66524816023577) (lf 68725718605853) (lf 3326259)) (node (lf 88521357582479) (lf 11806492703664571351088) (lf 136904835915977) (lf 3359083))) (node (node (node (lf 10403029131) (lf 117658348077086) (lf 10403029131) (lf 10403029131)) (lf 129205167038635) (lf 14832738445) (lf 68727597867093)) (node (lf 3422740499) (lf 132503030849681) (lf 16443416725) (lf 3326211)) (node (lf 50031738707987) (lf 1414163272303001642) (lf 1135028616763703452) (lf 3522881)) (node (lf 35736342732817) (lf 47834057990151) (lf 130307900334283) (lf 3391859))) (node (node (node (lf 112710479126669) (lf 1884262) (lf 112710479126669) (lf 112710479126669)) (lf 7315365933) (lf 5436465229) (lf 1135043461982863540)) (node (lf 29138736029715) (lf 1378133375302656018) (lf 991319) (lf 3244315)) (node (lf 6862900449933387776138) (lf 68723570860085) (lf 194620672491619) (lf 3359055)) (node (lf 160532187676712) (lf 1035945575462789254) (lf 68727060930605) (lf 3539325)))) (node (node (node (node (lf 4765048839) (lf 136349106503696) (lf 4765048839) (lf 4765048839)) (lf 2751782921) (lf 12175328519691929477130) (lf 13577380161132188991568)) (node (node (lf 87420906365063) (lf 133053792796736) (lf 87420906365063) (lf 87420906365063)) (lf 97318524510351) (lf 12470512453668838203410) (lf 14020102025498824769596)) (node (lf 118208171532423) (lf 16443154611) (lf 120960977617098) (lf 3309867)) (node (lf 8117288054694580748428) (lf 139100905906333) (lf 127008761233574) (lf 3408225))) (node (node (node (lf 110511187435657) (lf 105563585773596) (lf 110511187435657) (lf 110511187435657)) (lf 58827026571307) (lf 5436448843) (lf 134706483716307)) (node (node (lf 97316511015053) (lf 128658296356966) (lf 97316511015053) (lf 97316511015053)) (lf 62126769446957) (lf 696403) (lf 1056889)) (node (lf 828750302635278472) (lf 136901614280857) (lf 6241755165) (lf 3359035)) (node (lf 720663361889681550) (lf 12953559217) (lf 136905372803241) (lf 3178861))) (node (node (node (lf 11476787339) (lf 131951999451166) (lf 11476787339) (lf 11476787339)) (lf 837765199746654346) (lf 44535523139599) (lf 13724936101522781667380)) (node (lf 5570453523) (lf 106114751733905) (lf 5839151127) (lf 3547567)) (node (lf 87421711769747) (lf 12685107371) (lf 778327) (lf 3227973)) (node (lf 4362346521) (lf 12027736550504451858438) (lf 129758144512202) (lf 3342709))) (node (node (node (lf 918828892453707914) (lf 2031736) (lf 918828892453707914) (lf 918828892453707914)) (lf 15906218155) (lf 7583965261) (lf 2039929)) (node (lf 117108525703317) (lf 133603213598867) (lf 696345) (lf 3359007)) (node (lf 51129237069837) (lf 68723839311917) (lf 16242229475) (lf 3539279)) (node (lf 12081004712) (lf 663625) (lf 139104396091627) (lf 3441023))))) (node (node (node (node (node (lf 141838208024582) (lf 85771570872336) (lf 141838208024582) (lf 141838208024582)) (lf 1324114368224616454) (lf 13490512009) (lf 130307900154029)) (node (node (lf 43432789811215) (lf 126456320278586) (lf 43432789811215) (lf 43432789811215)) (lf 15906218125) (lf 101553901283135817486237712) (lf 136905641238713)) (node (lf 17044108140551) (lf 3825639475) (lf 1794139) (lf 3522847)) (node (lf 103914386186389) (lf 103916399665309) (lf 57731273252903) (lf 3424599))) (node (node (node (lf 10134610055) (lf 113259898847256) (lf 10134610055) (lf 10134610055)) (lf 12416524455) (lf 120410282221707) (lf 16175169768)) (node (node (lf 113810124955787) (lf 126457662455886) (lf 113810124955787) (lf 113810124955787)) (lf 11745452175) (lf 133604958691475) (lf 139104597410012)) (node (lf 1677910025) (lf 16443154581) (lf 1810525) (lf 3506479)) (node (lf 17044242358287) (lf 1532079) (lf 66527500755017) (lf 3342691))) (node (node (node (lf 1006739467) (lf 131951865233436) (lf 1006739467) (lf 1006739467)) (lf 58827831861259) (lf 5436448781) (lf 134156727894194)) (node (node (lf 792713258540826760) (lf 138554169589866) (lf 792713258540826760) (lf 792713258540826760)) (lf 91882494649641645356941328) (lf 696341) (lf 3162371)) (node (lf 50029859676187) (lf 864792845361676440) (lf 139103053766861) (lf 3326269)) (node (lf 18144022437905) (lf 1679561) (lf 1117024664621220008) (lf 3375473))) (node (node (node (lf 7453250302387237781643) (lf 113261375242286) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 3288703019) (lf 12322848423038629232654) (lf 139104664576213)) (node (lf 10403111059) (lf 8855301943827497320616) (lf 118211594469526) (lf 3211535)) (node (lf 102814874558603) (lf 846779546229620890) (lf 6376054863) (lf 3211591)) (node (lf 88521223381137) (lf 118210990497927) (lf 1941613) (lf 3187075)))) (node (node (node (node (lf 9799024774) (lf 102264245534736) (lf 9799024774) (lf 9799024774)) (lf 95668787273862) (lf 50033081294923) (lf 139104127393965)) (node (node (lf 25840603750407) (lf 138550948364346) (lf 25840603750407) (lf 25840603750407)) (lf 26941189349391) (lf 63227623530515) (lf 136905574121656)) (node (lf 10256777027746147745798) (lf 3825639445) (lf 12765570287955625000986) (lf 3260709)) (node (lf 121508719730843) (lf 139100906021021) (lf 1612345848116068390) (lf 3391835))) (node (node (node (lf 13355901063) (lf 128653061865496) (lf 13355901063) (lf 13355901063)) (lf 15637815465) (lf 129206509461643) (lf 1990771)) (node (node (lf 6420178585566483398790) (lf 138552290541646) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 26941189365777) (lf 133605361344659) (lf 1139544861982818492)) (node (lf 101715631349911) (lf 66524816023605) (lf 6241869853) (lf 3162419)) (node (lf 10551960966121102950414) (lf 1581121) (lf 136905372803303) (lf 3211625))) (node (node (node (lf 5033287691) (lf 102265185058846) (lf 5033287691) (lf 5033287691)) (lf 96218878664843) (lf 15906480331) (lf 68727597867123)) (node (lf 1204243) (lf 106114751783081) (lf 16443416787) (lf 3260675)) (node (lf 32437673615371) (lf 33539064487963) (lf 139103053652125) (lf 3440961)) (node (lf 2214846481) (lf 1630279) (lf 1630362445917470762) (lf 3506545))) (node (node (node (lf 95118293049483) (lf 1687630) (lf 95118293049483) (lf 95118293049483)) (lf 4094042157) (lf 13893189774) (lf 136905641074869)) (node (lf 14161240211) (lf 63225878454323) (lf 118211594469526) (lf 3522833)) (node (lf 120407194820747) (lf 35738222026781) (lf 12987084340327048937504) (lf 3244363)) (node (lf 864779649745649808) (lf 127008023044231) (lf 68726792478797) (lf 3416479)))) (node (node (node (node (lf 4764852231) (lf 126453501706256) (lf 4764852231) (lf 4764852231)) (lf 1384489) (lf 58829979607051) (lf 1974385)) (node (node (lf 87420906365067) (lf 126456722931776) (lf 87420906365067) (lf 87420906365067)) (lf 1360113478899417102) (lf 63228026183699) (lf 68727329366077)) (node (lf 118208171548823) (lf 12416622771) (lf 121510733439131) (lf 3211559)) (node (lf 121508719730837) (lf 139101174472877) (lf 127558852821190) (lf 3244381))) (node (node (node (lf 84122371432583) (lf 86871887822876) (lf 84122371432583) (lf 84122371432583)) (lf 8560118009301034123400) (lf 1053955576194228362) (lf 1666395641519816754)) (node (node (lf 82209907429036952849072140) (lf 131956025983066) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 62126769446959) (lf 1089990970819895442) (lf 1056893)) (node (lf 720660063086346376) (lf 11511308765289616048152) (lf 8389369941) (lf 3391797)) (node (lf 10805829783) (lf 11806492703664571351072) (lf 136904835915945) (lf 3391851))) (node (node (node (lf 11476770955) (lf 119857371365406) (lf 11476770955) (lf 11476770955)) (lf 129205167055019) (lf 15906480269) (lf 68727597867061)) (node (lf 5570224147) (lf 106114751766673) (lf 1098999269653364884) (lf 3350935)) (node (lf 50031738707979) (lf 1414163272303001626) (lf 1135028616763637916) (lf 3547567)) (node (lf 2214830097) (lf 56630151012359) (lf 130307900334251) (lf 3424627))) (node (node (node (lf 112711552868493) (lf 1917034) (lf 112711552868493) (lf 112711552868493)) (lf 7315234829) (lf 5436465225) (lf 1117027414004367540)) (node (lf 46732801122323) (lf 1378164161628233746) (lf 712729) (lf 3375389)) (node (lf 8043492070650799079562) (lf 68723570860077) (lf 194621209362531) (lf 3440975)) (node (lf 1417385) (lf 1646665) (lf 13429734148749316948012) (lf 3359103)))) (node (node (node (node (lf 9597689991) (lf 85772107743256) (lf 9597689991) (lf 9597689991)) (lf 3825606697) (lf 120410416455883) (lf 13577380161132188991536)) (node (node (lf 113809185431687) (lf 136352327729216) (lf 113809185431687) (lf 113809185431687)) (lf 11879702695) (lf 120410953392339) (lf 14020102025498287898684)) (node (lf 711652314142883974) (lf 12685090997) (lf 990912328639266970) (lf 3326251)) (node (lf 8117414157133615939732) (lf 7084401006900703232156) (lf 1908841) (lf 3490145))) (node (node (node (lf 110512261243017) (lf 113260167282716) (lf 110512261243017) (lf 110512261243017)) (lf 58827831877675) (lf 6241755211) (lf 134706483716275)) (node (node (lf 97316511015049) (lf 131956831289446) (lf 97316511015049) (lf 97316511015049)) (lf 35737416572945) (lf 6241820755) (lf 8658034753)) (node (lf 828750302635262088) (lf 106115288604825) (lf 8389369885) (lf 3391803)) (node (lf 1318945) (lf 12953526449) (lf 132506789159081) (lf 3244397))) (node (node (node (lf 13624270987) (lf 136350046027806) (lf 13624270987) (lf 13624270987)) (lf 1053944579064430763) (lf 43435743043599) (lf 13724936103172250435636)) (node (lf 82814444134824463330082835) (lf 132504104607913) (lf 5839052823) (lf 3383707)) (node (lf 87421711769739) (lf 103916399648923) (lf 778319) (lf 3260741)) (node (lf 4362346513) (lf 118211393167559) (lf 129758144512170) (lf 3252619))) (node (node (node (lf 1171471) (lf 2064508) (lf 1171471) (lf 1171471)) (lf 12685025453) (lf 5436448785) (lf 8121131113)) (node (lf 954862087250813074) (lf 102266662445202) (lf 991305) (lf 3408159)) (node (lf 85837127663781805736280084) (lf 68723839311901) (lf 16242262243) (lf 3260753)) (node (lf 1368103) (lf 7047094345) (lf 132507057873101) (lf 3473791))))) (node (node (node (node (node (lf 1138823) (lf 86871082516496) (lf 1138823) (lf 1138823)) (lf 127005338443943) (lf 15638012041) (lf 139104396091597)) (node (node (lf 43433863553039) (lf 128655343566906) (lf 43433863553039) (lf 43433863553039)) (lf 8707709976289488486540) (lf 1728595) (lf 16712106216)) (node (lf 47830836387863) (lf 4094074931) (lf 51133398212635) (lf 3178789)) (node (lf 121506572230805) (lf 139100906021045) (lf 56631493189671) (lf 3490135))) (node (node (node (lf 11208351879) (lf 117657945423896) (lf 11208351879) (lf 11208351879)) (lf 15637749927) (lf 129206375243915) (lf 132506990739632)) (node (node (lf 113811198697611) (lf 128656685744206) (lf 113811198697611) (lf 113811198697611)) (lf 792729753094504590) (lf 133605361377491) (lf 139104597409980)) (node (lf 3825410071) (lf 9002857885867424759956) (lf 6241869909) (lf 3522863)) (node (lf 86441664234464075638292494) (lf 1532063) (lf 66528037642281) (lf 3359079))) (node (node (node (lf 1812045835) (lf 136349911810076) (lf 1812045835) (lf 1812045835)) (lf 10994520702001000833034) (lf 7315628109) (lf 134156727763122)) (node (node (lf 792721505079378060) (lf 136355548954736) (lf 792721505079378060) (lf 792721505079378060)) (lf 106114751783085) (lf 7852499029) (lf 3187075)) (node (lf 50031738724379) (lf 1116998273120764072) (lf 121510733389981) (lf 3350935)) (node (lf 35736342749209) (lf 1745097) (lf 1925227) (lf 3408241))) (node (node (node (lf 1155085) (lf 131953073193006) (lf 1155085) (lf 1155085)) (lf 4094009387) (lf 113813078204559) (lf 139104664576181)) (node (lf 12013723795) (lf 8855234388183685070992) (lf 14430126230) (lf 3244303)) (node (lf 120407060603019) (lf 1548349) (lf 6376054815) (lf 3342663)) (node (lf 106113677893785) (lf 127008023109831) (lf 68727060930667) (lf 3219847)))) (node (node (node (node (lf 2617319431) (lf 105562780467216) (lf 2617319431) (lf 2617319431)) (lf 126455515512999) (lf 58829979639883) (lf 1080994218401956012)) (node (node (lf 43432789794823) (lf 113262583201856) (lf 43432789794823) (lf 43432789794823)) (lf 26941189316623) (lf 63228026216531) (lf 16712007864)) (node (lf 87421443301523) (lf 7852204085) (lf 12765570287955624935450) (lf 3309861)) (node (lf 121508719763613) (lf 106115557138589) (lf 1612345298024710182) (lf 3473755))) (node (node (node (lf 13356032135) (lf 131951596797976) (lf 13356032135) (lf 13356032135)) (lf 12416524425) (lf 129207314768011) (lf 64329148424243)) (node (node (lf 7600842271574581174410) (lf 136353804124246) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 35737416622121) (lf 1089990970954121427) (lf 25636634718)) (node (lf 101715094462601) (lf 35737953443865) (lf 68725718605909) (lf 3277107)) (node (lf 10551960965571011592206) (lf 35738222010417) (lf 132506789404873) (lf 3309929))) (node (node (node (lf 2885902347) (lf 105563719991326) (lf 2885902347) (lf 2885902347)) (lf 129204361732267) (lf 13758980237) (lf 66528306159669)) (node (lf 1543675923) (lf 132503030849705) (lf 14295916693) (lf 3285391)) (node (lf 50029859659787) (lf 33539064422427) (lf 1135028616763703500) (lf 3473729)) (node (lf 4362346527) (lf 47834058006599) (lf 1630362445917274154) (lf 3539313))) (node (node (node (lf 112710479093899) (lf 1753174) (lf 112710479093899) (lf 112710479093899)) (lf 3288702989) (lf 13893157006) (lf 139104664330421)) (node (lf 14161436819) (lf 63225475784723) (lf 712789) (lf 3424531)) (node (lf 120409073868947) (lf 68723839311931) (lf 1859683) (lf 3293515)) (node (lf 368681) (lf 963883583378350214) (lf 68726792478765) (lf 3473789)))) (node (node (node (node (lf 2617434119) (lf 128652524994576) (lf 2617434119) (lf 2617434119)) (lf 3288670247) (lf 12175256455500821782538) (lf 62129722695729)) (node (node (lf 96216999387275) (lf 128655746220096) (lf 96216999387275) (lf 96216999387275)) (lf 1360113478899384334) (lf 12470404365078758055954) (lf 14020102025498824900700)) (node (lf 118207768879239) (lf 12685058227) (lf 121510733373595) (lf 3162411)) (node (lf 121508719730829) (lf 139101174472861) (lf 127558852821158) (lf 3318163))) (node (node (node (lf 110511187370119) (lf 1277980) (lf 110511187370119) (lf 110511187370119)) (lf 1400875) (lf 1053962173263995018) (lf 1666395641519685682)) (node (node (lf 82209907429036952849072136) (lf 136354072559706) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 62125695688721) (lf 1089990970954113170) (lf 8658067521)) (node (lf 828750302635278484) (lf 106115288703129) (lf 6241820701) (lf 3211577)) (node (lf 10671579287) (lf 11806492703664571285536) (lf 128108608430249) (lf 3457387))) (node (node (node (lf 13624254603) (lf 126454441230366) (lf 13624254603) (lf 13624254603)) (lf 129204361715851) (lf 1062970472097464460) (lf 66528305913909)) (node (lf 3422773267) (lf 132504104607917) (lf 1761367) (lf 3482023)) (node (lf 85231410240267290920763402) (lf 1414163272302936090) (lf 1135028616360984732) (lf 3178821)) (node (lf 4362346525) (lf 12027664488512367419398) (lf 130307900137643) (lf 3506547))) (node (node (node (lf 112711552966797) (lf 1966192) (lf 112711552966797) (lf 112711552966797)) (lf 11879686315) (lf 7583965263) (lf 1135041812513849524)) (node (lf 86321931657363) (lf 133603213615283) (lf 8120885273) (lf 3391773)) (node (lf 8043618172539877081226) (lf 68723570860061) (lf 133606435250403) (lf 3457359)) (node (lf 1482921) (lf 598087) (lf 13429788191944845393964) (lf 3383707)))) (node (node (node (node (lf 10134560903) (lf 86871619387416) (lf 10134560903) (lf 10134560903)) (lf 7046832169) (lf 129206509478091) (lf 13577380161132188794928)) (node (node (lf 96217938927759) (lf 138551351017536) (lf 96217938927759) (lf 96217938927759)) (lf 97318524477583) (lf 133605092925651) (lf 139104664527069)) (node (lf 963853893275631750) (lf 12416622741) (lf 120960977617050) (lf 3359023)) (node (lf 8117414157133615939724) (lf 1581243) (lf 66528037642343) (lf 3514795))) (node (node (node (lf 900812294115631238) (lf 119857237147676) (lf 900812294115631238) (lf 900812294115631238)) (lf 32438747488267) (lf 7315497035) (lf 134706483585203)) (node (node (lf 97316510998665) (lf 136354877866086) (lf 97316510998665) (lf 97316510998665)) (lf 62126769446953) (lf 7852433491) (lf 1056881)) (node (lf 1269787) (lf 136902151184553) (lf 105181121517887267174711324) (lf 3506491)) (node (lf 18144022470681) (lf 12953460897) (lf 136904835670185) (lf 3309933))) (node (node (node (lf 11476885643) (lf 138549069316126) (lf 11476885643) (lf 11476885643)) (lf 1053937981860438154) (lf 12322848423588720623686) (lf 139104933028083)) (node (lf 10403094675) (lf 132503030800529) (lf 12617996332616565440534) (lf 3211529)) (node (lf 120407194837147) (lf 12550824107) (lf 778271) (lf 3293509)) (node (lf 88521357631641) (lf 127007486189767) (lf 1062978719843958954) (lf 3375481))) (node (node (node (lf 17043571204107) (lf 105565599039546) (lf 17043571204107) (lf 17043571204107)) (lf 11879686285) (lf 7583965257) (lf 8121131065)) (node (lf 954862087519248530) (lf 133052988022930) (lf 598041) (lf 3440927)) (node (lf 85837127663781805736280076) (lf 95509714816837451367415836) (lf 1892455) (lf 3162451)) (node (lf 56628003282983) (lf 860233) (lf 132507057873069) (lf 3506559))))) (node (node (node (node (node (lf 1204359) (lf 95667175669776) (lf 1204359) (lf 1204359)) (lf 127004935774343) (lf 127556839325832) (lf 139104396091565)) (node (node (lf 25840603750411) (lf 131953878499386) (lf 25840603750411) (lf 25840603750411)) (lf 1433647) (lf 63227757764691) (lf 136905574121656)) (node (lf 47830836371475) (lf 7852171315) (lf 50033349713947) (lf 3195173)) (node (lf 103914386186381) (lf 103916399599773) (lf 1612345848116297798) (lf 3211609))) (node (node (node (lf 13355835527) (lf 119856968712216) (lf 13355835527) (lf 13355835527)) (lf 12416589993) (lf 129207314800843) (lf 16175169712)) (node (node (lf 113810124955783) (lf 131955220676686) (lf 113810124955783) (lf 113810124955783)) (lf 1450033) (lf 120410953375891) (lf 139104597278908)) (node (lf 84122774184073) (lf 1515577) (lf 6241869901) (lf 3178801)) (node (lf 10551960966121102983190) (lf 1433759) (lf 13282196222757367775272) (lf 3424615))) (node (node (node (lf 1812062219) (lf 138548935098396) (lf 1812062219) (lf 1812062219)) (lf 10994736874783114616842) (lf 7315496973) (lf 133605831098546)) (node (node (lf 792721505079378056) (lf 138554572243056) (lf 792721505079378056) (lf 792721505079378056)) (lf 97318524526737) (lf 7852433429) (lf 3195139)) (node (lf 32437673615379) (lf 1531963) (lf 139103053766813) (lf 3375425)) (node (lf 2214846489) (lf 1745101) (lf 59930564976683) (lf 3457393))) (node (node (node (lf 9887797121271134789642) (lf 1523770) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 3020251149) (lf 13893189830) (lf 139104933028053)) (node (lf 14161207443) (lf 1466419) (lf 118211594469526) (lf 3375377)) (node (lf 120409073885339) (lf 35738222026805) (lf 6375989279) (lf 3162443)) (node (lf 106113677893777) (lf 118211393151111) (lf 62129722712141) (lf 3375485)))) (node (node (node (node (lf 1543626759) (lf 113259361976336) (lf 1543626759) (lf 1543626759)) (lf 126455112851590) (lf 50033081278475) (lf 1135037413930401964)) (node (node (lf 43433863667727) (lf 117660629778496) (lf 43433863667727) (lf 43433863667727)) (lf 25841409253391) (lf 50033618214931) (lf 136905574121656)) (node (lf 118207768879251) (lf 7852236853) (lf 12765570287405265141786) (lf 3326245)) (node (lf 103914386137229) (lf 139101174472885) (lf 128108608643271) (lf 3490139))) (node (node (node (lf 7305658333200028598407) (lf 136349643374616) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 15637881001) (lf 1053962173398221003) (lf 63228563054643)) (node (node (lf 7600842271574581174406) (lf 126458467762266) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 62125695688745) (lf 981902380739747986) (lf 8658067577)) (node (lf 101715094446217) (lf 66524816023593) (lf 68725718605901) (lf 3309875)) (node (lf 88521357615247) (lf 35738221944865) (lf 132506789404841) (lf 3342697))) (node (node (node (lf 5033385995) (lf 113260301500446) (lf 5033385995) (lf 5033385995)) (lf 102815948431499) (lf 15906611405) (lf 68727329415221)) (node (lf 1812127763) (lf 132504104607919) (lf 16443482325) (lf 3293443)) (node (lf 50031738740763) (lf 32439015923739) (lf 995415378645057692) (lf 3506497)) (node (lf 35736342732825) (lf 56630687948871) (lf 1630361895557480490) (lf 3359091))) (node (node (node (lf 95118293082253) (lf 1785946) (lf 95118293082253) (lf 95118293082253)) (lf 7315267629) (lf 113813011087502) (lf 1135043461982863572)) (node (lf 1220629) (lf 63225878437907) (lf 712777) (lf 3211543)) (node (lf 120409073868939) (lf 33539064504349) (lf 63229100089443) (lf 3342667)) (node (lf 434221) (lf 1035941177416278150) (lf 68727060930637) (lf 3506557)))) (node (node (node (node (lf 4764917767) (lf 131951059927056) (lf 4764917767) (lf 4764917767)) (lf 3825541159) (lf 12175328513094859710474) (lf 62129722499121)) (node (node (lf 113809185431691) (lf 131954281152576) (lf 113809185431691) (lf 113809185431691)) (lf 1360112928808026126) (lf 12470512451469814947858) (lf 14020102025498824900668)) (node (lf 118208171532435) (lf 12148170901) (lf 120410684874907) (lf 3244331)) (node (lf 6936696433977169445004) (lf 139100905971869) (lf 127558852591782) (lf 3375457))) (node (node (node (lf 92919001391241) (lf 102265050841116) (lf 92919001391241) (lf 92919001391241)) (lf 32438747504683) (lf 1679437) (lf 1666395090623021106)) (node (node (lf 79724190736521) (lf 138553095848026) (lf 79724190736521) (lf 79724190736521)) (lf 35737416605713) (lf 1744981) (lf 8658034801)) (node (lf 828746454143238280) (lf 136902151184565) (lf 8389369933) (lf 3309881)) (node (lf 10671546511) (lf 11806492703664302850080) (lf 136905372803273) (lf 3506539))) (node (node (node (lf 10403045515) (lf 128653464518686) (lf 10403045515) (lf 10403045515)) (lf 129205167022219) (lf 1695823) (lf 13724918087124272185396)) (node (lf 5570256915) (lf 132503030833297) (lf 5839151175) (lf 3514795)) (node (lf 85232590957988797898440714) (lf 1414162721943142426) (lf 778331) (lf 3195205)) (node (lf 2214797329) (lf 12027736546106405347334) (lf 129207851638955) (lf 3309941))) (node (node (node (lf 918828891648401546) (lf 1982578) (lf 918828891648401546) (lf 918828891648401546)) (lf 12684992683) (lf 5436465169) (lf 1135043461982617780)) (node (lf 99516339658901) (lf 133602810945683) (lf 991317) (lf 3490077)) (node (lf 1286173) (lf 68723839311925) (lf 15705358563) (lf 3490127)) (node (lf 1482925) (lf 7047028807) (lf 13429788193594314162220) (lf 3408255)))) (node (node (node (node (lf 11208302727) (lf 1245208) (lf 11208302727) (lf 11208302727)) (lf 7046897705) (lf 113813212455051) (lf 13577380161131920359472)) (node (node (lf 113810124972175) (lf 117661569302606) (lf 113810124972175) (lf 113810124972175)) (lf 11879702671) (lf 118211795902611) (lf 139104664527037)) (node (lf 963857191810515078) (lf 16443187381) (lf 120960977551514) (lf 3408175)) (node (lf 8117414157133615890572) (lf 1581231) (lf 62129454243913) (lf 3539297))) (node (node (node (lf 900812294652502150) (lf 126454307012636) (lf 900812294652502150) (lf 900812294652502150)) (lf 58827831894059) (lf 6241787981) (lf 133605898215603)) (node (node (lf 6493974569610265067656) (lf 131957099724906) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 62126769446929) (lf 761941) (lf 8657969217)) (node (lf 17044376608779) (lf 136902151184537) (lf 139103053766869) (lf 3522875)) (node (lf 35736342749213) (lf 869298094524989600) (lf 1080992019110232232) (lf 3342701))) (node (node (node (lf 13624369291) (lf 1425454) (lf 13624369291) (lf 13624369291)) (lf 1053944578930204810) (lf 12322848423588720623630) (lf 136905641320661)) (node (lf 12013707411) (lf 132504104607889) (lf 118211661586583) (lf 3293449)) (node (lf 102814874558611) (lf 12550824091) (lf 6376087631) (lf 3342661)) (node (lf 88521357631633) (lf 113812943986823) (lf 129758144315562) (lf 3424633))) (node (node (node (lf 43431850270727) (lf 113262180548666) (lf 43431850270727) (lf 43431850270727)) (lf 15906250925) (lf 5436416017) (lf 8121032761)) (node (lf 1237015) (lf 133053390676114) (lf 991257) (lf 3473695)) (node (lf 121506840682651) (lf 95509714830349899516968988) (lf 57731273482311) (lf 3277139)) (node (lf 56628003266567) (lf 598025) (lf 139104127639757) (lf 3539327))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x218615a82bf10c1 0x218440382b31019 0x21862ad845c900f 0x20414948cb88ea) (w 0x1d1c3fa87a4919b 0x233e3fa86f88f4b 0x13fc41448d18e8e 0x234e3fa87469053)) (q (w 0x235646284ff1059 0x11aa46bc14f034d 0x1b643a848d98142 0x20a641488bc8ea3) (w 0x1c041db86d70e9d 0x1f7e3f087de91b7 0x2a46ec5750b25 0x1fd438e48df8952))) (q (q (w 0x238e467879691c3 0x239636d87f30d59 0x1ab43cb87f50fe5 0x1ce63fa873891cf) (w 0x16343d4c6d50f51 0x1c76469871c91d3 0x11b2475c4270a31 0x1fd43e148ed8046)) (q (w 0xf22478c7f311df 0x1b6438148f3883e 0x1eea47bc1a911eb 0x17d438488f98fb6) (w 0x23e43ac48fb83e2 0x1ba22fac3c10bea 0x23e63e586e98f3a 0xeda47ec6390bb1)))) (q (q (q (w 0x1ff435648ff8566 0x1ab436c87fe8ffb 0x1f2437f47038e06 0xdac42149018e42) (w 0x241608a84e89207 0x734483c14f0351 0x242e11f82929213 0xedc486c67f0c3d)) (q (w 0x2a487c7470f86 0x1f8c395491185f2 0x7c417987050e57 0x24561b683b09227) (w 0xbea48bc9010351 0x1ce43a349198626 0x1b3438581f09237 0x24762fc86228e17))) (q (q (w 0x176248fc65d0c89 0x23440d549218bf2 0x1d6c1e04923876a 0xcd40fc46cd8d9a) (w 0x1fa43f587988eb7 0x249e2db8684924b 0x4ca494c7350665 0x1e743cd492b8226)) (q (w 0x15ac497c74f125b 0x1dd63e487749263 0x7e23bbc79d0eed 0x238c2b54933871e) (w 0x6962ae81a511c7 0x24d63f487eb0e91 0x5860b081650015 0x57c49bc1630015))))) (q (q (q (q (w 0x24ee3fa87889273 0x1b5c39e493d8f2e 0x1cee3f5873a927f 0x24fc3c749418df6) (w 0x250e3608890927f 0x2a4a2c93b0fcd 0x1d7a4a3c15902b6 0x252638783c10da6)) (q (w 0x2a4a5c3e508cd 0x1fe4356494d894e 0x1d6e19d875a8ff3 0x253e2a1841b0a3d) (w 0x1c824a8c4a509c1 0x28c00547218daa 0x25562ab886e92a7 0x1e0a4abc2e706a5))) (q (q (w 0x23bc37c47838fc2 0x1c9636c87248df3 0x21e24acc5430791 0x2576436895b89e2) (w 0x1c024afc7eb0fd1 0x8940fc47018dae 0x1b5c3cd856a92c3 0x258e3aa83c08daf)) (q (w 0x1b4e0f886d30e1d 0xc2e1e0830b0ebe 0x7c2387c65d0d11 0x137c23747078e0e) (w 0x259e1d2886692cb 0x190a129c2530bbd 0x1fd43b849698cba 0x1e2a4b6c79712d7)))) (q (q (q (w 0x1abc44d496f8fd6 0xf6c23649718d6a 0x25d632e868492e7 0x189a4bbc7750dfd) (w 0x1ae444d49798c0a 0x1ae443c497b8d82 0x25fe360886892fb 0x11b4233805b0155)) (q (w 0x1dce3f087729303 0x211a4c1c4290a31 0x1fca423c36d06d6 0x1fce35683b511a6) (w 0x3f2469c8db0355 0x15140cc4317862e 0x93430185dc91b7 0x8943144985883a))) (q (q (w 0x50441f49878442 0x6aa4c4c88310aa 0x1ae4462498b8e06 0x1b543e3498d8d7a) (w 0x9dc14085de931f 0x1ec63fa87b09323 0x264e1ba823f06a9 0x1f4a4cac2b1076d)) (q (w 0x1fd43e747d38fc2 0x1fd62e086288f9f 0xd124cbc3e708d9 0x10ca4ccc1f303ee) (w 0x266e28e85210892 0x8324cec55910d9 0x24d41d9420d8446 0x26863d887e6933f)))))) (q (q (q (q (q (w 0x21224d1c49b0791 0x29c4a949a58aba 0x269e2ad886a92a7 0x7e24d4c1170015) (w 0x1f8c36149ab84ea 0x7c40018705135b 0x26c611c8241135f 0xa5a3e8c7eb0fa1)) (q (w 0x1c741da49b3847e 0x1b0c001471d8526 0x257c3e246c38d8a 0x26d6015846c8d8b) (w 0x1c7a4dbc64b0c69 0x13242aa471f8fd6 0x26e648d83b28aab 0x2a48dc91b06a9))) (q (q (w 0x1b6439f49bb81c6 0x1cfe2f1869a8db3 0x17824dec7390fcd 0x176a4dfc05d00be) (w 0x23bc3b849c18bf2 0x1f1c36a874c8ee3 0x1f1e213886e8dab 0x2562477c5f90d45)) (q (w 0x270e28c89598a7e 0x1a8a4e2c7c90f69 0x19ca4e3c6a90642 0x272635486a30642) (w 0x1eca4e5c23f0b99 0xc5417d49cd8fd6 0x444086800a939f 0x274e36c835093a3)))) (q (q (q (w 0x1eca4eac5ad0c45 0x254c4d3471f8e3e 0x275e26786a88f67 0x1df63aa87e30ef9) (w 0x1a9a3b3c7e30ecd 0xac440b49d98cce 0xa1c159886590ca 0x2196403886493b7)) (q (w 0x1a6a4eec5e50d35 0xf7423649a19342 0x2786252852093bf 0x1e9a4f1c5e50c39) (w 0xf6c1e449e58fc2 0x27a61ba883893cf 0x17024f5c3db08cd 0x170631186270456))) (q (q (w 0xf224f6c3e709d5 0xc7c33a49ef8992 0x1a124f8c6850d1a 0x1a324f9c59b0c92) (w 0xd0a4fac3270b36 0x8bc2df49f78626 0x17324fcc6850d12 0xa0430649fb938a)) (q (w 0x1a6a4fec6a30d4e 0x1d5236dc6db0fce 0x1d561e08003135a 0x26b60358391032d) (w 0x22724a4c94903e1 0x154a4ffc6b30d82 0x1f2a2a8c551078e 0x129427245538f3a))))) (q (q (q (q (w 0x280626786408f97 0x1a12501c4a10a3a 0x8bc3444a058b7a 0x204404422f8d0a) (w 0x2522504c85f140f 0xcbc263844704e6 0x5f434c869b0656 0x1bcc3f383b302f6)) (q (w 0x112428e42738e8e 0x1fac37d44478a42 0x28364b787f69417 0x14a4507c6ad0a12) (w 0x1d52508c5570d66 0x9ca509c40b081e 0x1aec0df837b0286 0x285614086a284e7))) (q (q (w 0x147428c805f0865 0x1ad41bd83b28867 0x2866227860e942f 0x286e2e7834f0c6d) (w 0x1b6e28486db0f11 0x17223c4c2db0c49 0x100c01f4a1d8bca 0x16ac3144a1f8042)) (q (w 0x1e2e505878a9443 0x282e0a7850d11ae 0x288e153859b0c51 0x289620681430a19) (w 0x18a4311827f1431 0x1e3c3ce87fc9433 0x1ed43e4878c944f 0x10342e785090f6b)))) (q (q (q (w 0x28a60a081a68f93 0x28ae1e4849b0861 0x324062801b007d 0x28b61f284ea8037) (w 0x11aa517c5290a19 0x1f52518c05f00ae 0x1f563c786310f3a 0x105c36887450edd)) (q (w 0x17fc2ec4a338006 0x1e6a51bc41d146b 0xaf430d45538aa6 0x167c23e86188f37) (w 0x1e6e2d2879a9473 0x164c2cc82250415 0x28f62fe81f89477 0x1ab251fc4750c31))) (q (q (w 0x9e412c4a418fee 0x1fa43f587f69487 0x1fde34a87e98d5a 0x1a5a3afc75f0781) (w 0x24d434d4a458fce 0x1e163ce8784948f 0x292617d800904b1 0xd5c525c6d90ffd)) (q (w 0xac2724a4d8d5a 0x9c233402b89c2 0x1dc430c4a4f88d6 0x13823b8c4751196) (w 0xfc2528c02b07de 0x1872529c467149e 0x23c43564a5588ea 0x295e2ce858691e3))))))) (q (q (q (q (q (q (w 0x16cc2ca82230d19 0x1d663ac83c094b3 0xfb252dc33903f1 0x164c52ec595005a) (w 0x29861f4859894bf 0x1a8a531c5ab0d09 0x53c1ab4a658cba 0x29a61e584e694cf)) (q (w 0x1432535c6490d31 0x1d741e04a6d829e 0x191c18c86768ebb 0x9bc2fa4a6f8c82) (w 0x29ce3eb865694e3 0x15aa53ac5b903f1 0x29de041845f12da 0x1e3a3bec77d0781))) (q (q (w 0x5bc290478f8f3a 0x292e52586ac94f3 0x134a53dc59b0b0d 0x1842184a7d81f2) (w 0xd4a53fc5db0bb2 0x1dcc3d34a4b9496 0xb7416b81f88ee7 0x1ab4506850a8f4f)) (q (w 0x2a06072800a941b 0x1392541c3e509c1 0x26f434c4a859502 0x2a1e2d58622937b) (w 0xc5a544c0830351 0xeac43240df81be 0x1ece3d989a4862f 0x28ba432c56111ad)))) (q (q (q (w 0x157448448d78aae 0x1dc635e87709213 0xa487c6bb121d 0x1b4400146cf8d9e) (w 0x1b1e36380028da3 0xa364c6c90005 0x1bb406d40038d96 0x1b2e38281f081b7)) (q (w 0x7c2376c70903e1 0x1ccc18841f18e1a 0xf063ab83c08623 0x1ab2382c7ff0d59) (w 0x1fac37a46ad8ff6 0xc463f583108deb 0x1bda06dc7e101b5 0x1d4c37546f78f3a))) (q (q (w 0x1c263f187608dd7 0x1c52386c7e30e21 0x1f943b447118fc6 0x1b1e3f286c68e2b) (w 0xf02383c7e50e0d 0x1f6c36443c18fca 0x1bb63ed86ec8d93 0x1dea399c7db0eb1)) (q (w 0x1f0400147538f82 0x1b7e3ca86de8007 0x1b3a3abc7950ed9 0x1e543ae46cf8f2a) (w 0x1b863a286e08eb3 0x1cc238dc7450e35 0x1d143a147318e8a 0x1b463a286d08e87))))) (q (q (q (q (w 0x282a3a2c6b51229 0x68c231475d8ac2 0x1e0c3ba850f09ba 0x29043fc86ad12de) (w 0x9fc0f987f48ec3 0xdac1d947698c1e 0x1dee22786268edb 0x1d1a3c1c3f91291)) (q (w 0x23c430e479591ca 0x1f061a685cc8f3b 0x7e23edc6d50c39 0x294a3f0c2d505b6) (w 0x18142e047e38836 0x1fae2648a008fcb 0x1fd632184cb0c8d 0x10d23fdc60703f1))) (q (q (w 0x1ffe236846700b6 0x188c314827f0c1d 0x42408386d0922b 0x1b4a505c1ab1403) (w 0x263c30e4a2f86f2 0x2a3652383b49517 0x191a547c0ed095d 0x1f6c1da4a918ada)) (q (w 0x2a4e36286968fb7 0x191254ac6d10f01 0x12145484a97890a 0x16ac50c4a9185ce) (w 0x178c1538a8c9433 0x2a362d586230c52 0x69a3cec5e50f39 0x284a54cc7fd0e02)))) (q (q (q (w 0x1d441d94a9b8926 0x2a7e3f38698953b 0x2a862f2840d0db5 0x2a8e19b833d03f1) (w 0x118a552c7950765 0xfc42364aa78eea 0x10d4554c05b000a 0x18b434c4aab94a6)) (q (w 0x2abe1c586a6955b 0x1784558c2790c21 0x3fc2744ab38bb2 0x2ade049800a956b) (w 0x19243184ab98132 0x1eb63ac87ac9577 0x29fa55ec6d10f5d 0x1d643de4abf8bf2))) (q (q (w 0x2b0613887bd8be6 0x2a92561c4270a3d 0x6f454c4ac586d6 0xe340fc4ac7820a) (w 0x17c42f789489593 0x2b2e47886188be3 0x7e2566c5e50c31 0x1d941eb4acf8636)) (q (w 0x199c4fe43d78da2 0x27f609e851e8ecb 0x2aca568c6670d45 0x16ac52f4ad3884e) (w 0x2b5624284e494bf 0x187a56bc6490d11 0xc8435449f393e6 0x1f563ea850895b3)))))) (q (q (q (q (q (w 0x67c0ce80dd01f5 0x2b6e01384ea81f7 0x125a56ec4490bb1 0x11cc238877d8efa) (w 0x283e2068a0e95bf 0xf22570c11309c9 0x1aa4571c5490a96 0x198c24e8a7c95cb)) (q (w 0x2b9e36987be94fb 0x1a02574c1d90765 0x2bae2d2861f0436 0x14241e5848509c1) (w 0x39c2594aed9196 0x17ca577c4e909c2 0x16b42c945f38f76 0x2343684af187c2))) (q (q (w 0x2bd6014820a95e7 0x188a57bc3e10b25 0x44c2744af98802 0x2bf616f862895f7) (w 0x176257fc57514dd 0x12743204b018aea 0xf842cb4b038cc6 0x2c1e3328642960b)) (q (w 0x2c2621f843b08b9 0x1174025800f0da1 0x39c0054b0b88c2 0x1ccc3c9853c961b) (w 0x18c406c84948a7b 0x10842ec44958c66 0x12c20c47938bf6 0xf22587c46108ba)))) (q (q (q (w 0x11145384b1195e2 0x2c4e2ce86190c3e 0x2c56222843b0b91 0x13823d7c6d30f5d) (w 0x8841054b1787c2 0x2c660b289e08443 0x165258dc31905f5 0x29fa58ec5990802)) (q (w 0x2c7e2ba8b010892 0x1382590c3eb09d1 0x238c0d34b2395f2 0x2c8e2fc8b22964b) (w 0x1a92111c22303f1 0x1d1c1db4b278c72 0x454087800a9653 0x2c9e5938a7e9657))) (q (q (w 0x2cb628f80eb0961 0x2cbe15e832f0e89 0x82a598c36d0fe5 0x19f434c4b33805a) (w 0x9ce2988272966b 0x14c61e283e115dd 0x147a59bc0ff15a9 0xe240fc4b398812)) (q (w 0x2cf659b850a9677 0x1f6259fc3851675 0x15041e44b418da6 0x113c55845418a8a) (w 0x91a558c5d90bc2 0x2c8238bc6ed0e2e 0x1d9c4b14b438232 0xbbc31a4b45961e))))) (q (q (q (q (w 0x1b5e36b87fc968f 0x2cce2ca8b330b25 0x10841e44b4994b2 0x124408384dc9697) (w 0x2d362fd85d88923 0x9625a7c5b70791 0x16c42c94b5180ba 0x2bde2d88af696a7)) (q (w 0x16ac53184cf13e1 0xf142db89f096ab 0x2cb6596851896af 0x2d6630089910d51) (w 0x2d225adc33f0d19 0x48c0d54b5d8b56 0xdb41d94123816a 0x2d861b683b496bf))) (q (q (w 0x2d8e04682ef135d 0x28d25b2c3950d51 0xe143534a358842 0x185c34d4b678cd2) (w 0x1fe43e9863096d3 0x2db62cd859296d7 0x69a5b7c48515c1 0x166c2c54b3d967a)) (q (w 0x2dce190867496e3 0x1aa25baca5903f1 0x2de63008b778732 0x16e431282270d19) (w 0x19a40fc4b7b8bf2 0x2dfe13a82e096fb 0x1a6254dc4891535 0x12ac323499f933e)))) (q (q (q (w 0x2e0e4ac8a649703 0x15aa546c36d1519 0x24ec5764b858aa6 0xe445644aed92d6) (w 0x2b3623a8acc9593 0x2e1e33082f50c89 0x2fa5c4c1f505f5 0xe2c2a74b8b80de)) (q (w 0x2e3632e8a650d4a 0x29925c7c6070d49 0x12844ac83c90c0a 0x190454786429723) (w 0x2e4e2ba8af6951f 0xf225cac5751691 0x106c5964b978bf6 0x2e6e20e83c89733))) (q (q (w 0x1ca25cec66b0d11 0x13a2160c2c10e0e 0x27e2394c3e711da 0xf225cfc3c50cce) (w 0x25c0054ba18996 0x1d9c20b4ba38136 0xc1c32d476792c6 0xf225d2c6310c6e)) (q (w 0x18043524ba78cce 0x1d963b283c89753 0xf225ccc3c71731 0x1a2a568c95915a2) (w 0x147a5d5c649064e 0xf6c5774bad8a82 0x1642354baf878a 0x10ac5d9c5e11763)))))))) (q (q (q (q (q (q (q (w 0x2d3620e8b4c976b 0xf525dbc64b0d31 0x16241e080190ec6 0xf561e087628033) (w 0x153a3b1c3931265 0xaf43694933878a 0xc0c4894bb98572 0x2ef6204846a9777)) (q (w 0x29ca5dfc3cb0b0d 0x19840fc4a738eb2 0x2d065a086569783 0x2f0e18784c114e5) (w 0x19025e2c42b08d5 0x2f2624e8bc78cbe 0x2f0e34d8bc30d29 0x2f2e255816d0a41))) (q (q (w 0x188a5e6c41d08d5 0x16dc48a4bcf8896 0x12a42724bd18792 0x2e562d58b9497a7) (w 0x18a25eac0e51231 0xf6c3ff4bd7844e 0x11ac225876897b3 0x2f3c48a47698b82)) (q (w 0x1e262d78788979f 0x1d9a5edc44913dd 0x1cb41784bdd829a 0x2e9e5d3868897bf) (w 0x173a5f0c3e908dd 0x39c5414be38486 0x2bd25f2c3e509d2 0x164e2c984e9044a)))) (q (q (q (w 0x272257ac31f03f1 0x1a325f3c3c70c0a 0x2fae2d98be98682 0xbea5a9c3dd16a5) (w 0xf1c3064bed8952 0x2fc62a9861e97df 0x6e25f9c3df08d9 0x10a40054bf582b2)) (q (w 0xf6c25484e097ef 0xf6c394898097f3 0x12941ed84e097f7 0x2ffe334868897fb) (w 0x2a8a600c6d906a9 0xcf43464c038c0e 0x301636787d6867b 0x301e16c82d303f1))) (q (q (w 0x17c24ddca311375 0x142a328c6530ca2 0xa45864c09828a 0x21bc2138872961b) (w 0x303632088769817 0x303e41a853b10f5 0x142a608c4a510ed 0x130c1854b6f96de)) (q (w 0x5ec10d826d0886 0x191443b426d82fa 0x13ac23285208617 0xcc443c4465894e) (w 0x13ae089881e8987 0x2d82609c36b0769 0x13aa498c5291262 0x13ae43c895d09fe))))) (q (q (q (q (w 0x1a6a60ac5750bc1 0x145c2374c1786ea 0x21ba28bc9ed07ce 0xe0c0fc49ed881a) (w 0x52c3684c19870e 0xddc1d94c1b828e 0xc3434c4c1d8656 0x1b2a60fc3770766)) (q (w 0x13a2610c2a9055a 0x5343674c2393ce 0xca41d94c258292 0x15244ec4c2786ce) (w 0xaa415681f093b3 0x9414e82209853 0xa7614f86268443 0x2122615c56d16d9))) (q (q (w 0xe9c42f4c2d874e 0x30c6050885e985f 0x21a2619c3150d4d 0x76c61ac8490742) (w 0x12c5194c378396 0x147c07585189873 0xbde17b88769877 0x1ff261ec3a11091)) (q (w 0x8a450f4c3f8d82 0x67a620c0c1018a 0x6a06ec19d01ba 0x6e0648231080a) (w 0x2e02107c225041d 0x190a112c00b1222 0x1a525c0c2f50cc2 0x9ec3134c438cf6)))) (q (q (q (w 0x311e22785c0988b 0x50e0a185610351 0x253c624c3dd0791 0x313602b800a9897) (w 0x11b20e9c1d31065 0x1472627c3e70136 0x1bb43b54c5192b2 0x138458684e88ed7)) (q (w 0x314e1648626961b 0xed2626c0231899 0x2c6c320491b9236 0x17b434b4b1b8c8e) (w 0x315e252864698ab 0x129432083190c8d 0x99613289ae98b3 0x129462c82fb0c8d))) (q (q (w 0x31760ec882698b7 0x7461b581d10769 0x28ea62fc3e709d1 0x290c2ec4c6187c2) (w 0x1c7c2e64a438bc2 0x26a64d488248e3f 0x21b2631c1b71349 0x25543d9816908ca)) (q (w 0x318c4d289a70ab2 0x2c28b89a68f67 0x1ecc4aa81b902d6 0x145e2ac886d134a) (w 0x10a40b589650a41 0xf224b2c1190016 0x25944d34c6387c2 0x25544d28517133a)))))) (q (q (q (q (q (w 0x45c43645178f66 0x1ecc28b81690372 0x5a62ac8955134a 0x26ba28bc3e51475) (w 0x153a3d9c1ff03fa 0x259635386a5089e 0x202a4cec23f10e5 0x2a4c30d4c65856a)) (q (w 0x1a34344859b0c92 0x26940d981689527 0x11ac2538bf698cf 0x21bc63384e5132e) (w 0x1f4431a4c678aae 0x31a639282908c6b 0x13a2635c3e508d9 0x319c4d34c6d8802))) (q (q (w 0x1a863508b7298cf 0x9601280270b31 0xf225b9c3e109d1 0x11940054c6f929e) (w 0x5a40d881af12aa 0x319c4d380a70146 0xf0c5ec4169934a 0x6c61588b60835f)) (q (w 0x11960ae85470a3d 0x5a62ac816910d9 0x11b2258c4c90961 0x165248ac9150802) (w 0x112423549558b56 0x269e53d8684934b 0x188a53dc40107e1 0xe243524bd98b6e)))) (q (q (q (w 0x246418981f90c02 0x19040768689045e 0x1782633c65d0c86 0x2012638c5db0896) (w 0x203a639c085011e 0x31ce639884f0102 0x187c2408475101d 0x23c4c54c7593fe)) (q (w 0x31e60e6884898ef 0x72c4064c7b90d2 0x50441d4c7d909a 0x210a63fc87f109e) (w 0x320644388590282 0x28ea641c5fd0bb5 0xfb6218800507da 0x2c1f4802508d9))) (q (q (w 0x12841d183ed0856 0x320c4fc83c91792 0x246412885e118e2 0x8bc344831303f2) (w 0xfb6321864101da 0x213c3b8c3cf0ee1 0x2146428885910aa 0x6ec06481cd18f9)) (q (w 0x263c30d887498fb 0x21d2642c3b70e9a 0x27fc6428c878566 0x321663e885f064e) (w 0x224c4468771111d 0xe744288c85112e 0x2a3c56983a50746 0x190c32080ed1232))))) (q (q (q (q (w 0x31d23b8c5e30812 0x231a428c897100e 0x234c35a888f8d7e 0x1bfc4c78851062e) (w 0x21240b48c7d0356 0x3245fd885f18e6 0x31b41a180ff0256 0xc9c1d283a3073a)) (q (w 0x10143b884050b36 0x9fc1f683c50b62 0x31c42f085db0506 0x944641859b18ce) (w 0x1a2418981f91232 0x19040768685045e 0x1ac430c43178c86 0x1dc623a845e87db))) (q (q (w 0x186c23a82b31119 0x1af451f48518c32 0x274e4e98704947f 0x2b4e28984c90965) (w 0x16525fdc5750b31 0x13242574c758aea 0x275e4eb867298fb 0x934642c6010bb5)) (q (w 0x19c64eb86709913 0x275e23b8481114d 0x209e45a84ff104d 0x1892645c96b08bd) (w 0x1e8c2b94c8d8bf2 0x103422e4c8f8da6 0x3246206845e88bb 0x14241e58aa70f19)))) (q (q (q (w 0x324e294887a954f 0x1cfa64ac65d0d49 0x113c306473f92be 0x32663238876992f) (w 0x21da54bc649152d 0x325c3534c9b85f2 0xac08d4c978d4a 0x9e40fc4c9d89ca)) (q (w 0x32862fe85de993f 0x1e0a126c24d1905 0x9ac10d8309087e 0x186c34b86950c32) (w 0x59428f443f8d62 0x340184783885a 0x1b7c0f8400d87fe 0x2cc05a8267001a))) (q (q (w 0x99e23a856a8063 0xacc36fc59d0c35 0x329601c81329947 0x329e18180d105e1) (w 0x23ba654c7090d95 0x189256cc5f915b2 0xe143524cab8b56 0x10342864cad8cd2)) (q (w 0x2bbc00383ee995f 0x17945654cb18966 0x8fc2e54acb8d62 0x32d62d985949967) (w 0xbea65bc42d0015 0x15d46334cb981da 0x32f62d883c89977 0x232265fc42708d5))))))) (q (q (q (q (q (q (w 0x1ab2660c6b30d72 0x207a474c56f11d2 0x209227ac87909ea 0x209627a88ad09fe) (w 0x227e41184f3113d 0x22b6270840114a1 0x18a248ac3c31229 0x2f409d4cc38b72)) (q (w 0x4ec00e89ba817b 0xefc05e8197026a 0x21ac226846a998b 0x1ec0478a090182) (w 0x287c2364cc790be 0x2824663886b05b2 0x217c1de807b011e 0x331e1d08849073e))) (q (q (w 0x332643a847510d5 0x1f32665c1411069 0x20d430f814111ee 0x20240cf81cb0902) (w 0x7e4169827d1412 0xa9c267866b09a2 0x67441a44d18d7a 0x6a409e814111ef)) (q (w 0x9f430f87cd11ea 0x202417281cb0902 0x21d435e82a71412 0x176c5da8258999b) (w 0x11d42f2886b10e6 0x23943e1861f0c36 0x198443d86110af2 0xe7c1ce81f90cd2)))) (q (q (q (w 0x187a667c8750d7a 0x72c2408523170a 0x2e161698809199a 0x13441e485b1199e) (w 0xee415388750d7a 0x219c1d08849073e 0x8ac2cd8689073a 0xef40b483bb0d1a)) (q (w 0x16dc33583c889a3 0x1a3434484d10fc2 0x51c3d944d18776 0x6a411e82370cd7) (w 0x1c843808293052a 0x21ec35986ad0ffa 0xc0433488710396 0x1f842d58a091012))) (q (q (w 0x333642f82a705be 0x21bc41a85410335 0x6a4483813d0282 0x3fc5148834999f) (w 0x331c4358135198a 0x217c1dc8ccf011e 0xb9419184d10786 0x5a4666822b03ee)) (q (w 0xeec344868d077a 0xe84424839d10ce 0x1af43814cc7873e 0x4f404781ac99a3) (w 0x33140cb80ff10d6 0x20d440f8071026a 0x334466381c1038e 0xee40fb832305ca))))) (q (q (q (q (w 0x333443a822b09a2 0x1a2434683bd02d2 0x21241ce88670776 0x13461cf885f0742) (w 0x1af42688b8503f1 0x8ac0b48ccd10ea 0xa9c344868d0b36 0xe7c1dc83bb077a)) (q (w 0xe7443383a11092 0x50429188f689a3 0x6a42b58065027a 0x1ba4380892d0166) (w 0x282440484810ffa 0x1f8443a82a70d6e 0x219c1dc83bd180e 0x21242688879073a))) (q (q (w 0x21240e5839f0742 0x19660388090742 0x23de4368ac7103d 0x4ea563c01d0079) (w 0x23c4354b8581ee 0x33362a38834998f 0x11aa668c46b10d5 0x23c272886b17b6)) (q (w 0x69c0d480ff00f6 0x1ec0478cd099a7 0xe84424839f10be 0x21d416f880899a3) (w 0x33562b5826708ee 0x217c4ae870319a5 0xe844248169073e 0xc92669c4d112fa)))) (q (q (q (w 0x1a6407782e70c92 0x1cec4af817b06a6 0x2e8a37ac3750dea 0x1384274898101ce) (w 0x21ac1ed872908da 0x5a41cf8cd512ba 0x13444be85230742 0x4e4082881e9303)) (q (w 0x11b41ed840310da 0x3fc03d808f10d6 0x1e7c47a81a70352 0x217c1dd8cd31302) (w 0xe844248169073e 0x239c4c04cd3877a 0x50443788350a82 0xe744338cd3029e))) (q (q (w 0x25f41d0884902d2 0x1c0c0d648e789a2 0x23c09e813501fe 0x331405e886b032e) (w 0x202440f883501ee 0x239c0e581c70382 0x217c1dc83bb12fa 0x5a403284d1073e)) (q (w 0x239e1de83a11092 0x67c09a80bd158d 0x26060fa80f7170a 0x2604563c4ff103d) (w 0x19443c83b90776 0x13441de88e702d2 0x4d427288f69303 0x2cf460548f782d2)))))) (q (q (q (q (q (w 0x3344435895d1326 0x6a466a87391276 0x5ec37d87990de6 0x21ec29d83750dea) (w 0xeec07783230d4e 0x1941cf885f0772 0x504268897d02d2 0x21240e0839d10ce)) (q (w 0x207a077c8e70742 0x69c07f84ff026a 0x50429d86f50df6 0x1c0466743238382) (w 0xf242258cd10ffa 0x21ec35486a70cda 0x20d40e080ef0646 0x219c1dc83bb1302))) (q (q (w 0x5a40328879073a 0x239c4be83a11092 0x23da379c4d1077a 0x18341ed8427095a) (w 0x334443582df08da 0x3fc03d808f1412 0xe7c42f81a70352 0x1bcc1e283c303ee)) (q (w 0x199435481c10282 0x25f4191887b0d4e 0x134443c816900ca 0xef41dd83a11092) (w 0xe7443383b911ce 0x13444be81690e06 0x1dc05e8ac68647 0x20d40cd819f00a2)))) (q (q (q (w 0x21e41dc83bb0646 0x239c0b4806503ee 0x1bcc1e184d1077a 0x20d407b8ac6817b) (w 0x134443c80bd01de 0xf22032c16900ca 0x237443b40bd8cda 0x1c41cd86a881df)) (q (w 0x133c350432388a6 0xef60758ad28773 0x32268c39f10bd 0x1ad45b0400d8432) (w 0x18362b08a6c8433 0x2eda336c6b113c5 0x1ac44ee46a18d5e 0x1bd62af8a248de7))) (q (q (w 0x241a381c5671511 0x159424848e78ac2 0x23de3578c1c8923 0x99a483c55d187d) (w 0x1adc65142678d7a 0x27763608ae89303 0x1f224f1c6bd1599 0xf0c3f147c98abe)) (q (w 0x289635b8aea8fc7 0x24c24cfc6b5133d 0x1ad460f49318aae 0x214635e885094db) (w 0xc8a2b2c5651415 0x159c3b0407380e6 0x1d863588a928647 0x2b60568005015d))))) (q (q (q (q (w 0x29f2057c6bd1471 0x156c3b84a0b8a92 0x99e2ad82668ee3 0x283a0d8c6b50361) (w 0x1b04498455b8abe 0x283e35a8b309263 0x2c4a039c45100e5 0x1b045464a398d6e)) (q (w 0x2a261b587f294fb 0xf3c23b808508c1 0x1b9404845598ab2 0x19dc32146e58d92) (w 0x8c56d46778fea 0x2a4e1688628951b 0x237646e857514b9 0x162252ec2711291))) (q (q (w 0x16441074acd8ade 0x11dc41d402d805a 0x1dcc230420f9006 0x165458e85c28ee7) (w 0x176403082588b2b 0x1ebc2d34ad38bb6 0x2b6e0538bf28f5f 0x2ba62ed8c710c21)) (q (w 0x1392575c40d0b9d 0x38c0b94b138996 0xfe202803e82e7 0x173a229c45300f1) (w 0x181c35447b58f6a 0x181c3388b8e9663 0x23e647c80b4967b 0x21e233ac4cb0ce9)))) (q (q (q (w 0x16743404b618c96 0x2f860548be0976f 0xaa605c4a50c81 0x40c3684c1d894a) (w 0x30fe0b3851e983f 0x1a22651c42d14f1 0x1b143364a6b94d6 0x2ee43af46c58de6)) (q (w 0x19c633886a4998b 0x325c3388bef0ce5 0x333e1ef846897df 0x1482668c2b51009) (w 0x1fa43504cd38812 0x2a5c34c4cd58d5e 0x1e3c3f38a978a16 0x294a66bc7fd11ca))) (q (q (w 0x239454f4a53884e 0x1ff43bb8462953f 0x17403089e099b3 0x2f965f2800a99b7) (w 0x1a9a66ec3430d11 0x1a7c3124a15942a 0xb6c661469f8d0e 0x199c4bc83c899bf)) (q (w 0x338631485b70d12 0x338e35286210d0d 0x242a672c1411079 0x338238fc23f0e3e) (w 0xb5466f8b7d19c6 0x338e3b18ce199c2 0x33923d6c7ad0b51 0x16e434f4ce5829e))))))))) (q (q (q (q (q (q (q (q (w 0x1a7e6708ce305b6 0x10343ae4c039806 0x2a8e551869e99c3 0x2e3a4f7c9ef0055) (w 0x1a7c3128b8f8d06 0x300c551839305aa 0x1a7e4ce88668c4b 0x1da4cec6b90dad)) (q (w 0x1de0cf819b00a2 0x2a8e0a2814f1065 0x212440f810510d9 0x21cc648886a9807) (w 0x178c20485cc9923 0x31a6634870499c7 0x992673c6b10d59 0x33a614a82910092))) (q (q (w 0x3212675c2f5160d 0xacc1da4c8584a2 0xcf62d9833c99db 0x2400283390235) (w 0x65c038854c99df 0x2044694cf18336 0x201c44b4cf38562 0x242c439480793b6)) (q (w 0x1d1444783b093b7 0x1d1435a8a4699eb 0xb8e11382e28e8b 0x1392523c5e51965) (w 0xf3c2304cf781ca 0x33ee16f862699f3 0x33f6141827f0189 0x33fe0a780810351)))) (q (q (q (w 0x2772680c5330eb1 0xddc51749dd8662 0x340e5dc87d8945f 0x1b5a682c0490491) (w 0x14cc3af4b6996d2 0x340c32b4d078a6e 0x341414a4d03861a 0x14dc6804d058522)) (q (w 0x192c3298c8e9a03 0x29861048a60991f 0x80a684c21f0f5d 0x342e14882930022) (w 0x2b0a686c069032d 0x1c346854ac382ce 0x104005470d8d96 0x17d622285f49a17))) (q (q (w 0x17c2687c9c50b95 0x293a688c4f709f6 0x10a42354d13884e 0x345e0a586c29a2b) (w 0x15d465ac2051969 0x17ce37685f29a33 0x1bb62f28d0f19cd 0x2a92600cc010e09)) (q (w 0x177a552c55d039a 0x34762fd8d1b883a 0x347e2fd84210bbd 0x348632387f5095d) (w 0x2a5e4af896f152d 0x348e33083370d11 0x33400783f90ea9 0x1a642218043098e))))) (q (q (q (q (w 0x5ec0d481a70ad6 0x1c0449687e702fa 0xd4c39e87390dee 0x15741ba81410a76) (w 0x14a459240438d66 0x336359855d029e 0x33120bdc5af1919 0x14ac604417d88f2)) (q (w 0x131e25e865a8887 0x1a9a32dc5b70c51 0x1a743424c8d8cba 0x2ede35b8bb68d3b) (w 0x16a25b8c3cb16e1 0x34962c4858d07ee 0x274a68bc1471a2d 0x131c31b49d3847e))) (q (q (w 0x193431944c78c66 0x19363d081f10ae2 0x349e04580870d9d 0x189a694c6630d4d) (w 0x24041494d2b8bf2 0x14a40a78a969203 0x1832696c14f12ae 0x1e1c2804d2f881a)) (q (w 0x9fc2ef4d318782 0x18245a74d3384ea 0xd425a7c6270c52 0x3545dd4d35847e) (w 0x3125ddc35506a2 0xc6c3524d3780de 0xcbc47d4d39863e 0x263c23a861e9a77)))) (q (q (q (w 0x1a0426086589a7b 0x2b9e57385f68cb3 0x11a269fc43d0bed 0x27545724d418812) (w 0x350e1598a0e95cb 0x272a6a2c08f11cd 0x1bc0cf49cb881a 0x351e2d78628833f)) (q (w 0x55a6a4c91110ed 0x21d20abc6c90de2 0x20226a5c1f90b72 0xf2c2344d4d8562) (w 0x354615d83b69a9f 0x248a6a9c5290d31 0x180c2ef49238102 0x35562e88caa8c07))) (q (q (w 0x355e31e863f062d 0x16f61e485bd0d19 0x180a5a7c2d7169d 0xac4491460384a2) (w 0x3566359887a9247 0x205a6adc4050079 0x205e4eb880f08ea 0x21da4ebc5b30b2d)) (q (w 0x22c6124d5d85ea 0x358615387f29abf 0x2a7a6b1c0831315 0xb743144a9f8a52) (w 0x331c4244d658b72 0x130e261881e998f 0x1fca6b3c08f0355 0xce43444d698566)))))) (q (q (q (q (q (w 0x17fc68d4d6b8cd2 0x1e3c26c850a9a37 0x197411781f89adb 0x2e6e5cd85d89adf) (w 0x1bba478c8f10c3d 0x2a62085c10b0d8e 0x1c72377c7fd1ada 0x2cc26b6c2b1010a)) (q (w 0x35341da4b318712 0x2a2e54586fe9a9b 0x177a52ac2b314a9 0x154c1334d71885a) (w 0x2fc4133455394aa 0x1b0c3dc4d7388ea 0x139e1f784e69aeb 0x14e629c85350ebd))) (q (q (w 0x28ba6bbc8f50285 0x53c3774d79865e 0x35ee0a78a988ddf 0x20ea6bec2e71495) (w 0x239a6bfc8a1028a 0x283c60087010516 0x36060a7836d0ffa 0x1d526c1c5ab0d19)) (q (w 0x1c040a14d858292 0x1a642208ac09b0f 0xb5c69b4ac18d2a 0x25bc21c850c9a6f) (w 0x36262938a410dae 0x35826c5c06f0339 0x3d40054d6186ca 0x363e5178d069b1b)))) (q (q (q (w 0x219a6c8c3650509 0x1c40cc4d93829e 0x362e1cc8d8a9b2b 0x365e1e485b70d19) (w 0x366607b83970335 0x32526cdc36b1005 0x7e46cec6010732 0x368607b81349b3f)) (q (w 0x36026d1c2dd1a8d 0x1a40604d818d6a 0x35a635f8d689b4b 0x1bc12885fd0509) (w 0x1b2437881549b4f 0x99c43a415581ae 0x143454d850a8d93 0xce433086888de3))) (q (q (w 0x36a602486ce9537 0x36ae45285e5114d 0x1a1a6d6c1d51069 0x2a22343c3410b66) (w 0x1cda6d7c6c103aa 0x246239bc3330d9e 0x3b6320864301da 0x54e0a881530d9d)) (q (w 0x2db61e58b6d147d 0x2e6e1e485ff1735 0x16a22decb9f0b79 0x70441c45a9957a) (w 0x299e11f8a669b63 0x183237ac52b0de9 0x143a3dac23f0f6a 0x1a526d9c14d0826))))) (q (q (q (q (w 0x8ac4d54db5928a 0x7046bb87909357 0x33fc40a46f58dea 0x50a67fc88510ae) (w 0x200a471c52b11c6 0x325a6bbc1c10396 0x16521c7c1f7071e 0x334442c45958416)) (q (w 0x1af435988c699a3 0x21fc48588a49b6f 0x221c11f88be9b73 0x222c473885c9b77) (w 0x35dc0e988049b7b 0x21fc047884a83a7 0x319663288869aef 0x189a6dfc1c11451))) (q (q (w 0x33fc458473f8e7e 0x37062b78cb299ff 0x370e41681d9112d 0x37160e681c71041) (w 0x371e0e681d91039 0x372641184ff1151 0x11dc40c84ff1001 0x48a6e5c56b1b92)) (q (w 0x2322091c8f50dd6 0x372c294883109fe 0x372423a88d49063 0x36ac34d48d58ad6) (w 0xb4c1df4dcb9156 0x31fc54c42d383ce 0x17e45694dcd98ee 0x20c641888269b9f)))) (q (q (q (w 0xb4a6decdbd116d 0x53c40542d38722 0x6ac0d380811022 0x374e1f284e89ba3) (w 0x322e3cb84771915 0x22826eac2570bc1 0x69c0478d77029e 0xe4c5d44d778356)) (q (w 0x19ce58986728727 0x2c4e0f28ac9077d 0x1fda478c59d11e1 0x245c1494ba98bca) (w 0xe040f283be922f 0x200c24088429baf 0x376637988b29007 0x114a01fc231007d))) (q (q (w 0xa1c40344538506 0x158e2b18cf8900f 0x110a22ec55f08b9 0x15746df44438aae) (w 0x15862b08db299f3 0x1b7a47fc6bf11fd 0xb5c6d346df8d6e 0x2cf60fb8b3c9b4f)) (q (w 0x33ca491c1c91245 0x15745924cf38392 0x2a963608aa48abb 0x2a7a021c1c10085) (w 0x159c63b4a9f8d66 0x238e2ab88e28acf 0x48a592c55f19b1 0x1ae462141238386))))))) (q (q (q (q (q (q (w 0x1ae62ab8d2c8387 0x354a621c0e31899 0xe1c6d34c4d8d66 0x32be2af8cae98ef) (w 0x35ca3a2c36d0e89 0x1afc52a4cd98d7a 0x1e76358879c94ab 0x154a2abc557153d)) (q (w 0x70447145538d7e 0x157e2af86f091c7 0x158a35cc6b30d71 0x2f9c05e456388ee) (w 0x1392378c9590d4e 0x18bc2e743bd877a 0x36ec15a8814953f 0xc5ef4d2d847e))) (q (q (w 0x2ad61e58ab497bf 0xa662ef829908d5 0x146221fc5f1087d 0x5041a94d53894a) (w 0x2c5e58b83c89ae7 0x20dc40580810285 0x1fac53741439102 0x1c4c00082029b4f)) (q (w 0xc1410a87071226 0x299c1aa829704d6 0x299a000c23f1216 0x24f46574db385ce) (w 0x36ee0a2852b04ce 0x212a6dfc145195d 0x371c42641438286 0x75c406484b9b8a)))) (q (q (q (w 0x20b41b689dc83af 0x20b644b88c7110e 0x30ea4eec4271875 0x2eb26e2c4271562) (w 0x11d422e4dc782ca 0x34360f18d0c9bb7 0x2972637c3db18dd 0x260423c832f0656)) (q (w 0x1d1c3e1890f11fe 0x297615988e51ad2 0x29720ebc1d71041 0xacc478847d09ee) (w 0x3d40f1813094bb 0x377e2138a429bbb 0x19126d8cdb11099 0x78c0cb4de1893a))) (q (q (w 0x7540e688329bc7 0x7344274db19b62 0x151c28e4de5911a 0x37a601c80c09bcf) (w 0x36a60f8800f1b51 0xcac19782630352 0x36bc5528c010e02 0x37ae1b587fd1532)) (q (w 0x283c1b6852916d1 0x21125b4c8e50fce 0x2b542854ded8a8e 0x284a56ac7fd0f1e) (w 0x3fc56a4def811a 0x1e544ca4ad59532 0x2ec60308bb08f2b 0xf226a8c32f1aa1))))) (q (q (q (q (w 0x30a41db4df18fca 0x10e456087590cfa 0x14a447b8a110dae 0x13dc47287e70e8e) (w 0x9dc59e443989f6 0x1702508cdcf1382 0x1ffc23383c30896 0xc6618c8c32967b)) (q (w 0x2262619c2631225 0x2254449887d1b82 0x370618d839a9133 0x20060ed81d91001) (w 0x37ce6f88c6d1239 0x359a6fac7eb0a99 0xdb435c4df781fe 0x198c6f04df98e76))) (q (q (w 0x37ee02d846c9bc3 0x14826cdcd9b1015 0x24d410c4dfd89be 0x366e6cd83b29bff) (w 0x2f12700c40107dd 0x10b428c4bc58146 0x17a44a44e038866 0xa6c00f820a9c0b)) (q (w 0x18a42cb8407130e 0x45c5e9401f8b5a 0x31c13e80788b5b 0x318c4a840798182) (w 0x8bc4fb8642930f 0x17442334e078d12 0x29442ba8b1a9c13 0x38362648ae09c17)))) (q (q (q (w 0x4cc09c831d01f9 0x22ac65788b681fb 0x112421748b79186 0x230e6ec88b0885f) (w 0x257c4b788b70a16 0x86c38548b782d2 0x86453682630efe 0xecc34c84bd092e)) (q (w 0x9c01184e8892f 0xd4c06c8496897b 0x202224bc355116e 0x2022385c86b0e06) (w 0x231245bc86b0106 0x215a6ecc6af0d62 0x383e429884f0ab6 0x38460b4814f0a15))) (q (q (w 0x38564328e138f16 0x20c270bc0ff090a 0x5a410c874f125a 0xa9c39f87489063) (w 0xdb426188310766 0x24c239fc9ff10d2 0x20c644a881508ee 0x2b52498c4bd07dd)) (q (w 0x73444a4ad5829e 0x386e0e688909c33 0x203e44681db101d 0x387640881db1121) (w 0x244a70fc1db1029 0xae4181891381a2 0xecc43283530436 0x1d4447a86d90432)))))) (q (q (q (q (q (w 0x53c1b68dcb0fe2 0x213c45388a1111a 0x386c4294e2193fe 0x388e49d8cae9c37) (w 0x213238fc2b30e3d 0x6f641c8821037a 0x1bca0e2c1c51035 0x1f9c2e68caf069a)) (q (w 0x1ff447289c50f1e 0x5a42f286b119ce 0x20e60ec88689037 0x31744484ce7903e) (w 0x22441b688c298bb 0x22ac6f28e209187 0x22cc69788589c43 0x10343e08cae9a5f))) (q (q (w 0x335a3e0c7b11276 0x2a5a66bc1691afa 0x2adc67e495792ae 0x189c227860f13de) (w 0x27be0b48a0e8c1f 0x283e1e183c50a99 0x189c34c82a71bfd 0x1534703844f0c92)) (q (w 0x139450c84c90aee 0x27fc29181b30e7e 0x15440ef81dd06da 0x204411f8d6c8e7f) (w 0x35b440448119162 0x20c61b68831047e 0x20542f189a11395 0x20c415382b10c4e)))) (q (q (q (w 0x27fc291881106da 0x2a44284481186da 0x103411f8d350b9e 0x5a43d8893b0e72) (w 0x16b4507860e9063 0x22c615389ee8c1f 0x217c43588110c1e 0x202239fc73f074e)) (q (w 0x44c6d0481183b6 0x192434484c303f2 0x1f9c1d88699064e 0x20c443949a18e8e) (w 0xa9c16e82d71342 0x154429188110c1e 0xe9c42f886b13fe 0x21bc39f81bb06da))) (q (q (w 0x214645856a8c1f 0x298a39fc16908ee 0x183c43448118cc2 0x26862d68e0a8c1f) (w 0x153422788b10c4d 0x283c1a389a10992 0xce467348b18c1e 0x18e469986891a96)) (q (w 0x176431386230b82 0x15342278449163e 0x184c1a389a10992 0x21a4458860f141e) (w 0x32ba307c87b0742 0x53c66b478b8f16 0xdb44ff85231092 0x257c59a48b18c1e))))) (q (q (q (q (w 0x26860b48a41154a 0x37d2307c60f1091 0x272e58f8575089e 0x1d1c3a4873912ad) (w 0x21bc458886892af 0x29ae1938a6a9163 0x2548c56d1b4d 0x23c3c887250db2)) (q (w 0xe7c439885f195e 0x148c2be886b029e 0x289c70840018c56 0x15dc3f58a6f090a) (w 0x60b485230002 0x217c2428e131a89 0x1943bd4a2794a2 0x28642bb87eb0a9a))) (q (q (w 0x1acc458860f0002 0x29be2648a508003 0x272c5078c470a9a 0x289a59ac001152f) (w 0x23f2513c523073e 0xcfc2a68689089e 0x294440f84c917b6 0x2cd44358a27038e)) (q (w 0x272c4588a0f0c1e 0x39427340018002 0x443744e7800e 0x139c48c400190f6) (w 0x132426786450d12 0x183e206881a89cf 0x117240dc1691541 0x1f9c270896b0796)))) (q (q (q (w 0x11d440d86f3090a 0x376443a88731163 0x21a4435836d0a46 0x23f43f488c291fb) (w 0x5a40008dd90a46 0x230e7088e0e8fd3 0x91a307c60f1a5d 0x1c6c52681ad011e)) (q (w 0x1df43af80d901a6 0x13dc207840b06e6 0x53c3068e110d72 0x183c460885709f6) (w 0x1b644b7886b0742 0x13543828a4111ea 0x148c0b48dd90c56 0x91e43787e90002))) (q (q (w 0x255a207c36d10d1 0x24c40dc460f82d2 0x44c0ee87e989d2 0x20b61a38859105a) (w 0x217a328c4fb0ca1 0x11d430f83a7055e 0x1694597888d109a 0x4f40a7882d0ca2)) (q (w 0x1d4466b869b0d32 0x1f0c520895f0e0a 0x28922d2c16911ca 0x28fc27b85f10d26) (w 0x224c2ce847509f6 0xdb41b8888d112e 0x23943e187dd0b4a 0x1fa22d2cdd902d2)))))))) (q (q (q (q (q (q (q (w 0x4f442d882f0226 0x335c6fc81bb03b2 0x5a41b68a4116d2 0x19463cc82668be3) (w 0x169446285f11135 0x148c2a88a0f1396 0x169612380011bb2 0x30f22f8ce111091)) (q (w 0x148c52884851c22 0x29044b78a0f0b4a 0x46ec82471396 0x1f9a123c86f02d2) (w 0x1fb22d2c6f31062 0x19242cd86991a7a 0x33d419386890d1a 0xc9c3b046938566))) (q (q (w 0x229c44682b30e8a 0x163c32147459b56 0x370c089891909d2 0x1a24342832716be) (w 0x1d1c3f386990c92 0x217c2d688bf1062 0x27ca3b0c347074e 0x257c4c7869908ea)) (q (w 0xacc34987490e9a 0x1a4e1d3885f0ec2 0x1a4c44b85a51129 0x16961d3885f0e8a) (w 0xabc349c3fd0f5d 0x11d43e1866d0c32 0x225c44a85e50f82 0xdb41b88373111a)))) (q (q (q (w 0x19e41d3885f0b4a 0x11cc53942af8afa 0x1b6424b45a58982 0x2494133879f0f32) (w 0x11cc3be449784ce 0x24ec49685090ad6 0x11ce0b487470e9e 0x864536821b1681)) (q (w 0x1034260847316be 0x1a6c34c85eb0bda 0x15ac25c8ade88e7 0x1fbc49d892d0a12) (w 0x5a420684730fce 0x278c10e869288e7 0x1f0423a87c30cda 0x223444b88950bca))) (q (q (w 0x1a4e1b6837106e6 0x11cc36c80d106a5 0x7343c886fb10ca 0x2164697814f1bf2) (w 0x135445888970c56 0x734307849688e7 0x22fc44a8857029e 0xf2c61544978c56)) (q (w 0x263c22e85c913c6 0x1f9c3f6896b0f62 0x103437985e508ea 0x388423984968c1f) (w 0x15f44e58693055e 0x4315852309aa 0x32ba157c2470cf2 0x21ca239c5e51b6a))))) (q (q (q (q (w 0x24ec284840d1562 0x192431c86990fce 0x27e40b484850a46 0x153422482470002) (w 0x283c4358a510992 0x32ba157c40f055e 0x225a207c6f3128a 0xabc24bc6b10d6a)) (q (w 0x1a4e1d082af8002 0x1bec35cc73b0d71 0x1a142c786408e8b 0x1b646d986428ec3) (w 0x32bc3da87910ada 0x2124439814f081a 0x11cc43a479990d6 0x11ce4248873029e))) (q (q (w 0x217c3cc864910d6 0x44e58523073e 0x2fb2157c693055e 0x1a243208643066e) (w 0x36ac6da8e108f5f 0x18e42ec8473109e 0x27e43248a51090a 0x139c1e4844f0892)) (q (w 0x148c34982af141e 0x1acc1238001068e 0x91e3b084e08003 0x643d800110dd) (w 0x712157c16915d9 0x103450e41c5837e 0x8fc4dc835488e7 0x22941b581cf0662)))) (q (q (q (w 0x22a46bf883b1046 0x302442044e7911a 0x2c6a349c1690ab6 0x25bc34947618b5a) (w 0x213a349c1691482 0x21223dac8a11c2a 0x1f06437887319c2 0x20ec41183311589)) (q (w 0x1fa60b4888d1152 0x1fb66368e171159 0x110a416c3e31209 0xd54242873d0f1e) (w 0x139c1b5823f15c2 0x22346bf883b114a 0x21ca273c97b1142 0x24ec43788351b7e))) (q (q (w 0x21a460988348e7b 0x1a4e349886e905f 0x20c639e8747105d 0x20c4449cdad10d1) (w 0x148c4bd877b054e 0xedc15386289063 0x163c43488930986 0x13243f584e115c2)) (q (w 0x1cf43a388310a9e 0x1a4a418c97b0a46 0x20c42bb8761090a 0x217c4bd852309ce) (w 0x20aa273c347074e 0x1a4e2ad88c109fe 0x8fc3e4856d1621 0x1214435886f10e6)))))) (q (q (q (q (q (w 0xe9c42f8523162e 0x427385490a96 0x1ec1538db89057 0x44c63681b90c52) (w 0x4f46e4834703ba 0x1c144b787250a16 0x148c4508ae31482 0x1a4a418c16912f6)) (q (w 0x1a4e4bd88270a46 0xf8c0dc8ab71029 0x15ac571813d08ee 0x156c4b7892d0a16) (w 0x5a42918a410ffa 0x22c64bd886f102b 0x23f60dc83e3156d 0x225409e8ae31c3e))) (q (q (w 0x5a4291855b0a16 0x25bc458886f120b 0x77408984e91482 0x1d8424288310d26) (w 0x217c273882b0aee 0x25ec1a38001074e 0x21ca273c1690b5a 0x21ac43a88351b76)) (q (w 0x20c6449886f1057 0x224e45084431075 0x1e5a418c4e71061 0x21cc2068267055e) (w 0x13ac27448b190ea 0x1e343ba88cb0796 0x21d4439840d0a12 0x152458b84850a46)))) (q (q (q (w 0x21bc0b4886b0a96 0x2496000883109ce 0x229c4548a5d185d 0x23f457d493182d2) (w 0x203c0ec88230226 0x142c09e89310376 0x228c5718a4112de 0x5a44bd8523111a)) (q (w 0x20544b78904901f 0x44c27481691482 0x4407869303ba 0x20c427385ad12f6) (w 0x24942bb8761090a 0x24c0604693868e 0x24ac0058e1d0322 0x77420183e30dae))) (q (q (w 0x209c5718afb08ea 0x20c434988a11166 0x429185ad09ce 0x153a1f1c16912f6) (w 0x20bc26482a712f2 0x1cf407f874709ca 0x21ac4bd85230f82 0x139e1f180011b62)) (q (w 0x139c4378db11055 0x39432344e787c6 0x15dc349c4e51636 0x230c242873d962e) (w 0x5a41a38a4112de 0x42a4854b0a46 0x21bc27383e312f6 0x3fc6bd884887c7))))) (q (q (q (q (w 0x3d4087813289cf 0x2a640688a4a8ec3 0x1f060b4836b1bd6 0x2c0c1d38c610791) (w 0x2c7c2ba8b43089e 0x35fc5b787e8902b 0x3fc70a47e982d2 0x2c5c1f0848509d2)) (q (w 0x139c27248239092 0x29044b7850b090a 0xf22273c1691546 0x15d42278b031046) (w 0x208e0008523163e 0x15d42278b030a9d 0x37c44214827963e 0x24b43f48c0904ce))) (q (q (w 0x132452087fd12de 0x25ec2918a51090a 0xf0c49947e982d2 0x20ac3f4886e9057) (w 0x1fa600083e3104e 0x20f44298ce50f81 0x1fa427388b51122 0x2c9a273c97b0a46)) (q (w 0x17e45918d2b1ac2 0xb8c06447c182d2 0xe9c09c81911332 0x1fa608980391256) (w 0x1f0446a881703ba 0x148c36b87fd125a 0x20be0b4854b12f6 0x225c41081131be5)))) (q (q (q (w 0x223444d847509fe 0x25ec29186d7105e 0x2b8c0b488150a92 0x208600084e707c6) (w 0x2132411c82310dd 0x1f063e0891d0fda 0x21623f6c16915a9 0x1f043f6884f08ea)) (q (w 0x2b8c43781690dae 0x42a5897b0a46 0xf8c27388211046 0x311c264854e89cf) (w 0x17e458f882b14a2 0x28fc538861e8f83 0x13ec23a859d09ee 0x224c4228843107e))) (q (q (w 0x1ff43e1878f1812 0x20f23f6c16911ca 0x10dc3f6889103aa 0x294424284c90a9e) (w 0x148c3e088271056 0x139c4bd85c50d22 0x75a410c00107c6 0xb7409d81d79002)) (q (w 0xe640fc82270452 0x34ac59383970326 0x6ec2fc83c91646 0x31ea411c5490a96) (w 0x1a46204815902a 0x2b844d481b71002 0x135427284e10056 0xacc1d8482f8376))))))) (q (q (q (q (q (q (w 0x6e40898dc30986 0x10242ef825900b2 0x14241b2818b0732 0x148c4178485164e) (w 0xe9c42f854b0376 0x62e0b481d9068e 0x178c4078a5510e9 0x764417818b090a)) (q (w 0x23943e187470b5a 0x20544bd87fd0f1e 0x427388211046 0x5a41f183a710be) (w 0x62e2738c7b10d2 0x317470e87e91c35 0x20844118ae30316 0x139c0dd83e30002))) (q (q (w 0xc6c08983428317 0x37842c7896509d2 0x1a14387891912d2 0xec62d6865d045e) (w 0xec42bb89190c85 0xec6387865d0b5a 0x20cc42b8dbb10b1 0x33942ae43e39c2a)) (q (w 0x205c1f188531286 0x4b409587b50192 0x25a42c784e901fe 0xe6c13d83431232) (w 0x153c4b284510636 0x91c24284a90992 0x1a14387822f0b56 0x62c1d885230cba)))) (q (q (q (w 0x24621f1c3470002 0x2944273c6430952 0x197438783e30aee 0xd1c000818b1056) (w 0x62c1a383b11b62 0x139c45643b18002 0xec457185b10aee 0x1974342870f068e)) (q (w 0xe6a1d8c0010316 0x25945ed831b1322 0x1c3c32e83471056 0x3364435439b8992) (w 0x1a440381d710ea 0xe5c18e815b032e 0x217c0d983430016 0x12a41d38afb0232))) (q (q (w 0x3fc70a884883af 0xce46cf43e390de 0x31b40eb83e31096 0xe6c57185b70802) (w 0xec465d88ad090a 0x166c117870f0a46 0x40c5865d0d0a 0x23fc36a88508317)) (q (w 0x148c3cc886e83af 0x62c1d0839f10be 0x1e3c461886e8737 0x62a1d8c1690ffa) (w 0x1f843bd43e38742 0xe6c33286630792 0x1006415818b0002 0x22c441a81c11091))))) (q (q (q (q (w 0x1004291886f10d6 0x25f41d843e387c6 0x148c39e84850742 0x152c33183470316) (w 0xe6e1cd800107c6 0x15d41f085931639 0x21bc4c687ec8763 0x1214264854f086e)) (q (w 0x1f04415882714a2 0xe6c2e286910a46 0x2c8c1e443e38002 0x2152200c5f9164e) (w 0x139e42d885914ae 0x22a44538a571145 0x139c0a781ad011e 0x1ff43fc870113ca))) (q (q (w 0x1dcc52b44e782d2 0x214c457808f08ea 0x139c45088b51166 0x3fc1e5856d0742) (w 0x217c27284e10d26 0xec4200898d068e 0x152c2a483950792 0x40c5839f07c6)) (q (w 0x17c2273c1690736 0x5a44c687fd0f1e 0x139c24283a110de 0x152c2a483950802) (w 0x62c1cd852307c6 0x1324270439b8002 0x113c2d8858f0792 0x1d8c1c98c950aee)))) (q (q (q (w 0x8bc3d7833703f2 0xe6c32e870f0d0a 0x600083470316 0x62e4158827188d) (w 0xeda1c9c903112d 0xc545f6439b8986 0x22721f1c9690c82 0x139e4b888c90d76)) (q (w 0x71441a81cf1039 0x443341bd837a 0x33b22c9c39d038b 0xe8c42f45ad926a) (w 0x1cf6206873e8be3 0x327239fc47714ed 0xe8c433476399ee 0x45459047738002))) (q (q (w 0x1ebe04788488f33 0x32bc023807f02a9 0x25ac49d845f0a12 0x103423b856b0f2e) (w 0x5a439f407f82d2 0x215c03f880482ab 0x225439e880c8e7f 0x1e2c0d4473d911a)) (q (w 0x1214534478b82d2 0x5a4206855b08c6 0x10e427b877c8f6b 0x6a40a487b51182) (w 0x11c43ba870101fe 0x1ab43fe856707f2 0x23c31584d50dae 0x148c42f861302d2)))))) (q (q (q (q (q (w 0x13a42428aa68873 0x21223dac16909ca 0x27fc1d2886b0872 0x21ec4348773038a) (w 0x31ea21cc86f1432 0x10e40008867074a 0x76c0aa807e8873 0x15343bd82d11016)) (q (w 0x222c43e840d0d6a 0x4291887f110a 0x15dc3f5855102ee 0x71203fc3a30872) (w 0x23d46fb4773874a 0x142404787910f6a 0x29423dac1691092 0x10343da87c1890a))) (q (q (w 0x148c42f886b10e6 0x1fc3b98439141e 0x164c437877318f6 0x1a543cd8c8e80ff) (w 0x263c4e287e708e6 0x14241bc878d1276 0x5a42f2840d1036 0x1f9c0e189e28873)) (q (w 0x70e2f287b10f86 0x12140e18a9108e5 0x21f444388890872 0x148c43f88851116) (w 0x21ca0e1c4e70afa 0x31e445844398f92 0x148c1d2886b10d2 0x70e000807f0386)))) (q (q (q (w 0x19b2273c475117d 0x24b43e18267075e 0xebe23a87b70f62 0x19b40268e230f85) (w 0x1e8c38d8bb9048a 0xebc50e85cd0ae6 0x179423a837906ee 0x21f4443840d0c1e)) (q (w 0x15f443f88851116 0x275a122c3a3050e 0xac4884573840a 0x8242cc460f8c8e) (w 0x148c122420987d6 0x91603f80010c56 0xacc23a83af0d89 0x21f4443885f08e6))) (q (q (w 0xebe43f88851116 0x57c239c25d06c5 0x7e45f58c9d0012 0x1a5649b819682bf) (w 0xd0c0958129021e 0x1534228815f03e6 0x91c34684cf0c76 0xac270858f074a)) (q (w 0x15b41d78b8709ca 0x403f8551048a 0x139a0afc1c30a46 0x5a42318461081a) (w 0x8d421c886a89cf 0x10e62b6893906c6 0x31cc47a81a90e7d 0x142c060879118f6))))) (q (q (q (q (w 0x5dc291813d02fe 0x7dc1a1463b82d2 0xd8c12e822f0d12 0x45400e886b0c76) (w 0x27fc5a18b21097a 0x114421c885f000a 0x132431f86390a9a 0x15b41d7815f090a)) (q (w 0x1fc2a881c3048a 0x379200ec5230002 0x1fc43a88ced074a 0x223445388631b96) (w 0x234c39e415f93fe 0x3244038c730e7e 0xb8c11684e501fe 0x8bc3468639064e))) (q (q (w 0x148c4ff80011096 0xe945f5816910be 0xebc0af85b302ee 0xd94291856d0002) (w 0xe0c0fc818d032a 0x15b41d7801d070e 0x148c000807f0aa2 0x165a00ec2450386)) (q (w 0x1f0a0afc3eb040e 0xacc23a866d055e 0x21f4443885f081a 0x63643f88851116) (w 0x33620cac5ad0de5 0x237c307425d8566 0xe0e66c8874855f 0x386444e89e3112d)))) (q (q (q (w 0x1f0c1c18849039a 0xa9c03d84e712d6 0x7e4127828500c6 0x166c1e58939055e) (w 0xe945a48a3b14b2 0x21ac5c08451089e 0x1662127c523031a 0x93c00283eb161a)) (q (w 0xe1c5c08b74849f 0x1534291818d049e 0x70c122801d0fd6 0x1fc21785510002) (w 0x55200ec59310de 0x223c44e41558396 0x1f042ad418d892e 0x148c435818d10e6))) (q (q (w 0xe7403f801d141e 0x6437800110ce 0x76227844904a5 0x203fc1cd04cd) (w 0x1fc424418d952e 0xe94291886b10ea 0x5a466087fd125a 0xe740c681c510d2)) (q (w 0x1ebc149407f838a 0x6ec1db874711c2 0xc9c18e886b19e2 0x198434489ff10d2) (w 0xd641b08b7f03f2 0xa9c1d285b9046a 0x1dec31186030bbe 0x7442f8449089e)))))))))) (q (q (q (q (q (w 0x18e44fc401d8a9a 0x154400e85d914a2 0x714224844f00fe 0x283c4e58a6f0a9a) (w 0x3372000c5930002 0x13242678b87045e 0x1bd404785f0803b 0x21bc41a83a51092)) (q (w 0x1fe0e2886b10e6 0x9720c6c8270001 0x21e443888750b3a 0x217c0c581c390d6) (w 0x148c53783a30a9e 0x1fc0c681c50002 0xe946d8407f9056 0x1fe43481c500fe))) (q (q (w 0x32bc3be81491091 0x25bc23884f709d6 0x1214520899d09ca 0x21ac43c88730ab6) (w 0x18ac29184d510de 0x1fc57183f312f6 0x70a0c5c1690002 0x10041d1885f0762)) (q (w 0x15242a585230316 0x1fc0e2838b15c6 0xe9463c407f8002 0x1fe43481c500fe) (w 0x1fa0c5c1691419 0x170203fc1c5073a 0x1974117418d8bf2 0x744b28b3f0387)))) (q (q (q (w 0x403f865d038a 0x91659d8964803b 0x1fc32e81c514de 0x912127c82b0002) (w 0xce412782470992 0x71400e870f045e 0xe74000807f0cba 0x4ac34a401d838a)) (q (w 0xbe4636882d0252 0x15dc14189691c0e 0x16c42db870f192e 0x4ae32e838b0d0a) (w 0x205c0eb81a510b1 0x31ec63988690d82 0x624636801b01fe 0xd8c1d2813d02fe))) (q (q (w 0xbd419c82e310be 0x18042e981f90746 0x178c291812b18ce 0x166c3878327140a) (w 0x2b8c32e86850b6e 0x15245c6839d0716 0x71403f801d0a96 0x5a40d340018002)) (q (w 0x760b481aa8037 0x6b203fc1690351 0x5a4286412b82d2 0x6260b4850a82ff) (w 0x15aa0d2c1690a11 0x5a426e41a782d2 0x6ae0b4850e8353 0x11820d6c16908bd))))) (q (q (q (q (w 0x5a423141c582d2 0x9160b4898a83af 0x1b6a123c16911a5 0x5a4514424f82d2) (w 0x9760b488e484a7 0x1fe2141c1690e09 0x5a452042af82d2 0xbd60b487fc85c7)) (q (w 0x1f521c1c1690d59 0x5a458743af82d2 0x10060b48b0a8763 0x2a62217c1691499) (w 0x5a4584443982d2 0x11860b48b4488bf 0x2b2a231c1691811 0x5a4474449782d2))) (q (q (w 0x133e0b48b6a897b 0x1b5a26ec1691511 0x5a464844e782d2 0x142e0b487f68a13) (w 0x292a286c16919a9 0x5a44ce450f82d2 0x15360b486ec8a97 0x1e722a8c16913a5)) (q (w 0x5a46a1456b82d2 0x16660b487f28b27 0x1bba2d6c16918d1 0x5a46c4460f82d2) (w 0x19b60b48c008c77 0x33ca34ac1691245 0x5a46b146ad82d2 0x1b5e0b48dae8d8b)))) (q (w 0x3602091c1690245 0x5a46b446db82d2 0x1bbe0b48cfe8ddb 0x2ea2382c169122d) (w 0x5a46e8473d82d2 0xe7f 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1094496220117393614),(1,220453289410566),(6,145138152308745),(12,59485062437019035034756677438475403335),(13,1288047087694594070),(14,1288047087694561294),(15,132506654941382),(18,127008760782983),(21,14430126215),(22,15637995687),(24,370240508544743052037967345549153656774670),(31,128103306305670),(33,562982392370028573),(50,1581233),(57,76472122120488911333630093),(59,544755279439118145865691332752),(60,61661120461090940959932552),(63,1288047087694594062),(86,927837191354318991),(87,1657386792527913033),(94,1139545409590984885),(102,37782289530698984778358806),(109,127242468005662085500534803),(110,8117414157133615882380),(111,116560246309013),(118,1099011914909302969),(119,1058473471284658290),(125,544757697290793403921059741836),(126,64078972100324597892792456),(133,3172948079714691530758),(145,130869171668525227912077326),(149,1288046537603203086),(161,5801308944722386652897029327806496),(169,1824007880823758854),(170,4722780857471038906385),(171,27202970889757340920266758),(175,1044962121572753543),(176,120407060603014),(180,95),(185,8043492070650799120522),(189,9335137998015349260457),(190,34155253821948813988233265),(191,1558296054712582170),(196,1558296054712647706),(197,576511335945879578),(198,9335169526511544615112),(202,2596457948433337581045924848066592),(207,66497856833787026402869393),(210,1558296054712647754),(211,1585337443753263136),(212,1540278906820018198),(213,1558295504352788506),(214,1504246261309063182),(215,1053962174002225353),(216,96718677547955175890878481),(222,864778000343957537),(225,139104933011625),(226,1504246261309030414),(232,96718788228419618215272465),(233,86871888756769),(235,1504245711217672206),(248,222104838832168),(260,1040455773166362759),(262,126456253759655),(263,927827294809628700),(268,11806479192865622065184),(272,11879637135),(273,101716906573991),(274,8966135553747701547142),(279,16712106153),(290,576478346570022926),(291,316932297167877614730114940942),(294,1085496717980590253),(295,316950432973831408656149200956),(297,10551803340134145040406),(302,3383424),(306,18438037404183536125165574),(307,1585329197416046624),(310,47189460032616098684614842609962295322),(313,1020100375767538236669171064861),(321,3539072),(332,8707921662516351344815),(334,132506990272655),(343,3440768),(352,33851841631294956146851856),(361,869295894763380881),(369,3408000),(378,3506304),(379,99517816004722),(389,134154512908402),(392,126034796609696959604080660),(395,1121530463943221474),(396,139102986346675),(401,316940156329556390618482655263),(414,136904701386921),(449,3473536),(455,9335151511563211907253),(457,8855301932278463569979),(461,96723215838848410381058080),(471,35063091961364546388115530),(472,827043686533867342118183862342),(476,134706416558269),(478,1089992620288204950),(480,216059672625224),(490,179775788908616),(491,30830486416546749686562822),(497,626472924513779036704038428858),(502,13577366650333306880080),(512,123624987840968476690931730),(519,309519165923766794971609792538),(535,576493191252230170),(537,8634067138824709456076),(540,576478346570055702),(543,517290344743221007296047694860804300374056),(545,1558295504352665629),(547,120410617782426),(553,130302598029450),(558,12322906976431257542726),(559,1504253408134668358),(560,6774587278111916776881606179225670),(561,12765561280206010277917),(562,1139531115805270173),(569,579412764798963876194101182602),(584,12618090908207934595091),(586,916177787583101432530488442964),(587,563012083009781840),(600,1089992620221554834),(606,4722884455657577693222),(609,136349642924089),(611,921139219441970303187357696050),(615,576524531696156754),(616,1581102),(622,4722659249284238802973),(627,70374918848544),(629,16644300951),(634,16644243543),(644,12323478996806590398478),(645,576529479565672540),(646,563016481593065532),(647,576493741612089370),(651,8523413693780991524998),(664,1089998118048161993),(668,224306613780509),(670,37480131907821365445066780),(672,121510733349021),(677,66526628151328),(678,563012083009732650),(680,4722848401019082522671),(681,34156139315207796238442528),(682,1135028616293875868),(683,68727262109756),(684,12322888959833657434129),(685,4722848418613416312911),(686,38689020788883260604366870),(687,856689267197407851383156326406),(688,12765628834200420605963),(689,12322888959833657188366),(690,123623216985036756824997898),(691,4722722293080878473238),(693,563012083009585200),(697,1121523314097250473),(713,4612194960923368480800),(714,74962256293718159831400582),(716,576496490458251296),(722,36272091640007016319647796),(724,297139463225581012236298698758),(726,576487143736950822),(734,76473745650164370754699433),(736,1117025214578606280),(760,1531950),(761,33853944816841031007174696),(762,37480722275694266527842348),(769,1058458625931436205),(774,12765561280205473407007),(775,38689020838453094954303519),(786,139104932995265),(794,1878064824006098994),(797,576510785250131994),(806,8195009592078595304595239553302568),(808,1873559573567758368),(812,7627107077052457967525339045756980),(813,136905372541104),(821,2089234281818527575651939109789706),(822,576493741612023834),(824,9335169527061367193780),(825,9150688575523980214422),(826,1135041812513841332),(827,9298276039463032750258),(835,1121530463137374361),(841,1094498968695095482),(842,38688024574639534078345233),(846,1139547610829095133),(847,128655343083563),(848,14020088512500852293692),(854,38688024556625135568863249),(860,126039482375444899532595231),(865,213856219643910),(866,4722722284834474082321),(867,216055242899462),(868,1585399016404410400),(869,213308745809960),(870,220457719136328),(871,222652312666118),(872,224851335921670),(873,224853617901608),(874,3023169),(875,35738087718941),(876,3547451),(877,37782289463144991374442527),(879,13577348635934797389872),(880,3350797),(882,23575750664013640577925126),(884,3514641),(885,3547409),(886,508942496047685664),(887,5801348568476083368658189708288032),(888,626472622208528145703354466485),(889,14020088508102268911676),(890,3948013102772724670478),(891,3514653),(892,3023135),(896,3514655),(897,10551893412126692425745),(898,14508844018487257410519054),(899,216057524879400),(900,3187015),(901,10552465430852086784026),(902,747746613255447441372409577512),(903,139104933011640),(904,3186987),(906,3219787),(907,32038452888361113923944458),(909,3350827),(910,316932297315451575566866841614),(911,279807093823562070999276314638),(912,3481903),(914,3547439),(916,14430101639),(917,3186995),(920,3350835),(921,218258695880776),(923,297122838540062315287765139462),(924,3383611),(925,3416379),(926,4722929496602325114972),(927,708167595791243854139286085654),(929,3350845),(930,86749393237969451354644511),(936,3547457),(937,3285329),(938,3099395317538511470598),(939,3318091),(940,222656742391880),(941,106115288629401),(942,27808651491856696322809878),(943,224306009833544),(944,7932820613957418115208),(945,968389380619354264),(946,76473745650166570851860680),(947,32039633624114613744893962),(948,623996742093032377856529334414),(949,181972664418344),(950,96718788228419618752167965),(952,1504264403250921486),(954,3481935),(955,3514703),(957,132505983885488),(961,1058466873409249419),(962,3514711),(964,1085497268072095913),(965,264946977058585738679398121486),(967,3514715),(969,1085496717980950733),(970,38689094508318756245340177),(972,127008022667399),(978,2941249),(979,132503232192657),(980,3481959),(982,36271907132035531643879464),(985,31131758528153741401669642),(990,33853944816845430664527916),(995,129206509461594),(997,133605361377430),(999,3383667),(1000,3416435),(1001,3449203),(1005,316946806196318507277968867360),(1007,3449209),(1008,132504104632497),(1009,1035948325181448397),(1010,9335169526511208865992),(1013,133605831188693),(1018,133605831123122),(1021,1139543212782157992),(1023,1053962173465329862),(1024,83572547919905),(1025,1080949682140225564),(1032,1121529914053157045),(1035,131955220938833),(1042,16644751512),(1044,136354878128230),(1046,118210990121095),(1052,12885172249),(1059,1134992872366907451),(1061,105563720712225),(1072,1504246261309063238),(1074,10551947470165694996502),(1100,7342831510231565632045059540516911),(1103,117661569843278),(1110,1049465171444646094),(1115,113259361591311),(1125,1504264403250921542),(1126,11142049619144025038865),(1127,3383583),(1128,2629919),(1131,1558314196654440474),(1132,113813010899089),(1133,66196252509633430609363084),(1134,73450914556265487358607560),(1136,3383599),(1137,4722776354418281652238),(1139,10551947470165694996494),(1141,1058466873409683663),(1142,113812742267015),(1143,1139544862318485724),(1144,38690090848697360352673840),(1145,954876934080757899),(1146,3547423),(1147,11806479223652350337056),(1148,111526358554691710335696904),(1149,37480722275684918531293224),(1151,11806425149669892284448),(1152,1292559484488859662),(1155,28723126303),(1156,10551947473466041819150),(1157,11142315338119512449038),(1158,111225898316026436406157360),(1159,124523824041323385426673696),(1161,4206091864026900660247),(1162,9298244509316563935374),(1165,316932297315501115712523730970),(1166,139104396075240),(1167,1139547611231568050),(1168,1139543212648317130),(1171,136905574195401),(1172,14462787817083144306712),(1174,3514721),(1175,2892097),(1178,3121473),(1180,102814874558598),(1181,3383643),(1182,2892123),(1183,2842939),(1184,2580767),(1187,87421711769734),(1188,3099395317540793450536),(1189,127008023109834),(1190,986406530055225478),(1191,1139531116141191322),(1192,133605361377478),(1193,113810124980367),(1194,1121528813870399654),(1196,139103053766856),(1197,2031703),(1198,2031830),(1199,3416445),(1200,128105185640615),(1201,213310893555784),(1202,9335151499467107565724),(1203,1302586),(1204,1139547611231699122),(1205,3383631),(1206,2892111),(1207,3416411),(1209,118211393167502),(1210,139104933011688),(1211,2744607),(1212,139104395829424),(1214,2031745),(1215,1572993),(1216,111225640025577860217970735),(1217,990912328639307915),(1218,8670987641972487217325),(1219,8966158071747718054092),(1220,8486340030308973068315),(1223,3481969),(1224,129206173802669),(1225,94905289007684416478355482),(1226,96718788228417968880746513),(1227,118211392684167),(1229,8634062630277010899082),(1231,37783211921949166198521888),(1232,38690238458672697787777055),(1233,986406530055766216),(1234,121509928083598),(1235,13208990287230585815110),(1237,128105185681579),(1238,58337054090517623562469515),(1239,1918659564040838266886),(1240,32340684347767820887670790),(1241,11142315338119445266446),(1242,113809588076679),(1243,13651153631026661179442),(1245,113809856585862),(1246,11622025295916583059516),(1247,129207784136843),(1248,1139543212648317098),(1249,1139531116342493384),(1250,3481963),(1251,139104060407989),(1252,9335169527061367455956),(1254,3416427),(1255,103916332540050),(1256,87421443301514),(1258,132506990731465),(1260,1139547609218121885),(1261,11142887295272188502030),(1262,1058466873409659027),(1263,127007486189710),(1264,1094495120404332698),(1266,3449191),(1267,968390482010407111),(1268,7084252354570109820987),(1269,118211393175753),(1270,119853948723275),(1271,562985691509030944),(1272,1135044011537268948),(1274,16710967353),(1275,864792845294567576),(1276,1121530463741853896),(1277,1914089222441615402),(1278,120960977551387),(1280,1842020078430904330),(1281,1094498968963555482),(1283,79167991570447),(1284,95667175546895),(1285,9335146994218279608473),(1288,626472622208528154501192302766),(1289,27506161805062804009533446),(1290,139104597278893),(1291,11806479192865420607517),(1293,7505387856700126030729720984199195),(1294,13356005721448725102666),(1295,109412682498185),(1296,136905372786864),(1297,16174096433),(1301,64987548258139110620332170),(1302,1040449725517127830),(1303,1842040971433844776),(1304,13892804747),(1305,32039412254177976394006534),(1306,1139539913509396685),(1307,1139539913509298381),(1308,61147003124512628533347499552801423432),(1309,1040455772025503878),(1310,1085497818096238760),(1311,1657386792527921231),(1313,8670987639222433071242),(1314,15200693646216236204092),(1315,109412398870107956040917039),(1316,6862999541770848927915),(1319,13893189767),(1320,1035946125889749192),(1321,8671005662968670707912),(1322,13577312604387052888111),(1323,13208413754460270772294),(1324,136904701657257),(1325,1121498023584923801),(1327,75264524642109967228846280),(1328,1040455772629491847),(1329,136905574195431),(1330,1139547611231781084),(1331,94904624852840169098043423),(1333,114857139918467956908458041),(1334,114859759342597481028821024),(1335,8486497687635838484680),(1338,1121528814004240556),(1340,986403780672577675),(1341,1049465171377447046),(1342,616566985867709920896671506464),(1343,8707921672962785788108),(1344,98416425255046),(1345,127008023134415),(1346,968389380619190406),(1347,136905372827879),(1349,10589007621191241433136),(1350,118211594018951),(1351,9003105606939157643476),(1353,132506721837201),(1354,186368428949510),(1357,136905506594969),(1358,15975456864322930016288),(1359,109412029908191688335450154),(1362,35738154893343),(1364,8486466158039729242251),(1365,70730646931632093518201032),(1366,940873120095320660024565923891),(1367,1139544860908806301),(1369,9298240006267967471818),(1370,14428987415),(1372,87420973490319),(1373,1666466560019808338),(1374,198463056855046),(1375,76473450479738995181469900),(1376,63140926257732844179407098236942032968),(1377,8670960626971927077021),(1379,1245305),(1380,106115557032093),(1382,13208386729564038815782),(1383,103916265373864),(1384,9335174027361318961352),(1385,8707921672960638042284),(1387,16711614581),(1388,1139543212648267957),(1389,113812943659143),(1390,1062978719844114637),(1393,139103053611165),(1394,9335137998565105172637),(1395,37480832969660159670714408),(1396,9298240006267967209642),(1397,13355924648408021327914),(1399,1089990971021230278),(1400,1085494518957662409),(1401,15089792453708613804042),(1402,134702590951592),(1403,1121523315976626377),(1404,132506990485703),(1406,132506721984657),(1407,76171477315286115515269330),(1408,1094504467595583690),(1409,1139544311555875029),(1410,1044962121573015718),(1411,1139544311555596466),(1414,118210788909194),(1417,7121271971551621914777),(1418,1630361895557636173),(1420,8966104026352293486731),(1421,1094498968359354514),(1422,127008761258150),(1424,127008022642823),(1425,9335137998014275797193),(1426,4722776353871411855374),(1428,15200693613226860347424),(1429,118207768879242),(1430,8929215044004330766538),(1432,1139543211641364653),(1433,1044962122310992040),(1435,14429085719),(1436,120960977158219),(1438,74962293200719308108980422),(1439,139100906021032),(1443,13651113095329265180691),(1445,1058466323184050376),(1446,1085496717980852429),(1447,1121528812594897041),(1448,837765199746654363),(1449,1121523315976560841),(1450,9298280542513911357661),(1451,1135044011537342665),(1452,1139539913106604205),(1453,136904768495769),(1454,1121528813870399662),(1455,96718788498638895130804256),(1456,136347831410803),(1457,19109254895859496708051656836041007114),(1458,1139540462862344349),(1459,1139547609687875765),(1462,111229698818183583326920775),(1464,1612416773058781222),(1465,127008023060630),(1467,1139540462862180509),(1468,1139539913106366621),(1469,1139547611097555113),(1470,1139547611365474472),(1472,1121529913046163637),(1473,9335174031210750632136),(1474,6789217058629136621704),(1475,1121529911972421813),(1476,102266595254418),(1477,53199119357155448965939336),(1479,76473745654669618575777965),(1480,76473745663681217957617864),(1481,9187573052624927908041),(1482,9187573055923731357870),(1483,1085497818096500936),(1484,8929215044004330725581),(1485,9335110971468507898056),(1486,136903493353653),(1487,1139547611030405333),(1488,134704336044232),(1489,113809252556943),(1490,921139219441970303187357958226),(1491,1139547608614240440),(1493,136904767873081),(1494,986399382491603098),(1495,1089990971021189321),(1496,13892935819),(1497,1058470171139195019),(1498,129207784562827),(1499,13872496542763753201720),(1500,1842034374364004401),(1501,777460801270952862130324717608),(1502,13892698187),(1503,1612398074985767010),(1504,1121531013698519208),(1505,7707632599821051413454918989217864),(1506,129206509101195),(1507,1121529913046376658),(1508,1121529913046393045),(1509,1094495119531794579),(1510,129206509478030),(1511,1135039612953886923),(1512,9298280541963685626060),(1513,133605092409491),(1514,102266997989527),(1515,132506721919145),(1516,136905372827849),(1518,2150160748464547250445959834099739),(1519,2140056527769685803014),(1520,1040445326933483655),(1521,13355924648406880313355),(1522,1040449725315235974),(1523,9335169527061703000269),(1524,136904768299161),(1525,136904701190297),(1527,626472622208523650349258932396),(1528,13023977838920633810992),(1529,113812943519879),(1530,5903674262249538740366),(1531,986402131471908998),(1532,1094492920844198035),(1533,1094503917571063974),(1534,1094495120404373705),(1535,139104932528309),(1537,117658348617751),(1538,205060126621702),(1539,106114953126033),(1541,1099011914909573335),(1542,134155586912370),(1543,16912711773),(1544,120410953375858),(1546,1094503917571096746),(1547,114852675792881974466011165),(1548,103916399558813),(1549,1842004685268148230),(1550,133605361377415),(1551,15089576277628300705802),(1552,1747432393037717551),(1553,968390482010407062),(1554,1824007878944710662),(1555,96718788228419618550841369),(1556,1819489987075645487),(1558,1433630),(1559,1302574),(1560,113809185431598),(1561,34456304550111119189278738),(1562,524318),(1563,270353),(1564,32039412254177976394047494),(1565,120960977551507),(1566,1581086),(1567,990912328102273181),(1569,10403111055),(1570,132506990387373),(1571,9150670554528803823816),(1572,1040448076048335047),(1573,76473081472792229632860314),(1574,1711436585662898236),(1575,118211392708743),(1576,1139531116342476954),(1577,132506990272685),(1578,114852675792886373519163437),(1579,1094498968963571890),(1580,1094498968963571893),(1581,8966135553749580988562),(1583,118211392749703),(1585,1040449725651321031),(1586,8855274904080005603375),(1587,1139547611231772898),(1589,127008023109774),(1590,128107534688406),(1591,76472638732920062094139546),(1592,129207784546474),(1593,927828394320977935),(1594,1094503917638443174),(1595,8892389092256384262289),(1596,10603733025),(1597,12886196257),(1598,995415378779332754),(1599,7600896314770914394139),(1600,8855274911783164182555),(1601,1085496717980573866),(1602,1139539913509134509),(1603,131945757810735),(1604,1139539913509036205),(1606,1139547611231649980),(1609,16912195675),(1610,1139547611231781052),(1611,9335151511563211866284),(1612,124258908258418),(1613,102816350888050),(1614,968389379210018962),(1615,130304208887976),(1616,1085496716369961130),(1617,1058466323049701515),(1618,7416311777694326096017),(1619,1378133375638200343),(1620,179773641162792),(1621,1121528814205984944),(1622,1139547610761617589),(1624,599232500292500700848365093064),(1625,13355929156955920621615),(1626,1121523315976298665),(1627,1058466322579603590),(1628,116010960453811),(1629,1139547611231772903),(1630,1121524415823773900),(1631,129207314800782),(1633,136905372336297),(1634,34155253799430815851380785),(1635,113260301246479),(1636,16107814993),(1637,85765866643483),(1638,139103053766684),(1639,932356187030143111),(1640,8855148803289835233310),(1641,120410617364555),(1645,1094495120404078731),(1647,136905372475561),(1649,1630433370859986986),(1652,6125438744705404038538038238920710),(1653,1139544311555645621),(1654,96718788444595699669393440),(1655,9187311814154826997899),(1656,5111707026057354508643886771110033),(1660,1288061931101593622),(1661,132506990420113),(1664,222659493994568),(1665,297140974715081595626671513649),(1666,747805852612901954708832616486),(1667,224308761436232),(1668,36271648864101102483046444),(1669,9798991883),(1670,56825306493165181198278795),(1671,1914089222441812010),(1672,4612231016112021995560),(1673,129207314800775),(1674,120410415939723),(1675,1751932692720738310),(1676,9187573052624927580329),(1677,1139539912234213546),(1678,1085496716705767594),(1679,1085496717511073962),(1680,8966135553199758000274),(1681,136905506693301),(1682,891425031574052344718489354278),(1683,1823983689688825871),(1684,1139544311153205436),(1685,139104396075184),(1686,594281947880267333963476230187),(1688,4427605933442835480600),(1689,129206173704365),(1690,11585037196439035723823),(1691,8892109854235006476430),(1692,139104060121269),(1693,2515318405289453831147565816905772),(1695,13429788193594314154028),(1696,113812742193227),(1699,132506654736553),(1700,842271545871089778),(1701,1121524412400894064),(1702,96719378807960052785602592),(1703,113813010628679),(1704,96718788480624495413166097),(1705,1094495670428688586),(1706,75264524660127115389788336),(1707,1121529913650340019),(1708,2064513),(1709,1049431081818857606),(1710,102816485367922),(1711,14942272553111431372815),(1714,136905372278929),(1715,86441664446142054620454934),(1717,139104932503705),(1719,1139547611231322284),(1720,1062978719373934731),(1721,11584825526706189361181),(1722,200662080110598),(1723,47524322924691855586246767918727815190),(1724,15089999668772650590265),(1725,38689094625413994817773590),(1729,136905372786872),(1730,225330477396380492665574211590),(1731,15827716260403152658446),(1733,76472675437228434505547921),(1734,707149264137044102),(1735,4612104892779514535976),(1736,8707655931444491026493),(1737,102260688543771),(1738,66498483964537087903039633),(1739,1121528812595151032),(1740,76472675473257231524511897),(1741,6490831634016568900885639239827472),(1742,9335174031210683146397),(1744,6789217058629136621718),(1745,132506654679185),(1746,5903665248452677296264),(1748,15717659162145441464860687),(1755,16913399937),(1758,708177872841491411418101317646),(1760,7084401006901038776476),(1762,76171182131347190535807123),(1763,986399382491603083),(1766,34231393810884068181906870472183898134),(1767,76473450479738993033724076),(1769,127008023109782),(1770,1058470170803527819),(1771,7121285486749087408281),(1773,12322934006825852985414),(1774,55616380669045303061651592),(1775,71032730817082911062605962),(1776,1139544310817661106),(1777,56825306493165181198278796),(1779,1139531116342124698),(1780,7416311777693990502540),(1782,9335169515515353694236),(1783,225330477507074490446970503183),(1784,9335169526511208923336),(1789,113813078196363),(1790,8080642289268698595479),(1792,1049465170840576134),(1793,8117553796213143863435),(1794,279807396055062016701030105128),(1796,1067482319538479302),(1798,995413729444356249),(1800,12765561280206010277919),(1805,981890282486972449)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574519,get4 s2574519 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574519 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x35da3b9c1691b99 0x5a43ca477d82d2 0x1e560b488f08f1b 0x359a3cdc1691af5) (w 0x361c17a416982d2 0xcde19b8b9c8f3b 0x109422a80530bbd 0x1e8e5e08a8e80a7)) (q (w 0x189a3d7c81103f1 0x19123d8c5fd1a66 0x197c264868913ee 0x1ede2fe86268f6b) (w 0xfc421a80091939 0x21aa1f8c46d08d6 0x20c00e47c1838a 0x1f5655a81c48f93))) (q (q (w 0x298c6c1831f0ce9 0x13e427e875e8fd3 0x1fce18f83428fdb 0x1fa3fbc3cb0389) (w 0x5040e887f991a2 0x69c222861c8ffb 0x201e23c87970f86 0x1a3434485b71741)) (q (w 0x203604781c49017 0x203e2388527034d 0x1fa40acc6d0b7d 0x404368481b8282) (w 0x2086480801c903b 0x12ee25d80d70ea9 0x992411c2170521 0x33c0268015042e)))) (q (q (q (w 0x7403f82950526 0x99618488f50e4a 0x69a413c6071889 0x9fc510482b92da) (w 0x208c386427f950e 0xedc13283b48e1b 0x49c06042658ea2 0x20be6f48ae29047)) (q (w 0xa0a418c75b077d 0x257c171483391ea 0x1a40ad8198907b 0x213611f842e907f) (w 0x266a427c2b51199 0x62a428c16d01ce 0x12340d54853891a 0x1a2418d86a690ab))) (q (q (w 0x271c0fc485b8cd2 0x223e6ba85f690c7 0x1fa449c4490861 0x114a44ac77911ea) (w 0x114e23580c300aa 0x2aaa44dc5b917ad 0x288431486050b6e 0x1a92451cd2b0c4e)) (q (w 0x1a0e45186210d06 0x1a765ec85b70d39 0x2562453c40910a9 0x226c346469d8d3a) (w 0xc6618c82fa915f 0x22c6121823b111d 0x22ce138826906a9 0x21ca261c4c310d1))))) (q (q (q (q (w 0x1a12461c8710ade 0x12b2464ca63115a 0x22540d644ad9962 0x23362db8a92912b) (w 0x2fa2469c60716ed 0x2dec2bd48d58b72 0x237e2dc897514b2 0x7e2457c5b9115d)) (q (w 0x9fc0fc48e591a6 0x298c33488df11d3 0x23f612e8b2891e3 0x1a14303889b16f9) (w 0x1fea44dc6230d1a 0x226a3fdc89b0b72 0x38341a1490194ea 0xf2433386890d56))) (q (q (w 0x28c2358aa9083e 0x50c48586ee8d57 0xe0c1b187010e42 0x253c031807b05ea) (w 0x2b8c63d8a31083e 0x199c1e4841f08aa 0x25fc17e8b8f0d12 0x217c13e82d7054e)) (q (w 0x32542bc89c10592 0x209c355862704ea 0x16dc2dc87fb1202 0x20403f41439136) (w 0x50e0a1800a84fb 0xf2220fc9db10cd 0x1a943548667134a 0xe0c390841f00f6)))) (q (q (q (w 0x217c15385b712fe 0x15e44e082c91136 0x240413a8827192a 0x269222ac7fb0c4e) (w 0x199c1d283c90156 0x2422a86a50d52 0xb5c44d85b70286 0x240441386270592)) (q (w 0x112452740ab8ff6 0x1a9435486670792 0x209c055889b0b6e 0x622055c7fb1202) (w 0x5cc2394143891a 0x228c27283a519de 0x18844b284c90746 0x32b434e8ae30bf2))) (q (q (w 0x7dc44d85b716ce 0x19a4344831b0626 0x1ec12241738156 0x25fc42481bd07e2) (w 0x20044ca8d9a837b 0x9744e687471132 0x6dc42f845305c6 0x139407f81bd074e)) (q (w 0x1a7457184c91146 0xc6c193897f0d4e 0x18842f186690d12 0x17e42db86050792) (w 0x2ac6b5803f02e6 0x256435341739136 0x1ca40b98d38836f 0x1a2418d81b70d06)))))) (q (q (q (q (q (w 0x226c2db80ab0cd2 0x1ed4571896482e7 0xc6c0db8173191a 0x2ac3348d6b0d12) (w 0x23c444d85b70b72 0x69a0b9c86b0157 0x263c1c141bd8a46 0x23f44c7890c87e3)) (q (w 0x1e140d444538706 0x11ce31a82e288ab 0x14b40d585611b09 0xf441e6896f0a5e) (w 0x103419182e30ab6 0x116c0d44323891a 0xa0a095c1ab0256 0x28f431341a9953a))) (q (q (w 0x109c29043cd8f4e 0x116e4fd838287a3 0x3220aac40d02a9 0x3d40cc452d80e2) (w 0x1a143f9868c8ab7 0x18d64e283828c43 0x1794358825d1489 0x1a7629482668d07)) (q (w 0x11ac236841b1891 0x1bbe24081a68d57 0x1ed60fb8669192d 0x7e23f9c77705e9) (w 0x150456147898f12 0x200604f846c8ff7 0x147222dc40d08b5 0x12ba1afc63d06be)))) (q (q (q (w 0x18f6264851301d6 0x1234413c40d0355 0x2266437886b10e6 0x319241ec83d0d35) (w 0x226e14a82971a5a 0x34c25c804b0ea9 0x1e3c31d84630c1a 0xbd4380807f001e)) (q (w 0x139c1fc81410872 0x3c11d89ae88c7 0x10e403f83550092 0xb8c39d82f50e02) (w 0x13b4277875e8eab 0x129c25282fc9147 0x1acc29d84e691e3 0x20f61b6883c8d67))) (q (q (w 0x1db2480c64b0a15 0x25fc1714903837e 0x18d631a85ce920b 0xa42486c4450be5) (w 0x175412f42918566 0x97e1528bb104f2 0x97a2eac6d514a9 0x189c235846d005a)) (q (w 0xb616880a10c52 0x97e21582550bc1 0xed236ac2870751 0x2a2c03f47f98ff2) (w 0x2eca488c0810902 0x17546764917884e 0x4de01a81368bab 0x247248cc1e31949))))) (q (q (q (q (w 0x101a491cd2b0456 0x23c0eb45b58b6a 0x24ae0f480c8924b 0x155628f85550a41) (w 0x24c61da89351899 0x139a499c97f05e9 0x132c25949358a56 0x250e21285de926f)) (q (w 0x25160b489771249 0x552419c83311cd 0x14a430741558a52 0xfee1fd8d0892af) (w 0x18b6708862d1899 0x1cec4b7895f06a6 0x14a4473814f0df6 0x25c6050846c92db))) (q (q (w 0x6da4bbc5431731 0x31420dbc3c50cce 0x99a4bdc3c50936 0x25624c5c4751472) (w 0xcec1df498d8b62 0x1974320499585b2 0x5ce31281728c83 0x26524ccc2511905)) (q (w 0x150c5f3499583d2 0x267635a8b5e9337 0x20fa35fc6bf19d9 0x1af4377483f83be) (w 0x260e4c18e028ddf 0x2142403c6bd100d 0x1aec6a848518012 0x1df60d0877c8d77)))) (q (q (q (w 0x311a4d2c3c514dd 0x1ac40ca49a98786 0x1ff60df87fc832b 0x1cf22eac6c10ba9) (w 0x1adc3ca46b18d62 0x1cf636089308d6f 0x20ba3cac1e31045 0x1b044d0482383c6)) (q (w 0x20be15a89108d83 0x24461d5897f0769 0x20f2357c6af1201 0x1af4417483d8d6a) (w 0x20415887f8905f 0x1a9c2278c948ff3 0x24c603d86aa9203 0x31aa4d0c46b0001))) (q (q (w 0x31524d7c517004a 0x182431349b986e6 0x19165ea86448c13 0x24220c4c4850311) (w 0x7e23a2c36d0e8a 0x184453f49099246 0x189c4d586228c23 0x21d24d5cc710bf6)) (q (w 0x272e43588731bb6 0x191a4e9c14f104d 0x242a17cc4a905f2 0x11dc273464791c2) (w 0x14ac23149d78396 0x13ec27b898a88c7 0x26ae4d58abe9317 0x21a24edc70100fd))))))) (q (q (q (q (q (q (w 0xa0453249e3990e 0x43c6ee49f3991a 0x1d860f1876093ef 0x222a4fdc5291155) (w 0x20de423883706f6 0x1482423c9fb1141 0x1782258c51f0962 0x371a4fdc5d9193e)) (q (w 0x78c50f49ff8852 0x2232502c0c50186 0x2c62506c89708ea 0x29644fd4a0f885a) (w 0x198418b4a198aea 0xcc0f081328cc3 0x218421d8460943f 0x27ee33089fa88c3))) (q (q (w 0x3a607580e9123d 0x1a6c536826f0d95 0xed61da83b30436 0x27aa136c3f904d9) (w 0x1aa2512c3db1bf6 0x289e57183c90c0a 0x21da14fc29f10bd 0x10340d64a29992a)) (q (w 0xfb62f283ec9473 0x4e609c831d0265 0x20ee41d836b1119 0x1c2e17a87010e15) (w 0x204a51ec23f0cd9 0x21ba409c8190b3a 0xb340bd4a419b26 0x21640df884282f7)))) (q (q (q (w 0x11b402d8be4837f 0x161a522c7291296 0x13bc29c40198032 0x18ac5ab4539834e) (w 0x87c10b85889497 0x293632d83c8842f 0x130423d83f90f79 0x305c34c81a7046e)) (q (w 0x14ec4c983550dde 0x257c39d814106ea 0x206c46787970df6 0xff42fa47bd8102) (w 0x187c48588b30a6a 0x120415a882f0dde 0x1c843cb87bd118e 0x1bfc467873b131e))) (q (q (w 0x2040a0881b0df6 0x2c40e988351092 0x23e430f41d39b6e 0x2b3a1ffc3fd07fe) (w 0x14d6646870f0386 0x1fd239dc49d09c9 0x34a23dec49d150a 0x3b434445498a92)) (q (w 0x22142b7888281db 0x231e4de8354905f 0x217a47cc77703ad 0x27cc29a490b8152) (w 0x17e456e8abe8a6b 0x26f61188d5a9327 0x27ce04c81110371 0x6aa52ac59b177d))))) (q (q (q (q (w 0x187a52ec48d029e 0x1dac20a43f187e2 0x992534c43d04e2 0x2402040c2b10102) (w 0x20414149018cba 0x8e01189b48103 0xedc1d982a71b21 0xa14227819c936b)) (q (w 0x2ec42ef428580ea 0x38c1e84a6f8856 0x185c41e4a7181ce 0x23f230bc9ef09ce) (w 0xacc229483d8566 0x6a433e855694e7 0xcbc33f843e8aaf 0x12144db443f8656))) (q (q (w 0x217424b8858936f 0xc0c068875490bb 0x6a428784390576 0xc0e35a836d13de) (w 0x56e0ad80930371 0x111c464865f130d 0x6d625287cb036a 0x16ac5ca829b18e9)) (q (w 0xf961f28a448537 0x191434444a58002 0x1ad624e865f09ca 0xa6412c48c98792) (w 0x10742fd87b10c4e 0x25ac43047b19a3a 0x19741f14a458f2e 0x29d60ef815a87c7)))) (q (q (q (w 0x1a2a1f1c3e31919 0x163c34946458c8a 0x163c17c468b89c2 0x69a345c4e10d16) (w 0x1b1c36e469397e2 0x29de48b8dde8dbb 0xbd4496880f0fd9 0xab419688fc94ff)) (q (w 0x148c59c8770950b 0x10e406981aa9513 0x2a2e17a878f0292 0x1024291882b0359) (w 0x1462415c5210a3a 0x233c2048797037a 0x20ac09e807f112a 0x20ae20488d6837b))) (q (q (w 0x87c1fe867f0f59 0x110622088fa8f5b 0x4aa359c4750d65 0x228a095c48f020e) (w 0x41c26d840108be 0x11d426d81c4891f 0x24d60ea893491f7 0x6a240ec81d0fd9)) (q (w 0x2ee45178683061a 0x13dc1878948861b 0xecc340826b07f2 0x9743a382af0fbe) (w 0x7c427b875884d7 0x1aec15b847f08f6 0x11ee12e874711ee 0x109c1f380a908dd)))))) (q (q (q (q (q (w 0x129c3c1800a87cf 0xf0c3f2446f8a82 0xbb4245863688ff 0x1ee43dd86c30e66) (w 0x87430a85f715ce 0xfdc025801304de 0x1c9456682970b5a 0x1f441c187a90506)) (q (w 0x15bc31a843d05c6 0x122e325868285db 0x27ba399c7f308b9 0x26720e4c2bf0392) (w 0x1f223ddc36d14d6 0x21da3f2c0830faa 0x149c4b147f397f6 0x240443b4a6b8a4a))) (q (q (w 0x2a3e63388769203 0x21da548cc5710ed 0x20c45446b98d72 0x1af443a40839032) (w 0x2a4e1e58d408d7b 0x2bf23b4c9150ed1 0x19941c749158b36 0xdbc1758352871f)) (q (w 0xe742ba8ad286df 0x2a5e1ce8ad28ccb 0x2a660fb8d230af2 0x25fc35e86251ab1) (w 0xcdc5ab83c88d7b 0x21da4bfc6251a46 0x1af44be491f923e 0x25f64ed82f48d7b)))) (q (q (q (w 0x16624edcbd310ed 0x221c44b8393037e 0x1f9c5564a9d8d7a 0x1af412e850f0316) (w 0x1ebe13f87ae9543 0x25f635e808f12f9 0x17ca551cb4f03f1 0x29043854aa784de)) (q (w 0xdb41a9470b8d7a 0x17bc2854353829e 0x4aa285c6bd0a5e 0x190c43b412b8292) (w 0x15d62ba88768a5f 0x15ea2f7c62b0cdd 0x18fc43b457b8c56 0x18e631c88768c7f))) (q (q (w 0xbf21dbc6bd076d 0x18ac25942fd8c56 0x190e32e88768967 0x1a0232ec66310ed) (w 0x127443b46638d7a 0x12862508876893b 0x12d2251c4a310ed 0x12ac43b44b58c56)) (q (w 0x12a625488768957 0x186230ec6bd0c39 0x1af434d46198d7a 0x186e35e861a8cdf) (w 0x69a340c6bd0d2d 0x1af434c41a78d7a 0xbfe31582fe8d2f 0xeca32fc65f10ed))))) (q (q (q (q (w 0x1af430f43b38d7a 0x91635e82448c3f 0x21da123c6bd048d 0x18ac2bc469993c2) (w 0x1a6e31589f08af3 0x21da127c6bd049d 0x299443b49e19406 0x280e57f887693e3)) (q (w 0x2bba4e4c62b1391 0x2c0c43b4a658c56 0x97635e825c9553 0xa0a505ca0b10ed) (w 0x1af415742838d7a 0xb8e35e82e2855f 0xe0a17ac6bd05e9 0x1af421743838d7a))) (q (q (w 0x1fae3f58876885f 0x10e23fac7f510ed 0x2f2443b44398d7a 0x2ac63158b54955b) (w 0x21da55bcb9310ed 0x2c0443b4abf972a 0x14c631585309587 0x21da562c6bd1785)) (q (w 0x18ac596495192a2 0x2b3e5c888769597 0x2eba569cbcb10ed 0x2fe443b4ad58c56) (w 0x2b7e5fe887695bb 0x1c72570c6bd184d 0x316c43b471d8d7a 0x2bbe62c887695db)))) (q (q (q (w 0x21da18bc31710ed 0x1af40e84afb9702 0x896112887683a3 0x12f21dcc62b0771) (w 0x1af426744bd8d7a 0x25a64b48876899f 0x137233bc67710ed 0x237443b44dd8d7a)) (q (w 0x2bfe60e887691bb 0x139a580cc0b10ed 0x1af42ae44e78d7a 0x2c0e58388768abb) (w 0x2fba338c62b0ce1 0x2e1c43b4b078c56 0x2c2e58d88769613 0x21da587ccdb10ed))) (q (q (w 0x1af42874b119706 0x1f2e3e588768a1f 0x2c9258bcceb10ed 0x1af42a84b198d7a) (w 0x166635e85988aa3 0x21da58dcc8d10ed 0x348443b470f8e1e 0x2c9665d8876963f)) (q (w 0x21da32cc6bd0cb1 0x346443b4b27982a 0x16b635e85ac9653 0x2b02307c6bd0c1d) (w 0x1af42b34ac18d7a 0x18ee35e863a8acf 0x1a52336c6bd0cd9 0x1af435646958d7a)))))))) (q (q (q (q (q (q (q (w 0x1b1635e86c48d5b 0x19ca471c6bd11c5 0x18ac37846738c56 0x2cb635e8c168de3) (w 0x1e323b9c6bd0ee5 0x378443b478d8d7a 0x28463158a10965f 0x266a3cdc6bd0f35)) (q (w 0x443b499b8c56 0xe6e35e839a8003 0x21da59acd5310ed 0x204443b4b3b9b3a) (w 0x261e4c388769023 0x21da0c5c6bd0315 0x18ac3f44b419aae 0x203e35e880e8fd3))) (q (q (w 0x214a132c6bd04c9 0x1af447e48538d7a 0x12b631584ac91fb 0x21da3d1c7a310ed) (w 0x25d443b46418c82 0x2d0e691887692eb 0x240a33ac62b0ce9 0x1af43fe49038d7a)) (q (w 0x1d5635e87548ffb 0x35323b6c6bd0ed9 0x31d443b4b458d7a 0x114e35e84529693) (w 0x1e72191c6bd0645 0x1af431a479d8d7a 0xd7e1af88768c6b 0x118a22dc6bd08b5)))) (q (q (q (w 0x1af44ab44638d7a 0x25de315897692af 0x1fe2239c6bd08e5 0x18ac49b47f98d7a) (w 0x26e635e89b8926f 0x21da1dec62b0779 0x2f1c43b49a19342 0x12c631584b096ab)) (q (w 0x552074c0e910ed 0x35bc43b41558d7a 0x286650c88768c57 0x6a2330c66110ed) (w 0x1af43ed41a98d7a 0x213635e884c8fb7 0x21da419c6bd1065 0x1af429c41c38386))) (q (q (w 0x283e50788768a73 0xffa17cc2f910ed 0x1af41da43ff8d7a 0x1d163a28876876b) (w 0x21da4fdc9fb10ed 0xf8c43b44a5894a 0x15262a4887687c7 0x202542c6bd1509)) (q (w 0x1af451e40818d7a 0x6d60da8876947b 0x20f214dc29b10ed 0x1af4349483d8d7a) (w 0x185e35e86168d27 0x231a4ebc6bd13ad 0x1af453948c78d7a 0x155e35e855694e7))))) (q (q (q (q (w 0xfc253fc6bd14fd 0x191443b43f18d7a 0x14d629a88768c8b 0x21da35ac6b510ed) (w 0x1cec43b47bd8f7a 0x26d635e89b48e77 0x21da076c0ed10ed 0x1af40de468b8d16)) (q (w 0x2a2e35e8a8a837b 0x24d248dc6bd1235 0x1af418649358d7a 0x9ae35e826a861b) (w 0xbb223dc6bd08f5 0x1af439942ed8d7a 0x1af635e87ba8e67 0x21da3ddc8c910ed))) (q (q (w 0x199443b438f871e 0x1ebe3d788768ccb 0x221a43bca9b10ed 0x31cc44d43938726) (w 0x2a6e2b78aea9193 0x1aa435386050179 0xe0c2b78d0e817b 0x21fc22d888095d7)) (q (w 0x21cc22d886a96af 0x274e24289d288b7 0xbac69a830f08e5 0x672187c2830db2) (w 0x211206ec0dd02ea 0x167456641758886 0x18741fd861a8887 0x2d7e03d846c87f7)))) (q (q (q (w 0x1d6a0bec47d02f9 0x30d20cfc395033e 0x21d20eac1c103aa 0x1944344b678dda) (w 0x2dae12e879696d3 0x21525b7c065077d 0x63c4954b758096 0x20d456480370276)) (q (w 0xefc1d088490382 0x30d25bbc1bb067e 0x76640f81c703b2 0x56e0ad8d8d1231) (w 0x56c4e880931b49 0x24620adcae30072 0x56c4f98111030a 0x1a44e8415b95c6))) (q (q (w 0x24aa0c2c1b90182 0x1d6c6038b7b80de 0x21a41ca8b6f066a 0x202401c815b18f2) (w 0x75441a8ae3186e 0x2dea0adc1bb03b2 0x67c3ad8c07025e 0x21a41ca8b6f066a)) (q (w 0x67e0ad81bb18f2 0x251c0c089d1143d 0x2dee060818500d2 0x274400580f50265) (w 0x2dee5bd80930132 0x251c6c58d9903f1 0x67c5bd8033006e 0x20d20adc15b0376)))))) (q (q (q (q (q (w 0x56e0ad819f83aa 0x56c40f83a11071 0x7540e3884883ab 0x21220adc15b103e) (w 0x56c40481c78396 0x76c43441cb8742 0x56c40481cb03ab 0x274463c8b6882b7)) (q (w 0x31ea098c1bb0262 0x3dc0c08c07030a 0x30406380690262 0x31e2098c19f0376) (w 0xefc005886913e6 0x6ec0c7818101ea 0x4ea0c2c19f00d2 0x301c63d41cb8376))) (q (q (w 0x6ec0c280c89073 0x3dc41c41858396 0x3d455c8185033e 0x4c60cf81310396) (w 0x2a064cc070191 0x4cc07a818113e6 0x67c03481bb13a2 0x1bc3ad886918f2)) (q (w 0x65a0c2c131033e 0x301c56480bf1886 0x67c0dd83350676 0x274463c41cb8252) (w 0x4c40c281cb10d2 0x20e40498c789073 0x4c40c281cb10d2 0x4c60c281bb0182)))) (q (q (q (w 0x72e0dd81850181 0x3d40e58ab918f1 0x67c0dd81310266 0x72c06488688397) (w 0x6ec0c281310272 0x2c02c82848193 0x65c07c80f50792 0x4d2098c19f0376)) (q (w 0x31e455c810d01ea 0x4c45648869068a 0x4c60cf81bb03ee 0x31e455c810d0269) (w 0x378c18d838d10d2 0x6ec09881f901ee 0x13944ae4131833e 0x15c00580e301d6))) (q (q (w 0xdc01980390262 0x3ae06480b70176 0x21d42f2840d0e3d 0xa044c8862710e6) (w 0x7e419c81348263 0x1504449886f0262 0x259c4358de30332 0x251c08680f510be)) (q (w 0x2ae404e8093013e 0x3ac5bb886918f2 0x67c0ad887b0376 0x1ec01b80330072) (w 0x27606480b70176 0xc840fc827b0189 0x13aa075c9cf0616 0x31f407583b90d12))))) (q (q (q (q (w 0x43441f80690a82 0x4b4093811313a2 0x21a463c89470372 0x67c0dd8ac91832) (w 0x32401b80330072 0x34344e84039813a 0x6ec4a381b9024e 0x2740648033033e)) (q (w 0x4b45b740eb8072 0x6ec0758c7910d2 0x312086c0c90072 0x21a40dd809d00ca) (w 0x4d2032c0eb18f2 0x6ec032806f0eb6 0x3ac63c8869033e 0x301c1df4065821a))) (q (q (w 0x67c0dd80f7025e 0x3ac63c886900ca 0x71a01cc0c90072 0x75401c88090742) (w 0xe60ec80391012 0xe44248c030f35 0x21ec1b681a880cb 0x300a037c8670072)) (q (w 0x217a04ec0ff1ba6 0x25ac3f240c9985a 0x257c34040eb919e 0xe5458d410d8e92) (w 0x18a41138620825f 0x4d62108c3e8263 0x22d209cc52909cd 0x20cc424417582ea)))) (q (q (q (w 0x186a0c2c86710de 0x1f2a0cfc74d131e 0x3965768a9101ca 0x21d440487a70185) (w 0x69a061c47508ee 0x15401c80c3148a 0xf2c201886b00b6 0x2bfc4a88adf0016)) (q (w 0x111c1e485230812 0x30444f0851d0d32 0x3945488c9b15de 0xd7c58040c38aee) (w 0x30a0ddc0e51522 0x2bfc4c3800b1946 0x2a4464d8c11088e 0x2bfc11240c381ca))) (q (q (w 0x30a0e3c0e502de 0x30e0dd81c70fd6 0x2bfc00580e30f95 0x304459a851d00be) (w 0x15dc4dd83d08377 0x2bfc0618c111506 0x247436441c78f96 0x257c3cb8b2d10f6)) (q (w 0x94c2f186fb119e 0x219c42488350bbe 0x328c0b58a0f161e 0xe428a80e30016) (w 0x3fc57f81bb0a46 0x15d4456886b0f96 0x38e60881c70186 0x23404486d10fd9))))))) (q (q (q (q (q (q (w 0x1dd443081d708e2 0x13e4560416b8dfe 0x1e5c3f381a704ce 0x20d42a3887b04ba) (w 0x217c1d1886704a6 0x148c01c816b02d2 0x171407f83cb0376 0x15d41f783f310d6)) (q (w 0x32c20481c712a2 0x45c424810f103e 0xc2c32480c30016 0x38c34c842d1502) (w 0x38e6088aff0f96 0x212443a81b509d5 0x23d4496825304ce 0xe434b87f10fde))) (q (q (w 0x21ac3e580ff0a46 0x150441a8375038e 0x15dc1f0895910f6 0x5ae0dd89510186) (w 0xb9c02184eb1091 0x5ac324830b0c8a 0x163c3e58c1110ce 0x256443d8541106a)) (q (w 0x2544061857707c2 0x17c2021c0e30376 0x2c53c8409128a 0x10c1d288511092) (w 0x2bfc608803901c6 0x1f2c07f89510796 0x1182021c1c710d6 0x13bc17a84e70eee)))) (q (q (q (w 0x21b4281803909da 0xe0a061c4750086 0x1714061416b8eea 0x9fc1118d828187) (w 0x15d44ae881112aa 0x10c4ae41b58086 0x71e2b689a68377 0x12840dd8b550cbe)) (q (w 0x188a0e5c2af13ca 0x17ec2b685870b36 0xc9c4ce41d58f26 0xe45ad868d10d2) (w 0x7541e481bb0b6e 0xabc3a889e50396 0x684601887b0506 0x30c43a81b510e2))) (q (q (w 0x249a0dac8670086 0x17e458881cb8c86 0x21d40da81bb03ab 0x136c43640c38186) (w 0x133a061c0c30086 0x29aa0dac487098a 0xb4451041d78d86 0x88e54586c283b3)) (q (w 0x298a140c4ef1425 0xb24142cd8315ea 0x13cc40f4321859a 0xd165258a5e8673) (w 0xd7e41b89e91139 0xee63a887e70d79 0x1bcc1f7c95f05c5 0x11862f28aea888f))))) (q (q (q (q (w 0xeda134c2690491 0x148c1334487925e 0x120415f861c8a2b 0x289447984668c8b) (w 0x15402f81988e3f 0x17e22a82f480ab 0xd7e1af883710f9 0x11560738023023d)) (q (w 0x201442c848110b9 0x10ac23347a790ae 0x137c08a80e70016 0x1ca408d411588aa) (w 0x45622a80e7022a 0x119a394c79b1091 0x2a3e5c45509be 0x1f2c21480e70046))) (q (q (w 0xf1c08a87fe8f97 0x1f2c22a84df14ca 0x137c24e871e822b 0x21d208ac11508aa) (w 0x2a38fc8090dde 0x45426f80e711da 0x144463e411588aa 0x476011811c88ab)) (q (w 0x137c00580a308d9 0x47408a80e70232 0x106c257411d81ce 0x5d444444df878e) (w 0x47421589d082eb 0x13c40ba442b822a 0x1ffa0bac9330f1e 0x1a1407685770b1e)))) (q (q (q (w 0xe940d9805502ea 0x10d426684cb0742 0x21b424284b5095e 0x47408984df08aa) (w 0x2fdc21580e7022a 0x454073811d0222 0x454073895308d6 0x39e01c873e80ab)) (q (w 0x3b621481650a41 0x39a08ac05509c1 0x39e42482f50e02 0xe4437872910cd) (w 0x15407680ff073a 0x219c066887a81db 0x476424803910de 0x4720bac2d91255))) (q (q (w 0x6ce09d8037102e 0xe541c8875b03f2 0x236c0cb838d0702 0x472036c1e500da) (w 0x15044c142d981fe 0xe5440b82d90936 0x8a41e48dd7077e 0x1b40f2803b006e)) (q (w 0x4b407f811f01da 0xc9201bc0050236 0x254417f85470bde 0x1b625980008077) (w 0x1ac034839f05c9 0xdc5898ac9032e 0x1408d81e5025a 0x4ec4d6875a806f)))))) (q (q (q (q (q (w 0x1408d81e5006e 0x39e1ce80e6806f 0x217c20f87250505 0x39c216839d0453) (w 0x217c0568c7300c6 0xb14035827505a6 0xb160f283bf054e 0x8a60028cb70451)) (q (w 0x101a0c8c1910a3d 0x6440ce85411bfa 0xa9c093839d0452 0x3dc0fc82cb0456) (w 0x6460f28129077e 0x1f02073c0ff01cd 0xf2c114c2f50eee 0x64407342d3880e))) (q (q (w 0x2654165885f18e6 0x3fc1df82c503f2 0x4a407681e5023e 0x1408d803701ee) (w 0x64611582d281cf 0x202443a8289109d 0x232420f87a70457 0xa0c3928c730f06)) (q (w 0x644119859b023a 0xe5400280ff0422 0xe0442f8c731592 0xf842da4191902e) (w 0x18a0c8cac90322 0x4743c1842304b6 0x2b440b81910792 0xe041c8839501fe)))) (q (q (q (w 0x4a4076811f073e 0x1408d80f9024e 0xdc073818f0326 0x39c564818f02ea) (w 0x1408d8037024e 0x60c3ad81b2806f 0x7941ca83911592 0x912031c16302ca)) (q (w 0x2b663988490072 0x3fc076839f10be 0x4b41dd80be81cf 0x15c0f280e716de) (w 0x3b401b806300a2 0xde07f80050236 0x14656481e516dd 0x4ea031c2db0c51))) (q (q (w 0x39e1e48a51099a 0x8c4073852d0159 0xb6c03185af0b76 0xe7c42f81e50676) (w 0x144de8b8480c7 0x1401e8b8481cf 0x138401d806c807b 0xf1403b813b0806)) (q (w 0x39c346803d0786 0xb7c16a81f901ee 0x2b240f28b13073a 0x15c05f80ac8077) (w 0x1d6c16a806b032e 0x2b2401d8129025a 0xdc1cf885f00c6 0x47c08d81e501da))))) (q (q (q (q (w 0x182201bc0ff000a 0x2a643f0403b85aa 0x17ec3bd89a9059e 0xe7c2bc8a96807b) (w 0x3ea031c1f71686 0xe4403a83bf067e 0xf1c03187e103f2 0x170401e8cdf0bf6)) (q (w 0x1e2201ec5fb0786 0xee01e803b0bf6 0x347c2ef844d01b9 0xe8402985fb04b2) (w 0x14e1c681f70bf6 0x14a031ca651049 0xe7401d8627059e 0xf1c03140538bf6))) (q (q (w 0x163c5a885dc80c7 0xcd418e819700c6 0x3682035c38d03ee 0x9640318009006e) (w 0xe8454b85df0b1e 0x1514228844900d6 0xb3c332862300a6 0xe7401d81f70c4e)) (q (w 0xa6a01bc5fb007a 0x189451085ab0d36 0xde1e3803d006e 0x12e406b8a950931) (w 0x11c04683cf00be 0x340a01dc2450872 0x111c0d48599098a 0x5e4033403d8d06)))) (q (q (q (w 0x1ba438080b300fe 0x179c3af86e105ea 0xffc25f861d0bd2 0x1b740064053856a) (w 0x1fc05a8015019e 0x1bac0918295003a 0x14c3e6872511ea 0x365b582b5034e)) (q (w 0x11439186e90165 0xad41208705109e 0x34aa006c07b001a 0x109c4a54045854e) (w 0x18e32f83c880a7 0x26ba033c2070fe5 0x2b7c4e1406b8aea 0x1d92036cc11084e))) (q (q (w 0xdac6b940758a7e 0x1084515851c80ef 0x2ce2518b54815b 0x2cca05ac4a90015) (w 0x35e17d857503ea 0x35e06b8b890b85 0x376044814d00fd 0x2bca073c101183d)) (q (w 0x429a40ed8292 0x6c46883b281ef 0x1fc46883b681f3 0xaa415686d281f7) (w 0x126c4d2851c8247 0xac4168a2a824f 0x4a625384e48057 0x4b628f8c3b02e1))))))))) (q (q (q (q (q (q (q (q (w 0x4ee1e4849b1385 0x217a0b1caa90791 0x121c37741659652 0xab4573417183b6) (w 0x1db20bac26f0566 0x2dcc1e44179839e 0x139459080b4831f 0x63c2ff8ac3084a)) (q (w 0x280a05ac5751552 0x15d400484a90f7a 0x19dc0fa85948323 0xf0c638825501ae) (w 0x15d4585849d031e 0x35e59081910016 0x35a0c7c73b031d 0x17ec005844b1baa))) (q (q (w 0x2c840c8818f0aea 0x64400580611586 0x15d40c78c711642 0x10943308a1880c3) (w 0x2d40308575031e 0x82c0f98a4880c3 0x32645a482f70542 0x2c25482f90d16)) (q (w 0x63c6388b2100c2 0x23c13240618aea 0x11d435b40b58506 0x21ac159887910e2) (w 0x77c5fa40d790ea 0x29fc54286d2831f 0x746af801a8323 0x52400983d68327)))) (q (q (q (w 0x10e402f84ef008e 0x161a02fc48d048a 0x2b620d9c5a307ea 0x2c120e7c9ab1326) (w 0xfac3f941db98da 0x57a014cb210052 0xe4c0d4415f8b66 0x36a440d41f3912e)) (q (w 0x1c0417582630436 0x143c33681f3153a 0x221c42c82f50872 0x225c0df83931086) (w 0xecc10d8bba837f 0x7ce3a886d91222 0x1da0dfcc81037d 0x6e20faccf91282))) (q (q (w 0x6420f0c1e1013e 0xe8c016419195c2 0x82e31280aa805b 0xaa0e0c1c108c5) (w 0x6843b9402b800a 0x8ce177884c8423 0x966488834d0525 0x1c043a8872500fe)) (q (w 0x19b212dc9330506 0x25c44d429b8282 0x29468a42a180f6 0xad6286887a814b) (w 0xb1628f85230e3d 0x14842648c6f08d1 0x230c31b42cb8a3e 0xb4e2148466859f))))) (q (q (q (q (w 0xe468a80970e3d 0x1dea16ac2f5125a 0xa0c392841f054e 0x9ec478836285b3) (w 0x1dec45782e103ee 0xb5416c839d0b82 0xb4c1ed83c9089e 0x148c4a58579122e)) (q (w 0x1ec052885f0a3e 0x1a6468a8059012e 0x334213dc49b0852 0x28c04b82a10456) (w 0x10a413d85208457 0x21cc240800c84f7 0x219a006c80910ea 0x2574543880903a6))) (q (q (w 0xf744ff83c9089e 0x25c052885f08ce 0x132413d8d150146 0x74e21485210a3e) (w 0x8ac3f18a4d12b9 0xa0c392841f054e 0x345403d80a510be 0x148428f84c904f6)) (q (w 0x312c0e9422b8852 0x147c264822b08ce 0x13d20e9c4290a42 0x29ec201897501fa) (w 0x1408f886d1896 0x242588d150146 0x256429084c904f6 0x119c214851f0a8e)))) (q (q (q (w 0x25c2a3839d03d6 0x10a428f8d150146 0x2f444ae40fd83a6 0x345404b800d0fc6) (w 0x147c264827b0072 0x217c214852101fa 0x2a1c38f400d814a 0x113c12e879712ba)) (q (w 0x3423383dd0792 0x9ec01c8d15012e 0x148428f84c90a46 0x345405188490852) (w 0x29ec342895c801b 0x2c9c48b863908ce 0x12c4290800d00b2 0x10a468a827b0012))) (q (q (w 0x9f44044009800a 0x2402b8d14801b 0x1c04504807e8013 0xdd4336405785ea) (w 0x1a7c41a886710f6 0x2774005405990be 0x13b429e40978012 0x1dd4273845f09de)) (q (w 0x2a44cb40a58706 0xac404282928153 0x2b343d4838281fb 0x17ec53787b0823f) (w 0x1f0c2c0861a83a7 0x1b2a115c25d0b5a 0x166447e8379065e 0x9ee12e874711ee)))))) (q (q (q (q (q (w 0xc42150c41117c5 0xcac32a80f305d2 0x1b1c1e0870706ce 0x1962079c2010e26) (w 0x1f6457585cb0b02 0xd9c1d686d302ea 0x8061c189c506da 0x12fc65986970bed)) (q (w 0xcac32a86630b02 0x1b0c3d987b912c6 0x1f9c2a88a3d01aa 0xb4e1c189c504ba) (w 0xb564ba81c31029 0x7a16ccd13012d 0x24fc0a1401f87ba 0xbb4575414386aa))) (q (q (w 0xf3c47c82f485b7 0x95612a8d7085c3 0xedc18483fd1a11 0x28ca172c7471222) (w 0x235c0c5804b0926 0xbd43c788ab108e 0xe5c57180bc85d3 0x9140768438817b)) (q (w 0x1c0406e8a7f01ce 0xbb643780ed85ea 0x11c40d6843b09cd 0x207217fc2f50eee) (w 0xf52188c1030a4e 0x7140d683d90816 0xc440d3879712d6 0x23d406e801d0206)))) (q (q (q (w 0xc4623a84fd09f2 0xae42d385f5147d 0x9c4172431d857a 0xc74488861f0c3a) (w 0x1eac03f88cf0e8e 0x69c1e085290a0a 0x1f340d68a39101e 0x13e418887790f3e)) (q (w 0x1872188c47509fa 0x1de43e6845d0bea 0x494432837c863b 0x23d448883b70652) (w 0x6a18ec31d0ea2 0x169c0a4861f0df2 0xc740f680e70da2 0x1c243a187ab07b2))) (q (q (w 0x149c53587ed0782 0x13f427c85290a56 0xc44046808908ea 0x69c49e855e83db) (w 0x3c406d86fc863b 0x374073801a81b7 0x22440a7887c81e3 0x4c1fa81d6864b)) (q (w 0x5242828861035a 0x2de443941ad81ba 0xcd605e81f883af 0x4a219dc5751665) (w 0x5642ad4129822e 0xe0624f800a86fb 0xc2e24e865f0615 0xd8a087c10f13b5))))) (q (q (q (q (w 0x1d1c0c842fd85fa 0x29b42d2419184ba 0x4e46268aa10aae 0x257c31d836d0a52) (w 0xe3612e874705c6 0x25e440f802b0bbd 0x1a7c15381910bf2 0x166443a8235046e)) (q (w 0xe3443d86ed0cda 0x2dea015c03910d6 0xda40c8881f0066 0xe4437886b0056) (w 0x57409e8997074a 0x2640ef81190372 0x21a41d3885f0016 0xae1d288670742))) (q (q (w 0x57621888931b29 0xf24038844f0331 0x646313862918da 0x290c20f82a713c6) (w 0x384141872502ba 0x276c2728579093e 0x5640ef812910be 0x45c0c7809f00f6)) (q (w 0x8de1e584e882bb 0x1ddc4468a0d038a 0x76c571439185ea 0xd940fd819b19e2) (w 0xe4415986ed052a 0xe443a82830e4a 0x4a41d3885f0742 0x27c03d815903be)))) (q (q (q (w 0x38424f8117031e 0xe46563887883f7 0x2b8c18d8ab113ee 0x76c0cc819703f2) (w 0x88405c82dd05ae 0x3840fd81910176 0x5640ef84a9093e 0xac0ae8117031e)) (q (w 0x13941d283a1074e 0x1882015c02b022e 0x30401f868d045a 0xac2758a74807f) (w 0x141d081df007e 0x29d408980690126 0x2d9c43440058056 0x96402387b28057))) (q (q (w 0x1c9412e87470b5a 0x994141403f8506 0x2cdc0c540478566 0x23460d40b98872) (w 0x3860a484388177 0x4600880130979 0x4e026804f0c69 0x45e08384db0801)) (q (w 0x56629a898d12e9 0x1c320aec8af03f1 0xda4488418b86d2 0x65e2ba81ce8323) (w 0x2d520edc01300fd 0x107403141fb8942 0x215461c807e80c7 0xbd43c787010c76))))))) (q (q (q (q (q (q (w 0x8b610c887a8443 0x21c440488b70ac5 0x228a16bc2f50eee 0x17e02f863b1402) (w 0xb76439832310dd 0x290402f8b751065 0x21b417a878f10ce 0x20d4295860e80bf)) (q (w 0xc6e436886f10ce 0x21bc43381c11069 0xc8e1b6803c8383 0x21d21c9c2d10c4d) (w 0x21a443388730646 0xe5e061886a8647 0x13c445e803b1151 0xe8e36288088743))) (q (q (w 0x1ddc1d3c1171145 0x22dc23b890705fe 0xaa40f943bb9012 0xefe47b8c2083e7) (w 0xf56273845902fd 0x2b921ebc33102f1 0x234c43143eb8bf2 0x214c298886c87ff)) (q (w 0x5ec1ff852315c6 0x274c27243ff8bf2 0x3fc433840190e6 0xffc44c886d0872) (w 0x24144b784571482 0x324c1ea43ff8382 0x101e17a870100fe 0x25bc1ff840b9482)))) (q (q (q (w 0xffe01c886f120a 0xc044d880171631 0x22140fc8b57081a 0x34ac6a385e30c0e) (w 0x1d7a208c4570c4e 0x155c517842989ee 0xa9c15684111b7a 0x222440784fb04ca)) (q (w 0x1df447383250292 0x1c0422b81a112fa 0x217c04782f5125a 0xc9601c828307fe) (w 0x5436387130405 0x5c4924015855a 0x19343ab86cf0832 0x26cc101c297069e))) (q (q (w 0x51c15682a9002a 0x25f43be82590296 0x220444888b505fe 0x217c04783251c36) (w 0x1ddc3a8872507fe 0xbd414187d10e02 0x115c2be81a1120a 0xb361668d46864b)) (q (w 0x21cc4b1840d0445 0x37617a870101ba 0xf5443c852509f6 0x1fc046892d101e) (w 0x88e52082f50e02 0xc940cb890512de 0x25bc205432588ae 0x21bc01c8325120a))))) (q (q (q (q (w 0xe4e1c988b6864b 0x21ac2be83e500bd 0xf9443643ff864a 0xc96192886a8817) (w 0x10461798d270e5d 0x104200fc01f15c5 0x2c0a20cc30501a2 0x29840fc800b05ee)) (q (w 0x15d40bd824d04be 0xc9400f81c0849b 0x11b4302829c803f 0x2f4472429d8ffe) (w 0xa741ee82cd0382 0x6841d4824d003e 0xc9200fc3ff064a 0x255c43d40bd87ca))) (q (q (w 0x2f4433886d003e 0xa0c0f989ee803f 0xe400f886e817b 0x93620b8a8a803f) (w 0x284a00fc01f10e9 0x17d451f867b168e 0xf2c24287331196 0x21b415c84e909ca)) (q (w 0x1f0c3e8808d01fe 0x13ec27b84530eee 0x20cc3cd84e709e2 0x11d417a825d120a) (w 0xa7643c8691003e 0xa7417a878f080d 0x21bc433886b029e 0xafc240890e853b)))) (q (q (q (w 0xbde278840a859b 0x31ac23588a710d9 0xbd4419878f00f6 0x21bc14e8867029e) (w 0x187a14ec8690072 0x372172c47505ca 0x13ec278886d00c2 0x18ec13384bf10f2)) (q (w 0x3fc419808d029e 0x219c12e87970f36 0x21bc435829d003e 0x37611f870c803f) (w 0x7c14ec3e512b9 0x54101401f8072 0xbd43bb814b028e 0xab41418725048a))) (q (q (w 0x80e17f897d0552 0xc962388537034d 0xc9419486d30fd9 0x101e0f18d3687ff) (w 0x22aa215c97b1391 0x14dc2f942038406 0x192c47b850d0d02 0xab4154820306da)) (q (w 0xa0c392875104b2 0x27ba101c25d0fce 0x22c4558d17077e 0xa0c3a88203011e) (w 0x9662b884948407 0x1a0434b88f71219 0x1bec467895f0e8e 0x1ff46f68ad8877f)))))) (q (q (q (q (q (w 0x20e40c808303f2 0xd941b58ccd0d51 0x275419a442d8bf2 0x10ac436420f841e) (w 0x83c0d384f10a46 0x22dc03f881b027a 0x1d1c3a788cf125a 0x20c2fc842d1222)) (q (w 0xa9c433817b0592 0xea400f85f90c4e 0x27bc43d40838342 0x15943d0825882f7) (w 0x1b343af87590efe 0xc9427d814b0a66 0x257c496807f0d42 0x1d243a788cf0f9e))) (q (q (w 0xdb432582190e8e 0x21ac43c88b710f6 0x83e00f85030afa 0xbd447a87770fc9) (w 0xf8423742c98506 0x25742748b2109ca 0x1f2440d80ff106a 0x202415b82bb077e)) (q (w 0xdb430985c5003e 0x21e443d864b10ce 0x17144338083041e 0x80a041c86b116e) (w 0x80e4be89050fa2 0x25f442f82d11a55 0x132c28e813d10d6 0x27544ac83c911de)))) (q (q (q (w 0x962107c99b0bf2 0x1b3427887a10efe 0xc9427d85331a02 0x1f3c4af892d0d42) (w 0x192c3a387490e9e 0x9bc1f7868084b3 0x8644ce821b0582 0xdb4325825911ee)) (q (w 0x1714281857d10f6 0x1e0c0568bac84b3 0x140c1018258815b 0x219c10788790b8a) (w 0x7c30980830162 0xb92041c86b0afa 0x32a41ec42038f86 0x14f417f845f011a))) (q (q (w 0x19fc0d4890306ce 0xae415e85f5147e 0x114c3a387c30eee 0xbd427884fb09ee) (w 0x21d423a84e704ba 0x1714281857d10f2 0x1a444338083003e 0x10fc43d420f90d6)) (q (w 0x1f9c03782598cfa 0x97427d84f70f86 0x83c041887910ea 0x83e19288a28107) (w 0x10e404687971836 0x80a15bc24504ba 0x25720c8c7470322 0x20c2ba801f01ca))))) (q (q (q (q (w 0x80e278886c8107 0x21e4041801f00a6 0x20e2fc89c880a7 0x23f2029c05310d1) (w 0xe402942bb864e 0x221c23a854a80a7 0x21e2172c87f1112 0x25641af82b5856a)) (q (w 0x15ec4ae8af1066b 0xefe00f852300a6 0x13a407f8cf91069 0xcd21ecc2f50e02) (w 0xb944ae83d907c2 0xb96291801f077e 0x14c2bd8af112b9 0x1e5c364886a866b))) (q (q (w 0xb942a0833504ba 0x7360e68523003e 0xb964cd89a30865 0xad61af8c0f0569) (w 0xb962bd8af105c9 0xb02164c4770591 0x23dc4dc8335865e 0xd7e43d864b133a)) (q (w 0x25f40a581470029 0xd7c04785671366 0x9743f387470592 0x219c0bd82830e4a) (w 0xb94435887310f2 0x184c0e6801f0afa 0x331200ac95d00a6 0x81430581f90602)))) (q (q (q (w 0x126c15283c91392 0x4b428f851900ba 0x71422f840900f6 0xf641e583e11196) (w 0x11d417a87770342 0x9743cb8267097e 0x2db422f405d854e 0x5dc29e41c5888a)) (q (w 0x12fc281869100ba 0x17612e879704ce 0x9640bb899d0a79 0x217c0e2805d056a) (w 0x13c4539890f10da 0x13ec1338475097e 0x1d1c2bd801f0a06 0x9743f387c30f2e))) (q (q (w 0x14c43a82f50eee 0x5443c886710d6 0x10a200ac039039a 0x176192805389f6) (w 0x5614e801510d1 0x4f42048a9f1099 0x121411f8c511386 0x8160218202839b)) (q (w 0x5600f80150375 0x10e200fc56d0a5d 0x11a05dc2450176 0x20ec51e4259811e) (w 0x88c43542b592fa 0x73c17a878f10de 0xa6a111c0150af2 0x4f4336429b86d6)))))))) (q (q (q (q (q (q (q (w 0x1aa426583651bce 0x20d42a3808311de 0x270411a88670536 0x88c00a85790bf2) (w 0x8040ff82d28107 0xab411f89b309f6 0x96c42088450552 0x26240a0814b05fe)) (q (w 0x540d0897d011e 0xa0c392825d0fba 0x229463f82b48403 0xcd2100c2010342) (w 0xdbc14d82630e06 0x80436b81411206 0x1c0412e8747106a 0x21ac14186d905ea))) (q (q (w 0xd3c3aa420190f2 0x178c5528aeb065e 0x192435386a306ca 0x18dc31882ef05d6) (w 0x8042a38433090a 0x21c443c88731186 0x20c15787d310ce 0x184c00a82231336)) (q (w 0x109c56a85c08107 0x25742bc85f91242 0x4ea100c083002a 0x2a2c458413b93d6) (w 0x20cc00786350b92 0x1ec4e68bbd0f36 0x230c0c289050c76 0x6844378a4110e6)))) (q (q (q (w 0x20c3098691002a 0x286a111c8670402 0x3fc46184e3090a 0x31bc236807b003a) (w 0xbd4380813d12f6 0x42a15ac2af0fa6 0xb4e03b83d705de 0x151c35189c70ce5)) (q (w 0x90c2f182d3106a 0x3c46186350b92 0xad421c807f01fe 0x1c0412e874709aa) (w 0x80c14186d905ea 0x4ec101424390e6 0x27344cd82430812 0x88c43c8015120a))) (q (q (w 0x20e041820110ce 0x21c4435898b10e9 0x20c34888790277 0x5412e87c30f2e) (w 0x88608382208403 0x149431781b30031 0x12430681ab085e 0x279417a878f0096)) (q (w 0x1c5420b4019855e 0x1b940488a8b0dc6 0xd9c1b48d3a8097 0x12c5b3883d1302) (w 0xb3400782210032 0x1674419879b0c76 0x21c44378a4110ea 0x21e400a825d0f86))))) (q (q (q (q (w 0x10ec61c401988ae 0x3c4298a5d020e 0x1a4400c82008097 0x6643385c50106) (w 0x5c20d5c08900fd 0x1a4409d4171857e 0x1e5c04188790b8a 0x4ee00a825d0f86)) (q (w 0xb6405085471005 0x21c42ce8619197e 0x178c11a829b10ea 0x29dc21385d90bc2) (w 0x219c12e87c30276 0x20c00c88790af2 0x20c43a4019802a 0x2c541e980f28143))) (q (q (w 0xae415e82a10b0e 0x110c229859d0ade 0x28423a826710e2 0x21e427d88670402) (w 0x9743cb80d710d6 0x24144e682af13ca 0x2d7a050c0150106 0x230c0c28a570796)) (q (w 0xabc4f281a110e2 0x64050887910ea 0x258a079c083002a 0x4ee54586c30912) (w 0x29a206ec0dd1171 0x7f431a8367010e 0x1a7c5b380471302 0x295c1e5897110be)))) (q (q (q (w 0x21cc40488c30886 0x97416684570f86 0x5415789e510e2 0x284433887910ea) (w 0x3cc28180830032 0x1a041978aa68033 0xdb44ce88f70107 0x5ec43d864b064a)) (q (w 0x184c433886b10f2 0x9743f387970e8e 0x2b02050c5c50032 0x14a409c84f709f6) (w 0xd4a079c25d0fce 0x1ce449d895f0c5a 0x8061b687470e92 0x1c5a110c01910f5))) (q (q (w 0x12413188f7065e 0x1cf44638201133e 0x192c0a7852912da 0x88443786db06da) (w 0x80643388790b8a 0x2eb427889eb10d9 0x1b641aa813d0aaa 0x2d841b686810fe2)) (q (w 0x17842f1823510f6 0x8043c984270bb2 0x542bc887910ce 0x198a050c0a10032) (w 0x1f9c27b84fb087e 0x192c12e87c30fba 0x221c44588830b3a 0x13ec21f42019112)))))) (q (q (q (q (q (w 0x1f0c3f3853310ea 0xdb412e86c10352 0x2400542238c96 0x21e2121cdc51a26) (w 0x54100887b0446 0x120a050c0a10032 0x1abc27385eb08f6 0x1d4c680805d04f6)) (q (w 0x1cb439787310e56 0x6cc31980d905e2 0x24b44f287d311ee 0x133c15786130ea2) (w 0x804141864b05ea 0x22144458883105e 0xaa42fb42019112 0x23c68b825b0f72))) (q (q (w 0x17b42e5422392fa 0xcac041423b8476 0x1b040d487e70a6e 0x20e1b6825d13de) (w 0x230c43881b31291 0x14cc195832f1372 0x20c3f389e50a6e 0x97415786c10352)) (q (w 0x88443c864b06da 0x6405082010c26 0x2bc6834083802a 0x2314379830d0bca) (w 0x1f9c3e188bd1182 0x344445f40af84ba 0x25242b781b28443 0x9bc110848b1176)))) (q (q (q (w 0x1b0434085370a66 0x86c057864b11ee 0x21ec1b689ef133a 0xabc3a387e713ca) (w 0x54100808304ba 0x18d200cc0a10032 0x131c1a485cb1a7e 0xda436987bf0fb2)) (q (w 0x20e15787d306ce 0x20c10e8215023d 0x2862b781a911fa 0x1b7c30f82710881) (w 0x1674195832f075a 0x178c08683b2815f 0x6600c8868821b 0x143c06882eb0ea9))) (q (q (w 0x26dc28e42018872 0x1abc34085230696 0x2b0210ac13d0c96 0x99a110c1a707f2) (w 0x6410241ad835a 0xea102ca4110f2 0xf2212dc2e10346 0xf6c6f8426392e6)) (q (w 0x9be2bb8aa9167a 0x6842fc83930751 0x21cc413886a8537 0xad6585848510de) (w 0x1e3c4ed829b0aee 0xbd4380807f01fe 0x5400c895d0872 0xf6c39d83c88537))))) (q (q (q (q (w 0x80c13784e903a6 0x5421c80ff0536 0x262c438429b8032 0x9743e1879710ea) (w 0x276c15a42d390d6 0x10e417a80ff0f1e 0xb4c4ae85c50aee 0x21e414d8019002a)) (q (w 0xcbc48942b5840a 0x15b451b816285a7 0xf6c43a887114ae 0xabc4f284e90796) (w 0x217a0b1c43901fe 0x342c04842d98152 0x13941e084a90dc6 0xf2421b84f709f6))) (q (q (w 0x115c14380a9035e 0x97416680ff001e 0xda4169842e8123 0x2d9c34f883d06ce) (w 0x2aa443a809110be 0xa6c00c81630aee 0x10e415a886710f2 0x5417a870100fe)) (q (w 0x21ec43c8203040a 0x17e459185c0802b 0x19745f98df08123 0x52054cc0d0016) (w 0x42a00ac0190376 0x19b419880d10092 0x219c1b6899d0a1e 0x290421c807f001e)))) (q (q (q (w 0x97417a87470e02 0x12643c801509aa 0x143c33681071865 0x26741978a410872) (w 0x23dc433836d02f6 0x124436825d0e8e 0x54348801910f2 0x12629480b8802b)) (q (w 0x55c291837b0769 0x33c084851f0d86 0x96c01d8409009e 0x9743f387470a06) (w 0x30a413d40b9827a 0x23dc0438d270d86 0x520b1c25d0e8e 0x24200ac0190376))) (q (q (w 0x5443440199822 0x14a45de875c802b 0x5601c801482f7 0x1a320d7c40d05c1) (w 0x288415388fd064e 0xa12102c0150b56 0x1eba12dc27f1b46 0x814664427b915e)) (q (w 0x124c17780da84ff 0x207436180f11772 0x7b42938a6b0ebe 0x13e4044808d063a) (w 0x75a06dc4fd0622 0x225441a840d15c6 0x2de44e540f191c6 0x1dd4698883507ea))))))) (q (q (q (q (q (w 0x148c29285270a56 0x75e432855d0dfe 0x1644005824b0549 0x3fc08584e90196) (w 0x1ec044808d03ae 0x1e640fc82c701e2 0x19e406d881f1ad6 0x21bc2d984d50afa)) (q (w 0x7b629888671482 0x42c27280cb126d 0x2340eb84d501fe 0x7e409080f10112) (w 0x19a426a86790c42 0x207a078c86f0d0a 0x21bc078834101b6 0x1a3426a857d0cf2))) (q (q (w 0x7b44338a410a62 0x54385827f10ea 0x6841d4886b040a 0x29746f7883281b7) (w 0x1e14380886f0256 0x13b443382f50f1e 0x17c45040f189de 0x15f406d886d01e2)) (q (w 0x139449d818881b7 0x21b40d380ff0f2e 0x53c4ab8529019a 0x3324433887b10de) (w 0x14d2066c20501b6 0x3c630780db8a46 0x21bc43380f710da 0xff41f683b08243)))) (q (q (q (w 0x4ae38a83c107ea 0x103c436806110e5 0x3fc1b689570a52 0x47443d886b10ea) (w 0x3324433814f0342 0x814066886f0242 0xf4c49240cd802a 0x4862b486bc823b)) (q (w 0x18a42fd85b70f75 0x52c33541898c4e 0x26742cd8baa83af 0x7b61b684970d06) (w 0x1e7c47a87d50039 0x21ea125c79712d6 0x21ea13fc14f0092 0x3c31d82e9071a))) (q (q (w 0x21bc3cd8833029e 0x15e42e281cf10ce 0x32c1f98a12850b 0xf2c25984ad10c2) (w 0x11d45cf84e909ca 0x1ddc1ea852510ea 0x53c14282f50f1e 0x3c07f801504fe)) (q (w 0x9fe435879b1066 0x13b4083828110d5 0x9fc007886d10aa 0x21bc3cd8833029e) (w 0x33417a878f10ce 0x626168818884ff 0x21bc43d88b70e89 0x27c20c4c0f70312))))) (q (q (q (q (w 0x183c43d85230bf2 0x624436886f12ae 0x540d083a910ce 0x1ae4328418984fe) (w 0x21d443d836d0a52 0xa06000853510d6 0x183c291853510f5 0xa04142c86d12ae)) (q (w 0x9fc0c4886f10ce 0x1e3c2004189802a 0x21ac3cd80ff05ea 0x1e3c0a7889910da) (w 0x624433886f05ea 0x1e4449d83b884ff 0x21ec206852911ae 0x219c0a7887310d6))) (q (q (w 0xa142bb800107c6 0x62413f886f10ce 0x146a066c0cd002a 0x193c0be41898a46) (w 0x196c4ac417d8a66 0x49c52583c884ff 0x34aa093c5790f26 0x9d64e08dcf04ea)) (q (w 0x912140c49b14a1 0xa1617a877711f6 0x42414dcc1b1145 0x1c0417f824500fe) (w 0x11c405242b585ea 0x6840df88a302ee 0xbd43c283cf0922 0x11d429c80a4837f)))) (w 0xf3c12e8797037e 0x23404486d1041e 0x1e5c1e78491056a 0x29617a878504ba))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,995415378846400626),(1,220453289410566),(2,118208171581585),(4,14698537099),(6,10552186154348875866138),(8,517972787932028935),(9,58830448975883),(10,136352328269855),(12,626472622171607642006760382578),(13,1288047087694594070),(14,1288047087694561294),(15,134152364900451),(17,13892771975),(18,127008760782983),(20,1058472920454586482),(21,1080969467712102432),(22,132505044115601),(24,370240508544743052037967345549153656774670),(27,8892389102153331114141),(28,33),(29,282281462117727569246406565910),(30,309521281802300121991927529504),(31,140207136345683326276755943755684906229778),(33,14698602610),(34,139104396075057),(35,4169256920474808737806),(36,7932662951678455308314),(37,470969905621178990970224987483604441554959),(40,869295894427836569),(41,27381407820),(42,14161666199),(43,783705502147403802),(44,9298212957728678314010),(46,15054128499943426088992),(47,4422095188152172117812562431836191),(48,1058472920454709362),(49,75264672234066509316030578),(50,963857191877173307),(51,8671010155020405497970),(53,8671010164368804790386),(54,9335110967620418527346),(55,138550947881016),(57,76472122120488911333630093),(58,626472924366164547869290889416),(59,11584848044704326213661),(60,61661120461090940959932552),(63,1288047087694594062),(64,292759816450072593),(65,492749472769627473792103522737424108576808),(72,76473708761182573487120594),(75,1058466873409659014),(78,1040445323980505111),(80,492749472769627473792103545255422111186976),(82,326702977488812706527196311687930967228447),(84,344406966280489292627176340900462405435506),(85,1139547611097325760),(86,581898317464849825274986209434),(87,7464233779847732975262144062267449),(89,1121520566324584562),(90,2914878324013321682975),(92,298108124922625970065864949709856122855451),(93,15089792469102716248086),(94,309519466605551063654891601952),(97,71032472413995956953145367),(100,376862),(102,65894058092349045755609119),(107,9150666050928168673327),(109,139104931954781),(110,50183103494211076549645554146947227692),(111,116560246309013),(112,409845160357314579),(113,129207314866290),(114,1017933926738903154),(115,1841989291702673418),(116,1139547605325471858),(117,124829523335493560442282001),(118,409870998947749913),(119,1058473471284658290),(120,626472919716940953969666293791),(121,37783396497502135961477152),(123,9335174017465445892210),(124,19647258430245742634549270),(125,19647110820264355939172366),(126,11142189240628413808657),(133,3172948079714691530758),(134,71633467020638500919115808),(135,118207768846450),(138,118211393142935),(139,123624987872494224442384407),(142,100949106322925775902466055),(143,517972787999858726),(144,940931153109499722452672405536),(145,1842007985212497967),(147,41875732783974291076349817665906491507),(148,120410952949907),(149,65305790046649865414982046028749463628),(150,66499000662538279307149450),(151,9335174018563480723570),(152,9187564043773788233880),(154,8670960626971792859293),(155,7416419864085382987911),(156,68725584298016),(157,19109498344203116817389008955421835270),(161,284754017687187867269845041178),(169,1824007880823758854),(170,4612167953620597465105),(171,27202970889757340920266758),(172,1139547610426335346),(173,2072609),(174,136905372369068),(175,1121523315238051975),(176,120407060603014),(177,2535600801592744571832816499810310),(178,9187537021624724111406),(180,10551893420373096783894),(181,335),(184,508957339790278673),(185,139104932995150),(186,37480722140570882396266543),(188,11806208973589243469849),(189,512550097742839631575158874134),(190,309520375144828891471957991473),(191,1558296054712582170),(194,981886983951613966),(196,986403780672307293),(197,50180425807610790075323052444025741354),(198,9335169526511544615112),(199,5866771763054372855950),(200,8356649896469834601656662903619616),(201,122414291183444772564230166),(202,309519165923766780676683456544),(203,76473450479741743960539250),(207,1445717610041507888),(210,1558296054712647754),(211,193520221159456),(212,35738154893344),(213,10551893412126692425739),(214,58492806847479776048998492368934264859),(215,3948067152569081389070),(216,96718677547955175890878481),(217,1612355193965133897),(218,517967839459205205),(219,1139547609620979900),(221,16644792434),(222,66196436616743308373516302),(224,119859250954271),(225,139104932405362),(226,911224822743391341560090714189),(227,13208990287238907355206),(228,4612194960923368349713),(229,1139547611097276530),(230,7342858740377850935391221648416815),(231,9335137998015014060238),(232,11806208973588706598929),(233,1085496716705767610),(234,9335174030111171895410),(235,255033481667300729449699598363),(236,1121528813869981841),(237,86442144147048117584379915),(240,7637668203529170501777),(246,6490987605091199964086985199935520),(248,222104838832168),(249,8782565628357388804037725246537760),(250,2398342469450127876118),(253,1121520566727778418),(256,284758550015187177772763308058),(257,1753209),(258,72846303892336848987750431),(260,1040455773166362759),(261,139104932995279),(262,126456253759655),(264,62266542601536204991356950),(266,7708231791210006797421539622346779),(267,1612345298024603689),(268,11806479192865622065184),(272,7708187196958503680857185354154016),(273,2141040337724335526318425236714267145230606342),(274,8338914712448710787186),(276,113255066943502),(277,34156139364758386114945066),(278,11807051150018298118176),(279,16712106153),(281,4243233054552072863763),(283,14429634631),(285,13356005718149585920045),(289,9298240006267967594703),(290,17594266599438),(291,19647110820264355939139598),(293,106695636041274122821689358),(294,6693457639999320171120349900070922),(295,37782916774058281973399612),(297,10551803340134145040406),(298,1062978719373975691),(300,4169319980766203215903),(301,136905372786833),(302,413),(303,1058470171138973835),(305,968390482010407054),(306,130868618266211813188427790),(307,1585329197416046624),(308,10994750418568285085706),(309,2454429078053575525455006456414240),(310,5760432132887264623588805680799770),(311,5132063720829772909830683879923826),(313,1020100375767538236669171064861),(314,9335137998015013798062),(317,136905372786802),(318,10551749296938616569873),(319,9335174030110232371376),(320,8486488680436583743688),(321,432),(322,4169356017258796933134),(328,11142342363015744405542),(332,8707921662516351344815),(333,3210075774834815754246),(334,16644890831),(335,11879440430),(336,13355924648407215857675),(343,420),(347,37782141952242795474575382),(349,101709188038688),(352,33851841631294956146851856),(354,106394327549642127363407904),(356,968317352741691409),(357,76472638732917312979157134),(359,13651644583309428277298),(362,76473745650164371492618354),(363,8486430094600308383775),(364,118211392626734),(365,307043890308155370335036063782),(366,70730203790885125263843359),(368,463918595677175822),(369,416),(374,981828151623802905),(378,428),(379,15503843449),(380,1017931725836279922),(382,56826413414912540334506099),(383,43435876941838),(385,309517350985362219609727647761),(389,1121514519010885746),(391,4243233067197262110767),(395,1121530463406276722),(396,1139531664487506066),(397,8043744288722672418847),(400,1121528813869998255),(401,594281948101817450320989405216),(402,1585335793613381664),(411,136903493427381),(412,1245271),(413,8671014676762310541426),(414,136904701386921),(418,623997044324473768516387455091),(439,11585073224685896048666),(446,66496823753066854348906636),(448,968391032034115718),(449,424),(455,9335133493863415980146),(456,2031768),(459,71032472504107534267965463),(461,11807033183448947097632),(464,5030607096387571513239377558102038),(465,648561779198386198),(467,100948516031621767549411351),(471,35063091961364546388115530),(473,1441187618913452064),(475,1441187618644951072),(477,510074820725172088841028493335),(478,995413725551968371),(486,1085496714893525137),(488,1058466323049865370),(491,11806461178467112427545),(498,15503909071),(499,8670956121173276352647),(501,9335137998015349358749),(504,62129386946608),(509,7464223873909382567510261274902572),(511,7139717689373892605146036376436761),(515,8892109852585470599310),(517,15503843414),(520,34456304550110018872164367),(524,34456636591503345644134415),(527,11142887365091176865806),(540,17594266632214),(545,108203325485551235583762470),(557,1053955569750859818),(559,1504253408134668358),(560,4612203994514123972650),(562,1139531115805270173),(569,63779392602162),(575,1139547061341700301),(583,100948737424076399412764695),(584,12618090908207934595091),(586,916177787583101432530488442964),(590,118211795902578),(594,1040453024588947570),(596,118211661160562),(597,120410684416114),(605,28110587807869520008265734),(606,517972787932479526),(609,136352327991353),(611,921139219441970303187357696050),(615,63779392733266),(616,1581102),(622,292766414593589277),(627,6174670880),(629,16644300951),(644,12323478996806590398478),(645,563013732679770189),(646,563016481593065532),(647,32989308665882),(650,1585388572453232672),(651,8523413693780991524998),(663,134155586650226),(666,139104932823154),(670,37480131907821365445066780),(672,121510733349021),(676,1139527816330846322),(677,66526628151328),(678,563012083009732650),(680,481918149437308975),(681,34156139315207796238442528),(684,12322888959833657434129),(688,12765628834200420605963),(690,123623216985036756824997898),(691,355810211233259542),(693,563012083009585200),(697,1121523314097250473),(698,129208120270962),(700,15436898419),(701,15705333875),(713,4612194960923368480800),(716,35738154827808),(724,297139463225581012236298698758),(726,26391433527334),(734,76473745650164370754699433),(736,1117025214578606280),(746,34156139256653304165687328),(760,1531950),(762,37480722275694266527842348),(769,1058458625931436205),(775,3394610784961363705887),(776,623994324019996184319509495980),(779,4612194975767178207264),(781,1657386792527921200),(784,1121523863450353816),(789,1139547607003398258),(794,58830449360938),(796,134705409843314),(797,50032946708506),(798,121510397894811),(799,124808731189362),(800,1139547610090717298),(801,139104933027954),(802,1657386792527601681),(803,15237492522483032907790),(815,136905641074802),(823,1711436585126035516),(824,9335169523759611019379),(826,1135041810433212531),(832,1711436585663037500),(833,563013732679901244),(835,1121530463137374361),(841,4169432585602509176864),(842,2398346971400487747601),(843,1711436585662906428),(845,1135044010866016371),(846,12987070839973460172832),(847,128655343083563),(848,14020088512500852293692),(853,1040451924674601102),(854,2398328957001978265617),(856,563013732679901276),(857,563012081130143773),(858,1121514519010951282),(861,11806461178465904492561),(862,940931153109499728499986358304),(863,11806425149670160719904),(864,4612231004564197179423),(871,222652312666118),(872,224851335921670),(873,224853617901608),(874,105565599809583),(875,35738087718941),(876,3547451),(886,508942496047685664),(888,626472622171535567917967384691),(889,14020088508102268911676),(890,3948013102772724670478),(891,3514653),(896,3514655),(898,14508844018487257410519054),(899,216057524879400),(903,139104932528242),(904,3186987),(909,3350827),(910,19647258394225192691040270),(911,1585399019894177824),(912,3481903),(914,3547439),(917,3186995),(923,297122838540062315287765139462),(924,3383611),(925,118211795402866),(926,37783211917445566571085856),(930,37783138130469271665631246),(936,3547457),(941,106115288629401),(943,224306009833544),(944,7932807100959110078600),(945,968389380619354264),(946,76473745650166570851860680),(947,32039633624114613744893962),(948,76171477306278366437564558),(949,181972664418344),(950,11806208973589243494429),(952,1504264403250921486),(954,3481935),(955,3514703),(962,3514711),(965,264946977058585738679398121486),(966,292764765259038737),(967,3514715),(969,1085496717980950733),(970,47455983803686217311174796),(972,127008022667399),(973,409860003831472150),(974,409845160357371918),(977,616562451916671906465533198450),(978,2941249),(980,3481959),(982,504460888263721017),(985,31131758528153741401669642),(986,9335174029561348718773),(987,132506923172013),(989,9187446934790850691186),(995,129206509461594),(1000,3416435),(1001,3449203),(1005,34156139261156903793066016),(1007,3449209),(1009,1035948325181448397),(1012,9298280541963484291187),(1014,27381039129),(1017,1058472919313989746),(1018,124259109585010),(1019,1504311682318065678),(1020,19647258389713345988214801),(1021,8670956116774760177821),(1022,19647221500728248306376718),(1024,113812742332561),(1027,1855545174051389472),(1029,1121528812528042168),(1030,12322785372643577421855),(1033,9150620967646654177296),(1037,10551803340134145040398),(1038,2804044724537739264006),(1040,14508844018487257410486286),(1041,76472712258655138790621324),(1042,16644751512),(1044,136354878128230),(1045,1558357079889764378),(1048,7121289985950399856793),(1049,409860003831472142),(1054,508942495779250208),(1061,105563720712225),(1062,481917599077490714),(1063,11142342353119804121105),(1065,517964540790104090),(1066,12765664862997775466522),(1069,139104932823221),(1083,136901345615986),(1095,307042983687456023622700843014),(1103,117661569843278),(1105,27381129292),(1110,1049465171444646094),(1111,16712081577),(1113,1414190210337841178),(1121,128658296430691),(1125,1504264403250921542),(1126,1121528811856715921),(1127,3383583),(1130,136905372278937),(1132,113813010899089),(1134,71032952232058840738758770),(1135,1139547611097522345),(1136,3383599),(1140,1121528813870022824),(1141,1058466873409683663),(1146,3547423),(1147,11806479223652350337056),(1150,35737886392352),(1151,11806425149669892284448),(1152,1139547608681250930),(1153,11806208973589243486237),(1154,3408064),(1155,28723126303),(1156,1139543212647940268),(1157,113809051148334),(1162,132504104345705),(1164,7416298266895443984529),(1165,19647258443765338347929626),(1166,139104396075240),(1167,1139547609016713330),(1169,139104396075177),(1170,12322780866295170981919),(1171,136905574195401),(1172,14462787817083144306712),(1174,3514721),(1176,1040451924674600975),(1177,3506368),(1178,50033148305437),(1180,102814874558598),(1185,1062978718434410635),(1187,87421711769734),(1189,127008023109834),(1190,986406530055225478),(1191,1139531116141191322),(1195,4612095893826194112543),(1196,139103053766856),(1197,2031703),(1198,2031830),(1199,3416445),(1200,128105185640615),(1201,213310893555784),(1202,9335151499467107565724),(1204,1139547610090455154),(1205,3383631),(1206,309519769796236659144075239438),(1210,139104932921458),(1211,9335038907277064642675),(1212,139104395829424),(1213,1139531116678127770),(1214,355810211233259546),(1215,1121528812058190005),(1216,111225640025577860217970735),(1218,8670987641972487217325),(1223,3481969),(1227,118211392684167),(1228,1085496717980688557),(1229,9335169526510470668403),(1230,11806479192865622130720),(1232,8154442783509445722226),(1240,32340684347767820887670790),(1241,11142315338119445266446),(1242,792352958149339777467081490464),(1247,129207784136843),(1248,1139543212648317098),(1249,1139531116342493384),(1250,3481963),(1251,139104060407989),(1254,3416427),(1256,87421443301514),(1259,50582836731921),(1260,1139547609218121885),(1263,127007486189710),(1264,1017933926604423282),(1266,3449191),(1267,968390482010407111),(1270,119853948723275),(1271,562985691509030944),(1272,1139547610761887858),(1273,5903674260600472608903),(1274,16710967353),(1276,1121530463741853896),(1277,9187537018878160076914),(1278,120960977551387),(1282,60150553536432805996773516),(1283,79167991570447),(1284,95667175546895),(1285,9335020892325443477618),(1288,626472622171607639805522198643),(1290,139104597278893),(1291,11806479192865420607517),(1294,13356005721448725102666),(1295,5866753748655930482823),(1296,136905372786864),(1297,16174096433),(1299,9335137985368885264541),(1300,1139547610761625714),(1302,1040449725517127830),(1303,1842040971433844776),(1304,13892804747),(1306,1139539913509396685),(1307,1139539913509298381),(1309,1040455772025503878),(1310,481918149437284378),(1311,1657386792527921231),(1312,119859249930267),(1313,8670987639222433071242),(1315,109412398870107956040917039),(1317,1135044011469906035),(1318,1121528812595151024),(1319,13893189767),(1320,1035946125889749192),(1321,8671005662968670707912),(1322,1612416773058781282),(1323,13208413754460270772294),(1324,136904701657257),(1325,1121498023584923801),(1328,1040455772629491847),(1329,136905574195431),(1331,94904624852840169098043423),(1335,129758144356491),(1336,1058466322848080019),(1337,4464621016580431929376),(1338,716158662482206859),(1339,8670987648569691291822),(1341,1049465171377447046),(1342,616566985867709920896671506464),(1343,1837518681048088601),(1344,98416425255046),(1346,292759817054060569),(1347,136905372827879),(1348,100953386305342292135370766),(1349,409868250168680467),(1350,118211594018951),(1351,1139547610694828146),(1352,1017933926738837618),(1353,113808983547975),(1357,109412029908202684592807978),(1361,9187564032777866510481),(1364,1139534964968824946),(1365,70730646931632093518201032),(1366,1121520566459342962),(1367,1139544860908806301),(1368,9298280541963484373107),(1369,9298240006267967471818),(1370,14428987415),(1371,9187537021627811831922),(1373,1666466560019808338),(1374,198463056855046),(1375,9187564045425672831090),(1378,940872213216484013512659140680),(1381,8117553798412569755763),(1382,13208386729564038815782),(1383,76473745654661923538010226),(1384,9335174027361318961352),(1385,986399381619105906),(1386,981902930159935603),(1387,16711614581),(1388,1139543212648267957),(1389,113812943659143),(1390,968387732828217458),(1392,11806208973589042167833),(1396,9298240006267967209642),(1397,517973337956999210),(1400,1085494518957662409),(1403,1121523315976626377),(1404,132506990485703),(1405,1121520564580032626),(1406,132506721984657),(1409,1139534962686836850),(1411,626472622134709627167352127603),(1412,1121511768487010418),(1414,118210788909194),(1418,1630361895557636173),(1419,1139534963089514610),(1421,1139547609687883890),(1422,127008761258150),(1423,8338910223695174844530),(1424,127008022642823),(1426,1139547610694869106),(1429,118207768879242),(1430,14020088505352482938909),(1431,1139528917520367730),(1432,1139543211641364653),(1436,120960977158219),(1437,9335174026808475754610),(1439,139100906021032),(1440,1121525513992953970),(1441,136902151151730),(1442,11806564761258609205280),(1445,1058466323184050376),(1446,1085496717980852429),(1447,1121528812594897041),(1449,1121523315976560841),(1452,1139539913106604205),(1453,136904768495769),(1454,1121528813870399662),(1455,13893156879),(1456,136347831410803),(1457,19109254895859496708051656836041007114),(1458,1139540462862344349),(1459,1080899648723738656),(1463,106115490054304),(1464,1612416773058781222),(1477,53199119357155448965939336),(1483,1085497818096500936),(1485,9335110971468507898056),(1487,1139547611030405333),(1489,113809252556943),(1490,921139219441970303187357958226),(1491,1139547608614240440),(1494,986399382491603098),(1498,129207784562827),(1499,13872496542763753201720),(1500,1842034374364004401),(1506,129206509101195),(1510,129206509478030),(1511,1135039612953886923),(1512,9298280541963685626060),(1516,136905372827849),(1518,2150160748464547250445959834099739),(1519,2140056527769685803014),(1520,1040445326933483655),(1525,136904701190297),(1529,113812943519879),(1535,139104932528309),(1537,117658348617751),(1538,205060126621702),(1544,120410953375858),(1549,1842004685268148230),(1552,1747432393037717551),(1553,968390482010407062),(1554,1824007878944710662),(1556,1819489987075645487),(1559,1302574),(1560,113809185431598),(1565,120960977551507),(1566,1581086),(1567,990912328102273181),(1572,1040448076048335047),(1573,76473081472792229632860314),(1575,118211392708743),(1577,132506990272685),(1583,118211392749703),(1585,1040449725651321031),(1589,127008023109774),(1590,128107534688406),(1592,129207784546474),(1593,927828394320977935),(1595,8892389092256384262289),(1598,995415378779332754),(1602,1139539913509134509),(1604,1139539913509036205),(1612,124258908258418),(1613,102816350888050),(1614,968389379210018962),(1616,1085496716369961130),(1617,1058466323049701515),(1619,1378133375638200343),(1621,1121528814205984944),(1625,13355929156955920621615),(1626,1121523315976298665),(1628,116010960453811),(1630,1121524415823773900),(1631,129207314800782),(1633,136905372336297),(1635,113260301246479),(1636,16107814993),(1637,85765866643483),(1639,932356187030143111),(1641,120410617364555),(1649,1630433370859986986),(1652,6125438744705404038538038238920710),(1655,9187311814154826997899),(1660,1288061931101593622),(1661,132506990420113),(1664,222659493994568),(1666,747805852612901954708832616486),(1673,129207314800775),(1675,1751932692720738310),(1677,1139539912234213546),(1678,1085496716705767594),(1682,891425031574052344718489354278),(1683,1823983689688825871),(1685,139104396075184),(1688,4427605933442835480600),(1691,8892109854235006476430),(1692,139104060121269),(1696,113812742193227),(1700,842271545871089778),(1701,1121524412400894064),(1703,113813010628679),(1706,75264524660127115389788336),(1710,102816485367922),(1714,136905372278929),(1717,139104932503705),(1724,15089999668772650590265),(1729,136905372786872),(1735,4612104892779514535976),(1739,1121528812595151032),(1760,7084401006901038776476),(1792,1049465170840576134),(1794,279807396055062016701030105128),(1796,1067482319538479302)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574519 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2492046c08d0535 0x43465541bf8812 0xdb41938649021b 0x21ec6c18a630642) (w 0x1a3440588ac841f 0x6dc46683c88537 0xa6c19381a906ca 0x202214dc2d112f2)) (q (w 0xa6e14d81730592 0x147c20482371249 0xa9c09e80ff04fe 0x1ddc05a897d0ace) (w 0xa6c42f817305ea 0x2844fa8586846f 0x21c443988c3079e 0x28615789e50cf2))) (q (q (w 0x184c16b82d11a56 0x424111427f8d22 0x230c2b382ff1966 0x217c13a8cc710e6) (w 0x21b4433817304fe 0x27343098691046e 0x3341028579120a 0xb02111c0150342)) (q (w 0x85c5a78d4b0602 0x230c34d89ef0476 0x21ec439806f1012 0xabc4f2861310e2) (w 0x15e41e48793050e 0x38040138a04846f 0x1a6c27480710b72 0x50407f8809106a)))) (q (q (q (w 0x2d44be8567054e 0x219c164823710be 0x21ac52582810792 0x306c0d586d0804f) (w 0xadc45184910212 0x21c443d83cf064a 0x1e14380825d0f2e 0x21b4433886b05ea)) (q (w 0x24144e68223004e 0x9e0668015040a 0x3ae15f80eb0321 0x180434481831b81) (w 0x6dc4bd849b09a6 0x25641e48ad10cce 0x2c0af81f88307 0x9544e38c3b16b2))) (q (q (w 0x25640c185ff0842 0x180412a415f8af6 0x15cc3348b0d03f2 0x16c41f086850b2e) (w 0x57e2bd83a902be 0x60e51a8af70305 0x171c00d8ab51195 0x1f6c48d88cf12d6)) (q (w 0x1fb4494401b8322 0x3e41758bb90e0e 0x3e615e814103ea 0x1fc1b78b6300ed) (w 0x26d43a388cf0e72 0xa942c8868d064e 0x129c0058041012a 0x3e407f84e509d2))))) (q (q (q (q (w 0x20d40a0801b057a 0x1aa41b2839904ee 0x1cc13082c70c16 0x1d9421b885b03f2) (w 0x32d41048af712b2 0x15f443a80eb1012 0x57c0c188730cf2 0x64200dc0150342)) (q (w 0x217c159808f0c8e 0x57c0c188730036 0x19e443588751992 0x219c2be81a1002a) (w 0x71200dc0cd004e 0x10e404686310ada 0x102446584db09ae 0x285432486671596))) (q (q (w 0x2fac6b5852303f2 0x21d419c828504ce 0x1f0c3cb886b10ce 0x1f4c17a877704ba) (w 0x5400d886d055e 0x125200dc027019a 0x117c3c08a3f0afe 0xda429e8bb90bea)) (q (w 0x6a447e876d06ce 0x8bc1f983270c92 0x28d40fc83c90b7a 0x1a4428185c51912) (w 0x1ddc3e187470af2 0x135415787d305ea 0x148c42d8b9f10e2 0x9743cb887504ce)))) (q (q (q (w 0x27e42428aba8083 0x2ea03bca5100e7 0xfcc3af8d3101ce 0x230c58a82a100ee) (w 0x217c25f804110e6 0x219c43a825904ce 0x9743cb867910d6 0x9c26a82af0fa6)) (q (w 0x6c0668905139a 0x2944354041802a 0x104436886710e2 0x9c06685030036) (w 0xadc19283a68037 0x21ac433887b1992 0xbd43bb825d0f2e 0x2b203bc86d0083))) (q (q (w 0xbac1f9850f027a 0xffc43983330a02 0x148c15c87350f0e 0x4ac10d81ed106a) (w 0x185c4f783250a66 0x21d4664836d0d66 0x21ac433887b00de 0x1e5c3a385030cf2)) (q (w 0xbd43bb825d0f86 0x9c00d807709aa 0x33200dc0cd002a 0xe8a013c01b0086) (w 0xea40ec886b0776 0x9c43680150342 0x20d4193890280ef 0x102046c5470e1e)))))) (q (q (q (q (q (w 0x9c03b886d02b2 0x9e00a801b019a 0x19044b484ab0631 0x45a03bc867011a) (w 0x21ec19288a30242 0x10c436886700ee 0x9743f387970e8e 0xe5c2bb82f50eee)) (q (w 0x21ac021886d0076 0x134201dc50310e2 0x1de4358a4112fa 0x11dc2d58afd1011) (w 0x2ce2046c86b1992 0xf2c1f0892512b2 0x13a424d8c62812b 0x81c0fc40a589ca))) (q (q (w 0x20d42a2851e815b 0x331c4be881b027a 0x2c211839f10be 0x2c8405284e5094e) (w 0xbd4380886b0342 0x219c03b895d01fe 0x3ae2b384d08177 0x1fa05dc86b0176)) (q (w 0x69c47a852313fa 0x331c406824b0ef2 0x2c211839f10be 0x13a427283cb094e) (w 0x21ac0d08b21014a 0x1ddc24740f9811a 0x3e443682f509ce 0x234435807701fe)))) (q (q (q (w 0x1de43580eb0176 0x1da02fc05f10dd 0x199c355408d853a 0x219c41a814100b2) (w 0x29da05dc39f00f6 0x133c2b680bb073e 0x14441a881b09b2 0xcfc02f86890c92)) (q (w 0x115c2be81a1013a 0x21b417a870110ce 0x23419e807707ca 0x14619f8050813b) (w 0x27412988350672 0xbd4380808d067a 0x1dc43383e510da 0x1442d98b5a813b))) (q (q (w 0x1c04433881b106a 0x1a22028c08d05ea 0x24c402840bb8cbe 0x274046833f0176) (w 0x684601805180ee 0x21ec1ca8b6e81d7 0x219c0e0895703ca 0x1c3c43d40f990de)) (q (w 0xcfc075886f12ae 0x2740d0886d1806 0x1dc1f2808d10ce 0x21b4028833880ef) (w 0x21ec291812e80a3 0x219c4ab860f0636 0x274028886f10da 0x1e6c4374051811a))))) (q (q (q (q (w 0x219c03b80510086 0x2a0464c4051813a 0x1fa4475407780aa 0x61c418408d9562) (w 0x27601980bf1716 0x21ea028c03900a1 0x21cc43a869f0a9a 0x151c5b240bf9186)) (q (w 0x1e4201846881d7 0x206c4ac854300f6 0x20240758835025a 0x173c42785e30812) (w 0x21c4461887515d6 0x1c9417a8701047e 0x2fc17189cd0506 0x1e600481a100a2))) (q (q (w 0x300c03d83bd0595 0x4b467c881b01fe 0x202407581e9106a 0x173c42785e30812) (w 0x21c4461887515d6 0x1c9417a8701047e 0x2fc17189cd0506 0x1e400481a100a2)) (q (w 0x3ac41a407990e6 0x331c575881b0bc6 0x1e411f81a110e2 0x21cc05f82f50e02) (w 0x1b3c3a0407980a2 0x21c06882eb06fe 0x299c51e88b30116 0x61457581770f36)))) (q (q (q (w 0x21c40e0886f1482 0x1b6411f81a10756 0x1e402880390506 0x14405f86910072) (w 0x2e8c667407990e6 0x14845d684ab0016 0x27460141178012 0x4f40b084390136)) (q (w 0x26e0d081e7022e 0xa9c04d8ccb00b1 0x291c2e6822b0812 0x21b4020887b0bca) (w 0xb8c4e6807901ca 0x21d4427880910e2 0x1c9442f8873047e 0x10602885770506))) (q (q (w 0x19044b484ab05f5 0x1041c784f110f2 0x217c03c80e510da 0x147a020c0510aee) (w 0x1662a380eb19c6 0x28f2020c0390081 0x6143cd884d0832 0x21cc520886f0342)) (q (w 0xe4020885f00f2 0x1bcc24281888083 0xd3c1a684090c6e 0x21c44618461143a) (w 0xe7c0204079827a 0x331c54482668083 0x4f45208a7710d6 0x27e204dc85f0342))))))) (q (q (q (q (q (q (w 0xcdc2728b9f0cea 0x2a2c368409d878a 0x21e427d875f0ece 0x21b413184b7013a) (w 0x29dc437863b0096 0x1ec0458087179a 0x10e403f886b01fe 0x1ddc3c7809b12fa)) (q (w 0x97417a87970e02 0x14442f85c50af2 0x45c162409b90ea 0xe5c2b3409d884e) (w 0x9743cb809d10d6 0x4f40a08a41106a 0x39603d846a813b 0xbd4213870100fe))) (q (q (w 0x98a061c0c310d6 0x21ec5e683950a92 0x20cc024886b00f6 0x21bc42f897d0382) (w 0x217c04e80c301d7 0x45e020839f0136 0x148c43d812f12b9 0x21b40e0860f12ae)) (q (w 0x274061886f022e 0x1041cf885f0136 0x10404d809d0872 0x10601c839f10be) (w 0x26cc56689151411 0x2074085409b90be 0x1dbc20a85671146 0x53c0a581471836)))) (q (q (q (w 0x8fc4388aeb087a 0x33ec02b409d80a2 0x1c9404d81ff013a 0xa0c31a85e313ca) (w 0x8fc4618aeb055e 0x15e028887110be 0xc1c34b85371145 0xaac0eb83710aa2)) (q (w 0x282420f89b30aca 0x52c438885f1012 0xbd4380825d0fce 0x154204dc2830e4a) (w 0xb0c0f7837305e6 0x1b3c0fe87270e5e 0x42420f89b31a2e 0x52c43883ab0346))) (q (q (w 0x1c94021886d028e 0x273402c887b0506 0x50441a805105c6 0x276520823f027a) (w 0x359469b8b4303f1 0x274122895d00f6 0x21ec04d80b103ce 0x21b417189cd00b2)) (q (w 0x50452088350086 0x8fc0288613027a 0x1fa02cc05710be 0x1c0406883050822) (w 0xbd44268a3d0872 0xe7c42f805700b2 0x7e202bc04110e6 0x235401b897f080e))))) (q (q (q (q (w 0x8441d0889f03ce 0x1440d08cbf18e6 0x91403d886d0ace 0x5c0df85d8806f) (w 0x17410a8c1b0bc6 0x21b42b288a280b3 0xbfc02c8879024e 0x29dc4358cc70ace)) (q (w 0x68409e814b1482 0x21ec12e87e70f2e 0x1ddc380857904ea 0x217c15787d305ea) (w 0x21bc415846a80b3 0x21ac03d8a770137 0x1e3c02c897d00fe 0x9d417a887b0e02))) (q (q (w 0x21e202cc85f0af2 0x13c431c8bad124e 0xe5c53b83d1084e 0x20d4021886d006e) (w 0x4f40a0814f1482 0x1041cf805910be 0x3aa01bc05700a2 0x1041cf80590086)) (q (w 0x27601b805700a2 0x20243ad82df0f6d 0x300c061827d01f2 0x21b417a84390e02) (w 0x217c02c8037013a 0x1440d08057073e 0x16dc5cb40378082 0xde01c80368083)))) (q (q (q (w 0x22403f804f0ee1 0xde01b886680a3 0xf241ed81151845 0x16632580f280af) (w 0xbac187850706ad 0x8ca044c2830db2 0x2240f887b302a6 0x2bac2e785e90826)) (q (w 0x7f417189cd1186 0x2572044c87103fe 0xdc61e409d84f6 0x2c61f28828806f) (w 0x1a5a061c53b1659 0x1f9c29d837515ae 0x32e432040eb84ba 0x334c31a40f992d2))) (q (q (w 0xabc3e98637090a 0x45e151885e822b 0x832090c98510bd 0x236442f4127850e) (w 0x4b61438abe8257 0x290a097c28716b9 0xa1c51d4141850e 0x52e1438516828f)) (q (w 0x28420a9c29910bd 0xa1c53b415f850e 0x5de143827482c3 0x217a0c1c25f10bd) (w 0xf9c42f402d805a 0x626530885e830f 0x217a035c28700d5 0xa1c19d419198a6)))))) (q (q (q (q (q (w 0x68e5f0885e8343 0x29ea0d3c20f10bd 0x2e9a010c0c70042 0x13cc20540c78b62) (w 0x6de39d80568357 0x6fe59d88770c55 0x109c65f81170bc1 0x28dc5cf83c915aa)) (q (w 0x242c00541c58af2 0x268416a8add19de 0x17443dd870f0c56 0x1b451489010c02) (w 0xc9c38741d78a6a 0x75c1b281a903b3 0x2e7c1e441d7951e 0x76441e41e595aa))) (q (q (w 0x78609e81e083cf 0x1af20e3c1c7062d 0x9743f387470a52 0x7be35a805683d3) (w 0x17ec20e81530c4d 0x82c5258a5282a7 0x6462fe819083eb 0x126c0058a7109c9)) (q (w 0x93a0c3c009030e 0x17842ed84090bc6 0xa7c1e28a4c840b 0x81e0e98cbf14a6) (w 0x7e2104c0bb1b2d 0x21dc10483410322 0x1d1403d817a8323 0x292c14083c8841b)))) (q (q (q (w 0x17e45ec8ad0841f 0x10431442118f26 0x8440e740418c4e 0x31e063868c839f) (w 0x2ffa108c2b30c35 0x2ac428c42159a72 0x14a453e42238fd2 0x360c5f58a5a845f)) (q (w 0x8de01b88688467 0x18e18b806313f5 0x2cc3d181210791 0x60c005807700c2) (w 0x2d4c12181650312 0xf1403a40618aea 0x1d44f384e080eb 0xf0c20d89c280ef))) (q (q (w 0x242c5f9407780ee 0x4864bb87648167 0x5962f2837907f5 0x6264ac894f0ec9) (w 0x8fe35884c10cad 0x178c496851513e1 0x93e35f85d50e9e 0x28a429185e30aa5)) (q (w 0x93e12783651636 0x200206dc0db02e1 0x8604f86290042 0x154465982e7003d) (w 0x1a9c35183650bc6 0x3e4189870e803f 0x1f40ed417192d2 0x2f4203ec28311ea))))) (q (q (q (q (w 0x5442441db8fc6 0x14a430b4253806e 0x219c43a887b10de 0x94a12ac03710d2) (w 0x4ac404425f985e 0x109c2ec85e30c8a 0x12c436412b90ea 0x21bc21c807f038a)) (q (w 0x1f0c0958a4104aa 0x241c12e87010f1e 0xdc43488671092 0x17142bc825f08ae) (w 0x6d44b1404b985e 0x1c7c0848d17162a 0x1ec618824500fe 0xb644a680768213))) (q (q (w 0x185415d40778012 0xf2c53d85870d1a 0x172423682af13ca 0xb8c4e6846b0812) (w 0xf241f980b30212 0x2e7c03b886d12ee 0x21d4433803710d2 0x24b438088c310e6)) (q (w 0xb8c4e6887105ea 0x2e9203bc25f0096 0x41c2928561180a 0xabc3e9860f091a) (w 0x1cc27240b38f36 0x3fc059886d15aa 0x61443780110f36 0x219c33c869100ee)))) (q (q (q (w 0xbd43c788c310e6 0x97c15787d310e2 0x802008c8490096 0x1bc1b68079042e) (w 0x2124008887b04aa 0x21cc43a803710d2 0x21c412e87e71186 0xabc3e989e510ce)) (q (w 0x30bc02582e3139a 0x7040df80648023 0x21a40eb8cbf10de 0x15dc4248867006e) (w 0x12e12f801102e2 0x36a032c05505a9 0x1ce618880903b2 0x21a412f80110096))) (q (q (w 0x952025c875006e 0x19e4191804b197e 0x12c43d801104be 0x7244044011806e) (w 0x12c43d80111862 0x21a443388751092 0x8b2008cc2f006e 0x1e7c41a87510a8e)) (q (w 0x202438f82bf0ffa 0x148c65f807b1862 0x21d421381a3012e 0x1de4ac81208097) (w 0x185c0f6817d0d05 0x1dc43d836d13de 0x21cc5a9825d0e8e 0xf9443a804b0af6)))))))) (q (q (q (q (q (q (q (w 0x219c42483e500be 0x97c22b803710d2 0x12e61780110afa 0x1d202fcb2500c1) (w 0x3a40054061878e 0x18423683e91896 0x3c443740618012 0x219c635886d00c2)) (q (w 0x21d401b886900e6 0x97c008804b00be 0x184191887a80c3 0x12c02f80370cf2) (w 0xe4064825f0022 0x317c1c084e48023 0x61c437817b01fe 0x50c11a82048097))) (q (q (w 0x21bc520848d0a52 0xdb4025886d03ea 0x60c434886710f6 0x5cc52583c90af2) (w 0xdc00a815308ae 0x1f1c2f0404b8022 0x12c03d811712da 0x5cc43d836d0af2)) (q (w 0x44424801508ae 0x12e01b886910ce 0x21bc0c88c030419 0x21a402581ef040e) (w 0x54c0b9887b10ce 0xdc424801508ae 0x69a025cc2f0022 0x4422b805f82e6)))) (q (q (q (w 0x12c433803710d2 0x18600a80c88097 0x1daa025c0370096 0xd442f5841505d6) (w 0x1ce11d8aeb0b9e 0x1cc1a78ad70c65 0xc0c193821b029e 0x1f4c4e6821906da)) (q (w 0x1d1c43d806f0db2 0xa0c15782e300fa 0x21a4461825d02e6 0x54438887310ce) (w 0x10c0ed4073806e 0xc0c09e8a4113c2 0x2024039817110f6 0x4422b8015005a))) (q (q (w 0x21cc433803710d2 0xb6064804b0aee 0x4422b805f00c1 0xb4433803710d2) (w 0x1f0c05740118072 0xb65b3883d04ba 0x21d443c88710b26 0xdc43488670072)) (q (w 0x14a025c5c50022 0x1f0c10886d30bce 0x16740fe836706d2 0x2d9c15985ad04ba) (w 0x1a7c43c887110e6 0x21a4433803910ea 0x12e0258011006e 0x77440484c30f19))))) (q (q (q (q (w 0x21a44a381b903be 0x9b449a4053806e 0x1b5c3b6852b028a 0x1d1c17a86f706d6) (w 0x13ac029405f84ba 0xdc434805f106a 0x32fc437801110ce 0x78440f406184a6)) (q (w 0xdac1eb8a3d168a 0xdc4348053106a 0x9743a3887910ce 0x18443984eb0022) (w 0x8f43d9405384a6 0xda40658293052a 0x2d1400582b106ce 0x1ec04f80a31012))) (q (q (w 0xa0c3a3872500a6 0xdc434825304ba 0x14e008887110ce 0x20240d8818d10f5) (w 0x184627895c80c3 0x18656d825d0e8e 0x21cc5278ce30b81 0x273456d80610d3e)) (q (w 0x21a443382e300a6 0x94c0258011006e 0xd9c0c5404b8072 0xa0c376883d0e4a) (w 0xa7402540538566 0x4401b86d48097 0x12c0f3801080c3 0x2f7c3eb84c680e7)))) (q (q (q (w 0x1d604580871a4e 0x11f423c895f1589 0x1de30d86930f8a 0x1e63f388071589) (w 0x14d203ec30902c9 0x2f3c235409798fa 0x2f3c072871c813f 0x28e2d58a21054e)) (q (w 0xfa059c36d0179 0x102442a834d02a2 0x7944368bc50282 0x28dc3c7836706d2) (w 0xacc12a82f50b32 0x21a443a887110de 0x184433804b006e 0xfe2bc801102c2))) (q (q (w 0x224204846510dd 0x13742d68635106a 0x2fc34f88730566 0xdc43488751186) (w 0x219c01f801100c2 0x1ce0398874807f 0x219c43a859310f5 0x4411b80730113)) (q (w 0x29c4cb403f807e 0x1a344ec8cbc80e7 0xc9c1b288351a36 0x20f437686d7046a) (w 0x12c2be808900a6 0x21a443a82b310ce 0x22601f8011006e 0x219c43a869f00a5)))))) (q (q (q (q (q (w 0xfc2be803710d2 0x12a01fc0110112 0x30c41a40538416 0x189c01085e303be) (w 0x1f9c15382b11012 0x21ba010c25d13de 0x21ec096822f011a 0x29e0f4886e8113)) (q (w 0x21a4025857902c2 0x2f60088867006e 0x8405e81d303dd 0x44029887b0112) (w 0xdc434804b00c2 0x24053408990ce 0x4a405340bd90f6 0x21ec03980bd0016))) (q (q (w 0x1cc051802080e7 0x1a7c029887b06da 0xdc43488670112 0x12c01f80610022) (w 0x6c42440118072 0x6e008803710d2 0x5406680270075 0x4401b88691092)) (q (w 0x12fc29e40158036 0x8661780148037 0xacc41e89f507e1 0x846648a7310f2) (w 0x21d401b88690022 0x332453988788043 0x8601c8020804f 0xdb43508d011851)))) (q (q (q (w 0xffa01dc9ef11ee 0xfe4f7899d0552 0xa2427687ad0b15 0xe400a404b864a) (w 0x5d2029cc2f002b 0x1db436b80618656 0x10244378465106a 0x32cc2e78a9b087a)) (q (w 0x57c46188730d3e 0x271427d803b10f6 0x9741c187470fce 0x219c435887110f2) (w 0x15e4010803710d2 0x1ce00a80530022 0x207a044c1130149 0x22441a84c302f2))) (q (q (w 0x21ec4cd895d000a 0x1d1c3f384fb0076 0x21a4433887904ba 0x1cc00a8021006e) (w 0x13ec00d408980a6 0xbfc4f781d10a96 0x21415884770e8e 0x21ac43c880904ba)) (q (w 0x4401b886910ce 0x6e02985030112 0x11dc1b283eb0a11 0x144048b45010a) (w 0x13ec01d887b12ba 0x1d1c3f38775106a 0x21bc12e838300be 0x21a4433886b10f2))))) (q (q (q (q (w 0x1cc00a8011006e 0xe400d80530042 0x21423b87f68037 0x14089880909d2) (w 0xee008886b10da 0x246405b854106f9 0x274407a818f0266 0x1502039c1dd0016)) (q (w 0x1e540cc88231496 0x1cc0498a7500d2 0x251c0ee801b0042 0x73c0504073802a) (w 0x1cc43781e910f6 0x184c01d85591012 0x219c01b88690072 0x21c42bc80150042))) (q (q (w 0x6c1c189c50eea 0x1ce029801110d6 0x173c21e81750b31 0x21cc34f8cb30106) (w 0xfc43d81771186 0x1cc40f8a8515c2 0xe0c3a38797138a 0x19e4309857904ba)) (q (w 0x219c01b88690072 0x4443580210036 0x2fac474403f80a6 0x846c18a63063e) (w 0x16ac6c1813100e7 0x8400d8037007e 0x27cc0c080c0807f 0x77404c8033143e)))) (q (q (q (w 0xea019c0150222 0x17e4354403b82d6 0x148c2ac8d8301ba 0xc241b2836910f6) (w 0x139c3928775064e 0xe0c3c6859913de 0xac423b803b0506 0x21a401c80331012)) (q (w 0x6c00a8867006e 0x14c008886b0042 0x11dc1144033807e 0x13a440483cb010a) (w 0x21ac43680050232 0xcc40f84f30022 0xce0298015007e 0x230c43981cd0c61))) (q (q (w 0x19242db887b02ee 0x21bc344868d01d6 0x27142bc802100be 0xc9c15787d30706) (w 0xcc41a836b0352 0x14c01c801b10ce 0x21ea01dc03710d2 0x188446f8227021a)) (q (w 0x298c193864900e6 0x219c41a836b1b06 0x842d5803710d2 0xe401d80330036) (w 0xa5427f80308037 0x1aec23b80fd06ce 0x20245a280850562 0x974373874710f2))))))) (q (q (q (q (q (q (w 0x2572018c2830e4a 0xdc4348031000a 0x54008886b10ce 0x6c0dd400580a6) (w 0x21a402f886e8063 0xc4019c867006e 0x1601c8005106a 0x2cc49687a90095)) (q (w 0x24cc1c183cf13de 0x754438887b00de 0xdc4348613025a 0x44435803910ce) (w 0x14617804310da 0xc601080150036 0x21ec3218547003d 0xe41c180b3138a))) (q (q (w 0x30bc01888730d3e 0x21a400d8005002a 0x247200fc867006e 0x17e410a8b3b1a96) (w 0x21a430981e910f6 0x8401c8867006e 0x8643780050036 0x25a4514831501f1)) (q (w 0x18d443d85e30ada 0x6c00281e908b6 0xe4433803710d2 0x444358873081a) (w 0x21bc02980210d3e 0x7cc36b4005803e 0x30bc34f836b0506 0x21a400d80150062)))) (q (q (q (w 0x20d401c8867006e 0xe40194011800a 0x1600288350022 0x12008c0970c81) (w 0xe740024015868e 0x1200fc8690037 0x118443840218be2 0x12018c87510f6)) (q (w 0xe1400240339aba 0xee1288004806f 0x1201fc2570009 0x5bc002404b9a92) (w 0x17e0b6800480a7 0x12037c1670009 0xd8c002407386b6 0x2161c580048107))) (q (q (w 0xbc2044c0150491 0xe940024093802a 0x2661ae8004812f 0x12050c3610009) (w 0x326c00240a386b2 0x2ce1c48004814f 0x1205bc3870009 0x2bec00240bd95a6)) (q (w 0x3061128004817f 0x12061c015194d 0x5468240c99946 0x36e5848004819b) (w 0x1206ecb170009 0x540ab40e58c06 0x3ae59f800481d3 0x12078cc770009))))) (q (q (q (q (w 0x30fc00240f99272 0x4263fd800481fb 0x12086cc850009 0xbe400241119332) (w 0x45e55780048227 0x1208cc01517bd 0x5413441219662 0x4ae09a80048253)) (q (w 0x2e2002c2fd0009 0x5403a40b9802a 0x34406982ce802b 0x1cc2898b1a80eb) (w 0x21ec5b0863080e7 0xc443940d19186 0x21bc09c887a8063 0x11d40d640d39992))) (q (q (w 0x9743cb828311ea 0x11b2096c2f50eee 0x15bc04fc09f14aa 0x25a403986408263) (w 0x4d611885be80e7 0x10e20a0c65f13f1 0xbd4380807f001e 0x17c029800a801f)) (q (w 0x21ec16e886a80a7 0x35e06b88688287 0xb443841458042 0x53e434802d90f2) (w 0x8400d85c50d22 0x54e01c815190ea 0x2c1a015c3650055 0x56c015867104f2)))) (q (q (q (w 0xae00d802102a6 0x5162bc82430289 0x1dbc693850b0499 0x1b4c0f880870c96) (w 0xddc149887910de 0x2d9c01682b306f2 0x21d41c1872110d2 0xe442480d708ae)) (q (w 0xec0fc8213028a 0x8d400d80210b8a 0xae01582350062 0x7c4016c21f0421) (w 0x19c406bc2610bc6 0x21c06586cf160e 0xc2402380050116 0x21a45b3883d06ca))) (q (q (w 0x212443a825d0f86 0xac00d802102a2 0x35c57441458072 0xb44d840d78bb6) (w 0x21cc018887b0bca 0x22c0658d2701ae 0xd941848265000a 0x21a45b3883d0566)) (q (w 0x97414188490f86 0xac00d80210af2 0xae01c8875028a 0xa3c00280cb19d1) (w 0x124400a402d846a 0x1f0c108822b0b06 0x1c8414882b304ba 0x41c0c940d78706)))))) (q (q (q (q (q (w 0x35c13881f10f66 0xc241c187210522 0x99404386ed107a 0x84c01682b30506) (w 0x79443781f910da 0x21ac51b8cbf021a 0x99403d808b10e2 0xac33c8579016a)) (q (w 0x1e1438082830d22 0x6c48287d11266 0xc241b283830e42 0x7c15986ed107a) (w 0x452016c8490042 0x10e4437823501aa 0x32c03a80e1000a 0x9944618873002a))) (q (q (w 0xa0c348802b0cf2 0xd9400d89050fa2 0xacc376883d0612 0x21240168021003e) (w 0x4ec0d2400590ea 0x14a423e84790812 0x2f344378ab30272 0x22c0438cc70486)) (q (w 0x21ec434804700f6 0x2124499878f0af2 0x1ec5498cc6802b 0x11c50e828f097a) (w 0x21a4461803110e6 0x24144e6887110f6 0x1443a80151092 0x1601c801b0042)))) (q (q (q (w 0x142bc81111211 0x166403083b2802b 0x178c21e867106ca 0x1d1c3488aeb0c6a) (w 0xa24132402b84ba 0x288c2c4402d851e 0x1ea44618283005a 0x21aa030c8710706)) (q (w 0x18405a826516be 0xac016858d0796 0x21c4461887910e6 0x841c187a90506) (w 0x5443488490057 0x2d200ac0050036 0x5cc4348045808a 0x223a030c0211092))) (q (q (w 0x2bac31a81ff087a 0x32e1c18721052e 0x12f469283d31579 0xab415480cb0512) (w 0x23c05a80cf0026 0x21cc0b9897d0ace 0x1a4430988711186 0x21241c187a90cf2)) (q (w 0x6c00a806110d2 0x21aa00ac0050042 0x13c437892507a2 0x7fc3d98585184a) (w 0xa5c026808880c3 0x18cc2428061009b 0x1c44395809308e6 0x33c1548c291842))))) (q (q (q (q (w 0x1714122807f04ca 0x1ddc380828310d2 0x1f4c1c1872105ea 0x10245454061855e) (w 0x58c65f886f08d6 0x18403d808b198e 0x2d8412e874711ee 0x212443d886910f2)) (q (w 0x54010801b10e2 0x1a0422284ba811f 0x36408c83050a1a 0x7fc00b84bc8127) (w 0x91403f80130126 0x18cc3f382f50e02 0x1ea40d982af0fa6 0x331a049c25d0706))) (q (q (w 0x21cc049807b0ed2 0x21ec461887916c2 0x1f4c438884901a2 0x14010808f055e) (w 0x3594404408f802a 0x7e400d88690102 0x7a065c8490222 0x18cc06183050766)) (q (w 0x1d1c13087b30c9e 0x1cb415787d304ba 0x21a2001c1ff0006 0x330c00d82a704ca) (w 0x8742d440d583f2 0x47c14a801707ee 0xc06a40d7897a 0x1fc03a801301ae)))) (q (q (q (w 0x21ec33c8613048a 0x1c8417a87010506 0x21c415787d30706 0x331a001c8731186) (w 0xc06ac07b0262 0xe0c3d480cb10e6 0x5404788711092 0xe400285790042)) (q (w 0x160fb8ae88007 0x178c347859b0c35 0x2bc43c82150cd2 0x1eca00ac3270d22) (w 0x8d420482911516 0x21ec0028ab306f2 0x32fc5e6886f002a 0x23fc03d8087198e))) (q (q (w 0x21a415986ed008e 0x21c442488750036 0xc18085790b8a 0x1c8412e87c30e8e) (w 0x18d2002c0210706 0x295c14783cb1a82 0x1ec1c187a90886 0x10246a784bc811f)) (q (w 0x21ec0188a1d005a 0x331c04788790f6a 0x1bb4023836500f6 0x230c439801b10d2) (w 0x14438884910ea 0x841c18283138a 0x1c8414940058006 0x2dc45af40cb8706))))))))) (q (q (q (q (q (q (q (w 0x1c6406640d98c52 0x5fc5458c250f66 0x21bc23585290812 0x21c6638379197e) (w 0x9942cc807b0116 0x1714180801b10d2 0xbd43c782831092 0x21ec01083830e42)) (q (w 0x29341e28108822b 0x83c170886c8213 0x20d43c9810910d6 0x309409f804f10de) (w 0x15e401081ff0f66 0x1fc067804d10e2 0xbd438085c5048a 0x13601083830e42))) (q (q (w 0x134663828d01b1 0x30a461082a90e22 0x454153801b10d2 0x212400280030602) (w 0x8443883830f52 0x16465f886e809b 0x6c030807b198e 0x21242e286130602)) (q (w 0x21ec5b088790042 0x21c40028003009a 0x331c57c846c809b 0xa9c149818d00f6) (w 0x17e46958235042a 0xe0c390804d1382 0x1400185790042 0x8e403a87b2809b)))) (q (q (q (w 0x32c14a82450482 0xabc3e983830e42 0xe0c3d480d4809f 0xaa43d9406190e6) (w 0x19e400d80d710d2 0x24a065c6130602 0x32c43c80d116c2 0x1fc02780750026)) (q (w 0xc0443d8061048a 0xe0c39082f50e02 0x212443882af0fa6 0x12f2030c8731186) (w 0x10241e585cf005a 0x331c434846b08da 0xc04027801b00f6 0x21c41c189c50506))) (q (q (w 0xb643988c31092 0x1b3c3d980170b19 0x91403f80750026 0xe0c3d482f50e02) (w 0x1632009c2af0fa6 0x4c146828b05b6 0x6c43482a91852 0x21cc0308691005a)) (q (w 0x1ea443888491186 0x84002804d0706 0x331a001c0030602 0x16010807b197e) (w 0x26a001c0390005 0x1e3c03f807b197e 0x25f4499886b0e02 0x4f4010884910f6))))) (q (q (q (q (w 0x2702009c01b0006 0x2a016c5790142 0x28dc0f2805f132e 0x1cda026c579137e) (w 0x84c4368107020a 0x5443c81f9009a 0x20f43768309015e 0x21c00d88690566)) (q (w 0x1f0c03f810d00f6 0x10e4007886b0e02 0x15e44be82f504ba 0x212434885c5027a) (w 0xb443a802110e2 0x131a007c0030026 0x1bb40618309011e 0x1f4c12e874711fe))) (q (q (w 0xf7c0294013855e 0x11ac01b84350de2 0xac518847f08da 0x21a400988750156) (w 0x21ac43988711186 0x1f5c397807b12fa 0x1f4c21c80751a4e 0xc09e807f055e)) (q (w 0x3c010828311ea 0x4e00d86911092 0xa3c2048d4f0b19 0x279443a8031143a) (w 0x230c17189cd055e 0x21ec03d887310e2 0x21ac03d8013013e 0x2124438897d00fe)))) (q (q (q (w 0xabc47a89e51186 0xc007813d0506 0x940a540038042 0x27b4492400f98d6) (w 0x8427483cb012a 0x4e12280ff0406 0x4f400982f710d5 0x24cc380877700fe)) (q (w 0xc097801b10f2 0x8443988490af6 0x84023801e8027 0x4c012c875002b) (w 0x4bc4ae40139092 0x331c1f2802b8af6 0xb601080030026 0x11ac30584490d51))) (q (q (w 0x1ed433381f90792 0x256c5a98a590d12 0x20f4376832706ca 0x21b4434802d10ea) (w 0x1ec66383e50036 0xc010857b0026 0x21d42fc8a868027 0x4c0108cc7002a)) (q (w 0x2e9a00ac0031092 0x1ec1938bcd13be 0x21d4159804711fa 0x212401080150156) (w 0xc009801b10d2 0x331c0228024802b 0x21a4424802110d6 0x2572009c0130036)))))) (q (q (q (q (q (w 0xc00983e5002a 0x5601f89428027 0x1acc096805101d1 0xb617a87770e02) (w 0xec1d784091941 0xc6119856d0c92 0x102429180fd1069 0x1de43b882670a76)) (q (w 0x54005403f8f3e 0x2c8405284a70bf6 0x3554111401589ca 0xa9c00a895d068a) (w 0x21ac2b380b501fe 0x202200ac01f0042 0x3c411940458102 0x207c41a88791012))) (q (q (w 0x3b43ce805913ae 0x21ec29486130b8a 0x9400a886f10d6 0x1ddc00b880c802b) (w 0x1fc06782f5005a 0x332401f88f502d2 0x5e43a802110d6 0x21b4664824b0d39)) (q (w 0x21d400b886f0286 0x5e00a886b10f6 0x1d4405a88f70245 0x17400f80258506) (w 0xbd4496884910f2 0x21ec435857b025e 0x846638015002e 0x5600988490006)))) (q (q (q (w 0x6c4348005008d 0x692002c0211092 0x11e442984ed17ba 0x4e4294848d07f2) (w 0x115c424800510de 0xf9443682f50f1e 0x4c43d8003002a 0x13c403e40058b8a)) (q (w 0x1d4415988ff0dda 0x7c12e87c30506 0xf9443688750afa 0x21d4002887310f6) (w 0xc00a80130042 0xf94046895c800b 0x298c018881e802f 0x123443c81ab025e))) (q (q (w 0x5c437852909e2 0xf94436887b0042 0x541f280050056 0xe01080030026) (w 0x5343688a7f0215 0x1f0c03e4005819e 0x4e12e883d0dda 0xa5a00ac0370f69)) (q (w 0x22c0b140178112 0x1ecc3888016803f 0x1c9413282a91842 0xe01c8002802f) (w 0xae01d80b70105 0x652001c0970005 0x21d2016c53b06f6 0x18f40414031907a))))) (q (q (q (q (w 0x1a9401980db0ba6 0x70c29a80eb0686 0xde54786430e1e 0x456c81211211) (w 0x2d2a000c0030032 0x29640d089fb0b62 0x8412c88748033 0xfe434884910d6)) (q (w 0xc40f804305d9 0x1061538040808f 0x212c424804710d5 0x21242b38020808f) (w 0x212c0238c0310d6 0x9e0138874808f 0xf84578863909c1 0x2372026c117144e))) (q (q (w 0x18440fc83c30b66 0xee2ba80bf0076 0x192023c097008d 0x13e001802100d6) (w 0xc0278763123d 0x1465db80b0809f 0xf2435183db1c11 0x25940518d1b0a9e)) (q (w 0x1b443c80510c92 0x2682029c003165e 0x175c14986a900f6 0x21404182350ba6) (w 0xc036802100a6 0x1924028887880b3 0x2122028c0030a5e 0x4f407c8c4f001a)))) (q (q (q (w 0x21d4028805300b2 0x46a006c04f0042 0x29c31f84e50046 0x204c10840238006) (w 0x12c2f18c4f0c8a 0x2640118bb50bb6 0x1d1c47088cf001a 0x263c035874b0fbe)) (q (w 0xacc027839b0e9a 0x21a4010800310ea 0x36023804f0986 0x8e0068003006d) (w 0xf7458e80ad028d 0x2c0c3fa810d1736 0xde00180210aea 0x12c0fc83e900cd))) (q (q (w 0xdc06e8bb5021a 0x209201bc0030aea 0x31b2006c00d0046 0x170448e809100aa) (w 0x8e01b820b0bf2 0x34011820b1049 0xf94023400d808e 0x11c0328640809f)) (q (w 0xc006804f0aee 0x8441e886880a3 0x14643a80510986 0x2a440548a8d0095) (w 0x2ac13780091822 0x14402785770226 0x3600680470006 0x34027c33910d9))))))) (q (q (q (q (q (q (w 0x6ac40f400d9096 0x344c0054051808e 0x14e2138009017a 0x17e02380598006) (w 0xc60881131939 0x167c680823e80c3 0x28bc10881f10fb2 0x1bb43e1832906f2)) (q (w 0x179412e8031150a 0x21d4438887310f6 0x8402f8869103e 0x14433c800d0006) (w 0x7ec03081da80bf 0xc02f80590aee 0x17e028800d008e 0xca41bc87b319d1))) (q (q (w 0x384392808b010e 0x914542883d0dda 0x21c4437887b0506 0x18601082b3103e) (w 0x19e24e87630615 0x1b603d8bcd04c6 0x1b203ac003048e 0x49440f406d8006)) (q (w 0x21240108061107a 0x144006886910ea 0x2ab4551406180be 0x88203dc003017e) (w 0x12dc3ec85290cae 0xab40208377145e 0x19e401080750766 0x257c2e280030c26)))) (q (q (q (w 0x233c3cb87470df6 0x327200ec06d003a 0x34741e4880b15ba 0x744108327046a) (w 0x19c020806d0042 0xde4337401d8006 0xa4c09480890a52 0x30943a3871911c2)) (q (w 0x1fc407d83b7029a 0x74081812504ca 0x842e2806d0082 0x21bc40f887b00ce) (w 0x184434800d00be 0x1ea00ec003008e 0x28bc3f640479aca 0x1b63568695065a))) (q (q (w 0x1d60a680e70fd9 0x1c14184832d1361 0x40403a87f901f6 0x281c158806d0206) (w 0x2f4421b80471012 0x21bc00e857710e6 0x34010887b103e 0x19c434806100be)) (q (w 0x13c424800300a2 0x51c3fa8c48801b 0x7600180210096 0x3bc3f9803312c1) (w 0x7400383e9163e 0xe40068390800f 0x62006c01b012e 0xc2ba802103f6))))) (q (q (q (q (w 0xa4064804a8033 0xc2ba8c111522 0x28a200cc01912ba 0x70c31580eb0c02) (w 0x76006800310ee 0x502019c00301c5 0x101409a404b878a 0x1462a2812a809f)) (q (w 0xfe0018053007d 0xc9c0e387a5142d 0x14e00180bb0cbe 0x2d202fcb4f02b9) (w 0x10601080530082 0x2d0440484770379 0xd040fc802b01e2 0x20d403780510412))) (q (q (w 0x21ec66383cf0082 0x2124434886b10e2 0x164019886d10ee 0xc010801d007e) (w 0x257200cc019001a 0x27ea00cc0190066 0x2fac1e4800b084a 0x3455b80290226)) (q (w 0x682014c0030aea 0xec52c8c71197a 0xc5c32f80290042 0xa60018b250aea) (w 0xa45a98beb00c5 0xc00c800d0aea 0x7400c80d28053 0x20d43b0800a8057)))) (q (q (q (w 0xdec5278a6f1012 0x1dc39e84810bc6 0x21a429482b30d26 0x19e400c887b10de) (w 0x192443a801d0042 0x13c2cd83c313f2 0x3940fc83410d1a 0x12c02b841d10ee)) (q (w 0xa4006802b0006 0x1c840fe80cc8057 0xe0c38d8a2f06f2 0xacc23c88a30b32) (w 0x21d443d88710272 0x21b401085c510de 0xa400e802b10d2 0x1ac013401d8032))) (q (q (w 0x21a44ae80030042 0x17140a74027803a 0x1a4400e80270042 0x11e46bc875e804f) (w 0x13ec27b883d0dda 0x21bc43d88790272 0x21d4013802110d2 0x3aa00ec019003a)) (q (w 0x17e40018a291246 0xc01b8196804f 0xa4000895c8053 0x8c4ae4001804e) (w 0x7400c8001004e 0x21dc45783cc8003 0x3401080811012 0x2124001801d10d2)))))) (q (q (q (q (q (w 0x19ec156826a8047 0x3cc05a82ff0cfa 0x21ac663887b0272 0x84434886f10f2) (w 0x7430980190b8a 0x1a013c0230002 0x9c0078b4d176a 0xc01085750222)) (q (w 0x172003c01d0032 0x21ec4998025125a 0x5a007c87910d6 0x194c0a68149003e) (w 0x21ec07980490506 0x21a4437887110f2 0x184c00c85c50042 0x8c0038001003a))) (q (q (w 0x6424802312ba 0x1e001810f0019 0x562000c0390001 0x4c43d40178006) (w 0x21d400b82b30027 0x15f401088730cf2 0x6612d8044802f 0x5e0108869002e)) (q (w 0x4cc0178ba303d5 0x4dc1ef8035024e 0x240c480550182 0x93c05380df10d6) (w 0x21ec4b4864100e6 0x340108835005a 0x15dc0fd887310d2 0x2643a80030002)))) (q (q (q (w 0x7604285471635 0x84403c85a11b1d 0x9742b587c308fa 0x7443d85e5007a) (w 0x19e443a82b30012 0x84000887310d2 0x2b3a004c00310e2 0x7600186410396)) (q (w 0x76c43580b912f9 0x7ec004801d10f6 0x21b400b857710e2 0xc01088690086) (w 0x19407b40098002 0x25a432080a70022 0x67c47f40118006 0x31c4ba83270b36))) (q (q (w 0x2cc51489010bc6 0x54321868703f2 0x21d41598003001a 0x21d415980130042) (w 0x443988690cf2 0x21a400c857d0042 0x97403c40138042 0x14a42f280770b3e)) (q (w 0x21d400882b310f6 0x8443786790006 0x6bc435401190e2 0xf1c5554015998e) (w 0x21b400a805f078a 0x21bc0408809008e 0xc05f88710042 0x4c43985770022))))) (q (q (q (q (w 0x2124000800910d2 0x2400181ba8013 0x2cac2548a2c8023 0x252c635805b1746) (w 0x20244ae800d0006 0x21d45398cc90902 0x84004886910f2 0xc021809c8027)) (q (w 0x282c02640158026 0x21ac37a8835010a 0x8425283e5198e 0x44398003001a) (w 0xc00a809d10de 0x1e6400540158026 0x6740cd806901ea 0x1e2c404813d03c6))) (q (q (w 0x84663886b02aa 0x12941f28529001a 0x20d404e886f0006 0x14a4360836506f6) (w 0x21cc43c887b10de 0x4c00a801110d2 0x2e00480010006 0x914206811d0009)) (q (w 0x1dd4663886b00fe 0x13dc70240058706 0xcbc19584fb1302 0x15c0188875086e) (w 0x1354554800504de 0x21e443985770006 0x9743e1887110de 0x24cc380895d0042)))) (q (q (w 0x24005800110d2 0x1c40db40018022 0x91415380ff018a 0x5240f1801f04ca) (w 0x9cc5d18049106a 0x20244ae84fb000e 0x21ec437800f0102 0x974141886910f2)) (w 0xc01080110002 0xe44248009001a 0x1b012e 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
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
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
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
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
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
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h27 h44 h55 h59 h61 h91 h95 h104 h112 h128
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u108 := (R u44 Z2223 44)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3983 u27 27) u91 91)
  have u81 := (R (R Z3984 u27 27) u91 91)
  have u33 := (R (R Z4036 u27 27) u91 91)
  have u97 := (R (R Z4037 u27 27) u91 91)
  have u48 := (R (R (R Z4041 u27 27) u91 91) u112 112)
  have u50 := (R (R Z4042 u27 27) u91 91)
  have u114 := (R (R Z4043 u27 27) u91 91)
  have good : Claims4 f s2574519 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3895,(R u1 Z9 1),(R u1 Z9 1)⟩,(R (R Z938 u17 17) u27 27),(R u98 Z1828 98),Z2788⟩,⟨⟨Z308,Z4055,Z308,Z308⟩,(R u82 Z1120 82),(R u48 Z2031 48),(R Z3093 u59 59)⟩,⟨Z513,Z1288,(R u44 Z2247 44),Z3465⟩,⟨Z702,Z1529,Z2598,Z3706⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3925,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z997 82),Z1886,Z2898⟩,⟨⟨Z336,Z4104,Z336,Z336⟩,(R u95 Z1166 95),Z2096,Z3222⟩,⟨Z565,(R u82 Z1332 82),(R (R Z2328 u111 111) u125 125),Z3540⟩,⟨Z724,(R u127 (R u95 Z1589 95) 127),Z2654,Z3773⟩⟩,⟨⟨⟨Z194,Z3956,Z194,Z194⟩,Z1039,(R u34 Z1917 34),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨(R Z401 u104 104),Z4160,(R Z401 u104 104),(R Z401 u104 104)⟩,Z1205,(R u44 (R u34 Z2131 34) 44),(R u63 (R u48 Z3274 48) 63)⟩,⟨Z621,Z1440,Z2362,Z3603⟩,⟨(R u48 Z781 48),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R Z2697 u114 114),Z3823⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4019,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1076,(R Z1983 u55 55),Z2995⟩,⟨(R u65 Z441 65),Z1229,(R (R (R Z2217 u108 108) u111 111) u123 123),Z3380⟩,⟨Z651,(R u95 Z1487 95),(R u63 Z2398 63),Z3642⟩,⟨Z808,Z1780,(R (R Z2752 u119 119) u125 125),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z3901 u27 27) u91 91),(R u65 Z28 65),(R u65 Z28 65)⟩,Z962,Z1852,Z2795⟩,⟨⟨Z315,Z4063,Z315,Z315⟩,Z1130,Z2070,(R (R (R Z3120 u108 108) u123 123) u128 128)⟩,⟨Z530,(R u18 Z1299 18),(R Z2297 u61 61),Z3491⟩,⟨Z706,Z1535,(R (R Z2616 u55 55) u59 59),Z3733⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3934,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1008 82),Z1893,(R (R (R Z2910 u104 104) u119 119) u128 128)⟩,⟨⟨Z345,Z4112,Z345,Z345⟩,Z1184,Z2106,(R (R Z3227 u125 125) u128 128)⟩,⟨Z594,Z1406,(R u48 Z2332 48),Z3546⟩,⟨(R Z748 u31 31),(R u95 (R Z1600 u91 91) 95),(R Z2673 u50 50),Z3789⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z3964 u27 27) u91 91),(R u1 Z206 1),(R u1 Z206 1)⟩,(R Z1048 u17 17),(R u98 Z1936 98),Z2965⟩,⟨⟨(R Z405 u104 104),Z4167,(R Z405 u104 104),(R Z405 u104 104)⟩,Z1212,(R u98 Z2148 98),Z3321⟩,⟨Z631,Z1452,Z2374,Z3615⟩,⟨Z785,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2721 u55 55) u61 61),Z3830⟩⟩,⟨⟨⟨Z275,(R (R Z4035 u27 27) u91 91),Z275,Z275⟩,(R u18 Z1083 18),(R (R Z2006 u104 104) u111 111),Z3004⟩,⟨(R u65 Z449 65),Z1241,(R (R (R Z2221 u108 108) u111 111) u123 123),Z3397⟩,⟨Z657,Z1502,(R u48 (R u44 Z2446 44) 48),Z3663⟩,⟨Z820,Z1791,Z2757,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3908,(R u1 Z100 1),(R u1 Z100 1)⟩,(R (R Z969 u81 81) u91 91),Z1868,(R Z2805 u114 114)⟩,⟨⟨Z323,Z4069,Z323,Z323⟩,(R (R Z1151 u31 31) u55 55),Z2080,Z3177⟩,⟨Z543,Z1311,Z2307,Z3498⟩,⟨Z715,Z1540,Z2630,Z3741⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3939,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u82 Z1012 82),(R Z1900 u97 97),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z353,Z4128,Z353,Z353⟩,Z1190,(R Z2114 u97 97),(R u63 Z3266 63)⟩,⟨Z612,Z1413,Z2339,Z3561⟩,⟨Z755,(R Z1628 u31 31),Z2681,Z3801⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3970,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1058,(R u98 Z1949 98),Z2977⟩,⟨(R u1 Z420 1),Z1218,(R u98 Z2163 98),Z3327⟩,⟨Z637,(R (R Z1469 u31 31) u61 61),(R Z2378 u112 112),Z3619⟩,⟨Z791,Z1764,Z2732,Z3835⟩⟩,⟨⟨⟨Z288,(R (R Z4044 u27 27) u91 91),Z288,Z288⟩,(R u18 Z1094 18),(R u48 Z2013 48),(R Z3013 u114 114)⟩,⟨Z462,(R (R Z1256 u17 17) u27 27),(R u48 (R u44 Z2229 44) 48),Z3445⟩,⟨Z665,Z1507,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3680⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R Z1796 u97 97),Z2768,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3916,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z973 18),(R Z1877 u33 33),(R Z2880 u55 55)⟩,⟨⟨Z331,Z4076,Z331,Z331⟩,Z1158,(R Z2089 u33 33),(R Z3200 u61 61)⟩,⟨Z556,(R u82 Z1323 82),(R (R Z2323 u111 111) u125 125),Z3524⟩,⟨Z719,Z1546,(R (R Z2646 u119 119) u123 123),Z3759⟩⟩,⟨⟨⟨Z185,Z3946,Z185,Z185⟩,Z1027,(R u34 Z1906 34),Z2946⟩,⟨⟨Z382,Z4153,Z382,Z382⟩,Z1197,(R u44 (R u34 Z2119 34) 44),(R u63 (R u48 Z3270 48) 63)⟩,⟨(R Z616 u108 108),Z1436,(R u48 Z2344 48),Z3589⟩,⟨(R Z772 u111 111),(R u95 Z1634 95),Z2691,Z3810⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3977,(R u65 Z232 65),(R u65 Z232 65)⟩,(R Z1070 u81 81),Z1962,(R Z2990 u50 50)⟩,⟨(R u1 Z426 1),Z1225,(R u44 Z2174 44),Z3339⟩,⟨Z645,(R u95 Z1475 95),(R u63 (R u48 Z2388 48) 63),Z3635⟩,⟨(R u48 Z796 48),(R Z1770 u33 33),(R (R Z2747 u119 119) u125 125),Z3849⟩⟩,⟨⟨⟨(R Z298 u66 66),(R (R Z4048 u27 27) u91 91),(R Z298 u66 66),(R Z298 u66 66)⟩,(R u82 Z1109 82),(R u48 Z2025 48),Z3071⟩,⟨Z498,Z1280,(R u48 (R u44 Z2236 44) 48),Z3460⟩,⟨Z680,Z1515,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3688⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u44 (R u34 Z1810 34) 44),Z2781,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3896,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R (R Z941 u17 17) u27 27),(R u98 Z1829 98),Z2789⟩,⟨⟨Z309,Z4059,Z309,Z309⟩,(R u82 Z1121 82),Z2034,Z3112⟩,⟨Z517,(R u18 Z1290 18),Z2276,Z3467⟩,⟨Z703,Z1532,Z2604,Z3719⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3928,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z998 82),Z1887,(R (R (R Z2906 u104 104) u119 119) u128 128)⟩,⟨⟨Z341,Z4108,Z341,Z341⟩,(R u95 Z1169 95),Z2100,(R (R Z3224 u125 125) u128 128)⟩,⟨(R u44 Z574 44),(R u82 Z1334 82),Z2329,Z3542⟩,⟨Z735,(R u127 (R u95 Z1594 95) 127),Z2655,Z3774⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3957,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1043,(R u34 Z1918 34),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨(R Z402 u104 104),Z4161,(R Z402 u104 104),(R Z402 u104 104)⟩,Z1208,(R u44 (R u34 Z2132 34) 44),Z3317⟩,⟨Z622,(R Z1441 u91 91),Z2363,Z3604⟩,⟨Z782,(R u98 Z1735 98),(R Z2699 u114 114),Z3826⟩⟩,⟨⟨⟨Z244,Z4022,Z244,Z244⟩,(R u18 Z1077 18),(R Z1984 u55 55),Z2997⟩,⟨(R u65 Z443 65),Z1230,(R (R Z2218 u108 108) u111 111),Z3384⟩,⟨Z652,(R Z1498 u125 125),(R u63 Z2399 63),Z3644⟩,⟨Z814,Z1781,Z2753,Z3866⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3902,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R (R Z964 u81 81) u91 91),Z1854,Z2799⟩,⟨⟨Z317,Z4064,Z317,Z317⟩,Z1132,Z2074,(R (R Z3121 u108 108) u123 123)⟩,⟨(R Z536 u27 27),(R u18 Z1302 18),(R Z2299 u61 61),Z3493⟩,⟨Z707,Z1536,(R (R Z2619 u55 55) u59 59),Z3735⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3935,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1009 82),Z1894,Z2912⟩,⟨⟨Z347,Z4113,Z347,Z347⟩,Z1185,Z2109,(R Z3229 u128 128)⟩,⟨Z597,Z1407,(R u48 Z2333 48),Z3553⟩,⟨(R Z749 u31 31),Z1606,Z2678,Z3794⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3965,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1052,(R u98 Z1937 98),Z2966⟩,⟨Z406,Z1213,(R u98 Z2151 98),Z3323⟩,⟨Z632,Z1453,Z2375,Z3616⟩,⟨(R u48 Z786 48),Z1746,(R (R Z2722 u55 55) u61 61),Z3831⟩⟩,⟨⟨⟨Z281,(R (R Z4038 u27 27) u91 91),Z281,Z281⟩,(R u18 Z1087 18),(R (R (R Z2008 u104 104) u111 111) u119 119),Z3007⟩,⟨(R u65 Z450 65),Z1242,(R (R Z2222 u111 111) u123 123),Z3399⟩,⟨Z659,Z1503,(R u48 Z2459 48),Z3665⟩,⟨(R Z827 u112 112),Z1792,Z2761,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3912,(R u1 Z101 1),(R u1 Z101 1)⟩,Z970,Z1872,Z2859⟩,⟨⟨Z328,Z4073,Z328,Z328⟩,(R (R Z1153 u31 31) u55 55),Z2083,Z3195⟩,⟨Z545,(R u82 Z1316 82),Z2309,Z3500⟩,⟨Z716,Z1541,(R (R Z2641 u119 119) u123 123),Z3745⟩⟩,⟨⟨⟨Z172,Z3940,Z172,Z172⟩,Z1021,(R Z1901 u97 97),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z377,Z4129,Z377,Z377⟩,Z1191,(R Z2115 u97 97),(R u63 (R u48 Z3267 48) 63)⟩,⟨(R Z613 u108 108),(R Z1418 u27 27),(R u48 Z2341 48),Z3564⟩,⟨(R u95 Z756 95),(R Z1629 u31 31),Z2682,Z3803⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3971,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1064,(R u98 Z1950 98),Z2978⟩,⟨(R u1 Z421 1),Z1222,(R Z2166 u108 108),Z3328⟩,⟨Z638,(R (R Z1470 u31 31) u61 61),(R Z2379 u112 112),Z3620⟩,⟨(R u48 Z792 48),Z1765,Z2733,Z3837⟩⟩,⟨⟨⟨Z289,(R (R Z4045 u27 27) u91 91),Z289,Z289⟩,(R u18 Z1095 18),(R u48 Z2016 48),(R Z3015 u114 114)⟩,⟨Z469,(R (R Z1259 u17 17) u27 27),(R u48 (R u44 Z2230 44) 48),Z3451⟩,⟨Z666,Z1509,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3683⟩,⟨(R u82 Z906 82),Z1799,(R Z2776 u50 50),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3918,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 Z981 18),Z1880,(R Z2881 u55 55)⟩,⟨⟨Z333,Z4077,Z333,Z333⟩,(R u95 Z1160 95),Z2091,(R Z3201 u61 61)⟩,⟨(R Z559 u91 91),(R u82 Z1325 82),(R Z2324 u111 111),Z3525⟩,⟨Z720,Z1547,Z2647,Z3762⟩⟩,⟨⟨⟨Z187,Z3949,Z187,Z187⟩,Z1032,(R u34 Z1910 34),Z2947⟩,⟨⟨Z385,Z4154,Z385,Z385⟩,Z1199,(R u34 Z2122 34),(R u63 Z3271 63)⟩,⟨(R Z617 u108 108),Z1437,(R u48 Z2345 48),Z3591⟩,⟨Z777,(R u95 Z1637 95),Z2692,Z3813⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3979,(R u65 Z233 65),(R u65 Z233 65)⟩,(R Z1071 u81 81),Z1971,(R Z2991 u50 50)⟩,⟨Z429,Z1226,(R u44 Z2179 44),Z3341⟩,⟨Z646,Z1479,(R u63 (R u48 Z2390 48) 63),Z3637⟩,⟨(R u48 Z797 48),Z1777,(R (R Z2748 u119 119) u125 125),Z3854⟩⟩,⟨⟨⟨Z300,(R (R Z4049 u27 27) u91 91),Z300,Z300⟩,(R u82 Z1113 82),(R u48 Z2026 48),(R u44 Z3085 44)⟩,⟨(R Z509 u66 66),(R (R Z1282 u81 81) u91 91),(R u48 (R u44 Z2240 44) 48),Z3462⟩,⟨Z694,Z1516,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3692⟩,⟨Z917,(R u34 Z1811 34),Z2782,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3897,(R u65 Z24 65),(R u65 Z24 65)⟩,Z950,(R u98 Z1841 98),Z2793⟩,⟨⟨Z310,Z4060,Z310,Z310⟩,Z1126,Z2064,(R (R (R Z3118 u108 108) u123 123) u128 128)⟩,⟨Z519,(R u18 Z1293 18),Z2285,Z3488⟩,⟨Z704,Z1533,Z2610,Z3722⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3929,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1000 82),Z1888,(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z342,Z4109,Z342,Z342⟩,(R Z1178 u119 119),Z2102,(R (R Z3225 u125 125) u128 128)⟩,⟨(R u44 Z575 44),Z1337,(R u48 Z2330 48),Z3543⟩,⟨Z746,(R u127 (R u95 Z1595 95) 127),Z2665,Z3784⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3959,(R u1 Z199 1),(R u1 Z199 1)⟩,(R Z1044 u17 17),(R u34 Z1922 34),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨(R Z403 u104 104),Z4163,(R Z403 u104 104),(R Z403 u104 104)⟩,Z1210,(R u34 Z2134 34),Z3318⟩,⟨Z628,(R Z1442 u91 91),Z2364,Z3613⟩,⟨Z783,(R u98 Z1736 98),Z2700,Z3827⟩⟩,⟨⟨⟨Z247,Z4030,Z247,Z247⟩,(R u18 Z1081 18),Z1997,Z2998⟩,⟨(R u65 Z446 65),Z1231,(R (R (R Z2219 u108 108) u111 111) u123 123),Z3385⟩,⟨Z653,Z1500,(R u63 Z2401 63),Z3651⟩,⟨Z815,Z1789,Z2755,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3903,(R u1 Z91 1),(R u1 Z91 1)⟩,(R (R Z965 u81 81) u91 91),Z1866,(R Z2802 u114 114)⟩,⟨⟨Z318,Z4067,Z318,Z318⟩,Z1135,Z2076,(R (R (R Z3122 u108 108) u123 123) u128 128)⟩,⟨Z539,(R u18 Z1303 18),(R Z2300 u61 61),Z3495⟩,⟨Z713,Z1538,(R (R Z2620 u55 55) u59 59),Z3738⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3936,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1010 82),Z1898,Z2922⟩,⟨⟨Z350,Z4122,Z350,Z350⟩,Z1187,(R Z2111 u97 97),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨Z599,Z1411,Z2335,Z3559⟩,⟨(R Z750 u31 31),Z1617,Z2679,Z3799⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3966,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1053,(R u98 Z1938 98),Z2969⟩,⟨(R u1 Z408 1),Z1215,(R u98 Z2152 98),Z3324⟩,⟨Z633,Z1455,(R Z2376 u112 112),Z3617⟩,⟨(R u48 Z787 48),Z1751,(R (R Z2724 u55 55) u61 61),Z3832⟩⟩,⟨⟨⟨Z282,(R (R Z4039 u27 27) u91 91),Z282,Z282⟩,(R u18 Z1088 18),(R (R (R Z2009 u104 104) u111 111) u119 119),Z3010⟩,⟨(R u65 Z452 65),Z1245,(R u48 (R u44 Z2224 44) 48),Z3405⟩,⟨Z663,Z1504,Z2488,Z3668⟩,⟨(R u18 Z890 18),(R Z1794 u97 97),Z2762,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3913,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z971 18),(R Z1874 u33 33),Z2872⟩,⟨⟨Z329,Z4074,Z329,Z329⟩,(R (R Z1154 u31 31) u55 55),(R Z2086 u33 33),(R Z3198 u61 61)⟩,⟨Z547,(R u82 Z1319 82),Z2311,Z3517⟩,⟨Z717,Z1542,(R (R Z2642 u119 119) u123 123),Z3756⟩⟩,⟨⟨⟨Z176,(R (R Z3944 u27 27) u91 91),Z176,Z176⟩,Z1023,(R Z1903 u97 97),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z378,Z4131,Z378,Z378⟩,Z1192,(R Z2116 u97 97),(R u63 Z3268 63)⟩,⟨(R Z614 u108 108),Z1432,(R u48 Z2342 48),Z3582⟩,⟨(R u95 Z762 95),(R Z1630 u31 31),Z2683,Z3806⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3975,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1065,(R Z1955 u104 104),Z2981⟩,⟨(R u1 Z423 1),Z1223,Z2170,Z3335⟩,⟨Z639,(R (R Z1471 u31 31) u61 61),(R Z2381 u112 112),Z3632⟩,⟨(R u48 Z793 48),(R Z1768 u33 33),Z2736,Z3840⟩⟩,⟨⟨⟨Z293,(R (R Z4046 u27 27) u91 91),Z293,Z293⟩,(R u82 Z1103 82),(R u48 Z2019 48),(R Z3016 u114 114)⟩,⟨Z486,Z1268,(R u44 Z2233 44),Z3452⟩,⟨Z670,Z1510,Z2525,Z3684⟩,⟨(R u82 Z907 82),(R u44 (R u34 Z1801 34) 44),(R Z2778 u50 50),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3919,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u18 Z983 18),Z1881,(R Z2883 u55 55)⟩,⟨⟨Z334,Z4078,Z334,Z334⟩,Z1161,Z2093,Z3220⟩,⟨(R Z562 u91 91),(R u82 Z1328 82),(R (R Z2325 u111 111) u125 125),Z3536⟩,⟨Z721,(R u127 (R u95 Z1583 95) 127),Z2652,Z3763⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3951,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1037,(R u34 Z1911 34),Z2948⟩,⟨⟨Z391,Z4156,Z391,Z391⟩,Z1200,(R u34 Z2125 34),(R u63 (R u48 Z3272 48) 63)⟩,⟨Z618,Z1438,Z2354,Z3595⟩,⟨Z778,(R u95 Z1640 95),Z2693,Z3816⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3980,(R u65 Z237 65),(R u65 Z237 65)⟩,(R Z1072 u81 81),(R Z1979 u55 55),Z2992⟩,⟨(R u65 Z437 65),Z1227,(R Z2196 u59 59),Z3352⟩,⟨Z648,(R u95 Z1484 95),(R u63 (R u48 Z2392 48) 63),Z3639⟩,⟨Z804,Z1778,(R Z2749 u119 119),Z3858⟩⟩,⟨⟨⟨Z302,Z4050,Z302,Z302⟩,(R u82 Z1114 82),(R u48 Z2028 48),(R u44 Z3087 44)⟩,⟨(R Z510 u66 66),(R (R Z1285 u81 81) u91 91),(R u48 (R u44 Z2241 44) 48),Z3463⟩,⟨Z695,Z1525,Z2594,Z3697⟩,⟨Z924,(R u44 (R u34 Z1813 34) 44),Z2783,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3900,(R u65 Z25 65),(R u65 Z25 65)⟩,Z953,(R (R Z1850 u104 104) u108 108),Z2794⟩,⟨⟨Z314,Z4061,Z314,Z314⟩,Z1129,Z2067,(R (R Z3119 u123 123) u128 128)⟩,⟨Z525,(R u18 Z1297 18),Z2294,Z3489⟩,⟨Z705,Z1534,(R (R Z2615 u55 55) u59 59),Z3726⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3930,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1007 82),Z1892,(R (R (R Z2909 u104 104) u119 119) u128 128)⟩,⟨⟨Z344,Z4110,Z344,Z344⟩,Z1182,Z2103,(R (R Z3226 u125 125) u128 128)⟩,⟨Z593,Z1394,(R u48 Z2331 48),Z3545⟩,⟨(R Z747 u31 31),(R u127 (R u95 Z1599 95) 127),(R Z2671 u50 50),Z3787⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3960,(R u1 Z205 1),(R u1 Z205 1)⟩,(R Z1046 u17 17),(R u34 Z1924 34),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨(R Z404 u104 104),Z4164,(R Z404 u104 104),(R Z404 u104 104)⟩,Z1211,(R u34 Z2137 34),Z3319⟩,⟨Z630,Z1447,Z2365,Z3614⟩,⟨(R u48 Z784 48),(R u98 Z1739 98),Z2710,Z3829⟩⟩,⟨⟨⟨(R Z272 u2 2),(R (R Z4034 u27 27) u91 91),(R Z272 u2 2),(R Z272 u2 2)⟩,(R u18 Z1082 18),(R (R (R Z2005 u104 104) u111 111) u119 119),Z3003⟩,⟨(R u65 Z447 65),Z1235,(R (R Z2220 u108 108) u123 123),Z3392⟩,⟨Z654,Z1501,(R u63 Z2402 63),Z3661⟩,⟨Z817,Z1790,Z2756,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3906,(R u1 Z99 1),(R u1 Z99 1)⟩,(R (R Z967 u81 81) u91 91),Z1867,(R Z2804 u114 114)⟩,⟨⟨Z320,Z4068,Z320,Z320⟩,Z1141,Z2077,(R (R Z3123 u108 108) u128 128)⟩,⟨Z542,(R u18 Z1306 18),(R Z2302 u61 61),Z3496⟩,⟨Z714,Z1539,Z2623,Z3739⟩⟩,⟨⟨⟨Z139,Z3938,Z139,Z139⟩,(R u82 Z1011 82),(R Z1899 u97 97),Z2932⟩,⟨⟨Z351,Z4127,Z351,Z351⟩,Z1189,(R Z2112 u97 97),(R u63 Z3265 63)⟩,⟨Z605,Z1412,Z2337,Z3560⟩,⟨Z752,Z1620,Z2680,Z3800⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3969,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1057,(R u98 Z1948 98),Z2972⟩,⟨(R u1 Z417 1),Z1217,(R u98 Z2160 98),Z3325⟩,⟨Z634,Z1464,(R Z2377 u112 112),Z3618⟩,⟨Z789,Z1763,(R (R Z2726 u55 55) u61 61),Z3833⟩⟩,⟨⟨⟨Z287,(R (R Z4040 u27 27) u91 91),Z287,Z287⟩,(R u18 Z1089 18),(R (R Z2010 u111 111) u119 119),(R Z3012 u114 114)⟩,⟨Z459,Z1254,(R u48 (R u44 Z2228 44) 48),Z3424⟩,⟨Z664,Z1506,Z2499,Z3670⟩,⟨(R u18 Z894 18),(R Z1795 u97 97),Z2767,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3914,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z972 18),(R Z1875 u33 33),Z2875⟩,⟨⟨Z330,Z4075,Z330,Z330⟩,(R (R Z1155 u31 31) u55 55),(R Z2088 u33 33),(R Z3199 u61 61)⟩,⟨Z551,(R u82 Z1322 82),Z2320,Z3521⟩,⟨Z718,Z1545,(R (R Z2645 u119 119) u123 123),Z3758⟩⟩,⟨⟨⟨Z184,Z3945,Z184,Z184⟩,Z1025,Z1905,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z380,Z4132,Z380,Z380⟩,Z1196,Z2117,(R u63 Z3269 63)⟩,⟨(R Z615 u108 108),Z1433,(R u48 Z2343 48),Z3586⟩,⟨(R u95 Z767 95),(R Z1631 u31 31),Z2690,Z3808⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3976,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1069,Z1958,(R Z2989 u50 50)⟩,⟨(R u1 Z424 1),Z1224,(R u44 Z2172 44),Z3337⟩,⟨Z643,(R (R Z1473 u31 31) u61 61),(R u63 (R u48 Z2385 48) 63),Z3633⟩,⟨(R u48 Z795 48),(R Z1769 u33 33),Z2745,Z3848⟩⟩,⟨⟨⟨(R Z296 u66 66),(R (R Z4047 u27 27) u91 91),(R Z296 u66 66),(R Z296 u66 66)⟩,(R u82 Z1107 82),(R u48 Z2020 48),(R Z3017 u114 114)⟩,⟨Z497,Z1271,(R u48 (R u44 Z2235 44) 48),Z3456⟩,⟨Z671,Z1513,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3686⟩,⟨(R u82 Z910 82),(R u34 Z1802 34),(R Z2779 u50 50),Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),(R (R Z3923 u27 27) u91 91),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z985 18),Z1882,(R Z2884 u55 55)⟩,⟨⟨Z335,Z4103,Z335,Z335⟩,(R u95 Z1163 95),Z2094,Z3221⟩,⟨(R Z564 u91 91),(R u82 Z1329 82),(R (R Z2326 u111 111) u125 125),Z3538⟩,⟨Z723,(R u127 (R u95 Z1588 95) 127),Z2653,Z3764⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3955,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1038,(R u34 Z1916 34),Z2958⟩,⟨⟨Z400,Z4158,Z400,Z400⟩,Z1202,(R u44 (R u34 Z2128 34) 44),(R u63 Z3273 63)⟩,⟨Z620,Z1439,Z2361,Z3596⟩,⟨Z780,(R Z1658 u128 128),(R Z2696 u114 114),Z3817⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z4017 u27 27) u91 91),(R u65 Z238 65),(R u65 Z238 65)⟩,(R Z1074 u81 81),(R Z1982 u55 55),Z2994⟩,⟨(R u65 Z440 65),Z1228,Z2211,Z3357⟩,⟨Z650,(R u95 Z1485 95),(R u63 Z2396 63),Z3641⟩,⟨Z805,Z1779,(R (R Z2750 u119 119) u125 125),Z3860⟩⟩,⟨⟨⟨Z307,Z4053,Z307,Z307⟩,(R u82 Z1115 82),(R u48 Z2029 48),(R u44 Z3091 44)⟩,⟨Z512,(R (R Z1287 u81 81) u91 91),(R u48 (R u44 Z2242 44) 48),Z3464⟩,⟨Z701,Z1526,Z2597,Z3703⟩,⟨Z936,(R u44 (R u34 Z1814 34) 44),Z2787,Z3886⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
