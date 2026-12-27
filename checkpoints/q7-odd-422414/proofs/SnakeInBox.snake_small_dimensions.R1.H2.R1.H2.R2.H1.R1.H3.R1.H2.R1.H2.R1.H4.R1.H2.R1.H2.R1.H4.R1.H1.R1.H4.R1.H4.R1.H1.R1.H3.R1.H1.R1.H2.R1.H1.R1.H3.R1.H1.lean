import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s1314816 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 1728707) (lf 66528037642343) (lf 85771570872336)) (node (lf 10035244958226898321416) (lf 6241787981) (lf 1990883) (lf 133051511095326)) (node (lf 1302673) (lf 133605092925651) (lf 3187075) (lf 133054732320846)) (node (lf 1450033) (lf 1810525) (lf 3293521) (lf 1450033))) (node (node (lf 1138699) (lf 98530627489893313900199942) (lf 59930565173323) (lf 85772107743256)) (node (lf 1302663) (lf 12322848423588720590862) (lf 8121147507) (lf 119858445107246)) (node (lf 1876137) (lf 9003002018649834406036) (lf 3424537) (lf 126458467762266)) (node (lf 1990837) (lf 139103053652125) (lf 3473761) (lf 1990837))) (node (node (lf 95118293049483) (lf 5973352521) (lf 132507057873069) (lf 133051108442136)) (node (lf 50029859676187) (lf 62127843434513) (lf 16712106216) (lf 12483076154)) (node (lf 58827831877675) (lf 66526963769429) (lf 3309867) (lf 15705350250)) (node (lf 1414164371881811994) (lf 53332555800657) (lf 3342701) (lf 1414164371881811994))) (node (node (lf 113809185431687) (lf 58829979607051) (lf 132507057660081) (lf 136349911810076)) (node (lf 10478020865789331144716) (lf 132506252353737) (lf 16980549821) (lf 15704342595)) (node (lf 12684992683) (lf 8265118743802991411352) (lf 3195205) (lf 136355146301546)) (node (lf 16980091053) (lf 860261) (lf 3424633) (lf 16980091053)))) (node (node (node (lf 13020250246) (lf 1745091) (lf 108807751488355205353373736) (lf 13087408144)) (node (lf 14026940559) (lf 14027432139) (lf 66528306159669) (lf 12482723875)) (node (lf 1286289) (lf 6241820755) (lf 3416479) (lf 123159664394326)) (node (lf 11879702701) (lf 51133398294557) (lf 3408215) (lf 11879702701))) (node (node (lf 10403045515) (lf 127008023060679) (lf 1630361895557480490) (lf 102264782405656)) (node (lf 1253401) (lf 114363102478534) (lf 7986896983) (lf 126455514972206)) (node (lf 125356406571176) (lf 12618104422856315822162) (lf 3408159) (lf 136354072559706)) (node (lf 7852204085) (lf 9298154428528259072156) (lf 3359079) (lf 7852204085))) (node (node (lf 25839664226315) (lf 14027399367) (lf 139104127393965) (lf 95667980976156)) (node (lf 50029859659795) (lf 62127843385361) (lf 2072819) (lf 131953878499386)) (node (lf 58827831861259) (lf 66526963769369) (lf 3522863) (lf 16242221170)) (node (lf 1548475) (lf 12987084341976450695256) (lf 3457393) (lf 1548475))) (node (node (lf 113810124955787) (lf 129206509478091) (lf 132506990543024) (lf 102265185058846)) (node (lf 8117414155484147122316) (lf 8855378520966094717072) (lf 1139544861982818492) (lf 16241942642)) (node (lf 15906349229) (lf 51133398278171) (lf 3342661) (lf 16913399920)) (node (lf 9298010295745849426076) (lf 1908965) (lf 3219847) (lf 9298010295745849426076)))) (node (node (node (lf 4764852231) (lf 1876173) (lf 136904835915977) (lf 123154966773776)) (node (lf 1234031379621249043) (lf 15906513101) (lf 136905641320661) (lf 16241279011)) (node (lf 1843345) (lf 14832804051) (lf 3383707) (lf 128657222615126)) (node (lf 16174686383) (lf 123709890978005) (lf 3359067) (lf 16174686383))) (node (node (lf 13624500363) (lf 127008023044231) (lf 1062978719843958954) (lf 117657945423896)) (node (lf 1261056277933662228) (lf 113813011087502) (lf 66528306077785) (lf 136351119769646)) (node (lf 3825541159) (lf 14430134471) (lf 3522847) (lf 126458870415456)) (node (lf 2007221) (lf 6510338079) (lf 3211625) (lf 2007221))) (node (node (lf 43432789811215) (lf 15638077641) (lf 62129722695761) (lf 117658213859356)) (node (lf 50031738707987) (lf 132505178595533) (lf 1990891) (lf 13826023502)) (node (lf 102815948431499) (lf 136904298930391) (lf 3359035) (lf 2064613)) (node (lf 33539064438813) (lf 15101305049) (lf 3359091) (lf 33539064438813))) (node (node (lf 113811198697607) (lf 129207314800843) (lf 65428660183123) (lf 117658348077086)) (node (lf 1288081174635470874) (lf 1728595) (lf 974911) (lf 2064579)) (node (lf 11142112670088899674126) (lf 12765570287955625000986) (lf 3490125) (lf 11142112670088899674126)) (node (lf 1548465) (lf 13208400238713586335814) (lf 3408255) (lf 1548465)))) (node (node (node (lf 1630343) (lf 56630151028807) (lf 132506789159081) (lf 131951059927056)) (node (lf 116560313385109) (lf 1695823) (lf 136905641074869) (lf 11677491246)) (node (lf 811043) (lf 16443449557) (lf 3522833) (lf 16913186902)) (node (lf 16174686377) (lf 139103322218709) (lf 3318163) (lf 16174686377))) (node (node (lf 24740957921293) (lf 1646665) (lf 62129722466349) (lf 15369175064)) (node (lf 1269787) (lf 53331750412361) (lf 113643491687329514818043960) (lf 113262180548666)) (node (lf 15637815465) (lf 48934106603545) (lf 3309861) (lf 136354475212896)) (node (lf 1405154423310975000) (lf 6376054863) (lf 3391851) (lf 1405154423310975000))) (node (node (lf 43433863667727) (lf 58829979623499) (lf 13577380161132188794928) (lf 126454307012636)) (node (lf 837756402579759242) (lf 123709085573265) (lf 1925307) (lf 15033172035)) (node (lf 1053944578930204810) (lf 136903762026649) (lf 3522875) (lf 136354877866086)) (node (lf 16980091067) (lf 1859683) (lf 3178869) (lf 16980091067))) (node (node (lf 7600842271574581174410) (lf 1679437) (lf 1666396741031444562) (lf 15369224222)) (node (lf 1302671) (lf 50033618214931) (lf 8658034785) (lf 15369617486)) (node (lf 11812593834) (lf 14832853203) (lf 3457359) (lf 11812593834)) (node (lf 680003) (lf 15571149026) (lf 3539327) (lf 680003))))) (node (node (node (node (lf 1138823) (lf 1859779) (lf 62129454243881) (lf 86871082516496)) (node (lf 10035389090457605750796) (lf 7315529805) (lf 1990867) (lf 136350046027806)) (node (lf 1843359) (lf 1089990970819895490) (lf 3293443) (lf 136353267253326)) (node (lf 26941189365777) (lf 53332555817045) (lf 3162451) (lf 26941189365777))) (node (node (lf 1812062219) (lf 98531217821732469624815622) (lf 1630362445917470794) (lf 86871619387416)) (node (lf 1761439) (lf 12322848423038629232654) (lf 8121147495) (lf 123156980039726)) (node (lf 1482925) (lf 1761367) (lf 3522841) (lf 128657491050586)) (node (lf 1990843) (lf 9298167940976811344076) (lf 3490145) (lf 1990843))) (node (node (lf 918828892453732493) (lf 7047094345) (lf 139104396091597) (lf 136349643374616)) (node (lf 32437539397651) (lf 62128917192781) (lf 16712106200) (lf 15369453626)) (node (lf 32438747488267) (lf 53332287332377) (lf 3408175) (lf 16107044965)) (node (lf 11584834534455803985946) (lf 70925010313297) (lf 3285391) (lf 11584834534455803985946))) (node (node (lf 96217938927759) (lf 99739700883462732043010058) (lf 132506789224625) (lf 16912711708)) (node (lf 10478164980977407000588) (lf 132505178546321) (lf 16980484317) (lf 15705071722)) (node (lf 12685025453) (lf 9150562459341049888920) (lf 3227973) (lf 16913350762)) (node (lf 16980091037) (lf 893029) (lf 3449251) (lf 16980091037)))) (node (node (node (lf 2617319431) (lf 1679561) (lf 136905372803303) (lf 113259361976336)) (node (lf 14027202705) (lf 14832738507) (lf 13724904574675183108148) (lf 14362001443)) (node (lf 1843357) (lf 7852433491) (lf 3482023) (lf 14362124374)) (node (lf 132503030849709) (lf 51133398229021) (lf 3424599) (lf 132503030849709))) (node (node (lf 11476787339) (lf 127008023109831) (lf 15906726115) (lf 10201096216)) (node (lf 48932092846089) (lf 936862535504150670) (lf 7986798679) (lf 128654538260526)) (node (lf 56628003282983) (lf 12618104422856315822150) (lf 3440927) (lf 16913219674)) (node (lf 11363716799950966136852) (lf 6510338139) (lf 3424615) (lf 11363716799950966136852))) (node (node (lf 17043571204103) (lf 14564270279) (lf 8855504637150434525356) (lf 102265050841116)) (node (lf 32437673615371) (lf 62128917192721) (lf 2072811) (lf 133053390143546)) (node (lf 90067113590792198824411146) (lf 123709622509781) (lf 3391797) (lf 16643981413)) (node (lf 1532075) (lf 12987084341976450695248) (lf 3482023) (lf 1532075))) (node (node (lf 113811198697611) (lf 113813212455051) (lf 132506722107568) (lf 10603749406)) (node (lf 1302559) (lf 8855446076609906966672) (lf 1056887) (lf 16643981379)) (node (lf 8707709976289488486540) (lf 51133398212635) (lf 3211591) (lf 136355683172466)) (node (lf 4228341807) (lf 1941733) (lf 3416479) (lf 4228341807)))) (node (node (node (lf 4765048839) (lf 1026937276964864194) (lf 136904835915945) (lf 15369109520)) (node (lf 15944596496403) (lf 15906611405) (lf 136905641320629) (lf 16643981347)) (node (lf 1008893188419813520) (lf 16443416787) (lf 3391755) (lf 131955757547606)) (node (lf 11879686289) (lf 123709890977997) (lf 3391835) (lf 11879686289))) (node (node (lf 7453250302387237781643) (lf 7896134315035445444742) (lf 1941613) (lf 119856968712216)) (node (lf 1261056277933662216) (lf 1712209) (lf 113643749955258445950943320) (lf 16912859182)) (node (lf 7046766631) (lf 118761685926086) (lf 3178789) (lf 128657893703776)) (node (lf 16443220149) (lf 6376087639) (lf 3228009) (lf 16443220149))) (node (node (lf 43433863553039) (lf 15638143177) (lf 70926084186193) (lf 119857237147676)) (node (lf 102814874558603) (lf 123709085573321) (lf 1990875) (lf 14362894422)) (node (lf 102816082649227) (lf 136903762043081) (lf 3391803) (lf 128658296356966)) (node (lf 12685107381) (lf 15101305041) (lf 3391859) (lf 12685107381))) (node (node (lf 113811198828687) (lf 120410416439435) (lf 13651122103080490647634) (lf 119857371365406)) (node (lf 10551960982613777399822) (lf 50033618231379) (lf 778303) (lf 117661569302606)) (node (lf 11142112670088899641358) (lf 12765570287955624935450) (lf 3359055) (lf 11142112670088899641358)) (node (lf 1540272) (lf 13208400238713586335782) (lf 3441023) (lf 1540272)))) (node (node (node (lf 13745036271623) (lf 56630687948871) (lf 8855486620552901755048) (lf 133050571571216)) (node (lf 1302681) (lf 44535523139655) (lf 139104664330421) (lf 13087653934)) (node (lf 10773348927599370633250) (lf 14564368533) (lf 3391763) (lf 123159932829786)) (node (lf 16174686353) (lf 139103322218701) (lf 3375457) (lf 16174686353))) (node (node (lf 42333143965709) (lf 5436416071) (lf 13429734148748914294828) (lf 126454038577176)) (node (lf 17044376608787) (lf 44535523123217) (lf 113643749955258445145505848) (lf 117660227125306)) (node (lf 1400875) (lf 66526963769431) (lf 3326245) (lf 16913268832)) (node (lf 1405189058262892584) (lf 6376054815) (lf 3457387) (lf 1405189058262892584))) (node (node (lf 96216999387275) (lf 58829979639883) (lf 13577380161131920359472) (lf 128653330300956)) (node (lf 981886983952629915) (lf 132505178595473) (lf 1794235) (lf 15033983072)) (node (lf 7315234859) (lf 136904298930377) (lf 3350935) (lf 16913317990)) (node (lf 12685058205) (lf 63229100089443) (lf 3309941) (lf 12685058205))) (node (node (lf 7600842271574581174406) (lf 5436448843) (lf 16443662547) (lf 126454441230366)) (node (lf 1302685) (lf 63228026183699) (lf 8657969249) (lf 126457662455886)) (node (lf 96768768688270) (lf 121510733439131) (lf 3490127) (lf 96768768688270)) (node (lf 811075) (lf 15571148998) (lf 3277185) (lf 811075))))) (node (node (node (node (lf 1597575) (lf 11953940565911115726914) (lf 108807456308923179341512744) (lf 95667175669776)) (node (lf 10035389090457605750792) (lf 7315628109) (lf 2007157) (lf 16912728094)) (node (lf 10537345169) (lf 1744981) (lf 3326211) (lf 16913121358)) (node (lf 26941189333009) (lf 53332555817037) (lf 3277139) (lf 26941189333009))) (node (node (lf 80396297311661228071944203) (lf 118211393167559) (lf 1630362445917470762) (lf 10200834072)) (node (lf 1761415) (lf 114912858300615) (lf 8121147479) (lf 11677769774)) (node (lf 1876141) (lf 65426915254355) (lf 3391773) (lf 131956025983066)) (node (lf 16241868980) (lf 9298167940976811344028) (lf 3514795) (lf 16241868980))) (node (node (lf 1171471) (lf 5436416009) (lf 139104396091565) (lf 16912678936)) (node (lf 50031738724379) (lf 62127843418129) (lf 16712007896) (lf 126456320278586)) (node (lf 58827831894059) (lf 66526963769417) (lf 3457327) (lf 16108003440)) (node (lf 1414164371814563866) (lf 106390194929471084095537232) (lf 3375473) (lf 1414164371814563866))) (node (node (lf 113810124972175) (lf 99740291233316286277107722) (lf 132506990739664) (lf 10603487262)) (node (lf 12684861595) (lf 132506252353681) (lf 16980484285) (lf 16107044931)) (node (lf 11879686285) (lf 1794139) (lf 3260741) (lf 133057014022256)) (node (lf 139100905971869) (lf 958565) (lf 3539321) (lf 139100905971869)))) (node (node (node (lf 4764803079) (lf 1745097) (lf 132506789404873) (lf 117657408552976)) (node (lf 5570207763) (lf 15906480331) (lf 13724918087123332661300) (lf 15033172003)) (node (lf 1253521) (lf 5973385237) (lf 3514795) (lf 15369683030)) (node (lf 11879702697) (lf 53332555767837) (lf 3473751) (lf 11879702697))) (node (node (lf 13624270987) (lf 118211393151111) (lf 15772442827) (lf 13087473688)) (node (lf 1261038683667202056) (lf 114363102478478) (lf 2039929) (lf 131953073193006)) (node (lf 56628003266567) (lf 12618104422856248672326) (lf 3473695) (lf 15033213024)) (node (lf 1548469) (lf 6510338135) (lf 3457383) (lf 1548469))) (node (node (lf 43431850270727) (lf 15638012103) (lf 9298226494919463764140) (lf 13087506460)) (node (lf 50029859659787) (lf 101553901350691461298487368) (lf 2072795) (lf 136351925076026)) (node (lf 96218878664843) (lf 136903762043093) (lf 3211577) (lf 16644874360)) (node (lf 1548349) (lf 12987084341976450662480) (lf 3506545) (lf 1548349))) (node (node (lf 96217938911367) (lf 120410282221707) (lf 1990771) (lf 13087522846)) (node (lf 1288063580369010702) (lf 8855446076609906933904) (lf 1056863) (lf 16644595832)) (node (lf 1433647) (lf 50033349713947) (lf 3342663) (lf 16913416306)) (node (lf 4228341791) (lf 2007269) (lf 3359103) (lf 4228341791)))) (node (node (node (lf 1171591) (lf 1630279) (lf 136905372803273) (lf 126453501706256)) (node (lf 29139004497941) (lf 14832738445) (lf 139104933028053) (lf 2064419)) (node (lf 319523) (lf 14295916693) (lf 3457291) (lf 133055269191766)) (node (lf 16174686381) (lf 139103322218715) (lf 3490139) (lf 16174686381))) (node (node (lf 1155085) (lf 8486430125394151096454) (lf 62129722712141) (lf 123155503644696)) (node (lf 1777817) (lf 53331750412365) (lf 113643749955258445950943288) (lf 12482797626)) (node (lf 7046832169) (lf 1777753) (lf 3195173) (lf 131956428636256)) (node (lf 66524279119897) (lf 6376087631) (lf 3309929) (lf 66524279119897))) (node (node (lf 25840603750411) (lf 1663051) (lf 13577380161132188991568) (lf 123155772080156)) (node (lf 120407060603019) (lf 132505178595529) (lf 1990843) (lf 14630469699)) (node (lf 129204361715851) (lf 136903762043033) (lf 3473723) (lf 131956831289446)) (node (lf 12685107373) (lf 15101272273) (lf 3424627) (lf 12685107373))) (node (node (lf 6420178585566483398790) (lf 129206509461643) (lf 1666396741098692706) (lf 123155906297886)) (node (lf 1288081174635470862) (lf 63228026200147) (lf 1720445434319323198) (lf 119860592590926)) (node (lf 97318524510351) (lf 12765570287405265141786) (lf 3408207) (lf 97318524510351)) (node (lf 581699) (lf 13208400238163494748198) (lf 3473791) (lf 581699)))) (node (node (node (lf 22541666230281) (lf 47834057990151) (lf 9150634525732254580904) (lf 136349106503696)) (node (lf 14429708441) (lf 12322848423588720623686) (lf 9150688575524852891828) (lf 113261375242286)) (node (lf 1417385) (lf 16443482325) (lf 3490067) (lf 14630559834)) (node (lf 8855234388183685070992) (lf 139103322218653) (lf 3408225) (lf 8855234388183685070992))) (node (node (lf 42334217707533) (lf 5973286983) (lf 139104396091627) (lf 128653061865496)) (node (lf 17044376608779) (lf 62128917192783) (lf 136905641238745) (lf 119859250413626)) (node (lf 32438747504683) (lf 53332287348761) (lf 3211559) (lf 15436914790)) (node (lf 1531963) (lf 6375989279) (lf 3244397) (lf 1531963))) (node (node (lf 113809185431691) (lf 50033081278475) (lf 132507057856721) (lf 131951865233436)) (node (lf 1286173) (lf 132506252353741) (lf 1135040162709586106) (lf 1876163)) (node (lf 7315365933) (lf 136904298930329) (lf 3547567) (lf 131957099724906)) (node (lf 16980091061) (lf 1089997568963535042) (lf 3252619) (lf 16980091061))) (node (node (lf 1187857) (lf 6241755211) (lf 2007283) (lf 128653464518686)) (node (lf 10671562897) (lf 102158438002440724053245970) (lf 1729453183464243296) (lf 128656685744206)) (node (lf 11812593806) (lf 14832853195) (lf 3539279) (lf 11812593806)) (node (lf 1630403) (lf 15503999174) (lf 3309953) (lf 1630403))))) (node (node (node (node (lf 1597579) (lf 1679555) (lf 108807751456828358694338600) (lf 102264245534736)) (node (lf 11879456911) (lf 100344827939109294114947084) (lf 66528306159701) (lf 11677319203)) (node (lf 1286297) (lf 5973385299) (lf 3350935) (lf 119861129461846)) (node (lf 62125695688721) (lf 53332555816989) (lf 3359063) (lf 62125695688721))) (node (node (lf 9597722763) (lf 113812943986823) (lf 1630362445917274154) (lf 95667712540696)) (node (lf 117658348617862) (lf 114912858267791) (lf 7986896999) (lf 15369355310)) (node (lf 1876149) (lf 103367511432038939215151174) (lf 3359007) (lf 133055537627226)) (node (lf 1482805) (lf 9298167940976811278492) (lf 3539297) (lf 1482805))) (node (node (lf 17043571204107) (lf 7047159881) (lf 132507057627309) (lf 86871887822876)) (node (lf 32437673615379) (lf 62128917192777) (lf 136905574121688) (lf 128655343566906)) (node (lf 58827026554891) (lf 53332287234073) (lf 3506479) (lf 16241279077)) (node (lf 12685107371) (lf 12986944728738600517712) (lf 3441009) (lf 12685107371))) (node (node (lf 96217938911371) (lf 120410416455883) (lf 132506990739632) (lf 95668115193886)) (node (lf 12684861581) (lf 8265082710607389065360) (lf 139104127525053) (lf 16107724912)) (node (lf 15906250925) (lf 51133398278219) (lf 3293509) (lf 136355548954736)) (node (lf 139100905906333) (lf 1876195) (lf 3187075) (lf 139100905906333)))) (node (node (node (lf 2617368583) (lf 1745101) (lf 132506789404841) (lf 119856431841296)) (node (lf 5570256915) (lf 14832771277) (lf 139104933028083) (lf 16107044899)) (node (lf 1843353) (lf 7852499029) (lf 3547567) (lf 126458199326806)) (node (lf 11879702673) (lf 53332555702301) (lf 3490135) (lf 11879702673))) (node (node (lf 11476885643) (lf 127007486173319) (lf 15772442795) (lf 113259898847256)) (node (lf 1261056275853246472) (lf 114363102445710) (lf 70926621122617) (lf 133052584837166)) (node (lf 10846892702916925472774) (lf 14564384967) (lf 3490079) (lf 15369764960)) (node (lf 1482901) (lf 6510338127) (lf 3539303) (lf 1482901))) (node (node (lf 25840603766799) (lf 14564335817) (lf 1974385) (lf 113260167282716)) (node (lf 50031738740763) (lf 123709085573325) (lf 2072763) (lf 16912957498)) (node (lf 129204361732267) (lf 123709622509769) (lf 3326265) (lf 2064485)) (node (lf 33539064504349) (lf 123709890961617) (lf 3539313) (lf 33539064504349))) (node (node (lf 113810124955783) (lf 129206375243915) (lf 64329148555347) (lf 113260301500446)) (node (lf 1288081172555055118) (lf 8855446076609772716176) (lf 1056831) (lf 2064451)) (node (lf 11142112670088899674150) (lf 12765570287955625001034) (lf 3293515) (lf 16913465464)) (node (lf 4228243487) (lf 1892455) (lf 3383707) (lf 4228243487)))) (node (node (node (lf 13355835527) (lf 47834058006599) (lf 136905372803241) (lf 128652524994576)) (node (lf 46731190542357) (lf 8707854109071898132620) (lf 139104933028021) (lf 102266258800686)) (node (lf 352291) (lf 14832836821) (lf 3457297) (lf 136353804124246)) (node (lf 11879653521) (lf 123709890977949) (lf 3539291) (lf 11879653521))) (node (node (lf 15944059559947) (lf 8486466154191170060422) (lf 62129722712109) (lf 10201374744)) (node (lf 14563877013) (lf 44535523155985) (lf 113643749955258445950812216) (lf 13087752250)) (node (lf 7046897705) (lf 53332287348821) (lf 3260709) (lf 133055940280416)) (node (lf 66524279021593) (lf 6376087583) (lf 3359083) (lf 66524279021593))) (node (node (lf 25840603750407) (lf 50033081294923) (lf 13577380161132188991536) (lf 15369207836)) (node (lf 102815008776331) (lf 132506252353743) (lf 1925339) (lf 14631329882)) (node (lf 1053944579064430763) (lf 136904298930389) (lf 3506491) (lf 133056342933606)) (node (lf 12685107357) (lf 123709823844560) (lf 3506547) (lf 12685107357))) (node (node (lf 7600770206283894702214) (lf 8634058123378647646346) (lf 1666396741098692690) (lf 10604027934)) (node (lf 1302683) (lf 63228026216531) (lf 8658034801) (lf 123159127523406)) (node (lf 96768768688270) (lf 121510733439179) (lf 3440975) (lf 96768768688270)) (node (lf 614467) (lf 127558852821190) (lf 3506559) (lf 614467)))) (node (node (node (lf 40133852274697) (lf 56630151012359) (lf 9150666052578913616040) (lf 16912613392)) (node (lf 1761433) (lf 12322848423588720623630) (lf 9298262528114529304756) (lf 117659421818926)) (node (lf 1482921) (lf 16443416725) (lf 3375385) (lf 15369715802)) (node (lf 1532085) (lf 139103053717661) (lf 3440993) (lf 1532085))) (node (node (lf 112709673787531) (lf 4899528713) (lf 132507057873101) (lf 131951596797976)) (node (lf 32437673631771) (lf 53331750412305) (lf 136905574121688) (lf 123157785346106)) (node (lf 58827026571307) (lf 66526426882073) (lf 3309863) (lf 15704342629)) (node (lf 1414164371881812010) (lf 1843297) (lf 3309933) (lf 1414164371881812010))) (node (node (lf 96216999387271) (lf 58829174300683) (lf 132507057856689) (lf 133051376877596)) (node (lf 51131384569869) (lf 132505178579089) (lf 16980549869) (lf 15436636262)) (node (lf 11879686315) (lf 136903761928345) (lf 3178821) (lf 133056611369066)) (node (lf 12684992669) (lf 1089999767986790594) (lf 3375481) (lf 12684992669))) (node (node (lf 44531361882121) (lf 7315497035) (lf 16443662547) (lf 131951999451166)) (node (lf 1302681) (lf 120410953392339) (lf 3162371) (lf 131955220676686)) (node (lf 11745443982) (lf 990912328639266970) (lf 3211601) (lf 11745443982)) (node (lf 1663171) (lf 1908841) (lf 83572547584016) (lf 1663171))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1dc615e83af0539 0x7ee0fa81fb07e1 0x46608a811907e5 0xab23b9c24f0425) (w 0xfc23bac2b10492 0x13c0b847778946 0x1dee2f785a88ef3 0x1ce2293c5ef0a4d)) (q (w 0x18ea3bec7310802 0xd2431f477f8692 0x1cc23c0c7670e6a 0x17823bfc7590efe) (w 0x178c2cf45e18bc6 0x100425184b28b3f 0x1e16293859a8f07 0x17b427a478781ea))) (q (q (w 0x17bc2cd45118a22 0x1e2e2f785ec8f13 0xf343c6c4f50b36 0x166c2f785508f1f) (w 0x1d5416586148aa3 0x1e4e28585ac8f23 0xaba3c5c78b0bbd 0xa243b94795802a)) (q (w 0x17bc2e24797855e 0x1e6e28785308f33 0x1e7639283870cb9 0x17e23cfc5f709e9) (w 0x14c629884f50a1e 0x1e862a285cb0a59 0xf323d1c215055d 0x129438747a58596)))) (q (q (q (w 0xeb438347a78946 0x12ac38b47a98756 0x1c6a3d3c7a70eb2 0x1ea63d487090766) (w 0xac23d5c0cf01e5 0xec433947978f2e 0xedc33a47ad8756 0x5c23d6c7ad0e36)) (q (w 0x199c33487af828a 0x1ece13582a88f63 0x3ca2d4c7990b51 0x10f423247b58f42) (w 0x1ee636980088f6f 0x1bc435980670011 0x1ef60f186848f77 0x15e23dfc5a50b45))) (q (q (w 0x16942bd45798b96 0x1f061d986728af7 0x166c2c8c5ef0b21 0x1f1628685568f87) (w 0x14a43e3c5eb0aa5 0x1f163e285948f93 0x223e5c6d70011 0x1b6c00447cd8de2)) (q (w 0x1f4635b80088f9f 0x14ec10285070ad1 0x1f5611582a88fa7 0x84a2f9c5f309e9) (w 0x15123ebc39b0732 0x1a437b45458a16 0xb3c10947d98f9e 0x1a141dd87188fb7))))) (q (q (q (q (w 0x19bc1dd86f28fbb 0xef41dc86708fbf 0x178c2c547df8fbe 0xcac3f1c52b0fc3) (w 0x161e2f785868fcb 0x1f9e38c84a50edd 0x15223f4c5cb0be9 0x1f842bb45498a1e)) (q (w 0x1fb60a6817a8fd7 0x14ba3f7c5870b35 0xd5426147f18a1a 0x1c24252873886ab) (w 0x1fd60c481288fe7 0x151a3fbc7510d66 0x143629781730a1a 0x1fdc3fcc18d0d65))) (q (q (w 0x1fee38681288fef 0x4a23fec55f0409 0x141c29d47ff8ea2 0x123c26145078236) (w 0x200622184648a77 0x5f2401c19103e5 0xeb41e548058322 0x20262f78572900f)) (q (w 0x2036150880b8b36 0x1624407c5eb0b25 0x204611582ae8b13 0x1da2409c2f706e1) (w 0x14b240ac6b30322 0x206615088178af2 0x206e33a84f90d05 0x207627b84fb0e71)))) (q (q (q (w 0x207e34082f70ce5 0x1d23c9c7930b19 0x208615782a9005a 0x1c32411c1fd046d) (w 0x3d2386c6790776 0x7b434b48258fca 0x7ac33448278cce 0x199a413c82703de)) (q (w 0x19c2414c69d077a 0xedc38347c18f82 0x1b4a3e0c7c10776 0x5fa415c66d0776) (w 0x20be156882d8062 0x80c1fe483180d6 0xedc394483383fa 0x1a6c00448358d06))) (q (q (w 0x20e63688008906f 0x20ee34083db0cf9 0x1c6a41ec3db0e65 0x3d241fc6550182) (w 0x7bc0b988418f42 0x119c128841c9087 0x11f40d2484588d2 0x6340be48478362)) (q (w 0x12ac25387149093 0x19ec05f86589097 0x16942fb484d8d8a 0x14c407a452f8a5e) (w 0x1cd427c87668a63 0xfb426045f7903a 0x94c235484f87d2 0xa241774851849e)))))) (q (q (q (q (q (w 0xa2615782b1049e 0x1ac2285c50b0b91 0xbba2e4c69f0676 0x16da177c20d041e) (w 0x8bc15745b78bde 0x17562f185d4845f 0x12ea2e8c5ef0ba1 0xfac22648538bbe)) (q (w 0x215e2f384fe90ab 0x216608d80010a66 0x174a0a3c13f028e 0x13fc00045d38bd6) (w 0x92441144ff8a02 0x216e00c82ae8a03 0x140615885010559 0x57c0ac485d84e6))) (q (q (w 0x217e2f5854282bf 0x7a40f948618aa6 0x47c432c19910c7 0x5143584867823a) (w 0x143c2ac48698d9a 0xf761f383dc8a1f 0x116a2acc7990ae5 0x12722b9c4010596)) (q (w 0x64433f449d8632 0x16ee2e585ba8f33 0x58e0b0816302f5 0x112a435c5eb0b71) (w 0x154c0e1446188c2 0x6fa284c509039a 0x103423245538a1e 0x16e642f85b890db)))) (q (q (q (w 0x160e2af85e70b05 0x20da2f3c2d707ad 0x16aa037c06f00e6 0x8ac15845ab8bc6) (w 0x21be1c9821290bf 0xaa2438c0730559 0x4e420e4873844a 0x84a43ac46508d2)) (q (w 0x84a43bc34b069e 0xe44437487986b6 0x21ee0b0817690df 0x5fa43ec3ff0989) (w 0xb4c3ed415582aa 0x21fe03982b08fb7 0x22440c2d70551 0x215c2af462d8c5a))) (q (q (w 0x6c2afc2050002 0x2cc04b8093003e 0xb84109401f8162 0x1f4e3e9811a90af) (w 0x220e38380c50ca1 0xe9a442c24b0465 0x17321d2c3a5041e 0x1e141e443a78b4a)) (q (w 0xeec078488781e2 0x222e2f585289113 0x12de27a878b096d 0x17c23c5c78d0791) (w 0x1e3627a836f101e 0x223600e81b70165 0x223e12b825d0abd 0xc82226c2930899))))) (q (q (q (q (w 0x119a190c331065e 0x202c1e248918332 0x11aa449c2bd053e 0x1fbc1e648958816) (w 0x7b407847ef8656 0x222c2c94897819e 0x33c1b988970b27 0xbe4179855e9117)) (q (w 0x157e1ab887885f3 0xdca42bc2dd10ad 0x113243cc25b0182 0x2266235846502ce) (w 0x3cc44dc7850799 0x7b405f80f0913b 0xdc43e183c8913f 0x13d429780f29143))) (q (q (w 0xe9e1d385a28a5f 0x168e1e6880b0539 0x162e2c5859f0791 0x167e19487e301e9) (w 0x3c2451c89b01e1 0xd241e447e58fca 0x17c62f884f4914b 0x16b22b4c5690409)) (q (w 0x10043bb84f50fd2 0x1e241e245ad8d5a 0x16942c747898bda 0x1fa628785f88b1f) (w 0xaa2453c4f5038a 0x1dda454c2ad002e 0xe9c1e245a98b52 0x156422a48ab88aa)))) (q (q (q (w 0x7ca456c2bd0ee2 0x8d419948af8332 0x22a411b48b1814a 0xd4426142378552) (w 0x22ce1a883d69153 0xfe245ac103104d 0x1f0c1e548b78826 0x22ee18984c29173)) (q (w 0x1dda45ec1030ccd 0x1f8419448bf8802 0x158e2b182049183 0xf2a461c40b097d) (w 0x33c0e248c58b36 0x17b42f788c4918f 0x132435945ed89ea 0x232606783728bdf))) (q (q (w 0x10222b3c5670409 0x4ce1f883f50266 0xf2a204c78909e9 0x232e14f87899016) (w 0x812466c19b0c09 0x20341e645838b06 0x16562d28594901b 0x7123f4c7e909e9)) (q (w 0x128c2d645518aa2 0x1fa40e045ad8d52 0x233e11583328fd3 0x14c2468c05101e5) (w 0x206407948d380a2 0x144302481980a2 0xf7610183dc91ab 0x8ca24fc3ed093d))))))) (q (q (q (q (q (q (w 0x804181423383fa 0x8d60fe82348607 0x112a13bc1ff04ed 0xfa420d444b87d6) (w 0x107e1f4841e8837 0x1ba20ec3e90839 0xfb424e406f80d2 0x22160fe8884893b)) (q (w 0x10123c1c4f70f05 0xf94245440587c2 0x88e0fa82228917 0x98a132c1f704c9) (w 0xf84203426383ee 0x12361f2848c880f 0x10ea097c115025d 0x7e417e443b87c6))) (q (q (w 0x52e08b814a85fb 0x1182110c1f50441 0xedc44b446187d6 0x235e0338154912f) (w 0x224a3d2c4fb0f49 0x13ec456489389f6 0x1ec641387b0915b 0x1fba08bc117028d)) (q (w 0x7dc4474147875a 0x168e1d785a283ef 0x228a17cc1f905f1 0x13ec45547ef8762) (w 0xeae1d588a0911f 0x240cc3bd1031 0x141400045038a06 0x141628a80248003)))) (q (q (q (w 0x242012c5130049 0x146c04845138a3a 0x1456299811a8123 0x46a28dc5350235) (w 0x14e408d451d8a6e 0x6ae2a581aa8237 0x812299c5610409 0x15c414342058aca)) (q (w 0x14d62fc84f4850f 0x13f227ac5f509e9 0x17f427e45378bf6 0x14962f5852489fb) (w 0x242012c5eb0049 0x17ac0d540918bd6 0x14862f185208357 0x141228bc5cb0a2d))) (q (q (w 0x169428945058b96 0xa1e2d282868a27 0x148a28cc55d0a31 0x17a428d45238aba) (w 0x14ce2f485328a37 0x158a29cc5dd0b65 0x170c28e454b8bba 0x8162e182048a3b)) (q (w 0x16022aec5990add 0x166428145618b32 0x158e2cc85668a07 0x22a7c55b0a9d) (w 0xf9c1ef40018ab6 0x156e101800887bf 0x11822b2c6dd0251 0x19b400444618522))))) (q (q (q (q (w 0x15be36f80088acf 0x222b8c6e90011 0x193400445818dce 0x169637180088b33) (w 0x224a2d9c6090011 0xedc44545c3875e 0x17763c983f08b97 0x15d22f1c2150551)) (q (w 0x107423545e9901e 0x17ae42a8167023a 0x1e6c44b45f590ea 0xedc45e45f98b9e) (w 0x17f614984688bf7 0x21d2304c267046d 0x205c079464d8886 0x30436fc2a30dbb))) (q (q (w 0x42c302864900a2 0x16241ba47938222 0x224e07986669117 0xabc154802d04ed) (w 0x11ac0b3885484ef 0x235414f48a188ca 0xa7a451c2b305ca 0x1b7602882c10dba)) (q (w 0x42c32480c11111 0x22f620588989157 0x2356295833f1181 0x23663cf87f101e1) (w 0x136026821f0541 0xa720fbc2fb03ed 0x162419448db842a 0x164c1b848dd86e2)))) (q (q (q (w 0x199c060888911bf 0x1f8c07748e18206 0x2396050883691c7 0xcca473c0f10ccd) (w 0x23a6178836711b6 0x23ae08188ab0ccd 0x128417b88d51155 0x43c31381030cce)) (q (w 0x23562b185b49157 0x1632476c33f0b3d 0xbfc45848ef8b76 0xcac02287a291e3) (w 0x228c40b88d08f47 0x1a82451c2e50c0a 0x132c35945fb8bf6 0x1aca47ac6ab11e7))) (q (q (w 0x22d446c48f7899e 0x199c06086b3099e 0x128408581030c92 0x23e62f786af0d62) (w 0x192433380bf11a1 0x44408581030c0a 0x23f626686b291f7 0x23e647c88ff8d42)) (q (w 0x23e2480c0bf11b1 0x1a7a47cc8fd0bf6 0x1254261490385ee 0x1312483c6b3120b) (w 0xd5c48349098816 0x23e434d86a70426 0x241e455869e91f3 0x10a4211815b0875)))))) (q (q (q (q (q (w 0x243635381289217 0x160c17e490f83ba 0x1e3612d878c8b07 0x1dc4488c0110445) (w 0x1022489c2bd053e 0x4dc2024409857a 0xf6c23784b70966 0x242c25085f30bc2)) (q (w 0x14cc2a585b10b7a 0x21ac12d878d05ea 0x11a2202c4a10be2 0xf1415982bf119a) (w 0x12de1ed842288df 0x8c00880010ad9 0x1dc414f891305f6 0x152e15e836f06e6))) (q (q (w 0xe7e1cf83a10425 0x17022d8c4a10f3d 0x1efc23748cd8a0e 0x15ac488446f8b62) (w 0xf04299829f053a 0xf6c23c4913868a 0xf0448988e9122b 0xe0c1c2825b0942)) (q (w 0xad420243c18646 0x189a15ac3c50572 0xe1c1a48649020e 0xcca202c3cb079a) (w 0x244e10a88e985e2 0x132c355491786de 0x16c43df84049233 0xcca202c6b1057a)))) (q (q (q (w 0x30446c491b8606 0x41407e86490cce 0x189c1e582bf0c0a 0x16c43df84a10692) (w 0x10f423740fd8d62 0xad435541058d66 0x16c43df80fd020a 0x1ab435886990d4a)) (q (w 0xf0435540fd880a 0x17cc2bd85d50996 0x128434c86a50b62 0xcd407e86b30d62) (w 0x42430241058b92 0x16c43df83cd057e 0x3f41c386490d62 0x17bc35740fd820a))) (q (q (w 0x92423240fd81fa 0x9442334105849a 0x244414e424988d2 0x87419542b5853e) (w 0x12ec0d4848a8783 0x3f447f44058966 0x10f6083864881fb 0x108a237c09d11cd)) (q (w 0x16f213ec28504fa 0x27c31342858a72 0x9341fc448b8692 0x94c3db453987fa) (w 0x94c45045bd849e 0x244610d83268f6f 0x2476105840d1141 0x1fc447d84db0d2d))))) (q (q (q (q (w 0x1ac435784a10f3e 0x1a8247dc0fd0d46 0x181446888fb0182 0x40c08886490cce) (w 0x1fc407e86a30216 0x1abc35884a10f3e 0x23ee08583a881fb 0x3c248fc817053d)) (q (w 0x132407e48df91be 0x93426240fd8d66 0x101e46a84069243 0x84a46ac3350985) (w 0xd341094923882a 0xd64109492586a6 0xa3c3b9435986be 0x10fc232435f862e))) (q (q (w 0x249e24f84c28ee7 0x11641238135080d 0x125c260413588aa 0x14fe281853e9253) (w 0x1dc2495c4130989 0xbc41b68333042a 0x24b60d9849e86db 0x24be106820f11f1)) (q (w 0x24c620d811f093d 0x3f2499c4970985 0x3440004935898a 0x85c1ba85690046) (w 0x2432068c01105ee 0x246a0f2c1e503ce 0x1a7c0f284e9092a 0x1924267869701a2)))) (q (q (q (w 0x1a941c08383070e 0xd9435786870d32 0x8f42a540d1842a 0x3443c6840905ee) (w 0x115414f8433086a 0x104c35682bd0ee2 0x1a1c34c83ef0816 0x1acc351825b01fa)) (q (w 0x15ec28885c507fe 0x23cc355879f0b2a 0x2068c6af11fe 0x1a5c23c814905f6) (w 0xe141c184cf0ad2 0x10a434386990d4a 0x199c067814a83cf 0x79c474878c8297))) (q (q (w 0x86c10f82190d3e 0x1aa41ed83f1042a 0x16ac2ea886b01a2 0x96c35785f30be2) (w 0x1a8c47f88f30d56 0x112a068c3ff0d66 0x83c41b80e90082 0xccc48d80a5062a)) (q (w 0x108c23883750172 0x8542e285910b6e 0xd9421988ad08aa 0x12a434f86ab04b6) (w 0xc5635682bd0d5e 0xc54267884709d1 0xe041c3864903ca 0x1aa4209840b07fe)))))))) (q (q (q (q (q (q (q (w 0x152a18ac6af094e 0x171411e88090b22 0x96c4568455111e 0xdb41b7454b857a) (w 0xc1448d436d86e6 0x8f415a856b0a66 0xdb4407859d078a 0x10d43c48771042a)) (q (w 0x1ab415e83150a96 0x129c34f86a90816 0x1a941ff80d10952 0x1abc1b286870d32) (w 0x23fc47986ab04b6 0x34607e86b30d46 0x24d211ec2b311b5 0x246c34f40d181a2))) (q (q (w 0x243215ac2150436 0x23ac47f43059266 0x8f448d431581a2 0x15ec18a869f1166) (w 0xd9407e879f0fe2 0x23fc47986ab04b6 0x1a9c35987d7125e 0x199a11ec0d10d36)) (q (w 0x246c10a81030f26 0x104411e84a90d3e 0x1aac12d83650d5e 0x34449788ff11e6) (w 0x8f607e84c501fa 0x56c09982850875 0x10a4121828308a2 0x21ac14e83f10846)))) (q (q (q (w 0x17cc2f8857b0b56 0x129c1ed82b50f3e 0x344497823d0d52 0x1a9447986ab04b6) (w 0x23fc1b280fd095a 0xbd40fb40d18d5e 0x8f605188e683ef 0x10a42a080a30295)) (q (w 0x8c17d84710a06 0xa741b9836f0022 0x166c40485910b6e 0x170c44783c5086e) (w 0x12a434f86870d32 0x1efc1e64011857a 0x13a421984550b9a 0xe041c3864903ca))) (q (q (w 0xaf426586ab0022 0x12f420584130d5a 0x1acc19a88ff07fe 0x34407e86af0d46) (w 0xfdc10a85a28023 0x20043564023866a 0xf7c01182b3057a 0x1a8c359801111e6)) (q (w 0x1abc254869f124a 0x1a6c35380fd01a2 0x8e3e183728023 0x96c48c414b8792) (w 0x1acc47f80110487 0x19240f284e88023 0x11541c083870866 0x1ab42e282bd0812))))) (q (q (q (q (w 0x12f420584130a22 0x34419a88ff07fe 0xf7c1fc80fd0d66 0x22120f2c8f30d36) (w 0x440f242858032 0xbdc48840118d46 0xf2435141e5894e 0x1aa425385110b36)) (q (w 0x34435783350022 0x87c10c81e6856b 0xc561ed825b094e 0xfd415c800f03cd) (w 0xad418a829d0546 0x1aac12d83db0d66 0x16ac2ea886b11e6 0x1e7c2f985f10af6))) (q (q (w 0x1a8c00886a9094e 0x1dca008c6af11fe 0x163c19442b590ae 0x12a415cc2f70f3e) (w 0x4418ac3510d3e 0x1abc47f80d1066a 0xacc234401181fa 0x3f624984c281a3)) (q (w 0x130a1b6c24f1239 0x17bc00843f588f6 0x10260ea81f28023 0xdbc22ac2550bc5) (w 0x11c62c38591064e 0x1aa423dc22b07f9 0x4e420d4503894e 0x152e21f82128a83)))) (q (q (q (w 0x167634f84a90f15 0x8de154824b046d 0x140e26583df0a05 0x1abc35980110d3a) (w 0xcd4351878b0d36 0xcd435786a30b3a 0x11403788928b3b 0x8ac45d891a80df)) (q (w 0x1a7c35485a3919e 0x16de35784a9094e 0x1aa42e1c3db07e1 0xaa43ea85e3842a) (w 0x233c2f183328ee3 0x8b43ca42f185e2 0x954178836e8bc7 0x132c355887d0ee2))) (q (q (w 0x165435980110d3a 0x1abc2f985ab0f3e 0xbc415985ec85e3 0x4434e83650b6e) (w 0xcb2178c6a30b3a 0x4434e82a9042a 0xb5424a82128ee3 0x4d435682d11186)) (q (w 0x1aa435984790842 0x9643b882b3122a 0x1a9c34d88f30d56 0x4434e86990d4a) (w 0x14442e28337095a 0x1e2c2f985d50b1e 0x1e7c2ca836f04aa 0xbc434f86af05ee)))))) (q (q (q (q (q (w 0x4434e83650b6e 0x7ca09ac59d0d46 0x4d447f42598302 0xbc616583ca826b) (w 0x1e2a19bc3a708b1 0x89448d44218b92 0x11ea2cec20d08b3 0x1a7434d88f307be)) (q (w 0x28c08945b78022 0x1ac4250878a8b93 0x108435786b10916 0x108635786b10942) (w 0x1a8a245c5330ad5 0x243a09ac1350842 0xbdc238442183c2 0x4d62f7813488e3))) (q (q (w 0x11923b8c24d0551 0x12442614773851a 0x1e3616a88728f13 0x14423cac4a30f15) (w 0xa342f548018946 0x1dce3b988a08bd7 0x22822f5c5eb10e9 0x134c2688277049a)) (q (w 0x176a439c2d50416 0xcec1e645db8ac6 0x1abc34d850290fb 0x16de2db869e8a07) (w 0x11441f9801307e1 0x11e41b3842303ce 0x174c43586a907b6 0xb1c2f985ab0be2)))) (q (q (q (w 0x23d409a86a30d5a 0x1acc288859b079a 0x4c000488f8d46 0xfcc1f885c105f6) (w 0xffc21d84790292 0x133c232815b0d2e 0x95422184230852 0x1a1c34c82a904ee)) (q (w 0xf6c22786a1070a 0x1bc156415b8d56 0x10cc211825506d6 0x8541f883ff08ca) (w 0x16ac1e682b302b6 0x166c3f8886b0ba6 0x14443cf85f10be6 0x223c26586ab07b6))) (q (q (w 0x140c35785b70d52 0x1acc35186a10d3e 0x1be008869d026a 0x121423983690479) (w 0xfc435883ff097e 0xf6c19a81350b5a 0x17c42e9879f0fe2 0x8f635485f30b56)) (q (w 0x8f410a88e908f1 0x174c1ed83350d3e 0x79a11ec6a90be2 0x199c1b580f50096) (w 0xd24313809d08de 0x84c48286b1068a 0xb6c16882d50c0a 0x1a84353869b02b6))))) (q (q (q (q (w 0x27635583db066a 0x12c423983671215 0x158c2da85bf0266 0x27410a83f1048e) (w 0x174c2d5823d089e 0x17c42f987f110d6 0x11ec35483db0f3e 0x1bc26586ab07be)) (q (w 0x1a9434d869f0a06 0x1acc008869d0d32 0x1a843578383070a 0x175a037c6a3026a) (w 0x102c1fc409d8b1e 0x12a415c86a08267 0x10f20adc06f0d5e 0x189c3518135070e))) (q (q (w 0x1a84037815b067a 0x1be35984cd0d46 0x1e9409ac3a708b5 0x1324037415b8596) (w 0xbdc194406f8d66 0x8ac481837483cf 0x8f615682af04aa 0x91e25482f70b3d)) (q (w 0xae61b785890659 0xd9e11285e31041 0x70a1b5c2f711c1 0xc5403743838f8a) (w 0xf6c2d64315866a 0xabc11e82150d52 0x1a74037892f0fb6 0x8f634d86a70022)))) (q (q (q (w 0x8f21c2c10300dd 0x199c06080f3008a 0x1bc0858649070a 0x1e7c2ca85350f36) (w 0x1aac18a86b10942 0x8f635786a111e6 0x4e425e842109d1 0x110c18ac46908ca)) (q (w 0x1f6c1ad855f0fae 0x1acc34d86a7125e 0xe16008869d00de 0xf7c43a847b120d) (w 0x1f6c47c84cb0886 0x1acc34d86a7125e 0x1ac4008869d00de 0x9da1c2c6af070a))) (q (q (w 0x108e105824b0b7a 0x24bc3ed823d070a 0x1a9c008869d00de 0x8f635086b30d36) (w 0x167434f836b00dd 0x1abc3eb83810d42 0x8f41eb839d0c92 0x1a6c353892f0fb6)) (q (w 0x1acc03780110d3a 0x1acc26686b30992 0x7c425e84e88023 0x7ca037c46908ca) (w 0x137c27284c108be 0x3142c88372847b 0xe841e386490b36 0x94c1c083170426))))))) (q (q (q (q (q (q (w 0x1a9c34d833500de 0x8f423284cf0d2e 0x1ab427c86b10d66 0x181415f893309f6) (w 0x4e40ca819b121a 0x96c11e846908ca 0x13e435884cb0d56 0x1be35984fb0d5a)) (q (w 0x6644868497098d 0xe16232846b088a 0x118c20b842103e5 0x243424b84e88743) (w 0x119c44881950842 0x1a9c34d835f0742 0xe84262435f847a 0x1ac434e806f06be))) (q (q (w 0x1acc27d86ad09f2 0x1b72037c6a10d46 0x199c32486050182 0x90c081810b0222) (w 0x1acc037869d0d42 0x17721d0c6ad0022 0x1aac10d81e507b6 0xffc20584cb0d52)) (q (w 0x110c34f86af08ca 0xcd42af83510bde 0x108627586a70d36 0xf5c3eb84150709) (w 0x1a84353869b0842 0x202210c06f0d3a 0x141c1118039001a 0x14cc2b481b70ad6)))) (q (q (q (w 0x12141c482bb0972 0x13a41b9829f034e 0x145c2bc8793121a 0x7c41f7880f0bc2) (w 0x96c0c08139032a 0x21d4294852b0a5a 0x110c46886ab08d2 0x14406084cb04f2)) (q (w 0x199c324860510ee 0x42c088869f0c4e 0x1abc455810f0206 0xffc12985ef0fae) (w 0x1a6435286a70d36 0x4435884eb0d0e 0x1324357443d866a 0x110c43b869f1156))) (q (q (w 0x1a9c34d843d08ca 0x21e448c443d8d62 0x3044688529101e 0xe0433386490c0a) (w 0xf5c081810b0222 0x1a743508421087a 0xe84359801100de 0x30412188a28843)) (q (w 0x40c08586670c92 0x1a8435983a10842 0x1be008806f0d3a 0x8da121c23d0629) (w 0x84c14582a9065e 0x8f4232840b082a 0x1a9c34d8243062e 0x1ab435984f90d62))))) (q (q (q (q (w 0x13e4358835f09f6 0x90e27d86ad0d66 0x105c23481950609 0x84a11ec385047a) (w 0x8f416882d5120a 0x1ac435686b30486 0x1a9c34d84f909f6 0x192211ec06f0022)) (q (w 0x14aa121c10b06d6 0x4427588eb1182 0x17bc34f86af05ee 0x8f435186a106a2) (w 0x11ec43a42d5866a 0x21dc265844307be 0x17bc35788ab0d3e 0x1acc35086a70d36))) (q (q (w 0x1bc27b86ad05ae 0x1a8c00882d50d62 0x1ab416b8423047a 0x4416a86b109ee) (w 0x1acc11e86a300de 0x1674121869e85ab 0x1bc16a86a10d5e 0x1a9c35987d70702)) (q (w 0x14ec11e86a30d36 0x8f435182d507ae 0x115419542438d66 0x14ac40787e106e6) (w 0x1a7c19f88eb0a52 0x189c33380c106ce 0x1ac408781030222 0x1f5c1ce86490486)))) (q (q (q (w 0x4427583d70702 0x1acc35382d50d42 0x8f4351806f0d36 0x13dc48286b08487) (w 0x90c16b86ad0fb6 0x1acc35382d50022 0x8f4351806f0d36 0x102c1fb401191fa)) (q (w 0x8f6167855e80df 0x127a121c3950bcd 0xc1626082d58632 0xc5616583370f49) (w 0xab219bc0c506e1 0x32c000435f80d6 0x129c28840c7818e 0x33c01183c48197))) (q (q (w 0x5f40af817e8047 0xd9e0ac817882bf 0xdae1ab82b50abd 0xe1617b888b03c9) (w 0xc9e1ba8589064d 0x10121cec80b053d 0x12a423843a18bb6 0x79e25481e6878b)) (q (w 0x101606083b701e5 0x1eb4210c4cd0d09 0x11563db85ea887b 0x11be26289310985) (w 0x62e08e818b1089 0x1eb4239c4cd0e75 0x57a21ec43d0762 0x28c21e44b189ae)))))) (q (q (q (q (q (w 0x7f40ff887e887b 0x137e43081c2898f 0x109a281c4d10e65 0x132439d456b8b72) (w 0x4b409588588b13 0x16b60c386068b3f 0x1d322dac22508dd 0x122c11045b7909e)) (q (w 0x174c23b422183ea 0x122e0ca840888ef 0x10c200bc01707f9 0x28400445b98276) (w 0x16fe05087b88b7b 0xeb43d484cd0e31 0x11cc3d445c1887a 0xb3221ec43d0b82))) (q (q (w 0x10f2239c5330afe 0x934411457f8206 0x176e2bf87c08b83 0x177601b803910b1) (w 0x180a2f7c3fd0835 0x182a333c05300b2 0x1a1e333866f009e 0x1f7a34cc8290021)) (q (w 0xa8234ec43d06a2 0xb0422d46a58436 0x1ac602c85308d5b 0x1ae433780bf0c9d) (w 0x19fc05f865c8f27 0xaf414f47a98d92 0x1ede2a985348f5b 0x13bc1c388b906e5)))) (q (q (q (w 0x63c30d47b989e6 0x202e3a481288f8b 0x202a3fac18d0fe9 0x562414c18d0312) (w 0x1b0c094485982c2 0x222e19d83aa90c3 0xc0a1d5c2f70755 0x4a21bdc37b0622)) (q (w 0x156414f488f8cf2 0x11ac14888548ab3 0xafc3dc429188ce 0x232a448c0c504b6) (w 0x13cc27782bf04b6 0x228e29c82329127 0x222e27782f71115 0x53e0bf814f02bd))) (q (q (w 0x1bfa0c5c4450315 0x198a455c2bf0596 0x110442248ad870e 0xbbc43848c1824a) (w 0x19841a486209187 0x1ca41a486329197 0x238642b846a91b7 0x13cc27782bf1019)) (q (w 0x239e08186be901b 0x23a635f83870c95 0xa722acc25b0ab1 0x19c2d9429d84b6) (w 0xa5a031c06d00c6 0x22b439548eb874a 0x13cc27888dc915b 0x162e2c581e691bb))))) (q (q (q (q (w 0x95e12e825705f1 0xea2479c21b1019 0x1cea1d4c20b041a 0x540be48ad915a) (w 0x10c426883dc91eb 0xbac10582ec8863 0xb9e10782e685d7 0x115a176c2bd0795)) (q (w 0x7640f948f98802 0x23f622f892883b3 0xf5a47fc4170989 0x774401490390ae) (w 0x96c1b94907904e 0xb8e17182129217 0x243e03580710011 0x514212491182fa))) (q (q (w 0x5f402f8008884b 0x19d4088860280bf 0x1dba48cc2c1122b 0xae248ec73b09f2) (w 0xcfc31442b985ee 0xbdc19b49318d9a 0x24de128841e926b 0x24e609281691089)) (q (w 0x24ee19d833f0c69 0x24ec321833d0e71 0x1c241a48630927b 0x6c423f81a4927f) (w 0x83410782e888ff 0x24f449f87169283 0x251624b86849287 0xe1c16588b9066d)))) (q (q (q (w 0x13cc27786610e72 0x22e60528566866f 0xdfa210c1ed0841 0x5fa136c39304da) (w 0xe441bf8031005a 0xccc136824d0426 0x19b445c847f098a 0x22c2136c4c30cf2)) (q (w 0x191245cc333049a 0x133438c873b067a 0x108621081030146 0x21ee0f8887b03d1) (w 0x123c43d87f503e5 0x3e443dc1b1034a 0x130c42780fb037a 0xcd408180a31286))) (q (q (w 0x6240f081f2928f 0x252e01581789293 0x44c447884900be 0x19b40f887bd03c2) (w 0x624447405f8d0a 0x125c02f81f3031a 0xd2434184c30d0a 0x17e31183350cea)) (q (w 0x123c3dec4970349 0x6f419a84c30d0a 0x6924a6c94703da 0x13240de894f8362) (w 0x254e26481a492a3 0x112c2744955837a 0x2566107839912af 0x256e1eb846109d1))))))))) (q (q (q (q (q (q (q (q (w 0x100441d85a90d59 0x8a4112867b0cde 0x246c10a895b0fae 0x19fc33c866d12b2) (w 0x7cc26484cb0302 0x25444aa890703ba 0x1a0c27781bd1292 0xcfc338868503da)) (q (w 0x180c4a686230d06 0x108402f83350222 0xdd202fc1ed128e 0x28c34f42299226) (w 0x189c08186a3067a 0x7ac0de805f104e 0x1a12210c0ff00bf 0x16a60d9888f1292))) (q (q (w 0x7cc0c48945111d 0x123c0f445a98b52 0x4740c681a503e6 0x1a0c26185a9023e) (w 0x41c04f86710676 0x17c19a810f0cea 0x6f4210882703da 0x10864a5817c80bf)) (q (w 0x16a60cc8195111d 0xb9616b82e50d0d 0x11e2483c1c90349 0x27617b81e7013a) (w 0xacc1b987c3100d 0x1cc43f82af04aa 0x105c14848078766 0x244e490833290ff)))) (q (q (q (w 0x248619a84c51285 0xf840fa8217080d 0x1e0c40085de83eb 0x15a402a8000880f) (w 0xf7e10183de80ab 0x11320b3c16708c1 0x28c2df444d87d6 0x16fe49d893e88c3)) (q (w 0x79a400c3b71191 0x4940c541e78766 0x21e61da88788317 0x1eaa464c3bd11a1) (w 0xed40f247ab876e 0x108e127842283cb 0x244a176c4fb05d9 0x7e42c148d186a6))) (q (q (w 0x160e08e88c083f3 0x7d243fc11d10fd 0x13dc20341f58436 0xf061dc83c0880f) (w 0x1b72304c20b0c11 0xeec47646dd877a 0xe161da83849183 0xc52193c3b3064d)) (q (w 0xedc123431589f6 0x45608a859e848f 0x154a1ddc3bb1049 0xc03d455383d6) (w 0x7b43d5407980f2 0x167e1a9859c80f7 0xbb23d5c3af0f59 0x129446042ed875e))))) (q (q (q (q (w 0xae61d982b88f5b 0xa82238c3b308e1 0xeb410d82bf00a6 0x209625586c4875b) (w 0x21640bb48c18d76 0x13c4277814690b3 0xeae06283aa91db 0x13bc1d54913870e)) (q (w 0xf6c1f943ab80be 0x24fe0ee81f29277 0xafc30f49458252 0x170415449478e0a) (w 0x25362af84c29297 0x1c8242ac20b10a9 0x1cc430a86591122 0x6b448346158ea6))) (q (q (w 0xfa41f584669123 0x1c1410d875a92a3 0x2576272846692ab 0x23b242ac8550839) (w 0xc428048ed8436 0x1a841c383aa92bf 0x192435186af0d3e 0x10bc1ef43ab83d6)) (q (w 0xfe429c841e8c93 0x108400a8008883f 0x258e419896182fa 0x5f400a80f90acd) (w 0x1c4a4b2c1ed0842 0xafc02f80a311da 0x25a615e88ec92cf 0x1dba48cc2bd1231)))) (q (q (q (w 0x183a4b5c75b0802 0x28c411496d870e 0x25be01882b10eea 0x1c124b8c4cd0eb5) (w 0x132c34249738992 0x241a4bbc83b12eb 0x25e60f981dd0992 0x25960f589650d66)) (q (w 0x22d24bdc48f0349 0x28c1d548b5837a 0x13021d5c4cd0992 0x22d41d5497d8816) (w 0x1acc0de882701f6 0x25ec26043ab83d6 0x52e1c3814a916b 0x9cc300860f018a))) (q (q (w 0x13cc27785bd01f6 0x180c30584c700be 0x7b41d58965031e 0x180c305887104aa) (w 0x7b416582bd031e 0x25ee15983ab12ca 0x16f24bfc1030c21 0x40c37b8981898e)) (q (w 0x25ec1d5897f0582 0x260e1d58965031e 0xb0437b882d10e1 0x19c0c781030c22) (w 0xacc1d589651306 0xb0437b497b92f6 0x1ac2b349838c22 0x1c442d498580e2)))))) (q (q (q (q (q (w 0x2614417856680e3 0x180c160866f00e2 0x7b4159897b031e 0x159a417c3ab12ca) (w 0xab41d581ed105a 0xeac4c283ab00e2 0x26141d5485b83da 0x13bc1e6497b83da)) (q (w 0x19ea4c3c05f09e6 0xcac10a821b07f6 0x161c285845b07fe 0x13bc4c3859b0b42) (w 0x17c0f684f309e2 0x262641789650302 0x100434189290d09 0xffc1fd898b8cf6))) (q (q (w 0x1e942d0850b08b6 0x60402f84f309de 0x223c0c78603105e 0x25941d5818d0312) (w 0x6841ef498d83da 0x19ec1fc8155131f 0xffc26286830802 0x2034285804508b6)) (q (w 0x85419787a50b42 0x19c4052898d0ace 0x17c27984ef1312 0x63c301882f0302) (w 0xeac0c68189111e 0xf7a406c1ed12ca 0x26260d0897592ea 0x6340c4888f07f2)))) (q (q (q (w 0x262c0f689650756 0xeac0c68189111e 0x262e1ff81ed12ca 0x13c41f881a112ed) (w 0xeac0c68189111e 0x1a124c6c1ed12ca 0xa1a4c8c1ed0992 0x7dc01e838b0872)) (q (w 0x191c23c851b0a66 0x19cc097810b0a7a 0x1a141f984cd0262 0x26443408977090e) (w 0x1e0c25d898d0432 0x17c0f584f10d06 0x69c33b86650cd6 0x19d40c68189111e))) (q (q (w 0x17443bd85cd101a 0x202402685c70bc2 0x6044c5845b0b8a 0x63c30184f309de) (w 0x216c33783ab12ca 0x9b201ec82f03da 0x2344126891b06f6 0x130c07e841b0932)) (q (w 0x8664598351098a 0x864338821b0655 0x13cc27883ef007a 0x223c227805f037a) (w 0x19d41d5818d0312 0x7b442d866f101a 0x262c22d85c50b0e 0x13bc41789650302))))) (q (q (q (q (w 0x542588672807b 0x19c405381e70006 0x107a10cc4c306a2 0x43c340821912ea) (w 0xf433d81a10362 0x262c22d85c50b0e 0x216c337880d0cea 0x60402f81bd09de)) (q (w 0x624447882f089e 0x7b44b283ab031a 0x223c4c4841e807b 0x63422781ed0312) (w 0x256a10cc9650756 0x7741ea83d30996 0x12cc242868504db 0x100422d85c70bc2))) (q (q (w 0x13c427782190cf6 0x223c417818100be 0x25941d5818d0312 0x8660f68683007a) (w 0x7b433a882f130d 0x640aa8566850f 0x19ec20f83fb07be 0x1684285845b0802)) (q (w 0x604277897b050e 0x63449b8683105e 0x25940c7821905d6 0x7b41d5803d089e) (w 0xe9c14342199322 0x130c1ff83d508b6 0x13bc10c81b10982 0x624447882f0302)))) (q (q (q (w 0x7b44b283ab031a 0x1d34094403d807a 0xa1e45183fc8433 0xdee00182750a01) (w 0xf41d5806702fd 0xd844618286874f 0x130c26082530836 0xf7c1d3803110f6)) (q (w 0xc0c781bd09ae 0x3ec081809b0146 0x6242db81290342 0x259401e8067031a) (w 0x1c0a1d3c3ab089e 0xfec3ac88ed10ba 0x1684285845b07fe 0x1ce40a383cd042a))) (q (q (w 0x28c08183a70e2e 0x13c4277800300ce 0x25940c0805f09e6 0xe9e01e882f0756) (w 0x16f400284cd0f99 0x1f3a1d3c03d074e 0xbdc46e83870206 0x15c42cc80c508c2)) (q (w 0x15943e581a101f6 0xf402f85bd000a 0x25941d5818d0312 0x79c38443d3874e) (w 0x130221cc7370e36 0x142c22d83ff0362 0x13cc27783cd0b42 0x4a4417818100be))))))) (q (q (q (q (q (q (w 0xeac0c4818d109e 0xffc49444b192ca 0x142c46e845b115a 0x1c242c680c505ee) (w 0x1cdc21c871b0caa 0x17c27781030962 0x28c1d3882f0302 0x213c09480fb0342)) (q (w 0x25941d5818d0312 0x4dc0fa44b1807a 0x201c00f845b0e06 0x85413f85230a16) (w 0xe1c3dc85a70b42 0x1e940a38315018a 0xcdc39c866105e6 0x190c38b810301f6))) (q (q (w 0x1bac3a5861d0e52 0x26c05184b10d26 0x17c27984f109de 0x63c01e882f0302) (w 0x841d383ab12ca 0x25bc0bf413787a6 0xcac3e687bb12aa 0x7ac27984f10e32)) (q (w 0x28c05083ab00be 0x116c2e28587007a 0x13bc41789650302 0x7ae2668438828f) (w 0x6840a38103079a 0xf4051805f09e6 0x17343df85c50b0e 0x20bc4b2818108b6)))) (q (q (q (w 0x25bc37c414789de 0xcac033821b02fe 0x4a43fd85bd0e7a 0x13cc27881470aca) (w 0xf405180a100be 0x161c1d5818d0312 0x25940c0845b0b8a 0x4a20a3c4ef105e)) (q (w 0xf9c0fac8d7131e 0x51c419841f0b7a 0x62401e84ad089e 0x4dc4b283ab031a) (w 0x1d6c2668614828f 0x235c0c780fb0206 0x5fc4b786fb12ca 0xeac050856f00ce))) (q (q (w 0x4dc0a38401007a 0xf9c0fa855a828f 0x6240c68147083e 0xf409b84ad0142) (w 0xf61d58965089e 0x8f409bc2ef06c1 0x107c14384c310e2 0x6c40d083df0a72)) (q (w 0x5fc01880a30136 0xc03388d70252 0x6343a285bd1066 0x20cc0c781910312) (w 0x51e01e83ab12ca 0x31427984ef0295 0x197412a82730e4a 0x40c07d85010e6a))))) (q (q (q (q (w 0x131c05180a10b7a 0x51c01e805f00e6 0x17e4b283ab0322 0x18644b381030e69) (w 0x1bfc0a38755031e 0x25941d5819100be 0xeac01e8799007a 0x5e201ec1ed12ca)) (q (w 0x96c48f405f838e 0x10843e8414781de 0x17c0c888f5007a 0x44a0a5c1911006) (w 0x179a0f6c2db05ae 0x24b20fac2a906fa 0x7cc26284c10632 0x4a40cc81d9082e))) (q (q (w 0x122c427819f0346 0x16a40f7890c85b7 0xbce26c83de85df 0x209a18ac0c11115) (w 0xbba19bc14b033e 0xcdc0a581950332 0x7cc26a890685df 0xcdc0a58827074f)) (q (w 0x67c094414b85de 0xcde0c4840885df 0x1c021d5c313093d 0x7ca1e9c61b0582) (w 0xc7423743e7831a 0x106c12887708963 0x8dc0fe82a88a67 0x229cc3d5046f)))) (q (q (q (w 0x1fd2000c0bd0176 0x65c17740bd833e 0xbcc1fe453d8326 0x163619780a685e7) (w 0x166627984ef1149 0x130a2d0c33f03cd 0x131224ac495062e 0x19a2127c251049e)) (q (w 0x29a2e6c03d099e 0x127a2e8c35106ba 0x1a1230ac1a3033e 0x241c0f945cd8b9a) (w 0xe9a3b8c1390e9b 0x180a1d3c11f0272 0x21541484799830e 0xac01882ac8f73))) (q (q (w 0x71e0e381f28057 0x13123ddc2b30541 0x203620b8807860a 0xc1620983051255) (w 0x4a2316c0a10c59 0x1d04094482f8c72 0x215637c81288e83 0x14c12d839d078d)) (q (w 0x1f3c41c82bf073b 0xcd41e882a9087a 0x130c37187cb08c6 0x132c26683810982) (w 0x1a6c2d988fd09d2 0x7f400381ff0aca 0xf434b43c7800a 0x2fc32945658022)))))) (q (q (q (q (q (w 0x1b8e079807b0d37 0x17241b0450d8a1a 0x10541e8839f016a 0x12542db84c10986) (w 0x6541e384ad09d2 0x200c45781f30336 0x5142b587ae873f 0x117c26043c7807a)) (q (w 0x4a21cfc1f3073e 0x22bc1cf83ed092e 0x1eba1cfc1f3032a 0x16dc09444958a92) (w 0x7842e4c4ad0ad7 0x130242dc39f03ba 0x216c1cf841709c2 0x216e24784c0873f))) (q (q (w 0x181c35c83870739 0x1b1c32586bf0d7a 0x96c38d439d887a 0x33c34d485d8dee) (w 0x172e12d85ca8d37 0x1e2a438c4f90bd9 0x18a427c887b8692 0x1e3a445c43d0d7e)) (q (w 0x33c32348a389f2 0xedc33748c3818a 0x30432548dd876a 0x5c43d0807a91db) (w 0x1cbc09448fd807a 0x1cf639e8128921b 0x159248fc95d03e5 0xbec04845fb8bf6)))) (q (q (q (w 0x50c08a80918126 0x23f42868529027a 0x196c1db804f080a 0x42c31e867d1186) (w 0x185c0d3810f0206 0x1cfc370875f0ea6 0x954213450d8e82 0x1a1c23282ad0866)) (q (w 0x16ec3d7804505ca 0x230c0e285550a8a 0x1324265850d028a 0x17ec0ca819b0302) (w 0x133448f81990322 0x4ac08b4427899e 0x5cc0b882fb025a 0x14b42e9854508f2))) (q (q (w 0x69c02784050a52 0x19a432584a107b6 0x1b3430386c510c2 0x1b1c36586c10d6a) (w 0xe7c081810b084e 0x66c0c084c90996 0x6640c885fb032a 0xfe426784cd123e)) (q (w 0x45e26484cb07be 0x712095c1030295 0x1f1c0858653017e 0x19cc02787af0a86) (w 0x1af430781450206 0x17ec09581170e46 0x60426584cd099e 0x45e48f81910336))))) (q (q (q (q (w 0x712095c04f11f9 0x109e01e85430f8e 0xf6c490809d0e11 0x3fc1fc87310146) (w 0x12840a2812b0cea 0x1ccc39c86110d46 0x10f439b871b0d7e 0x1334267839f022e)) (q (w 0x60426484cb07be 0x45e48f81910336 0x248438081e70de5 0x28404d80a30a02) (w 0x11412a825b07f2 0x163c2ca87af06e6 0x10f42aa85570a8a 0xf41df81c5007a))) (q (q (w 0x1284453450d828a 0xe1c330865f09f2 0xf41df843d0a1a 0x1684310450d828a) (w 0x1f8405180ff0ca2 0x197c27c84a10be6 0x10f428680c50cc2 0x18f2286c03d077e)) (q (w 0x13e41c380ff10f6 0x1d7c3b0865b0942 0xf7c1cf803d0a1a 0x15940c084c90996) (w 0x133c08b83bf087a 0x143607d891f0322 0xefc35c82bf0739 0x28c35d439d8c0e)))) (q (q (q (w 0x16642cd858703ce 0x3fc314888b0692 0x1b2c36688e90942 0xefc264839f0a1a) (w 0x143607d84cf022e 0x73c45380c30229 0xfe4390855303a2 0x15243d7816f0092)) (q (w 0x128401e84f90a6a 0x183c3948653028a 0x1c9c35e86d50e3a 0xe7c07d850d0e46) (w 0x132426583df099a 0x10f42b2819b0302 0x6442678117077e 0x125429a40c3923e))) (q (q (w 0x19cc25084f9009e 0x1c9c35e860f0e52 0x12561df843d0e46 0x454453808f08f1) (w 0xf6c212855302ba 0x16a41fc81a70cf6 0x13c024866b0cee 0x6040a287af02de)) (q (w 0x17c443585f30baa 0x1260a585350a92 0x19f4047c04f00f5 0x52c3cf87f10092) (w 0x231a024c3bf087a 0x185c301815d828a 0x66c2f887c70092 0x12840a583bf087a)))))))) (q (q (q (q (q (q (q (w 0x514095404989f2 0x1d7c30d868102df 0x18740b786828a1b 0xf7c28680490ec2) (w 0x1b12024c19b0302 0x32409f811507f2 0x3cc0b88173019a 0x16c429a87f10a92)) (q (w 0x13e425081a7009e 0x1b3430388610cd2 0x1b1c36586c10d6a 0x30c0a584950092) (w 0x45c1df843d0aca 0x6640cd81950322 0x13241ef891f0302 0xe7c26584cf099a))) (q (q (w 0xbb402c87868093 0x3261de86de8187 0x1732066c03d0fd1 0x2fc066411783de) (w 0xfb41f484be819b 0xe0e1c18372827f 0x3ca25fc5270a3d 0x154e067851f809e)) (q (w 0x88a030c061045d 0x9cc15642238ada 0xd761ae84c28adb 0x1f022ddc0bf0ca1) (w 0x18322eac7df04e2 0xb3c30445738ae6 0x196e0d688028bf7 0x1232335c59310f1)))) (q (q (q (w 0x1e6c464430b8616 0xf41c385ec891b 0x1b560f087fa8cef 0x11a442882930425) (w 0xf40a287b68dbf 0x11d418584788dc3 0x1b560ee86d48617 0x5c236fc3170dbd)) (q (w 0x111c491471d8f42 0xb8a223c46908d6 0x6fa16fc44705be 0x10841b341bf828a) (w 0xd9e250871485c7 0x14ec42d82530a81 0x106c12984c2888f 0x10ea235c929092e))) (q (q (w 0x16403d443b919a 0x106620c82128a83 0x137e0a284df0f5d 0x129625284a90ed5) (w 0x237a39fc7870799 0x1da2192c887064a 0x251c43e47a18596 0xaf430c47b78ede)) (q (w 0xbba3f4c8ab0c16 0x221a42dc48b082e 0x11dc29448798182 0x11de254840505ee) (w 0x185243dc41307f5 0x16407a487d863a 0x9ec02b8054910f 0xdcc20282fb060e))))) (q (q (q (q (w 0x203c120879b06e2 0x17c42f685350f16 0x236202ac0c1070e 0xe1c43c4307864a) (w 0x163c1b48328864b 0xda63cf878b11b2 0x15243cc4a10a69 0x96c064488b8942)) (q (w 0xaf409a82ec9157 0x19740608724826b 0x19ae3358404918f 0xe342b448cd870e) (w 0x33c183438f871e 0x1eee10a87ba91bf 0x12ca48fc4a90cbd 0xfda1f0c3e507c2))) (q (q (w 0xc1a1f2c20303fa 0xfde393865f0182 0x1d82490c53b0349 0x1284380486990d2) (w 0x24b630a84c29247 0xd9e25283670e2d 0x7de1b981f706e1 0x1d5a252c0070add)) (q (w 0x212e425870f0952 0x1f4a48fc91f0ca1 0x24de34787430dca 0x3ca233c16908cd) (w 0xe7c3b0495b817e 0x1b724aec7630eba 0x185a36ec25b0182 0x2596363867d0aa6)))) (q (q (q (w 0x1bd433980590dc5 0x51430b49678d7a 0x77410c496f8c0e 0x1e6433f497583c2) (w 0x25de20289668f33 0x1bf24bdc4fb0ed1 0x1d724c3c6b90f5e 0x1a124c4c6c9028a)) (q (w 0x6724c5c6cf00f6 0x1b2a4c6c11f0246 0x19a2286c4a10a1a 0x1b224c7c6b900b2) (w 0x61c30545ad8b5a 0x25dc325460b8dfe 0x26462a4817092ef 0x61c30380bf0c01))) (q (q (w 0x16ec35d49938f52 0x25964b287228b77 0x14124cac16f0c39 0x23b4183450584c2) (w 0x6540f9430791be 0xda619e836891bf 0x186c3d2804f0f0d 0x265e19e84a90eca)) (q (w 0x1e3a4ccc04f0a61 0x104c45a499b8596 0x1ca41928660916b 0x7cc0cd8112933b) (w 0x26863a28128933f 0x16415e80bf1139 0x188431f862f0c52 0x18bc1a48702913b)))))) (q (q (q (q (q (w 0x268e38f81288c5f 0x17fa4d2c3490d99 0x18bc15f861d0692 0x7024d3c3c90796) (w 0x4a2441c6bb1106 0xd243b746138c26 0x25da4d5c6451353 0x18a24bbc669131e)) (q (w 0x251c1e6498f934a 0x1e6c2a08704934b 0xcf438c49ad8b4e 0x26ac4d249af8c8a) (w 0x183428f86709363 0x7b60f684688a3f 0x47c09c81a3100d 0x18bc15e87809367))) (q (q (w 0x26d61df83c90796 0x26de38c84ab0eb5 0x1e8a4dcc1ad0349 0x1e8e2f985310fc2) (w 0x26f63c789bb8566 0x26fe25484d30ed9 0x26f44e0c6b10e09 0x26fe08b8685137e)) (q (w 0x14a43b187c702b9 0x1cac3b6889709a2 0x26fc08b84a90d9e 0x1a1c3f4873e9387) (w 0x13241b3473f822e 0xc94084891e938b 0xe7c2648727132e 0x2714254833d0646)))) (q (q (q (w 0xc8c08b89c3099a 0x13543b64997867a 0x265c26789970952 0x1ac43c988d8932f) (w 0xda439549c3822e 0x45c2648369937e 0xda24dfc997067a 0xda64cb833d022e)) (q (w 0xe824e3c21b0775 0x13341b443a1861e 0x79c3f188969393 0x1ac435c86f50e02) (w 0x265c19e81171392 0xcf44de49bf937e 0x265e4df8117132e 0xda64cb84cf06d1))) (q (q (w 0x3d407880590f25 0x26fe15e878e932f 0x7a40f981970225 0x106a4e4c11d023e) (w 0xd4e26184c106a6 0x1e6c4bb889712cd 0x59407449678b4e 0x26d24bbc1df03e6)) (q (w 0x45c1df88ad12ce 0x149c2cd89a492cf 0x166c452876e934b 0x26d61df88ad0a4e) (w 0x26c24c5c98b0e55 0x1e1e08b86870f0e 0xcbc1fe49b18212 0x272e240847d0986))))) (q (q (q (q (w 0x42402c89b501e9 0x2a408b87870e0a 0x65423381f28f0f 0x1c644e5878688cf) (w 0x1ada4e6c36909a6 0xf2416f86d7135a 0x7cc0ef88ad0226 0xd4c0ca8335069a)) (q (w 0x68423e856b0986 0x2a41df84ad109e 0x27341b484d30e32 0xb7c269878685bf) (w 0x26b64d889c885bf 0x21fa4d8c3bf1396 0xcd439f89cd8332 0x120c46882350666))) (q (q (w 0x272408480a509a2 0x272211ac9b1077e 0x8d44d648d18212 0x2a41df871905be) (w 0x1e8430f423586d2 0x185a3d0c3cd05bf 0x13c307860702ba 0x169c3cd850f01ea)) (q (w 0x33c39549ad8f42 0x5a40f649b18d9e 0xd4c0ca81f303be 0x272c0d0812908fa) (w 0x26ac4d649cf909e 0x227c46549d18152 0x1e544ce49d3931e 0x26d4078884d13a6)))) (q (q (q (w 0x10742334795915a 0x1ffc23d89d110e6 0x273c26881a10902 0x8d408b83690e32) (w 0x1e524dac0a909a6 0x26d4240847b0212 0x1c6405483bf139e 0x45c1b484d3046a)) (q (w 0x1e442518766936b 0xe8a4e7c3cd0f4a 0xefc3ca49d1851e 0x1e823cac0a9022e) (w 0x45c4b249d39352 0xcd423e84c292cb 0x26b626889cd135a 0x1e6c07a804f0c3d))) (q (q (w 0xccc19a83cd0b4e 0x27362f582b3054a 0x1f1c3b181bf0d9d 0xcc02280f50a52) (w 0x3942078483139a 0x7cc14881cd01ce 0x48408b819910e6 0x55c1df88d11392)) (q (w 0x3960b6811d09a2 0x13c30780cf0c0d 0x1e6c073c0f501e2 0x1f3407289d30b4e) (w 0x45c38c80a5135a 0x234411a84d306d2 0x13541df80a9136a 0x4860ed81f281cb))))))) (q (q (q (q (q (q (w 0x8d6091819d0226 0xfc045810911d5 0x2494216842b046a 0x20cc1fe897d0012) (w 0xfe26b84c3109e 0x208434389a501e9 0xfc1a9819b08c6 0x5b438c80a5065e)) (q (w 0xcd42608117077e 0xafc4b7403f8986 0x261c241c171079a 0x14b429385450b36) (w 0x118c410868701ea 0xcbc1fe83530336 0xfc1ef8719014a 0x130c2608181066a))) (q (q (w 0x6940d681b103e6 0xda4054811702da 0x26ac44d403f81ca 0x1f5402282b301ea) (w 0x21ce23d842d10be 0x1dfc3b584a70d61 0x2a41df83490c5e 0x128425187569137)) (q (w 0xd9c35886f28eaf 0x234608b89968de7 0x1d92475c4a10ed9 0xf342508705057a) (w 0x2344293859b0ede 0x18324b7c9a91386 0x23624cbc3671332 0x26961b381090b76)))) (q (q (q (w 0xf7c4d4c47b0e31 0x18742538998935b 0x26d61a4877f0ed6 0x273c3c884a30c39) (w 0x1fc42cd879f079a 0x129c3b549c38a4e 0xc842a588749393 0xacc41081fd044a)) (q (w 0xc861e483cd0702 0x1dfc3b584a70f3d 0x1fc42cd83210692 0x1e1c07388730a4e) (w 0xefc0b6819b09ae 0x259a190c0a9022e 0x222a5c0a909ae 0x152c15681ff04ea))) (q (q (w 0x8d404580870212 0x5b438c80a50642 0xfc1b480a9077e 0x7cc0d781b1024e) (w 0x6be07281a5035a 0x354151825506fd 0xff400482150662 0x226c24142a39066)) (q (w 0x261c4d383810546 0x149c2a285790b36 0x1a1c05280f50a5a 0x2a408b87870de6) (w 0xa8e07283df06d2 0x242f580d506fd 0x20840fe82250662 0xf241e683810566))))) (q (q (q (q (w 0x186c250861c81ab 0x1e6c28880f5009e 0x352190c5a70b36 0x265c0528321136a) (w 0x66c15189ad09ba 0x45c1df816d133e 0x60409383690152 0x3940d281ad03e6)) (q (w 0x11ec2b6879481ab 0x42405287cd12de 0x8d44d2808b010e 0x7cc0d783df01aa) (w 0x5b401f81a5035a 0xda40548117077e 0xaf4382403f81ca 0x23ac28840d5879a))) (q (q (w 0x1b3c0a28762824f 0xa8e08f81a4835f 0xbba01fc03f01ca 0x1ffa190c84f0916) (w 0x152e2458483833e 0x15b63ab89c90eb1 0x1022379c54b007d 0x1bd23abc2ef0a7a)) (q (w 0x3c402c864f0182 0xf242d3879b01ea 0x1cfc08484db115a 0xf7c4d48117077e) (w 0xfc379836909b2 0x94c493478781ca 0x67c403841b041a 0x120c09287568f2b)))) (q (q (q (w 0x15b43cf87bf0f42 0x45c37987870f2a 0x241a092c03f01ca 0x664379c1f3023e) (w 0x1e1e08f880c8eaf 0x1d9a406c4db1159 0x1c0a439c7650942 0x1e6c443489b9246)) (q (w 0x21cc06a85a71136 0xf7c4d481171382 0x35608f830509b2 0xc1637d84a70e01) (w 0x1bee08f89b30e99 0x20323a6c1c903e5 0x187c0cb81f303ae 0x1e2c1df8531009e))) (q (q (w 0x45c06a86fb0ada 0xfc092875706d2 0x142c35640d581ca 0x75e42782ee824b) (w 0xc7c08980d301d1 0x127c0c98165063a 0x75c09181d50812 0xefc38c80a50f9a)) (q (w 0x2a44d583350986 0xda406a803f01ca 0x233c189891a83af 0x1bec4d542ef8456) (w 0x39401f80d503ae 0x78446f403f8152 0x396095861c81ab 0x26740f981090302)))))) (q (q (q (w 0x25d436688690e52 0x143425941d782da 0xf241c084e9090a 0x14ac29385e10b36) (w 0x60422f80e7092a 0xefc4cf81f30212 0xffc266839f022e 0x77448344958092)) (q (w 0x45c0eb84950a1b 0x75e2668757073e 0x75a24ac51110a5 0x1220ebc4c90996) (w 0x7cc0d884e908be 0x75c01f480d83ba 0x75e01f84cf0152 0x7cc08481811329))) (q (w 0x25d446d839f133e 0x1d841df8757099a 0x263c26484cb073e 0x75c1a484cf073e) (w 0xebc03f0152 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,123615100178952994481725446),(8,95663820357678),(11,127008760782983),(15,381132868086438622484051445136945460682762),(17,21269615559050744215698446167692501023),(18,126033247002113479417102347),(21,114363102224523),(30,516155),(31,623969537092509820115260530713),(36,16980517096),(38,100949106390483070995275783),(42,11693328999160442753600325697767295731568692420637),(47,103916399624367),(48,1040445877024596103),(49,96217938911248),(55,1121528813870399686),(56,114363102257287),(60,927837191354318991),(61,1288079525166702606),(71,10551947470166701629457),(72,126034759855805555414343699),(78,35667554871172960487145559),(94,125356876374191),(97,279803768798023857342672920607),(99,123615100291544634567647238),(100,23879015370797896071069710),(101,15237587128865224638526),(102,38689980082640883326115869),(104,132506990280785),(106,16980517037),(114,5030394144708060616257149094674463),(115,708167595791243879979822735391),(126,136905506881717),(130,132506990485703),(138,2089335797133173826439968242941962),(139,10603716655),(140,1612353544764842019),(141,14905419600110310195234),(144,12148146333),(146,128453091209501157257248785),(147,124830889124165098591207486),(149,27505239328232134907518993),(151,1324083581899038726),(153,136905372786914),(154,38689795660256485684404272),(155,594278926709731764407953981584),(159,16711983320),(163,264947581521500075432136097806),(165,16174530623),(167,837765749569339530),(170,129204361478283),(173,316946806048821131826755403793),(174,94904624852841818969464863),(175,1053944579131293834),(177,103915594293390),(179,130307833077937),(183,32342123247851515010080785),(197,9335169526511208620205),(213,15385107008019648389140),(215,1135035761440448555),(223,11585037197538614534191),(227,12550799531),(235,596734856228231454067479797785),(236,16980074672),(242,103367400792108542938767439),(243,1540294300586934359),(245,103372492719546360958550104),(246,72846488427326089177825432),(250,72846082653021656684552390),(251,470969905499491962500187657180306317983750),(252,282280555275775397087943393298),(253,1612353544764842051),(258,14794739153262386675778),(268,1116991675178483832),(272,247614002861602096447494873094),(273,15053002578592818323462),(276,856719797112265680298453819418),(279,1040445877024571527),(281,963883583378350214),(282,594278925381386024572964503696),(283,8486479672687237652682),(286,75264044999737504878420162),(289,9335137992516986142927),(291,34759975017706604036612110),(292,132506990485680),(295,16711819465),(299,2028466291749516073564784185065478),(300,1540145),(305,12175256455500821782538),(306,12175328519691929477130),(310,76473561115158092832972972),(315,8634058125577939419334),(318,1630361895557636173),(322,119311374598343),(323,1040455773099507846),(324,72543814295617704243101838),(328,9298244509318241452204),(334,100949253964441708053258310),(337,16241868969),(346,596758131887771846590951170242),(348,35667554844149713186930758),(362,1135041812513890484),(365,16712081595),(367,1135039057157169233),(369,1053944579198673068),(370,8892344068353730928655),(371,8265100726655300206736),(373,1080987069898670224),(374,1585329197751697487),(375,74055635715979087561023695),(376,106390195001530327535157265),(377,133056410730683),(380,2028466291749516060052333485178886),(382,12470512451469814947858),(385,133055538430163),(386,1089997567486255182),(387,30907715274839433682184922111112888351),(389,112443752355271892504690740),(394,2454456317570733495200563322937373),(400,136905372426408),(402,316941969976580766937821470749),(403,292181355580764792915323568154),(411,12550791341),(425,9187577558973267239080),(426,136905573982361),(428,9187505488733100589209),(430,136905574064281),(431,936862535503962251),(435,136355683942519),(436,391227741619499571498249871385),(437,616566986015765833424005963970),(438,9298244509318174679241),(445,8671005660219421343883),(449,1906774311216278323433512003518490),(450,284757342233196325944452268058),(455,123314123386407213708361757),(462,38884340952089902338810253204984905775),(463,16980582641),(464,34346715889685198613663901072164325590920558346306),(466,1135030266232520860),(467,15637897385),(468,1135028616763613340),(469,1135041812513841332),(470,100949106403997718168330257),(477,35666558697440188184125454),(480,12618104419557713764359),(482,8377150211930636942867534420050007),(483,32644945066125572801159182),(489,8929151952371149840465),(494,16242229475),(495,16242262243),(496,13872528070710259392600),(498,15571148995),(499,12617900201),(506,136905506881747),(507,329429555806726416867765842978669123321887),(514,10551947471814895312910),(515,36574286196931022201487422),(516,12550799533),(524,72846377841457033391915177),(525,1080992019110232232),(526,1117020816129196200),(527,1117024664487215272),(528,11812593803),(529,9335137988668561154249),(530,13355929156955920621615),(531,166579971375130),(536,1062978720112394410),(540,103372086810108647520862296),(541,277331515718200797126260490274),(542,1835103),(547,9335174031211019157681),(549,1080994218401956012),(550,1135037413930541228),(554,41875712501564385193265023557654118603),(556,73148055839996933675016393),(560,10671439958),(563,16175136941),(565,9335174029561080225960),(567,623997044361407791259610415304),(568,8377150211930747717907568852140119),(569,2271877492634163252127011237855298),(571,287236849089221413035030323214),(573,127008761372879),(575,16443400378),(577,138551015866536),(581,16174768301),(582,15975236186289975017489),(586,316949224417000720346363969592),(590,1117027414004408500),(591,1135041812513849524),(594,126456924520550),(600,5111783788315420822729688700616904),(603,13355960682703672369226),(607,2351385),(611,113812541137055),(623,264937908971150433195214979086),(634,1909596618668884030),(638,1819525176011653216),(639,14351864145614343323654),(640,8486466158039661658246),(641,133605696028768),(642,1052281375515744511888757719051),(643,15089887040847405711394),(644,15385435771892159299610),(645,3481969),(646,16980525245),(647,3547451),(648,1860057022767808574),(649,1932089321863675923),(650,14315123789751604543522),(651,3481873),(652,3547409),(653,14499591230488700059682),(654,14794739135668052885538),(655,5801299032739074844463299578683418),(656,3449113),(657,3547417),(658,3416349),(659,3383583),(663,38689980082641980958654478),(664,4722897959306882441230),(665,8855486620551492485288),(666,1945625415687847998),(667,1801510777502171232),(668,8486515703133926711498),(669,139104933011672),(670,125356876374161),(671,10883876259756947619846),(672,10551947481162623344671),(674,3481903),(676,3547439),(677,138554639868072),(679,3350841),(680,1589804757282013210),(681,708130115585585138058687406097),(684,111527354886069713331937294),(685,15234842758),(686,3318091),(687,9187505493132019597506),(688,3318097),(689,14942313105852063088706),(690,102266259095598),(691,86870680715294),(692,15052993570294320398402),(693,98967590600824),(694,136355684073591),(695,126453099315302),(696,133050169081970),(697,61148828598326733016084066016172884016),(700,3481935),(701,3514703),(703,1302623),(704,131950657454192),(705,9150670557278186635437),(707,3383639),(708,16309289056),(709,316947410253463010211216949335),(710,977390531150807174),(711,3514711),(712,3383643),(713,2842911),(714,3514715),(716,12987052816778924646425),(718,8929206035155875651785),(719,9187568539678377894089),(720,12618117945200271351833),(721,75264561535593716735729871),(722,128652122570858),(724,1085466478122352670),(725,3449191),(726,8855274904080005603375),(728,15790989454375851376702),(729,79174099320848),(730,41875732786451682312181585703694098631),(731,1876088),(732,1062978719843958827),(733,7896044218846057586715),(734,13020422282),(735,1008923974476701785),(736,1049465171377447046),(737,108203214805083494590242886),(740,136901278662824),(741,3948017612972643278879),(742,10603716638),(744,1121520016837296262),(745,3416435),(746,1058463573800632415),(749,14631485535),(750,16616688715103144019930474951534026758),(752,3449209),(753,118211460325511),(755,1085491220020134095),(756,2842959),(757,5111781311226121239412233716981960),(758,38689980096170376120893502),(759,8855486618351999434920),(760,1873567821649920062),(761,1891582220159402046),(762,5111781311226121239412233716990152),(763,136355549806721),(764,202866002714655),(765,69521536649080326875357378),(766,1085489020191482032),(772,69521315265630145689002178),(773,8855364976073895190575),(777,810742502202146832),(778,138554908508347),(790,87421376086040),(791,9150512885652569923662),(804,16242204843),(806,626472622171585122908373622984),(813,16174719151),(819,711647911263723535),(821,264946977058585755172072562702),(827,316948316947827720632603729949),(835,927828394320977935),(844,927837191353647150),(845,981870484633411611),(846,1121515618052587615),(850,100949106390486919353589774),(854,111225898279992691517685777),(856,38689980082651328888037407),(874,1139528366153859158),(878,279806791001833873330267201553),(879,72846193342493847952310448),(880,38689980141206370246942767),(881,708167594684214037983493611534),(889,16241787049),(893,1135044011536900265),(902,125908443971679),(910,10588710347877613125646),(926,1035926881885814886),(927,39881018441158406897711222177040556063),(928,1053941280395296874),(934,1532080),(939,16242319529),(952,133056544800937),(953,9298244509318241714379),(954,113813011112078),(955,13208413749512468447302),(956,91276186993368266130579473),(957,3383655),(958,9150621011627119288416),(959,9150621011629736509529),(960,9150666047626010296409),(961,13872496542763753201752),(962,2892063),(963,1135044011537342633),(964,136905506881749),(965,38689980096170376120959038),(966,1085485721589465289),(967,38689980096170375852458046),(968,8855473062466563088465),(969,7600896314770914394139),(970,76171514204273412018757800),(971,68916778559838786648817806),(972,8855148803289835233310),(973,3547423),(974,8855419025868775497821),(975,1927611017178366014),(976,871585958838629179269170577496),(977,4219253743425791678271114873126943),(978,12987016787982040104977),(979,136354878636151),(980,8855274911783164182555),(981,12322934001327489499150),(982,36573216146140614382264334),(983,91277847263391892245962766),(984,747772005199160331514836926478),(985,936862535705477259),(986,11179150281119902154766),(987,7140032177226189344142080374194263),(988,5111781311226231937892171847663784),(989,12323366402967816757262),(990,1139547611366047930),(991,3514721),(992,119861130018911),(993,2892123),(994,1089968428347703312),(995,3416379),(996,2580767),(997,119856029548634),(998,16912564358),(999,123154564431968),(1000,102263843504186),(1001,2028448957264014187371642338213922),(1002,1040449725382910154),(1003,9335079445721964413122),(1004,8264857495986705793102),(1005,8412728724089973891266),(1006,138552827691103),(1007,117661569892447),(1008,3449175),(1009,2810143),(1010,292182262275129497289329205274),(1011,138555109851255),(1012,1080977169931051089),(1013,2810191),(1014,792729753295634571),(1015,38689205292379185078329370),(1016,3514655),(1017,1117015867252465760),(1018,125356406612143),(1019,138550546145326),(1020,138550344753198),(1021,963869287847886934),(1022,14315123807345938333762),(1023,138550546104488),(1024,12765561280205473407007),(1025,16174776495),(1026,16174669966),(1027,1135044011537268916),(1028,3383631),(1029,1089970077414260850),(1030,139104395952309),(1031,3416411),(1032,1040449725382910094),(1033,104576326571191325424279578),(1034,138550344286254),(1035,2744607),(1036,24181431293142290460262417),(1037,1117015863494451230),(1038,136354475286641),(1039,8929206003261447495710),(1040,62871780463815627174445190),(1041,1035945575462789254),(1042,1035930176863264826),(1043,102266259619903),(1044,1089970077749862514),(1045,117660831694943),(1046,111612175433867),(1047,810742502202212376),(1048,114363102257291),(1049,1892547),(1050,1117012564959494239),(1051,95666773737518),(1052,113258959781966),(1053,8929278060856559296542),(1054,8634085096041432768608),(1055,8265123215508995563547),(1056,1364642368300769294),(1057,3468204084480583131150),(1058,74962293209726508034556072),(1059,2007226),(1060,11745435790),(1061,133056343752823),(1062,8486340030308973068315),(1063,2040037),(1064,132505715417264),(1066,927840490828922958),(1067,8892357587952331268290),(1068,70729134154481968390193290),(1069,1121528814004633787),(1070,8265123242997524987979),(1071,1040449725315760270),(1072,837768498281513018),(1073,9297996781648163995804),(1074,76171218804133664291889308),(1075,1135039609732145308),(1076,9150639005139001606187),(1077,3416427),(1078,1085497268072218825),(1079,8412728729038447247554),(1080,36574359911844775065157694),(1082,74962293209726508034818248),(1083,8412728726839155589314),(1084,15938563406965527789630),(1085,136904701427881),(1086,138554908582075),(1087,9298280541963685331113),(1088,1085491219147604166),(1089,777492239024432028772729339964),(1090,977398780709625990),(1091,10551960991961706782751),(1092,1288077326344773658),(1093,11693362450278240549535038001344704704110951391261),(1094,10330721665213524025361),(1095,810742502202261534),(1096,1982653),(1097,264948488252807814149484716046),(1098,1121528813870252208),(1099,157236270161951),(1100,76171219020335037466517712),(1101,1117025762320244814),(1102,21924821789914996445578075071029131924811597209624),(1103,1288081174434144285),(1104,9298244509318241714380),(1105,36574359911844774796722238),(1106,106390195037559124554121241),(1107,38689980082641982837833754),(1108,136905574064343),(1109,264946674384368461349103288334),(1110,1135030266030686301),(1111,16174776489),(1112,69521204589670402503540930),(1113,1121520017039089872),(1114,9335174024610325102761),(1115,136904701657257),(1116,70428415467721786926940354),(1117,136903694917843),(1118,623997044324487282064988283088),(1119,13208413754460270772294),(1120,1035945574522609722),(1121,711654509138894875),(1122,15200693630821596889168),(1123,8855419025868774957083),(1124,10551893428619366842385),(1125,9150287705671201398812),(1126,264948488215860273458540945422),(1127,1040450275608510671),(1128,708163969013848120574089748511),(1129,38689980082651328887906321),(1130,16712106073),(1131,129204361617547),(1132,4722897959306882441242),(1133,9150566928848098377817),(1134,113260301639771),(1136,72846340947976033335263408),(1137,1544786351315173390),(1138,95668183056430),(1139,102265252479034),(1140,8264979100320718872634),(1142,6862891406993494630427),(1143,2974039),(1144,569518614729860658275137683650),(1145,255044967790932804962105827342),(1146,11812593799),(1147,12550783022),(1148,111225898316026438285582384),(1149,9298172444576438714572),(1150,27505239328232134907518990),(1151,136905372663977),(1152,38689980082641982837743645),(1153,72846193360509896266252482),(1154,139104932790485),(1155,16241893556),(1156,136905372786904),(1157,104576031423286146071388186),(1158,1008905284121591904),(1159,113812474028175),(1160,113812474036399),(1161,316947410253449497213042909213),(1162,86867861291024),(1163,856719797112265680849350508615),(1164,711630868967972894),(1165,8929206035155875692742),(1166,138555109933185),(1167,1089988768037789724),(1168,1139547609419432116),(1170,9187505488733838868674),(1172,139104932921525),(1173,136904701575337),(1174,1135044009792274619),(1175,1013427025824710702),(1176,9150422813659485626426),(1177,139104932790453),(1178,856689267271199337875698573341),(1179,594245071879327059109264850984),(1180,74962293182682366792278184),(1181,108203214805083494590242854),(1182,1117015863091470423),(1183,16980025520),(1184,1080981022584717456),(1185,1117015867252736089),(1186,1139536061862871208),(1187,1135020365459497041),(1188,16979976365),(1189,70428415458710739180142726),(1190,9187577552375861838018),(1191,16443654330),(1192,16175112368),(1193,16980066484),(1194,1135033563759697991),(1195,626471413208890030131974209708),(1196,626471413208890032881357258924),(1197,86441664369587457957797902),(1198,128650914431082),(1199,69521130766643865874161798),(1200,13020561583),(1201,15503589551),(1202,5801348568476083368658189708673071),(1204,34155954870290006558761023),(1205,1135043460975173737),(1206,8043428987816261165072),(1208,15436832870),(1209,16309141582),(1210,1139547057851531384),(1211,990887036314665108),(1212,2072752),(1213,138554572284001),(1214,136905574195431),(1215,87420838871056),(1216,113811198828682),(1217,8265069165717538734161),(1218,932341340737495070),(1219,6125867118507732276264404146053134),(1220,8855491099955487432747),(1221,10552672637127211859982),(1222,1080963428250927248),(1223,9150422813660022513722),(1224,15975159617400802197518),(1225,4868238866329340970683740094455835),(1228,38689980082641982032437265),(1229,316948317538137043439995830289),(1230,41210489820901970435092231808688308255),(1232,1080962878159519856),(1233,981883686357368922),(1237,1135043455740551257),(1239,1135024764042879065),(1240,1135026965347295259),(1243,138553901891703),(1244,16241893562),(1245,4198775736272732897989474642280479),(1246,4198775736272843605476064822280223),(1247,316948317538137043439995969598),(1249,47691084980646299959538397648278716478),(1250,139104865665143),(1251,292184982358223635152774619150),(1253,136905507004631),(1256,9298167940976811344081)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1314816,get4 s1314816 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1314816 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xaf437a83250c9d 0x270c07348538f3a 0x1964192872081cf 0x237e200849490e7) (w 0x214a475c4c9007d 0x166c1e483cd099a 0x45c08488d10a4e 0x75c01f83cd8e7e)) (q (w 0x5bc084860c8a4f 0x7cc19281810ca2 0x1aec38886d50e0e 0x217c0ff8796864b) (w 0x11ec19246d58456 0x132c1ef84cd022e 0xfc1b485270546 0x7744ab432591d6))) (q (q (w 0x1fc42d845278246 0x1cfe3de84c28b63 0x21043d74853866a 0x1640f981811083) (w 0x263c31789750ec2 0x2a408b82a310a6 0x1832429c3490996 0x7cc0c0819302de)) (q (w 0x1aec38887070ff6 0x130c24b82ef09c2 0x107c15184cd0996 0xcd426583df0546) (w 0xfc1b4832510a6 0x2682177c8eb03ae 0x1ac2192c855137e 0xcd439f862f0ada)))) (q (q (q (w 0xfc0548117079a 0xf3617788eb03ae 0x1944096838d0441 0x114408483f307e2) (w 0xb2c16184250c1a 0xf6c163886b0b56 0x17c42f9878f0f16 0x1c3c38986bb0e22)) (q (w 0x4b638587151096 0x4b415187bd06a5 0x192a096c2990996 0xc3c2b480c70002) (w 0x1004203811903f6 0x1e7443983e1058e 0x14c40848057133a 0x14442ef80e711b2))) (q (q (w 0x1e2c14085f30b56 0x23a435e40018f1e 0x15b4266800081cf 0x15c0634001825a) (w 0x9fc2b488d90a62 0xf6c43584250852 0x1d2c43487610be2 0x15b43b586eb0d26)) (q (w 0x1cfc265898f0efe 0xcd41a183470692 0x5b405483bf0002 0x45c47582ef079a) (w 0x133c0eb803f06d2 0xfe3428001807e 0x4740cc840f0521 0x5b411a81a480af))))) (q (q (q (q (w 0xf22063c0a9077e 0x191c46183870aa2 0x133433980c70212 0x19f40a2839f022e) (w 0xa8c00086690996 0x130a096c03f0992 0x4b419a81d7908e 0x8d62668672825b)) (q (w 0xbbe0848647070e 0x13a2187c4c9007d 0x7cc259845f090a 0x12444783ff03ba) (w 0xbbc063434381aa 0xd243c583810686 0x1a0425085110bbe 0xfc08b812d0d06))) (q (q (w 0x618782a30002 0x177c16182c70741 0x1444451878b080e 0xc82063c4010946) (w 0xe9c3ca412d8f0e 0x4267803e8587 0x221201fc6450003 0x1302177c019065e)) (q (w 0x12a41fb430f88fa 0x45c2dd851e8687 0xd4e250852e868f 0x187c3b680bf009e) (w 0xda63b786cf0cc6 0x604294850903e5 0x33c0a2816f0aa6 0x1c4430687070d76)))) (q (q (q (w 0xe8619d8718871b 0x6ce4c681b303e5 0xefc45683070e55 0x4e4431430789a6) (w 0x41c01f43cd823a 0x27c183871887ef 0xc1e1fb803f022e 0x6940d880b50985)) (q (w 0x45c1b48307007e 0xfc08683f7060e 0x1de42ff43078d0a 0x78c0f981090302) (w 0x18f40a285350a92 0x132432084cb0942 0x45c31186290c86 0xda6183839f0002))) (q (q (w 0x26621fbc4c9060d 0xfdc0d2440f8942 0x5b40f98109131a 0xc1c0f1810706d2) (w 0x1334445863286d3 0x190c264864108a3 0x18dc1838117073e 0x1884311862b0c4a)) (q (w 0x2272270c00106d2 0x130c19a834d0daa 0x21c0c9882f092e 0x45c1df81f30226) (w 0xda43118639060e 0xa8c254863109c2 0x432084a70c76 0x774417434d87ee)))))) (q (q (q (q (q (w 0xc1c151834d03c2 0x45c46c800107ee 0x188c1b48621017e 0x190a1a6c0010c52) (w 0xfdc320834d08a2 0x189431b8307022e 0x188c1b486210c56 0x61c0ad40018002)) (q (w 0x11462668728869b 0xd0c25483870e4d 0xd0c086838c8687 0x132c266809f123e) (w 0x227c44b8652871b 0x1fc41b484cd09c3 0x142608b83070f3e 0x1b2c02a84cd0d79))) (q (q (w 0x1a2436086b50c96 0x41fb838d0a12 0xe3608b830706d2 0x19cc1c388c31025) (w 0x12a43cf8595099a 0x27c33884c90d02 0x191c3348001022e 0x61c6830706d2)) (q (w 0x247c26d83430e31 0x27c0008107022e 0x198c02a872a860f 0x1a54377874f0eda) (w 0x45c083830709b6 0x401f84d50002 0x15609c83f8807f 0x14442cd87b70e31)))) (q (q (q (w 0xd0e3da8170860f 0x1e3a1b4c6570251 0xe362b682df85be 0xfa1fbc4ad0742) (w 0x133c3428001099e 0xfe07d80018002 0x272c1b6849106c1 0x1426268890912fa)) (q (w 0x22b44a187e70f15 0x134c01f851f877e 0xefc28480010146 0x14be01e86ce8a13) (w 0x12ac38845098a12 0x6fc41245518ea6 0x143c05185511106 0xacc2f683cb0b4e))) (q (q (w 0x5a42698469115a 0x15ac0ca81f3039a 0x3ec0d083bf095a 0x1426000850909a2) (w 0x147e26980a30a3d 0x142600080fb0a12 0x14222a9c11d10c9 0x3ec0d085530a5e)) (q (w 0x10ac03745098002 0xd84127824b10da 0x24244be83190146 0xd9c4a1878a8497) (w 0x412584d7115a 0x142407d80a3077e 0xd82125c52f0002 0x1bc1b68319065e))))) (q (q (q (q (w 0xdb61ef890912fa 0x154e0ff82730011 0xaa403481fd0011 0xacc2a9c553055a) (w 0xd9c4a183070f1e 0xdb400084dd0142 0x28c1df85090496 0x1e2a125c52f0002)) (q (w 0xc1e42583bf115a 0x1aec1d683c50d71 0x181c36286cb0d7a 0x20240518307007a) (w 0xcd423183c90b36 0x22b40f984c30982 0x69407d81ad108e 0x92c2848001077e))) (q (q (w 0x250c183436d89ae 0x3ec051852f077e 0x142400084d706da 0x2842a943078496) (w 0xf164a3878e86db 0x1aec35c805311e5 0xf1401e86070d8a 0x13741b680a31096)) (q (w 0x130c260833508c6 0x6940d681f30362 0x26ac1e245538002 0xacc4d5878e878b) (w 0x15b41e284dd06da 0x142400085530a5e 0x1972125c24b060e 0x712183c6010596)))) (q (q (q (w 0x6bc3958663018a 0x1e842d3850f0d9e 0x134426989cb135e 0x21b6c03f0496) (w 0x14bc01f836d0a3e 0x18a419e86ba807f 0x1da4255899a86db 0xf1630f87190eb6)) (q (w 0xfc12580a3135e 0x1db201fc52f0002 0x28c00045098952 0x154e0d681f28a3f) (w 0x5b42b4c1a5131a 0x130201fc03f0496 0x1da2125c8070366 0x25ac1a6c61f069a))) (q (q (w 0x40401f45a78ed2 0xfe00080ff0002 0x15c4230858b0f95 0x187402987028b17) (w 0x18960cf803e8bdb 0x1fec10c85a11345 0x1d5c312882f1016 0x250c1e4859b0b0e)) (q (w 0x22b426a80ff025a 0x407d83bf09b6 0x4051803f0916 0x18960398984825b) (w 0x702315c09b0c59 0xf40e141c1807a 0x71601e81c48387 0x1a92316c03d0f5d))))))) (q (q (q (q (q (q (w 0xed414e43b98772 0xec61d8889e853b 0xad2304c2070c11 0xf406542b58422) (w 0xae625482b88197 0x17ea317c4f711f1 0xf426f45fb840e 0x18e61f4885a89bf)) (q (w 0x211231dc39f0f0d 0xf4371465392a2 0xe0e01e83828caf 0x10ea352c9930f31) (w 0xf4453443b87c6 0x9b6091826c8dc7 0x56a04ec4a90139 0xebc061415b89f6))) (q (q (w 0xebe1de86b08187 0xad2238c4a908e1 0xed448542b5840e 0x6fe01e81be8d63) (w 0x22d209ac4fb0269 0xf40ae473f823e 0x2761d9809c82bb 0x1b7a061c1ef0185)) (q (w 0x7bc1d743b392a2 0x7de1da81f6875f 0xb9a15fc2bf053d 0xcf42c542e7841a) (w 0xed6050862b08c2 0x169a2c5c2cb0c3d 0x92a2d3c3bf1286 0x3fc08085a70586)))) (q (q (q (w 0x5b4000812d09aa 0x74c48342c3807e 0x7cc02a841e8b4f 0x136426a83df0b4e) (w 0x4044d7834c8c57 0xffc000812d01fe 0x1354161862b0496 0x4080812d007e)) (q (w 0x25b2096c51f02da 0x1e3c3ce83070596 0x133c096424b8f16 0xda448988608587) (w 0xc1e4d187fb1016 0x1b2c35e84710739 0x1e2c2cd803d0d76 0x26340d2434d8792))) (q (q (w 0x2032238c16d073b 0xc1c231834d0702 0x11c406a81990092 0x3ec1b382c3099a) (w 0x407f89430202 0x132c09681f3077e 0x10040ad434d825a 0xc1e151830688e3)) (q (w 0xc96192803d10c1 0x79a183c4cd060d 0x39c2cc859b0b0e 0x1b2c36686290d7a) (w 0xefc4a1803d0d76 0x7740f0830681cf 0xefc07f8943069a 0x4b4161800101f6))))) (q (q (q (q (w 0x92e266824a860f 0x6921a6c44508d1 0x26340f942c38586 0xb0c28fc1dd088b) (w 0xe7c000816d0202 0x4b4264812d060e 0x1c6a161c0010146 0x40c39d430789a6)) (q (w 0x46a2ccc2c30b0f 0x132c2b18733086e 0xb240da81b7090e 0x116c24a84b3058a) (w 0x1cb434686d908ae 0x13d428585f30bc2 0x17cc3f081ea88af 0x1fcc26786bf007a))) (q (q (w 0x166438480ff127a 0x166426482c30206 0x18ae161873a8b33 0x1caa300c9990c01) (w 0x30436786df89b6 0x1a144448601017e 0xd9c08b85350f36 0x18ac08581110e32)) (q (w 0x134c41f47538b32 0x424308478791b2 0x45c2988787009e 0x1d4c2cc86750fe6) (w 0x135430347878586 0x1e7c3f880f5009e 0x18043f88889017e 0x44434281170f3e)))) (q (q (q (w 0x16643a987870216 0x1fc426a83468f43 0x1a143d081170f3e 0x44408587530b32) (w 0x8d23a9c7e70f0e 0x1a043cf858f03ce 0x188c19f8753022e 0x1a0c1618675021e)) (q (w 0x1d4c26485990ce2 0x1e1e266883e846b 0x1844086894303d5 0x1e7c2c78531009e) (w 0x133c3a941eb8586 0x1ebe4cc86068f43 0x222430087b5817e 0x1e843cf87f1068e))) (q (q (w 0x45c0f5810b0222 0x7ae11a87530b32 0x18043f887b51111 0x7aa11ac1170f3e) (w 0x1d4c4e287530992 0x166626781a483d7 0x18ac3a9c39f0a3e 0x23623d0c16d03d6)) (q (w 0x42408b86750f0e 0xb0c31587a10202 0x1e1c264862a8f0f 0x12a42c487368f0f) (w 0x12a616187090f0e 0x1b7a11ac2350d09 0x1a1430088890182 0x444085879f0fe2)))))) (q (q (q (q (q (w 0x8d42548103022e 0x12a408181110216 0x101426d8706846b 0x13c3cf87f1068e) (w 0x8d432886710c1a 0x40c08b81110216 0x69426782358952 0x4440f5839f0a3e)) (q (w 0xd1e0b682350952 0x8d61a384c90469 0x8d41a3c5090e31 0x7ac088816d0ea6) (w 0x135436745098952 0x1d8c02788408c03 0x180608b86010c3e 0x5144c481870c2d))) (q (q (w 0x73429487c70386 0x1a942d681f31112 0x135408b86010302 0x6fc46046018e32) (w 0x1a1c07a85290f8e 0x7cc0e6816903da 0x15440d0856b032a 0x25f22a8c117095a)) (q (w 0x1804433855108fa 0x42c34284d109aa 0x40c28482350222 0x13240f584a9021e) (w 0xf6c04e41eb8a12 0x11f649886ba846b 0x1012254c0c50cc5 0x1c9c32f8509809e)))) (q (q (q (w 0x154608b86810c36 0x74e0ea81d31015 0x75608f8139100d 0x18063cf87f10cad) (w 0x1e9c2df877d0929 0x7ac3fc86f2892b 0x1a9606088e28b7f 0x16f236fc5310d09)) (q (w 0x1cc0bf84c702a6 0x16f41da86da898f 0x11444943b582a6 0x1f2c41c85a50f9e) (w 0x5fc033806300da 0x1afa031c4c7076a 0xf4031806781ce 0x1cea031c0ff01f6))) (q (q (w 0x22b40808063071a 0x18e07f894301f6 0x1aca033c03d00cd 0x1ffa031c1eb00c6) (w 0x1b2a036c19f0312 0x192c35e86bb062a 0xf42e6806d0d7e 0x1cea036c8ad0ede)) (q (w 0x1dbc03680e787ee 0xf41e2406d831e 0x250c39d84830d9e 0x6240c7806d020e) (w 0x1acc2df806303e6 0x136c367406383d6 0x63c39d83f7007a 0x7ac35981f300c6))))) (q (q (q (q (w 0x16fc1ef841f0ede 0x181c23886be80c7 0x1b601e86c90d8a 0x1b435d833b0d7d) (w 0x6040738315807a 0x63c26c876f03e6 0x18c0f586b303e6 0x1af419d809c81cf)) (q (w 0xe3635d86cb0d7e 0xd9c1c6803d0dbd 0x5fc02280f90ede 0x107c26b83d9085e) (w 0x1acc03180e709b2 0x120a031c5bf03d6 0x7ac35985bf066e 0x1a1405f888881cf))) (q (q (w 0x1fc4331803d0e32 0xd9c367803d0f3e 0x198401e890086cf 0xd9a1c6c6cd0d06) (w 0x18c081810b01ce 0x227c34240639122 0xd9e44f862281cf 0x19721dac33f0c42)) (q (w 0x1aca1e2c67f113e 0x18e0f580631006 0x18a1ecc7b90ca5 0x196c0f440639122) (w 0x64402f880287ef 0x255402883ba80bf 0x1c64342861f0e0a 0xdea263c33f08e3)))) (q (q (q (w 0x6843fb437b80d6 0x19ea2dfc1eb00c6 0x1b1436fc659113e 0x1c1e1e286c88de7) (w 0x1d4e330889f0d05 0x135429747878d9a 0x31c39d47a180c6 0x1ed61648562818f)) (q (w 0x1ede35f87a50c0d 0x1e8e30687a30c05 0x16ac20081fb018d 0x14442ef83e10be6) (w 0x1d6c3b789430f4e 0x1b3a3dcc46d0ed2 0x42c081866301ce 0x1e843cf87f10f72))) (q (q (w 0x1e8603187a709aa 0x1cea16fc2df0e75 0x43c08682df0742 0x1e9c3d0852f0ede) (w 0x16fc4b1806309aa 0x18c0f584d50aca 0x219c49c83d885bf 0x200a1d0c1911006)) (q (w 0x64417183a103be 0x7ac1ecc4d50aca 0x16fe03182df09a2 0x13542b2819112c5) (w 0x18c16f81eb0b7e 0xb7e26883d880c7 0x45c30f89990d09 0xb0c39d81030222)))))))) (q (q (q (q (q (q (q (w 0x4c11043d98ada 0x1aca2dfc8bf07e6 0x2ac25943d987b2 0x14642f08085096a) (w 0xb0435685cf0b8e 0x12ce26a83d88157 0x12cc19b818d0905 0x13405d85dc8907)) (q (w 0x146440480ef0106 0x173c2e284890f36 0x144160845b0156 0x2ae0608146809b) (w 0x135424185a703e5 0x3be0b687f68177 0xb2400784870441 0x11d445f83f3086a))) (q (q (w 0x18bc356845b0a62 0x25ac342861f07b6 0x1db43a787630eb6 0x14442e283230146) (w 0x174c3b485f30b56 0x604031856d0be2 0x2ec29783d9031e 0x26e40f9400f8ede)) (q (w 0x239a007c00f0176 0xf42b288270586 0x10d605d852e828f 0x42c342889f0cc5) (w 0x1b3c39d879b0206 0x12ce29a82c30907 0x1a12077c1a101dd 0x31a066c0ff019a)))) (q (q (q (w 0x31e3a7873b1356 0x31c073c10301cd 0x7ec29a879b019a 0x33620085f30b56) (w 0x198c083810b018d 0x3bc0f981cd019a 0x16ac0fd846d0d9e 0x12cc00884010be6)) (q (w 0x1d6c00780bb086a 0x31e251875a801f 0x1ed2007c769001e 0x3be08d80cd858a) (w 0x17fa162c8cb0ca9 0x1dba165c3490596 0x232430c400f801e 0xbc221ac67f0f52))) (q (q (w 0x1e6c073873b115a 0x1b3c331803d0a6a 0x1cec45688a481cf 0x187c08681110c8a) (w 0x166c25184d701ce 0xf43b4875b024e 0x3c05d84d10d9e 0x40c088843481cf)) (q (w 0x77c0c481f2824f 0x6042c5845a85e3 0xbc43ff81db03e6 0x100401f85650546) (w 0x171408581090e76 0x1d6c36787690196 0x134407380bb0eda 0x14c2007c76f001e))))) (q (q (q (q (w 0x44434281170cce 0x1284161873b0206 0x11ec3b687050d66 0x18c00784d907be) (w 0x2ee26d88c6807f 0x107c419805512c1 0x3c26c83df007e 0x1db42418878807f)) (q (w 0x128430040558586 0x15940a380548197 0x12842984055807e 0x702073c76d0d0a) (w 0x14bc07344358f92 0x10bc0bf80450146 0x18c02a841f07be 0xfe007803f0546))) (q (q (w 0x187c0c3804f0685 0x1cec34280bf0222 0x1da43678663035e 0xb0c26881470b0e) (w 0x15601f84d50aca 0x2584240818d083d 0xfc02a81479066 0x18ac3594055801e)) (q (w 0x15602a810b0903 0x1fba241c18d12c1 0xfa259c7e9019e 0x1dbc0078055028e) (w 0xfe0818480801f 0x236202ac0a30295 0x19d439b883f0942 0xb944088686828f)))) (q (q (q (w 0x44407382e5808a 0xb0c26d80a3028e 0x18c00783d900aa 0x1cdc207861081cf) (w 0x42c08480fb0cea 0x15400882c301ce 0x1a1202ac00f00c6 0x1fc4367866312b6)) (q (w 0x52c08882e50f3e 0xfc240876d0942 0x159400783d900c6 0x52c20740e780aa) (w 0x3ec33a87370c22 0xb0c073810b0212 0x1dbc00780550aca 0x192c284860680ab))) (q (q (w 0x1fc427080e78d7a 0x40c0a581110f3e 0x40c34280c7001e 0x13542b2848109a6) (w 0x23c18340c780aa 0x52c251879f0fe2 0x1afc39886750c22 0x31c085810901f6)) (q (w 0x15426a85650586 0x1d8a063c76f001e 0x14a43e3872b02ba 0xb9434286cf0cae) (w 0xfc2b284810222 0x1f1c0ae414789a2 0x1844047815d8a52 0x1afc33a87330e36)))))) (q (q (q (q (q (w 0xfc0a3810b0212 0x134c2b282c309a2 0x18c02a80c709aa 0x3c02f803f801e) (w 0x17e32d812880ab 0x254443383a10b06 0x154007803f0322 0x64417882e280c7)) (q (w 0x11040908128818f 0x194c4a88063018e 0xfc0c880550546 0xfc0b682df001e) (w 0xfc0c88963001e 0xfe267800f801e 0x19d405f81450dc5 0x40432a86bf0e66))) (q (q (w 0xb0c1ce81090222 0x1ec433e40558aca 0xfc2b6805480c7 0x1df449d405583e6) (w 0x1cd439b87310e66 0x26e402a40c78ada 0x132400784cb007e 0xc543664055801e)) (q (w 0x60449f4121807a 0x48601e812110c2 0x7cc3be818108ad 0x1ce431a861103ba) (w 0x92c48687350e6e 0x40407f89430242 0x3ec4a487a70206 0x15401f82a3001e)))) (q (q (q (w 0xf9a0a3c00f0992 0x2524089812103c6 0x424266806685bf 0xa8c090406785be) (w 0x19e033810d1292 0xf6c266809d0d79 0x11f4090c6c70d96 0x1aec3628067021e)) (q (w 0x15401f800f007a 0x1edc3644067828e 0x1e3c4dd832485bf 0xbc644787fb121a) (w 0x1e9415987a30fd1 0xc1e3cf87bf0f1e 0x121c077c43701dd 0x101c31781b708b6))) (q (q (w 0x18d424a86110efa 0x1cb436c868d0e66 0xc1c39b87310e72 0x250c3d384f50a16) (w 0x1e3c4de87e8860f 0xc1c38987350cfe 0x44c0f181f30302 0xa8c4a182f1034e)) (q (w 0x51c033800f1292 0xc1e01f80550f4e 0xc1c0ee818f03e5 0x51c3d3894305e2) (w 0x3c4a482a300ce 0xe3a178c03f00aa 0x4c40dc82c70a9e 0xf2424481fb07e6))))) (q (q (q (q (w 0x1e0c20088df0f1e 0x1cf448683db07c2 0x202c3a089a10432 0x17843cf87bf06d2) (w 0x1f4a0dcc5f30b56 0x4c407742c98592 0x237c317845b090e 0x13d4285877d080e)) (q (w 0x1b6439687390e62 0x31c30887350d1a 0x60412587370e66 0x6e40d381dd03e6) (w 0xa8c3d385f30b56 0xfc02a800f1292 0x86419d890c818f 0x15cc38740ef8ff6))) (q (q (w 0xec434141318676 0x1c4a0dcc6cd0cc2 0x4c60dc833b0262 0x1afc32a889f0ce9) (w 0x7740f981810262 0x43408380c701de 0x1fc40a382f10152 0x19c27a850b0f3e)) (q (w 0x3c4a482a30f4e 0xca2054c03f00aa 0x163c3f884e1103e 0x31e3f886f30242) (w 0x183424384370591 0x6dc06387150e22 0x1c1c200811903f6 0xa0c0d487f10de6)))) (q (q (q (w 0x190449a8632818f 0x31c31886210c52 0x133421984e90702 0x6040f8862f08b6) (w 0x1bcc20081110b2a 0x43c3f8810b0e0e 0x227c43040c7890a 0x3be0ee888f06d2)) (q (w 0x17843c180c711bd 0x18bc1f185f30b56 0xa8c07781f30302 0x13d428587071292) (w 0x1e7c3f8810b0de6 0x19c444f8650818f 0x1e1c063847d076a 0x3c054810b021e))) (q (q (w 0x1e7c3f8814700aa 0x132c3d3803f00ce 0x1a942d04067801e 0x3c26480668153) (w 0x6040c7806c80cf 0x31e4a4886080db 0xf4366806d127e 0x15401f82a3001e)) (q (w 0x3be4a4890c80db 0x1e0c1ed84870b7d 0x1cf440587410802 0xa0415e82c71292) (w 0xf84077878b0f1e 0x15b42f985ab0bc2 0x13341c3872881df 0x1e9430e81090cc2))))))) (q (q (q (q (q (q (w 0x1e7c3df87390f16 0x48605180668233 0x1e9430788970c05 0x4c63cf87bf0fe2) (w 0x18443be84570e6d 0x60409081310c6a 0x1e7c3df818f05be 0x464077893f099a)) (q (w 0xfc151806d0ada 0x3c03380550646 0x19fa036c067013e 0x133407d8725112e) (w 0x268449f818f0496 0xf43cf87f11292 0xa8c03686c90e6a 0x154265803f0ada))) (q (q (w 0x1b600784c9001e 0x1dda077c09f0c51 0xb1208cc21507b6 0x234c110412186ce) (w 0x17fc009887104fa 0x4241f883f30596 0x18f431b812107b6 0x28c04f86230c82)) (q (w 0xd041a483230802 0x21ac3cf87f1068a 0xf42f985ab0be2 0x19dc26687208243) (w 0x43408387910cb2 0xd2407781210efe 0x19c265856d00da 0x1c6a077c03f001e)))) (q (q (q (w 0x28c33a8897099a 0xf43cf87f1020f 0x15b407781218d7e 0x3be01f800f00ce) (w 0x27c44b84cd11b5 0x1e7c3f880a30d06 0x3bc3668739007a 0x3c033803f0ada)) (q (w 0x1f0c35840ef80da 0x4c6062838705da 0x3be00784c901dd 0x1b4077809f0f01) (w 0x8429f406d80ce 0x2c43e8812f0126 0xfcc00980a5111a 0x177c291877b117e))) (q (q (w 0x1ad420084bb0bca 0x126c3ed40138d12 0x16743eb83d704da 0x27c02686b8813f) (w 0x218449f8181099a 0x5b400981b71292 0x1adc36184010546 0xf6c34486b50d82)) (q (w 0x4e26586c70d96 0x12740f0844909d1 0x1ecc004404d90c2 0x1ab2077c0a5065e) (w 0x4be16080510ab2 0x1af409780ef0d71 0x13449f8181099a 0x4c1ea83d110ee))))) (q (q (q (q (w 0x18a4334864b0c0e 0x40c36186b70d8e 0xa8c088810f0216 0x4e200800f0996) (w 0x10043bb84e11075 0x8541e8891a809b 0x18bc219804d09d2 0x24fc26689590302)) (q (w 0x12144a481a503ba 0x101c3f885ab0a16 0xf43cf85f309ea 0x132c08581030026) (w 0xf446c4013801e 0x136362867b109a 0x1b408581030026 0xfc02a80670ada))) (q (q (w 0x40c01f856d071a 0x3c264806d0216 0x31e15180c68027 0x1334063809f127d) (w 0x31a04fc6b70d86 0x1af40978181127e 0x19a426586c7099a 0xcd404f86b90206)) (q (w 0x3c02a80670026 0xfc03681110c0e 0x189441682b0813f 0x22fc05282150ace) (w 0x1fc426684e11076 0xf42f985ab0f3e 0x96c11488be818f 0x19cc41d866f1186)))) (q (q (q (w 0x31c26684e10cfa 0x17cc3f885950b56 0x100404f803d0f3e 0xcd4036810b0206) (w 0x19c265856d0026 0x1341c6800f00aa 0x42c081803f0ada 0x4e00784c900da)) (q (w 0x1b24081810b0789 0xf40858126809b 0x1fc402640558d92 0x1b24251803d0f3e) (w 0x1b400987670eaa 0x4840f54013807e 0x1cc439c84a3001e 0x13601f85650586))) (q (q (w 0x462033c7af0cd1 0x20844b2855107fe 0x159416b84cd0092 0x44408581030996) (w 0x6d404a81aa80db 0x9fc21d8489039e 0x6140a284250852 0x188c301883b0306)) (q (w 0x191c34086650cfa 0x1b434388d100c6 0x42c0818565089e 0x21ac2658111021e) (w 0x16ac03386df0ea6 0x17cc05287f10a92 0x15b43cf85350be2 0x444085856503d6)))))) (q (q (q (q (q (w 0x19a2033c1030296 0x1324033406d81ce 0x13401f8013001e 0x13241518128809b) (w 0x6440c58951127e 0x3c01f8013009a 0xf7c151841e8027 0x4c265803f0992)) (q (w 0x2fc1a9403f801e 0xda4447880b00b2 0x41a026c21910aa 0x1ce401e88790f36) (w 0xb0c26487370d7e 0x3c267856503d6 0x1b2c2d8806c80cf 0x1284371406d8d9a))) (q (q (w 0x191c3408673018a 0xd3204fc1450d06 0x24fc02683fd0f76 0x14b41a185790302) (w 0x180432b869b1136 0x52c0368145013e 0x1d7c065867c809b 0x1b423d804d0ec2)) (q (w 0x42c088814b05ca 0x1d5c26680670206 0x7ac26584c907be 0x4c01f84cf0aca) (w 0x24fc0d24013801e 0x132426780130322 0x2582007c00f007e 0xc7c0744013817a)))) (q (q (q (w 0x10e1688042807f 0x13a2026c64d0425 0x19e0d281b1035a 0x157a036c57f0fbd) (w 0xef437a409f84ce 0x1f7205ec8dd0ce6 0x2942bf80c7899a 0x19e41de86f88197)) (q (w 0x1a141de870481cf 0xff2083c4cd01df 0x32c2ed411987be 0x1c841db867a8197) (w 0x1cac1db86848243 0x32e05280ca824f 0x4be33c83b70e3d 0x51e2b383bd1071))) (q (q (w 0x60e2b383b70f95 0x61639283b70cfd 0xcbc0d4c7db0551 0xaba0d5c43d0696) (w 0xcc40d441b9805a 0x1c0dc843d0602 0x10f418087db0662 0x1fb409441a9800e)) (q (w 0x132409341b98fea 0x10f43eb83d683d7 0x7ae26981ea83f7 0x19f2110c43d0206) (w 0x11ba114c723076e 0xd3c2ce424b91e2 0x1c9c1db868084fb 0x24143ed81fa84ff))))) (q (q (q (q (w 0x99c0d54281887a 0x10f4378875110ee 0x7fc1544267899a 0x99c063428383fa) (w 0x10f408580d884cf 0x5ee0bd892e81b3 0x3b422d804f0302 0x16bc3bd879b0b8a)) (q (w 0x1db430f83db117e 0x10f427984ed0d0a 0x61c0bd42b18802 0x5ee21e84ed0302) (w 0x5fc076804f125d 0x5ec22d85cf0f36 0x1004158867d0c2e 0x135c21e84f309da))) (q (q (w 0x3640178769099a 0xa94153837f0172 0x88417f8333042a 0xacc06384cd09b6) (w 0x99c21e83d705b2 0x10f41eb87510fb6 0xcca017c4cd04ce 0x84a05cc20103fa)) (q (w 0xde419982250ea2 0x133421e83930722 0xbc3b740d98172 0x99c05c84cd01b2) (w 0x13340778971018e 0x31e24c81a4805f 0x157c1eb87db0986 0x10f4415870d0bf6)))) (q (q (q (w 0x36601784db0442 0x2e43ed80c71151 0x3641a888b3027e 0xbc26d8221087a) (w 0x157c4a584c4818f 0x10f4415870d0fb6 0xd442da833281b3 0xe441bc837d01b2)) (q (w 0x32c21e80c70726 0x31e01784cd0442 0x36605c84cd0495 0x13141eb83791171) (w 0x1a7405c80d9049e 0x10f401780c70fbe 0x1ecc0c1402f8442 0x1f6c19780bd0196))) (q (q (w 0xd2c09780bd10ee 0x60a063c7c1087a 0x32c06380d9800e 0x88429381a4818f) (w 0xc4c16784cb099e 0x2f41eb87db0666 0x32c09780d9087a 0x3b601787c1018e)) (q (w 0x16b43cc88970c1d 0x1084497417b830e 0x116c0c0818302f6 0x16bc3bd879b0b8a) (w 0xf6c0768215117e 0x13b426784cb0452 0xacc090840104fe 0x2f41eb87db05b2))))))))) (q (q (q (q (q (q (q (q (w 0x31c09780cb01b2 0x10f4110802f030a 0x49a063c02f024e 0x9f409780c70fae) (w 0x10f411087c1017a 0x31e065802f01b2 0x20d41a88281024d 0x4bc13e80d9018e)) (q (w 0x10f401787c1017a 0xbe2bf82210196 0x1152063c24f05d1 0x20ac2af85390baa) (w 0x10f416b86090e1a 0x22842e081f50f82 0x1f0430484d7099a 0xbc21e82d70196))) (q (q (w 0xd2c1a7804c81db 0x17ac1f487728243 0x22841f485f482f7 0xb5c1a88120830b) (w 0xccc0d481828243 0x4840fd82250b3a 0x3b4017843d05ae 0x36606580d9025e)) (q (w 0x5ec10882070355 0xb5c1a8834f030a 0x135c076802f087a 0xfa41094121899a) (w 0xe441be88a10f1a 0x4842f380b90726 0x10f416b84d7099a 0x49a076c0ed005e)))) (q (q (q (w 0x10f408180ed01b2 0xfa41f5846481b3 0x1b606c806c81db 0xd3c02680d901dd) (w 0xbc45983d70696 0x51c00380e7087a 0x13606580d900da 0x135c1bc88b91131)) (q (w 0x1341ca839310ee 0x39c05e8147000e 0x36421e802f0196 0x23c2026c57f00da) (w 0x51c003885710ee 0x36406580e7017a 0x13416e82e100da 0x1b4051843d005e))) (q (q (w 0x1360ff809e805f 0x2f2036c55b08f5 0xf7c23d409f820e 0x27c01784d7017b) (w 0xf7a065c7dd024e 0xbc23d80d98996 0x1f02017c0cb013e 0x7ac065802f099a)) (q (w 0x9a443b402f8afe 0x10fc43b409f83fe 0x1f54440887503fa 0x27e2f3834f013e) (w 0x178c3ea827500d9 0x39e1a880b88197 0x130a077c3770555 0x25405841078962))))) (q (q (q (q (w 0x3be0778332812b 0x1caa090c4f70ed1 0x172c39541278952 0xe0434287630e0a) (w 0x1b3c264810309a2 0xdc2097c4c909aa 0x187a0a3c02f019e 0xb9c4e8417b80a2)) (q (w 0x164448b829c8307 0x616017825b1012 0x226445e83f51171 0x6a626884c901da) (w 0x6a40d5c91d001d 0xbc264812f0306 0x268c0a288fc8307 0x6640c085a90e82))) (q (q (w 0xe9408481828353 0x23120c1c4c9025e 0x25ec15e802f030a 0x1d8c382872b0ed2) (w 0x13441c081830e76 0xf44097c4c9025e 0x61607d83a48307 0x165a0f5c4c90306)) (q (w 0x20040678611091a 0x1ccc42e86750212 0x60c1d2871b0dee 0xf426884c90702) (w 0xbc007418383d6 0x60c1df8184801f 0x6840d441858992 0x6540c886990d0e)))) (q (q (q (w 0xf426881090766 0xefc1d1828f074a 0x4bc18b84c90306 0xaf401141a9830a) (w 0x1cac3b4868504b6 0x6a44bd87050ec6 0x13241c08183030a 0xbc097833509a2)) (q (w 0x135426486ce8047 0x8e26486f10046 0x1ac2097c02f0355 0xa3c2fe41838b26) (w 0x486090876e830b 0x6a638184f70dfd 0x6ae3b084f70eb9 0x7ae39484f70e49))) (q (q (w 0x7d637b84f90e05 0x7ee34184f70cfd 0x51443484f90e65 0x6f601781bd0aca) (w 0x7fe3ac84f70ea9 0x1312100c8c30381 0x60c07942078c72 0x8c41fe4183805e)) (q (w 0xc4418b88b08423 0x8a64bd873a8443 0x1cd430886dd0ce9 0x8c638d86550e66) (w 0x8c45882210605 0x3c601780f08047 0x3ca07ac02f01e9 0xbc1b940f3805e)))))) (q (q (q (q (q (w 0x92e01783708443 0xf2a127c02f06dd 0xbc1954267805e 0x9fe017832c84d3) (w 0xdd2140c02f0651 0xbc14f428f805e 0xa7e01782a0853b 0x210a150c02f0a61)) (q (w 0xbc3c542a7805e 0xac6017889e8557 0x236215ec02f0f3d 0xbc00842c5805e) (w 0xb1e017878e8023 0x1592164c02f0cad 0xbc0ad42cb805e 0xb3e017838282b7))) (q (q (w 0xd0a168c02f0dc1 0xbc16142d9805e 0x4b6017812c8587 0x2aa000c02f0001) (w 0xbc15f40ab805e 0xb7e01784e0857f 0x2a2170c02f0e0d 0xbc4df40a9805e)) (q (w 0xb9e01787e485cb 0x5fa017c02f110d 0xe7c3b642e9802a 0xbc627d876505db) (w 0xb9e27784eb05cd 0xc82011c86f0045 0x163c13443018c76 0x8dc076804c8607)))) (q (q (q (w 0x11a2026c35105ae 0x7cc1ea823782d2 0x6842b54307832a 0x130420b83070623) (w 0x6640944307895a 0x132426884670522 0xc1c25e849307da 0x16cc40c866c8523)) (q (w 0x40c15988c30436 0x129436981110216 0x2e41eb86d70d6e 0x1b4426984d500de) (w 0x80c00281fd000e 0x179c09f84ef1206 0xd5c3c4406f8522 0x9fa037c2ed00de))) (q (q (w 0x4fc09441fd8fc6 0x3f617680fd11fe 0x3f40ca818511f5 0x1bc26484c30922) (w 0x3f617684d305da 0x1ae4363866b0c95 0x12f4183413f8d7a 0x132426880ed1132)) (q (w 0x1bc07e83cf05da 0x66c081847080df 0xcd4099889103e6 0x135c1ef839f09d6) (w 0x3f6277806f08da 0x1320c2c94f0985 0x6141a880fd0266 0x11b426b83df09b6))))) (q (q (q (q (w 0xe7c342404d80de 0x1bc236818481fb 0x80e1b584dc8267 0xa46026839f0e55) (w 0xe7c099884f0405 0xf94037846d009a 0x225c476404d8816 0x954127420381e2)) (q (w 0x25542f388810702 0x79c13f8335042a 0x14a4295880f0fc2 0x13ac17b804d0406) (w 0x1bc07e839f09de 0x13614881030216 0xe7c09983510e31 0x11b4180804d809a))) (q (q (w 0x14407a406f80de 0x2f613880bc81fb 0x99a036c01500d9 0x81c0c241338f0a) (w 0x5402e857083cf 0x13143b8841a8407 0x127c1ca88b2840f 0x81c10682d30b3e)) (q (w 0x6ce1a884c30366 0x80c0d9806b0ae1 0x1f6a0d9c01505da 0x1b401687d51176) (w 0x1ba43a481b3119e 0x2f42d1402d86a2 0x1b6016835110be 0xa9426287710a65)))) (q (q (q (w 0x22a424c83130666 0xbb437487490fb6 0x41a05ec06d06a2 0x6ce37487490fae) (w 0x6cc11280ef0b3d 0x1b405e83511166 0x42016c2ed005a 0x1b60c0818712c2)) (q (w 0x2f60f981d31371 0x9b2077c015014d 0x57c0d28831092e 0x3bc0b7801102fa) (w 0x132c39386cb0ebe 0x1b43b684cd099e 0x1ba408781110c36 0xb4176876509e2))) (q (q (w 0x6c4261402d8d02 0xd6c00c823281df 0x14b20d9c92b10f6 0x130407a83ff024a) (w 0x6043e281b100a2 0x1d240098961034a 0x49627884eb0dd2 0x47c03e898d0179)) (q (w 0x2f4088861a817b 0x1c041768765024a 0x3f205ec681005a 0x1ab42e781d38f36) (w 0x2ac26687268407 0x42c32f84cb0ebe 0x80c1ff880700b2 0x186c1e986e900da))))))) (q (q (q (q (q (q (w 0x49435780bd0222 0xbb43b2802d0e02 0x40c34084eb09e2 0x7ca016c4eb001e) (w 0xffc0ad40bd82d2 0x1f140d281b10982 0x1d244b080130302 0x13ac16180110dd2)) (q (w 0xcd4278802d0e6e 0x1ba441489608027 0x1cdc27582c30022 0x4c07784f1005a) (w 0xb6275800e8027 0xbb401640138026 0xa7a009c0130eca 0x2fc079402d902e))) (q (q (w 0x13c38e80f4824b 0x8ce0d8897c840f 0x1de2127c003014d 0x99e0758117030e) (w 0x9b627c82f10ed5 0xa72138c2e9014d 0x10c019427f8bd2 0x1fac0f24043855a)) (q (w 0x95414741e58772 0x7f60fe80f28523 0xa9627782c11031 0xb4e2be879b01e5) (w 0x13bc028802d01f9 0x1ccc0b78674805b 0x12dc3ac42ed8c22 0x257a178c7610ed6)))) (q (q (q (w 0x55c0ac800300d6 0xc4e0e681c282b3 0x13ac17b80c5064d 0xa0412b829c862b) (w 0x87410b87e10af2 0x3d4016852b0a5a 0x95e02884ef09d6 0xc5e14e88171191)) (q (w 0xb2169c2d30539 0xacc14e43218436 0x14b41c0857907ae 0xc9612d80f30306) (w 0x1da193c7c90385 0x1312194c8490842 0x4c433e4285850a 0x19a433a867f0ce6))) (q (q (w 0x882098c6470cde 0x1034470432b870e 0x1f5a196c7d70732 0x9ec1314331820a) (w 0xc5e028831684c7 0x23407884bf0161 0x31419540f185fa 0x86c18182bc85fb)) (q (w 0xe5446382e6857b 0x13143b38121067e 0x42c12682250e26 0xf4410a810f0c7e) (w 0xc742618120849b 0xa2c12682130fae 0x19fc3a286e707a2 0x2ee05d87a8849b))))) (q (q (q (q (w 0x9ac2c0428b8cfe 0xb9c3898877045a 0x9341eb83350516 0x1bfc15682af042a) (w 0x444085861900a2 0x1d1437381030cfe 0x882116c0450566 0xe041ca8725118e)) (q (w 0x7c0a08504849b 0x25c122807f126e 0x223405880b304f2 0x1a3c372833510ee) (w 0x7e3a286e70e86 0xe643eb84590dfd 0x1d1437383d7064a 0x25400f42458e4a))) (q (q (w 0x12bc23a401f866a 0xf6c3898245003e 0x1ea4392875d0152 0x133c26684cb0d92) (w 0x14ac29685d30a42 0x1d9415980f50a52 0x19fc32e87670242 0x18fc27584ef045a)) (q (w 0x44430c81210992 0x7e081810b021e 0xff437f82151155 0x1d741ef872508f6) (w 0x133c26584cd0f52 0x133439240958cfe 0x1d5404a87130152 0x13bc2648765003e)))) (q (q (q (w 0x1974081867f045a 0x1d9c087863f0216 0x21dc1eb401f8242 0x7e00f8734812b) (w 0x91604b830901c5 0x8ee120823b0775 0x1b9c13c855f07ad 0x912120c2b30e8a)) (q (w 0xce4057828100fe 0x8ec1208563012e 0x13f412688b30e26 0xacc3a186e50ed2) (w 0x1974088861909d6 0x12b4087863f0216 0x14a44078525003e 0x3cc29587e10a42))) (q (q (w 0x40c33f822d09de 0x40c33f80bb0e6a 0xa2a05dc7350216 0x90639a810b0206) (w 0x1b9c1d4848f1299 0x936105810b0e8a 0xf5c12683950ed1 0x1d52126c35b0566)) (q (w 0xa6c1ff84110b86 0xd941318265098a 0x98e3b2835b04f6 0xbd4132c2050a6d) (w 0x1d9413187250496 0x13ac3a186e5049a 0x203c05d827b095a 0x3cc29585ab0a52)))))) (q (q (q (q (q (w 0x19fc11684ef0482 0xf5c1c082390206 0x1cd400f835b0566 0xb9c19c8264849b) (w 0x19fc3a186e504c7 0x22cc1a8802284cb 0x1d1437382650e26 0xaec14d84ad0e6a)) (q (w 0x44430c82b30532 0x9ec00f810f0c7e 0x1cd408182410176 0x158427e4023849a) (w 0x13bc275823b059a 0x22cc3eb876884cb 0x8c132871304d7 0x12b415987450dce))) (q (q (w 0x8b405d827b003e 0x93439a81030cfe 0x1bfc3ea87128047 0xa2e15982bb0476) (w 0x1bfc3ea82650e25 0x95400f84ad0566 0x19fc11680bb04f6 0x99601187350206)) (q (w 0x1d0c37282630e25 0x99414d826b0cfe 0x1b9c12680230516 0x186427582b30e8a) (w 0x12b4087863f0222 0x2ec13d8255003e 0x19fc11684ef0482 0x13f2011c7350206)))) (q (q (q (w 0x93600f84ad0aba 0x134439282610eb9 0x8e43eb810710de 0xe04071809708e6) (w 0x1d0c37288b306a2 0x43c31f87450dce 0x14a4292827b003e 0x8b4277824101e6)) (q (w 0x197401b81030cfe 0x93401186190216 0x2ec39a81110566 0x91419c8280812f) (w 0x25c389823b08e6 0x18fc27587430dca 0x149405d827b021e 0x3cc29587e10a52))) (q (q (w 0x19fc11684ef0482 0x93401180370206 0x44430c810b0cba 0x135c3ae40978e6a) (w 0x38e12e825f0e4a 0x93401180bb012e 0x1c4c10a81fc812f 0x11cc3ea82450552)) (q (w 0x25c14580e30dfe 0x14941268023006e 0x9ec12080f30a52 0x197431f80bb04aa) (w 0x42c087867f0c32 0x13bc11681030222 0xacc3a186e509d6 0x96c18b40238e6a))))) (q (q (q (q (w 0x18643ae86ff0fd2 0x3c2678120812f 0x38e05285808177 0x41e39280cf0d91) (w 0x7f60b484e70899 0xdec0bf815302b1 0x48c03989810146 0x4e253801282b3)) (q (w 0x130408f82530835 0x13c16c422d834a 0xd441ae80a68473 0x9061d384c48477) (w 0x19d439b84770e11 0x4b408b871b0caa 0x29c08782290d66 0x136c18f88cf12ee))) (q (q (w 0x21f430a83ab0f2a 0x1d403c8029099e 0x102419b848b0a7a 0x130c24282410252) (w 0x54022819f0346 0x4643ca4029909e 0x29c26784d9065e 0x68c094848b016a)) (q (w 0xa44278015033e 0xa426786fa8053 0x4c15040298346 0x834129892c80eb) (w 0x67c0d188070836 0x185446a809c8233 0x15c426d84cf0f96 0xf6c00482090346)))) (q (q (q (w 0x15c400488330ade 0x1692096c4610346 0x4b6014812d09b2 0x29a104c39f0dcd) (w 0x1bc2073c10f01ce 0x1f3c16184fb0412 0x2441b80e781ce 0x72e0e5817e8413)) (q (w 0x1b6a104c12d0412 0x2416182418206 0x902122c20911ca 0x24104824509f6) (w 0x82418086e68413 0x4b40e581a30012 0x19d44e38708825b 0x20f439841cb8e62))) (q (q (w 0x1c2404e871a8413 0x8a4161409d8e6e 0x1fd40e381768483 0x7541798118838f) (w 0x68c180874d099e 0x29a096c12d0032 0x18520eac92506b2 0x1a8201fc87d007e)) (q (w 0x1a7c35586a9046a 0xf5414442458d5e 0x82404e424d855e 0x8d43aa409d8e6e) (w 0x13ec389875d0e4a 0x40c04e82c304da 0x1a40a9817e813b 0xb6c0d1809c82a7)))))))) (q (q (q (q (q (q (w 0x4b40a980a3048a 0x133c120409d8346 0x906161873a846b 0xb6c08184cf0452) (w 0x170403482ae848b 0x1a8c49784c50fb6 0x189c34f84ef067a 0xcd412280110d4e)) (q (w 0x28c0038003013a 0x27609681530136 0x1c6c39b82b90e11 0x3ec3598235115a) (w 0x594204423584aa 0x59411a803282cb 0x133c09481510206 0xfe445b821507d2))) (q (q (w 0x1a40a9809d07fa 0x35c05182db033e 0x1a60d183df025a 0xc26782870231) (w 0x1bec09680a305b6 0x1a426781a307be 0x71a034c4db09b2 0x1a4014884f033e)) (q (w 0x60c392409d91ee 0x1c6a06bc67f0eba 0x4d433a87330306 0x4d433a40d781ae) (w 0x45c06b80590cfe 0xaac009875a81af 0xeba0a9c4c3066a 0x54c33a87310026)))) (q (q (q (w 0x4620a9c229022e 0x201c16d813907fa 0x5aa0b2c19f0346 0xaac37b415182a2) (w 0x4a42098153060a 0xa54149816502a2 0x130c19a81d505de 0x1c001838110fa)) (q (w 0x1a408b884f025a 0x8a40cf8807013a 0x68c26783df05b6 0x2dc18d809882a3) (w 0x67c01f80e90986 0x201c09c81f2807f 0x2660d184cf033e 0x2de46380c3107d))) (q (q (w 0x1c1405b825901ad 0xffc26d88ad0d0a 0x10401f40b7900e 0x26409480b701a6) (w 0x4b40cf81a302a2 0x274427806905b6 0x4c162403f899e 0xfe26c803e8083)) (q (w 0x22ca04cc2d50475 0x7cc29e80a7018e 0x21f442782db021e 0x2642618615041e) (w 0x4b40018069007e 0x72426781a3033e 0x26611d84c2807f 0x11ec42f827507bd))))) (q (q (q (q (w 0x1acc000873a813b 0x274053810f0452 0x7240f981390232 0xb6c00181a3100e) (w 0x1a401481c7007e 0x133c0cf812d109e 0x19d402087308003 0xfe19788228053)) (q (w 0x1143f4813301e9 0x1a12020c15500d6 0x1a63678663024a 0x1aea035c25b05a5) (w 0xf436486b912d2 0xb44399409d858e 0x30e22381a4816f 0x31e33a881b0585))) (q (q (w 0x2de16180b70d7d 0x1b34394886901c9 0x34e16582c309f2 0x34c35f82ed0e35) (w 0xe7c0c0819b018e 0x1afa06bc2cb127e 0x39643481bd09f2 0x3a60fa839f0e09)) (q (w 0x3ca08cc2830da1 0x53a096c0cf02ba 0x4ce1438003002e 0xc64428885706c1) (w 0x25444be8909112a 0xf42678696829f 0x447341518d66 0xb0c277800f007a)))) (q (q (q (w 0x5462e6815109de 0x4da0a9c1030b99 0xac07782330eea 0x26c0ac817f0062) (w 0x213c4c081b90146 0x13bc0a98849001e 0x4040a885cd00e6 0x133c38240318b9a)) (q (w 0xc601e80310d72 0x26e05a858d0499 0x5462778001001d 0x1afc2e8823d00e1) (w 0x181c19a83ff02b6 0x6040c780ef0982 0x1adc48887f5108e 0x1ae40a586c90d86))) (q (q (w 0x3c0a88827007a 0xc601880eb09de 0x1bda0a8c9490e09 0x3e42e8866f0966) (w 0x135c0bf82e90dea 0x106c1fe83df0c92 0xcd417784c104a6 0x1fd418880ef0362)) (q (w 0x12b4018818f031a 0x26e20a9c00f109e 0x5440a981f312e6 0x5840bc41518d72) (w 0x7cc26882e302a7 0x4da0acc1f31372 0x2404d802b0206 0x5fc12680190456)))))) (q (q (q (q (w 0x20cc487802b816a 0x6c4260822d04a6 0x63c00781a501de 0x5640c681890622) (w 0x26e00784ad02a2 0x22043c08703e5 0x19402e80e781ce 0x4442c4405d802a)) (q (w 0x1b5420d4065834a 0x434105820f049e 0x3bc0d881d50982 0x39c0038065023e) (w 0x140a032c05d109e 0x1afc0e689b9037e 0x8bc1888028826f 0x7cc04581970326))) (q (q (w 0xac429487c7026e 0x245435f8655017e 0x40403281110212 0xb0c256807d00ba) (w 0x81c3424029801e 0x1e5a02ec1af0c3e 0xd5c00280150032 0x1642384c30132)) (q (w 0x69426482410206 0x3c42781f3131a 0x12014c0110052 0x40c002c00f109e) (w 0xb0c01489b90b12 0x4e418740298022 0x1bf426881a4826f 0x1e4c34382d9028a)))) (q (w 0x1ae408581030cde 0xa430582c30dee 0x546018809b0022 0x1e4c34384350249) (w 0x40c0e6864f0cde 0x1ae401881f30216 0x2b3 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2039995),(2,1013423728095379584),(7,2031744),(8,11677450286),(9,16241320039),(11,127008760782983),(15,9150665995396523491409),(17,1080934836585889873),(18,126033247002113479417102347),(20,8855369502769709842494),(21,4868350298766414314401082033438862),(22,4759620302422661128209),(23,1288072928298393631),(24,639039),(30,516155),(31,1035947224730230918),(32,39881606673126874537824428853492695071),(33,40047192331988312521137636160897663115),(36,16980517096),(38,1121528813467418753),(42,10552618597779973734479),(43,1135039612953878697),(46,623992508823179557685955002415),(47,1085492866267316392),(48,1040445877024596103),(49,747786512751789650465547075598),(50,5050914265096896983595761605017647),(51,1139543762471190714),(52,86447494099215538184503310),(53,264946674421302481893168726030),(54,873760454277996561),(55,136905372737665),(56,114363102257287),(58,8928800649056736239630),(60,927837191354318991),(61,1288079525166702606),(67,12617654415),(71,10551947470166701629457),(72,126034759855805555414343699),(74,68917073743777161738289346),(75,39881586467469552325583787080674435098),(76,1121530462734631046),(77,1080966176895402062),(78,39881180819290173603671654292282605648),(79,5030634339837354449519372133859535),(84,299616249482075198741457084430),(85,32342123342444148541333518),(91,70730425426540735953862703),(92,14497276099),(93,16644964539),(94,15906242733),(97,76473745650164369546707121),(99,1117015863493779486),(100,23879015370797896071069710),(101,1058472920455184591),(102,122407908650548009959440401),(104,132506990280785),(105,5030617003537319964605787593375775),(106,16980517037),(107,5132046387553233741238970048954526),(108,16980525283),(113,131955824869488),(114,74962034901242087692312619),(115,1121483177895968815),(116,1085490669324083278),(118,16175112400),(119,16711876789),(120,460080703361113733852280081890414136868889),(121,1288063580369010702),(122,157234323775502),(126,1288072928298262545),(130,132506990485703),(131,8855419042361449373723),(138,2089335797133173826439968242941962),(139,10603716655),(140,13960241230),(141,14905419600110310195234),(144,138555110064257),(146,10551816865776434126862),(147,1135026963334258715),(149,27505239328232134907518993),(150,32342123261368361206145038),(151,16913465568),(152,4868357728522676066395152671014942),(153,69823804974949733995241645),(154,4169432588352093806640),(155,136905506562217),(159,38884340952089902338576046780894666766),(163,12765561280206010277919),(165,16174530623),(167,75264524642103368816656536),(168,8855274923876986912846),(169,103915661418669),(170,129204361478283),(172,68009678249647556790960175),(175,1053944579131293834),(177,103915594293390),(179,130307833077937),(183,32342123247851515010080785),(189,1134986276236419087),(193,264946977058585755172072538126),(194,136905439772858),(197,9335169526511208620205),(212,1117024662808698958),(213,1117024664687747178),(215,1135035761440448555),(217,9187519003930700398761),(223,1414189110893436975),(224,172627352576026),(225,1414163272302936090),(226,172627285327898),(229,38219848668453643058040948020069515278),(233,1950102073521725457),(234,75264044963701560026841222),(235,16711876794),(236,16980074672),(242,284757342233196325944519417870),(243,136905439977688),(245,1117024663614005338),(246,72846488427326089177825432),(251,57491443542417847953778846112267059206),(252,282280555275775397087943393298),(253,1117024659587473438),(254,130307833176253),(255,1117024664419311718),(256,11585266932798737317947),(257,316946806048740049438592196625),(258,14794739153262386675778),(259,2287612463763440263185),(260,8634112177563386011744),(264,127008761372807),(268,1116991675178483832),(272,1558296054712582170),(273,15053002578592818323462),(276,138554573062273),(278,75264635372121703042457786),(280,39881586512057760564886543915408810046),(281,136905372786869),(283,1085481872090595501),(284,18740121303150102636085265),(286,75264044999737504878420162),(288,138553498533935),(289,9335137992516986142927),(291,34759975017706604036612110),(292,132506990485680),(293,1558296054712647706),(299,21435829898323820345680815674276175889),(300,1540145),(307,11142342353119804121105),(308,1540295949653041222),(310,133049564938337),(312,963866538934517912),(315,8634058125577939419334),(318,8929237561452778873033),(319,1562793056464879630),(322,1121523864927060167),(323,1040455773099507846),(327,1558295504352788506),(328,1558357077607989274),(334,1504246261309063182),(335,1504246261309030414),(336,576525627650465806),(337,16241868969),(338,38992027002555304792768529),(339,216198623187427342),(344,157234122448925),(346,8892389116998885998797),(348,4243165518152533098566),(350,38689980123188675014680638),(351,12322861933837510909966),(353,8590729263),(355,4722897960957895114814),(356,10552519480646496935950),(357,12483674158),(359,27808651491857247890653210),(364,18740121303150102636085262),(367,1288149350664855583),(368,10552618576337618305136),(369,1053944579198673068),(370,38689980168229619157819454),(372,11745443975),(373,1080987069898670224),(375,14564311239),(376,896343550772709526475916542026),(380,2028466291749516060052333485178886),(382,12765583798203610259485),(387,9187577560623272960217),(389,112443752355271892504690740),(392,133602206875768),(393,1414234190802927642),(394,2616715592586410537196063029682205),(395,24181431311156688969744401),(400,38991658103708128400105489),(402,4564076983260720467598091026120718),(403,1292566082363932698),(404,62266173752290202386301062),(406,626470506182456906985476997296),(408,626470506366924347722572554434),(419,138554707198071),(422,1139543210835968173),(426,136905573982361),(431,936862535503962251),(438,7896044216647773003834),(450,284757342233196325944452268058),(463,16980582641),(468,1135028616763613340),(470,100949106403997718168330257),(476,12322888959833724805134),(477,35666558697440188184125454),(480,12618104419557713764359),(483,32644945066125572801159182),(486,9298208454129453703324),(494,16242229475),(495,16242262243),(507,76171218817647761910235292),(514,10551947471814895312910),(524,72846377841457033391915177),(525,1080992019110232232),(526,1117020816129196200),(527,1117024664487215272),(528,11812593803),(529,9335137988668561154249),(531,166579971375130),(536,1062978720112394410),(540,103372086810108647520862296),(541,33853944681719847509622818),(546,1080967276810059920),(547,9335174031211019157681),(549,1080994218401956012),(552,139104864895066),(565,9335174029561080225960),(567,623997044361407791259610415304),(573,127008761372879),(574,9150548933144977547322),(575,16443400378),(577,13020553385),(590,1117027414004408500),(611,343042845502130521737953718213688320049177),(623,32340979549718945017839630),(638,1819525176011653216),(639,14351864145614343323654),(640,8486466158039661658246),(643,15089887040847405711394),(646,16980525245),(647,3547451),(649,1932089321863675923),(650,14315123789751604543522),(651,3481873),(653,14499591230488700059682),(654,14794739135668052885538),(655,1139542659268198544),(656,3449113),(658,3416349),(663,16912957503),(667,1801510777502171232),(669,139104933011672),(672,10551947481162623344671),(674,3481903),(676,3547439),(677,138554639868072),(681,1482928),(689,14942313105852063088706),(692,1090003063702667408),(693,98967590600824),(700,3481935),(701,3514703),(716,16980525236),(720,12618117945200271351833),(724,1085466478122352670),(725,3449191),(731,1876088),(732,1062978719843958827),(733,7896044218846057586715),(734,13020422282),(740,136901278662824),(742,10603716638),(744,1121520016837296262),(745,3416435),(750,16616688715103144019930474951534026758),(755,1085491220020134095),(758,9150512881256066572303),(759,8855486618351999434920),(763,136355549806721),(764,202866002714655),(777,810742502202146832),(790,11142315338119512449038),(797,136905439977641),(804,16242204843),(809,9150670557827942449320),(813,16174719151),(819,711647911263723535),(835,927828394320977935),(854,111225898279992691517685777),(878,279806791001833873330267201553),(927,1139547610426065065),(939,16242319529),(969,7600896314770914394139),(973,3547423),(974,8855419025868775497821),(980,8855274911783164182555),(981,12322934001327489499150),(982,36573216146140614382264334),(995,3416379),(998,16912564358),(1003,9335079445721964413122),(1004,8264857495986705793102),(1008,3449175),(1012,1080977169931051089),(1016,3514655),(1018,125356406612143),(1019,138550546145326),(1021,963869287847886934),(1022,14315123807345938333762),(1023,138550546104488),(1025,16174776495),(1026,16174669966),(1031,3416411),(1034,138550344286254),(1036,24181431293142290460262417),(1037,1117015863494451230),(1038,136354475286641),(1043,102266259619903),(1049,1892547),(1059,2007226),(1063,2040037),(1066,927840490828922958),(1068,70729134154481968390193290),(1070,8265123242997524987979),(1075,1135039609732145308),(1076,9150639005139001606187),(1077,3416427),(1079,8412728729038447247554),(1083,8412728726839155589314),(1087,9298280541963685331113),(1094,10330721665213524025361),(1095,810742502202261534),(1096,1982653),(1110,1135030266030686301),(1111,16174776489),(1112,69521204589670402503540930),(1121,711654509138894875),(1123,8855419025868774957083),(1126,264948488215860273458540945422),(1131,129204361617547),(1136,72846340947976033335263408),(1143,2974039),(1146,11812593799),(1150,27505239328232134907518990),(1153,72846193360509896266252482),(1155,16241893556),(1158,1008905284121591904),(1160,113812474036399),(1162,86867861291024),(1164,711630868967972894),(1165,8929206035155875692742),(1166,138555109933185),(1168,1139547609419432116),(1170,9187505488733838868674),(1172,139104932921525),(1177,139104932790453),(1183,16980025520),(1184,1080981022584717456),(1185,1117015867252736089),(1186,1139536061862871208),(1187,1135020365459497041),(1188,16979976365),(1192,16175112368),(1193,16980066484),(1194,1135033563759697991),(1198,128650914431082),(1201,15503589551),(1210,1139547057851531384),(1212,2072752),(1214,136905574195431),(1215,87420838871056),(1217,8265069165717538734161),(1219,6125867118507732276264404146053134),(1220,8855491099955487432747),(1221,10552672637127211859982),(1222,1080963428250927248),(1224,15975159617400802197518),(1232,1080962878159519856),(1239,1135024764042879065),(1240,1135026965347295259),(1243,138553901891703),(1244,16241893562)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1314816 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x1bdc0ac898d02a1 0x26c00880290586 0xa437b81110062 0xc404d80110586) (w 0x26e08885f68053 0x44437b806100c9 0x196014809b0202 0x184157822b014d)) (q (w 0x4403284fb0dfe 0x94c0c7808b0836 0x24a449f8933010e 0x4040868031035a) (w 0xa404d81110452 0x7840c981f280c3 0x213c030812880cb 0x26c088822900ca))) (q (q (w 0x1fc417040618052 0x1b243d481c10aae 0x7cc0e681010212 0xac2043c061032e) (w 0x2fc0e085570fe2 0x13ec35f8655122a 0x65c0f981cd010e 0x444084810100c2)) (q (w 0x254a030c02900fa 0x40c2e8407d823e 0x7a409b81f2810f 0x47c0d2811d0216) (w 0x22e03e80290452 0x26e008886904cd 0x7ca086c07d0241 0x22c08641378626)))) (q (q (q (w 0x96416c408b8052 0x2624075810b0f52 0x4842fb804f0996 0x54626681ea821b) (w 0x268430c81e10219 0x436090851f0022 0x151c3f8808f02a1 0x13dc366861d0136)) (q (w 0x4842658011021a 0x2b418680cc811f 0x6c0dd80850166 0x46c28d84ff0a9a) (w 0x954178401b8a2a 0xacc22982150552 0x74201808507e2 0x6a04dc4f709d6))) (q (q (w 0x24fc0c0809b0122 0x25240a08219034e 0x16ac28b81c50292 0x14b43e3886b0a42) (w 0x1d2c03d85290a56 0xf6c06786eb0d26 0x6e26484f70ed6 0x24c23c85130bad)) (q (w 0x1ee06784eb05f6 0x13ac18581cf0401 0x13dc29485d30f8e 0x13fc16f85d907b6) (w 0x6c023804b00f6 0x43c1ed86430cc2 0x1a4c375861d0ed6 0x7ac0d584f70d9a))))) (q (q (q (q (w 0x132c1ef841f03fe 0x13342fb84c90216 0x6e0758121011e 0x11e0c4842101c5) (w 0x59c225828d06bd 0x268449f806701c6 0x1c4c13e87d7008e 0xac429587e10b42)) (q (w 0x1b9c3b2810f0c7e 0x19743a286c90ece 0x13240f5810b0036 0x132c2fb808f099a) (w 0x40c0fd401b8242 0xc40d485f70036 0x6e04580610052 0x9c2023c071010d))) (q (q (w 0xac23d807302ea 0x24cc12980b50836 0xf7c28f8929127e 0xae0d284cb0992) (w 0x1bfc3b486e70992 0x12e00d808b00c2 0x1c6030851f12a5 0x94c17783df0bdd)) (q (w 0x1ce49489330992 0xaa03dc94910aa 0x692015c4c91066 0x1324015808788d6) (w 0x18403884cb00f6 0x2442015c01b0116 0x1c60b686f10fee 0x1ee07781b10459)))) (q (q (q (w 0x11a038c0710342 0x258c3fb80ef047a 0x8a4427816d00e2 0x13442b440478de2) (w 0x2fc02782d9035e 0x42c08186630d0a 0x187c0238011030e 0xac11487050d9e)) (q (w 0xa4030801b0096 0xfc157401b8062 0xa42014c0a101f2 0x454218880f05f6) (w 0x50c39589b10a52 0x262c153813b027a 0x174027820709ae 0x187c3ad876d0d0a))) (q (q (w 0xa4377874f0d9e 0x6040cd845f08c6 0x69c0d681a103e6 0x1054261897d0062) (w 0xae00d88470982 0x6bc3958127059d 0x28c28082550d9e 0x22b40f680f90142)) (q (w 0x2d40e681df02d2 0x134426981f3009a 0xac2b581a5032a 0x12b4423897d0986) (w 0x13c096402b8036 0x1b3c30f87630e56 0xfe34284d109a6 0x1104023c5530ffd)))))) (q (q (q (q (q (w 0x4543ad404b88d2 0xe040a380cb05f6 0x69c0548719013e 0x5cc0d2813d0286) (w 0x1cac025818111fa 0x1dbc16b80ed09ae 0x1db4367874f0dde 0x203c331810f0c8a)) (q (w 0x1a429685450a52 0x42c088861f009e 0x6bc0e2404b8206 0x1a429487c70096) (w 0x187c331804f017e 0x40c342803f0d9e 0xac48e81110216 0x1c22015c01b0062))) (q (q (w 0x2dc0f684ab0146 0x7340b481df0e62 0x65426881f3060e 0x12b4161856b034a) (w 0x211c26180b512fa 0x13c150403f801e 0x1cc430886750026 0x66c2318029000a)) (q (w 0xfc0d681a103e6 0x25f426184c1082a 0xac00782c3108e 0xc4008801b0062) (w 0x18ec268887e800b 0x219c0cc810b025e 0x7ca002c01b000a 0x34c486401383c6)))) (q (q (q (w 0x35c0098181032a 0x78c45784cb099a 0xe7c07d80c70212 0x132c43440138022) (w 0x2fc11c4029873e 0x71406284508057 0x6040b885430f8e 0xfe1cf897503e6)) (q (w 0x95405182b90e2d 0xe1c15782ad042a 0x1334024872908c6 0xac40d803f008a) (w 0x7cc0c0819b0c3a 0x132413684f912ea 0xa43ab839f001e 0x4427c86cd0cc2))) (q (q (w 0xe7c00780130992 0x6c26487568053 0x10a44778438807f 0x10c4a1825504e6) (w 0x3e400480f70146 0x1ccc39b82090db6 0x1c244a183148087 0xab410a822b04aa)) (q (w 0x1c6c3ec8463055e 0x28402184cd0092 0x1844015881b01fe 0x243449f81810336) (w 0x1afc39b8655007e 0x132400881570052 0x132c07280310026 0x6c002839f001e))))) (q (q (q (q (w 0x4e00d800501aa 0x117c27481b10939 0xe7c26481f10092 0x7cc27284688053) (w 0x3b43eb85e70052 0x1334211402985ae 0x18340b78710807f 0xb2403140438ce2)) (q (w 0x92a025c5490f36 0xbdc02588c30b2e 0x11f412340438086 0x4402186690d76) (w 0x89c11280a68087 0x82c01f824304ee 0x46408781030052 0x14265801305ae))) (q (q (w 0x60409b40058036 0x1e4c37e8987028a 0x14b42a285290f8e 0x42c327866f024a) (w 0x44408186870d72 0x132c00280310022 0xb0a009c0050e0a 0x1400986f701d2)) (q (w 0x1600d80310022 0x2512009c01700ed 0x54c09440179292 0x64440189510cb6) (w 0xb8c26889068053 0x200c014811f023a 0x1600d80050322 0x6e0ed81090889)))) (q (q (q (w 0xa600280010175 0x1426787570a95 0x1600284d50052 0xad2014c41911c1) (w 0x7bc0174031841e 0xfe01e8124805f 0xb62025c0b91161 0x12ac15e404d83de)) (q (w 0x18608b8990809f 0xca2031c4fb05c9 0x1640084071831a 0x199c08886748117) (w 0x109c0b8408f80b2 0x184432a8053018a 0x35c0c0819b01f6 0x1c6c35f8005127e))) (q (q (w 0x1d5c48640918596 0x39404884c901aa 0x132c2fb84cf09de 0x4bc266800f09f2) (w 0x2242de80768123 0x4cc0be84210422 0x5a03bc34d0316 0x1cbc04882a30322)) (q (w 0x132426785f709f2 0x5e39c800f025e 0xbf434180fb0cc1 0x15d43cd880f0a82) (w 0x230c0c140898afa 0xf0c08081090d06 0x13bc15f829d0c3a 0x1a0a048c25b09f2))))))) (q (q (q (q (q (q (w 0x24402c85ed0202 0x96c27c82990112 0x24fc03b81288113 0x22400882a30322) (w 0x1ca44ae86cd0dda 0xf7c1f4801709f2 0x20742fb84cb0092 0x132426784cd09de)) (q (w 0x1414c800f025e 0xfc05f8326802f 0xefc0818685011e 0x13bc0088005039a) (w 0x1c6203bc00f002e 0x9640154089898e 0x40c08886850c3e 0x4436781af00ee))) (q (q (w 0xe541cb866309de 0x222015c017001e 0x1de32284ef09d6 0x200a015c4db0055) (w 0x1bc4437824903fa 0x484015819112a2 0xae00b800f072a 0x43c081811100ed)) (q (w 0xae26b802a80ef 0x2052025c2ff0095 0x70a044c1810c5a 0x258c0e68011035e) (w 0x1f1c2a2808903e6 0xfc05f85290a5a 0x1a14331861f00a2 0x14081810b0222)))) (q (q (q (w 0x136c367844f09de 0x3c09084d70ec6 0x12c03b408f802e 0x1414c8903041a) (w 0x1a2025c6f10ea2 0x22447040698216 0xd2c3788751089e 0xa6403b834f083a)) (q (w 0x3cc296854510ce 0x1b3c0858663017e 0x12c088861f00a2 0x1dbc0158121011e) (w 0x5c00784ef000a 0x24401887628123 0x219c43b834f083a 0x1414c810b00ee))) (q (q (w 0x23c02586f10ea2 0x3c01581210ede 0x40c00b402b802e 0xae26d802b0d0a) (w 0xc630e84f70c31 0x12e2015c4cd0055 0x7442f2843b036e 0x51426f8061078e)) (q (w 0x440d3848500a6 0x7c40c885a909d2 0x9e422184690302 0x199433686790426) (w 0x188c2e683bf122a 0x1a0c275844f021e 0x132c33e825b07fe 0x133c33480c5000a))))) (q (q (q (q (w 0x42c323802b0ce6 0x12412983d5066a 0x12e00b81030d0a 0xc5433d821507f9) (w 0x12c1a58671070a 0x132434083df066a 0x14265867d04b6 0x1a142678669018a)) (q (w 0x42c323802b0ce6 0x712025c0170206 0x51414e857d0a1e 0x5f2030c25b00a6) (w 0xa8c32984210026 0x117423180610596 0x31402583d70566 0x1241ef867d0cd2))) (q (q (w 0xa6426484cb099e 0xac3398111000a 0x42c32383bf122a 0x5c081800f0d0a) (w 0x1a0448d80428027 0x132426584cf020a 0x644008805309c6 0x42c08780050302)) (q (w 0x245401586730222 0xf441c085cd077e 0xe6433c866d0fae 0x5c00981030d0a) (w 0x138c01486528097 0x12c196839b0732 0x19e433680130d0a 0x3a009c0170206)))) (q (q (q (w 0x5c081801303f6 0x4840ca80bc8027 0x3440554029801e 0x198c30f876300a2) (w 0xa4088810b0e56 0x4c0078121032a 0xa6002802b002e 0x191433180a90e31)) (q (w 0x13640d2404b8ede 0xa6091802909a2 0x1861c583890ac5 0x5c0858867008d) (w 0x11e00781210052 0xaec00e80610235 0x1de06f80830102 0x20415d800b03ed))) (q (q (w 0x95401980350106 0x8043e680770442 0x145c2a28173014a 0x4ec09e87c7101e) (w 0x1a402685290a5a 0x198c30f89b10d9e 0x1bbc34a874f0c8a 0x36c3958013021e)) (q (w 0x219c3ff81a70056 0x440c080290216 0x4840c8807909de 0x1414c8111001e) (w 0x2e02380170206 0x87c3ad80570a95 0x2943e6802109fe 0xaec14787fd05f6)))))) (q (q (q (q (q (w 0x3241c58389101e 0x96c0c18529062e 0x187c3b180c1080a 0x1bbc34a874f0cc6) (w 0x42c002800b09b2 0x13bc00980170222 0xac007872b0242 0x13540e886ce8017)) (q (w 0x6d403f811b01c2 0x234078888d015e 0x81403081f90b0a 0x203c29082bb051e) (w 0xe2c1c483350a4a 0xc94294852b062e 0x304202825b0306 0x1914331861f0ec6))) (q (q (w 0x1dbc37786950e9e 0x14005876d09a2 0x5c088810b021e 0x3c39584ef0026) (w 0x92005c3230056 0xbe4010c0370292 0xa6c10e87630d9e 0x134426a82b70576)) (q (w 0x1db429482570776 0x304202833f0f5a 0x191433187190096 0x2c34a874f0ede) (w 0x13bc395861f00a2 0xac002800f09d6 0x5c088810b021e 0x84365400b8026)))) (q (q (q (w 0xe2c15d84cf05f2 0x60c19f83170782 0x1904348874704b6 0x132430d875f0e2a) (w 0x14a406084eb000a 0x13bc202852b0fc2 0x1c443d6863c8043 0x203c010828f04b6)) (q (w 0x1406084050a52 0x132432f402189de 0xa62648726804b 0x43c01580250042) (w 0x4c00b81110216 0x132c00540218016 0x2c2658020804b 0x2c01580288043))) (q (q (w 0x6440b780108053 0x186c3af86cb0302 0x44426484cf08d2 0x5c277800b0026) (w 0x138c04a40338052 0xc9201ac4c90dd2 0x197c37480c110ee 0x110c01a40378ebe)) (q (w 0x8400b800b0066 0xd626487488067 0xcc16e84c9006d 0x5c27780130216) (w 0x2c01080350052 0x1ac3ae4021800a 0x8400fc8c7003e 0x42c01583bf000a))))) (q (q (q (q (w 0xa42778013002e 0x8600584cb09ee 0x4fc021862d0e45 0x4407a852d0a8a) (w 0x126c1b1402989de 0xe041eb84e904a6 0xcc448d40298052 0x19c1e883990172)) (q (w 0xac00282990052 0x4440858103021e 0x842368013002e 0x6041f484cf004a) (w 0x1240f9845f08c6 0x8423681a50016 0x1434401800b099e 0x86010846d0016))) (q (q (w 0x94010801f03d5 0xac1df800509ee 0x13bc00980170216 0x1b7426581aa803f) (w 0x1ca400284ef0ece 0x4c088861d0056 0x5c085801f0cc2 0xaec03040218016)) (q (w 0x30412d8183062e 0x942658760804b 0x1ca4010844f09fa 0x1bac3a586610c3a) (w 0xefc00284ef003e 0x5c088810b0056 0x2e007800b0026 0x181400788050061)))) (q (q (q (w 0x2c022805900a2 0x5c00281110026 0x184c028888e8017 0x4e13f8220801f) (w 0x1a1430f82c10641 0x1439d81030222 0x111c2cc401789f6 0x48c00b81e103e6)) (q (w 0x69200fc3ef0016 0x14ec309813903b2 0xeec19a8933098a 0x13ac00282c11232) (w 0x444081800b09de 0x223c19086128043 0xfbc005800508d6 0x47c061800a804b))) (q (q (w 0x14ec19a82688053 0x47c015c00b034a 0x15dc3f084cf004a 0x40c08880210772) (w 0x86002821b09d6 0xaa012c46b1219 0xee42bb87e1099e 0x86c27582991306)) (q (w 0xfbc012811f000a 0x2482015c00b09f6 0x4040ec81cb066a 0x9408f802b032e) (w 0x13ac00580050042 0xfbc19184fb09de 0x2c200bc01f002e 0x15342b181bb0672)))))))) (q (q (q (q (q (q (q (w 0x177428d811b0126 0x1ffa00fc0390076 0x7400f81a70366 0x87410b80850106) (w 0x14b401685210a2e 0x3d4160806d0a56 0x40c08886850c3e 0x1bc43ad810f0c8a)) (q (w 0x1cec37786950e9e 0x2c25680050532 0x5c19184fb09de 0x862678952802f) (w 0x2a015c73f0015 0x3641fe40318b92 0x24cc23582ef0342 0x1414c8021023e))) (q (q (w 0xac01440338016 0x5e0198016806b 0x5c01bc1230041 0x2fc0e781c0802f) (w 0xec00086ce8077 0x214041801d003e 0x85c3e385210a2e 0x14a4295852d043a)) (q (w 0xb0403680f5005a 0x44432286850c3e 0x1d3c378810f0206 0x5c39d86ef0d2a) (w 0x13bc00584ad000a 0x4005401789f6 0x7cc0e681c0803f 0x92016c4fb0d7e)))) (q (q (q (w 0x44a014c00b0052 0x18b41aa86a3031e 0x132c0188733092e 0x1afc00580290056) (w 0x1cca014c1810146 0x252400884cb0c5a 0x151401681810052 0x2fc294852d0f8e)) (q (w 0x1c240518675007e 0x13ec27782290d7e 0xa606e8017003e 0x2c1a889331241) (w 0xee0918952805b 0x11ac28383ef0445 0xec01a87fb034e 0x3411f801d0072))) (q (q (w 0x14b428b80850106 0x16ec01f82c1054a 0x1a2c33886310c1a 0x60401686bb0e16) (w 0x37400b801f000a 0x444081800b021e 0x24fc4a9400d8052 0x3600f800d007f)) (q (w 0x206410a847f0665 0xd4405f82c10986 0x1c64342861f0d9e 0xa40818111001a) (w 0x13bc0058005003e 0x25fc333400d802e 0x2524032801100a6 0xd401f4017800a))))) (q (q (q (q (w 0x4c40c7808a8053 0x132c26680a30462 0x24fc00282990e12 0x13bc00b80290062) (w 0x19c4028860c807f 0xfc0818111005a 0x5ec342402d800a 0xfe39d81030222)) (q (w 0xb627d8005005a 0xbbc021c64907f9 0x24cc235817f0622 0xa4343800f0022) (w 0x1414c81030222 0x3e022800b095a 0x24fc023c07d0061 0x1a8c3088049831e))) (q (q (w 0x12e002805900a2 0x132432480a1050d 0x1a8c03e802502fe 0x19d4080861100a6) (w 0xfc00b800f0096 0x13bc00580050532 0x13ec0168323008a 0x3c267803e801f)) (q (w 0x37400284fb001a 0x1324021817e801b 0x2684499846b05de 0x14c008894900fa) (w 0x11400580050532 0x124008400f899e 0x404032867f00b2 0x14267800f0c32)))) (q (q (q (w 0x2524023400f89de 0x4c08087e88023 0x2334062825b0cfe 0x13344ae87250f3a) (w 0x1414c87350996 0x374277800b095a 0x4e00686c9001e 0x69c00e80390a39)) (q (w 0x60401880850106 0xc200bc1f30076 0xa400b81e103ba 0x18fc30c852d0a2e) (w 0x44402a85370046 0x1400983bf021e 0x1a3c3a1800b095a 0x1da4267800d001e))) (q (q (w 0x18c32e400d801a 0x24cc00d83350caa 0x13bc27580050042 0x3e0058229001a) (w 0x1414c811f00e5 0x132c00880138016 0x2c0008229001e 0xcc0858662801f)) (q (w 0x1c62006c00d001e 0x34007c75b009e 0x2c1a88335000a 0x106c0d083cc8023) (w 0xa644a0825108de 0x5e00584c5000a 0xf3420d84d30751 0xf5c00584c50342)))))) (q (q (q (q (q (w 0x44088810b002e 0x5c0c2800a802f 0x1a12008c52f0022 0x1ab42e7879b01fa) (w 0x2e4262806d07fe 0x34005800506a2 0x1a1200bc7690206 0xc441a3401b8206)) (q (w 0x6cc4b181890542 0x2c25680050532 0xffc14283fa803b 0x7416581870406) (w 0xa6400b801b00a2 0x1da4008800b001a 0x10bc0af4017800a 0x5400dc2e907fa))) (q (q (w 0x3bc04c82ef0006 0x209c4b187f5108e 0x12b42db80050532 0x5c30f401d8016) (w 0x4440818011003a 0x25e4008c00b0002 0x111c01a8086802f 0x4400b84cf0016)) (q (w 0x762678010802f 0xd401b81110339 0x4a010c011003a 0x844a480310996) (w 0x4e008801d006a 0x7640f0802b0061 0x5c00981f3127e 0x90435940118022)))) (q (q (q (w 0x3400880330027 0x5400c801a802f 0x2c00088330012 0x23d403d87f48013) (w 0x2425685b709a2 0x660058001002e 0x5c004807b0349 0x7ca004c00b0002)) (q (w 0x5400c87f510b2 0x68400084ad0b6e 0x1f3400580170012 0x12ac04e40098066) (w 0x6636286bb06da 0xf44db89af058d 0x343f480ff0032 0x28c00282990066))) (q (q (w 0x6601980110e76 0xc5a00dc00d00e9 0xa6438d885d019e 0x134439984d3007a) (w 0x19d4028803d0036 0x184435f87311306 0x1414c80110e6a 0x6c3ad401d8032)) (q (w 0xf401984d30043 0x6a011c00500a2 0xcc010401b89a6 0x74c2be4021807a) (w 0x96c3954025800a 0x134401287ab0ec6 0xcc00e80230042 0x8e0028051007a))))) (q (q (q (q (w 0x1c9408384d1012d 0xf400e82990042 0x6c011800500a2 0x1402880230eaa) (w 0x1a14019861f007a 0x1b3a00cc0190066 0x2c00080190066 0x5dc0a681e88033)) (q (w 0x16c0f98109035a 0x640048033031e 0x440068013003e 0x17e435640138066) (w 0x1afc30886750e36 0xf402040198e6a 0x6409a86c90cfe 0x75401382970702))) (q (q (w 0x10b446b84d702aa 0xffc1fe83df0856 0xbac07784c105de 0x63c3fa88470622) (w 0x258c24181810312 0x1414c8001002e 0x3400584ad0b6e 0x2400380030022)) (q (w 0x40430f40018026 0xe02c80530d0a 0x1e0f984d11121 0x39c13785b90255) (w 0x28c05289250d0a 0x117c00181e50e32 0x187c4a3875b07ba 0x1cac4be84c1066a)))) (q (q (q (w 0x79c13681810336 0x134400384d7108e 0x1425685b70532 0x7c36786f10586) (w 0x1e0058001073e 0x28c2bd83ad0e31 0x1d6c02e861f0a8e 0xc0c0819b0112)) (q (w 0x26e40d281f30466 0xb0c2778005089e 0x41cf87630d9e 0x66418840098016) (w 0x400584ad032a 0x1c644aa829e801b 0x3fc0518947029e 0x1fc401786850202))) (q (q (w 0x6fc2aa85570af2 0x340f981cd0006 0x1b3c00387630012 0x41cf82990de2) (w 0x1cec0058005003e 0xe000800b073e 0xb2c0c881531005 0x1e000801f0006)) (q (w 0xb2c401839f07ed 0x4005801f0006 0x1c40184009800e 0x54004810903b6) (w 0xb2c40180050532 0x1c000801f0006 0xc165819102fa 0x17a003c001003e))))))) (q (q (w 0x200c25685b702c6 0xb2c00380fb10ce 0x2c1cf801f0006 0xe00380f90002) (w 0x3bc19a8351001d 0x1bc1cf80050466 0x6640ca80310016 0x400181030296)) (q (w 0x7c11b81e8800b 0x7cc1cf81ad0216 0x2c0008003000a 0x41ea81d68003) (w 0x1800b003e 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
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
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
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
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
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
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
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
  intro h55 h62 h80 h83 h91 h92 h96 h123 h125 h128
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u95 := (R u127 (R u125 Z3256 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u89 := (R (R (R (R u91 (R Z1389 u83 83) 91) u92 92) u95 95) u123 123)
  have u75 := (R (R (R (R u91 (R Z1392 u83 83) 91) u92 92) u95 95) u123 123)
  have u73 := (R u89 (R u75 (R u65 Z446 65) 75) 89)
  have u11 := (R u75 Z512 75)
  have u81 := (R u89 (R u82 (R u65 Z864 65) 82) 89)
  have u25 := (R u89 Z1235 89)
  have good : Claims4 f s1314816 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u98 (R u65 Z1694 65) 98),Z2652,Z3896⟩,⟨(R Z374 u16 16),(R u34 Z1916 34),(R u125 (R u89 Z2956 89) 125),Z3978⟩,⟨(R u96 (R u80 Z811 80) 96),Z2093,Z3318,Z4111⟩,⟨Z1182,Z2329,Z3694,Z1182⟩⟩,⟨⟨Z194,Z1768,Z2706,Z3918⟩,⟨(R u91 (R u75 Z555 75) 91),(R Z1983 u55 55),(R u63 Z3019 63),Z4024⟩,⟨(R u82 Z909 82),Z2166,Z3434,Z4127⟩,⟨(R u91 (R u89 Z1265 89) 91),Z2375,Z3761,(R u91 (R u89 Z1265 89) 91)⟩⟩,⟨⟨Z281,(R u34 Z1810 34),Z2783,Z3937⟩,⟨Z622,Z2021,(R (R (R Z3119 u92 92) u123 123) u128 128),Z4057⟩,⟨Z1032,Z2235,Z3524,Z4144⟩,⟨(R (R Z1470 u25 25) u61 61),Z2446,Z3817,(R (R Z1470 u25 25) u61 61)⟩⟩,⟨⟨Z333,Z1872,Z2901,Z3959⟩,⟨(R Z692 u16 16),Z2054,(R u125 Z3210 125),Z4093⟩,⟨(R u82 Z1107 82),Z2271,Z3633,Z4160⟩,⟨(R u96 Z1541 96),(R u34 (R u18 Z2557 18) 34),Z3860,(R u96 Z1541 96)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81),(R u98 Z1732 98),Z2673,Z3905⟩,⟨(R u80 Z388 80),(R u98 Z1932 98),Z2969,Z3985⟩,⟨(R u96 (R u80 Z817 80) 96),(R u34 Z2122 34),Z3331,Z4115⟩,⟨(R u96 Z1210 96),Z2336,Z3718,(R u96 Z1210 96)⟩⟩,⟨⟨(R u65 Z231 65),Z1780,(R (R Z2726 u55 55) u61 61),Z3924⟩,⟨Z565,(R (R Z2005 u111 111) u119 119),(R u63 Z3030 63),Z4028⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R Z2193 u11 11),Z3462,Z4131⟩,⟨(R u18 Z1303 18),Z2380,Z3784,(R u18 Z1303 18)⟩⟩,⟨⟨Z303,(R u98 Z1826 98),Z2799,Z3943⟩,⟨Z631,Z2030,(R u127 (R u125 Z3151 125) 127),Z4061⟩,⟨Z1043,Z2242,Z3543,Z4148⟩,⟨(R u125 (R u89 Z1480 89) 125),(R Z2458 u16 16),Z3829,(R u125 (R u89 Z1480 89) 125)⟩⟩,⟨⟨Z341,Z1881,(R (R Z2909 u119 119) u128 128),Z3965⟩,⟨Z722,Z2060,(R Z3229 u128 128),Z4098⟩,⟨(R u82 Z1120 82),Z2283,Z3641,(R Z4164 u62 62)⟩,⟨Z1551,(R u98 (R u82 Z2583 82) 98),Z3868,Z1551⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u98 Z1740 98),Z2681,Z3909⟩,⟨(R (R Z429 u11 11) u25 25),(R u98 Z1943 98),Z2994,Z4011⟩,⟨(R u96 (R u80 Z823 80) 96),(R u98 Z2148 98),Z3341,Z4119⟩,⟨(R u96 Z1217 96),Z2356,Z3733,(R u96 Z1217 96)⟩⟩,⟨⟨(R u65 Z239 65),Z1792,(R Z2749 u119 119),Z3929⟩,⟨(R (R Z588 u11 11) u16 16),(R (R Z2010 u111 111) u119 119),Z3085,Z4032⟩,⟨(R u18 Z972 18),(R u75 Z2211 75),Z3467,Z4135⟩,⟨(R u89 (R u82 Z1323 82) 89),(R u63 Z2392 63),Z3794,(R u89 (R u82 Z1323 82) 89)⟩⟩,⟨⟨Z309,(R u98 Z1837 98),Z2871,Z3950⟩,⟨Z637,Z2040,(R u127 (R u125 Z3161 125) 127),Z4080⟩,⟨Z1057,Z2255,Z3589,(R Z4152 u62 62)⟩,⟨Z1508,(R u80 Z2474 80),Z3833,Z1508⟩⟩,⟨⟨Z345,Z1892,Z2926,Z3970⟩,⟨(R (R Z747 u11 11) u16 16),Z2064,(R u63 Z3243 63),(R Z4102 u62 62)⟩,⟨(R Z1153 u55 55),(R Z2299 u61 61),Z3677,(R Z1153 u55 55)⟩,⟨(R u96 (R u80 Z1646 80) 96),(R Z2615 u55 55),Z3882,(R u96 (R u80 Z1646 80) 96)⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z1752,Z2692,Z3914⟩,⟨(R (R Z509 u66 66) u73 73),Z1958,Z3007,Z4020⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z2157 98),Z3399,(R Z4123 u62 62)⟩,⟨(R u96 Z1226 96),Z2367,Z3756,(R u96 Z1226 96)⟩⟩,⟨⟨Z261,Z1799,Z2769,Z3933⟩,⟨Z618,Z2016,Z3095,Z4053⟩,⟨(R u82 Z1009 82),Z2227,Z3495,Z4139⟩,⟨(R (R Z1415 u27 27) u32 32),(R u63 Z2399 63),Z3803,(R (R Z1415 u27 27) u32 32)⟩⟩,⟨⟨Z320,Z1860,(R Z2883 u55 55),Z3955⟩,⟨(R Z665 u73 73),Z2046,(R u127 (R u125 Z3165 125) 127),Z4085⟩,⟨(R Z1074 u81 81),Z2265,Z3596,Z4156⟩,⟨(R u96 Z1530 96),Z2488,Z3842,(R u96 Z1530 96)⟩⟩,⟨⟨Z350,Z1905,(R (R Z2938 u25 25) u61 61),Z3974⟩,⟨(R u80 (R u75 Z755 75) 80),Z2077,(R u63 Z3270 63),Z4107⟩,⟨(R (R (R Z1177 u83 83) u95 95) u119 119),(R u125 Z2308 125),Z3684,(R (R (R Z1177 u83 83) u95 95) u119 119)⟩,⟨(R u34 (R u1 Z1668 1) 34),(R (R (R Z2642 u83 83) u119 119) u123 123),Z3886,(R u34 (R u1 Z1668 1) 34)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u98 (R u65 Z1695 65) 98),Z2654,Z3897⟩,⟨(R Z377 u16 16),(R u34 Z1917 34),(R u125 (R u89 Z2957 89) 125),Z3979⟩,⟨(R u96 (R u80 Z813 80) 96),(R Z2115 u73 73),Z3325,Z4112⟩,⟨Z1185,Z2330,Z3697,Z1185⟩⟩,⟨⟨(R u1 Z205 1),Z1770,(R (R Z2721 u55 55) u61 61),Z3919⟩,⟨(R u91 (R u75 Z557 75) 91),(R Z1984 u55 55),(R u63 Z3023 63),Z4025⟩,⟨(R u82 Z910 82),Z2170,Z3439,Z4128⟩,⟨(R u91 (R u89 Z1274 89) 91),Z2376,Z3762,(R u91 (R u89 Z1274 89) 91)⟩⟩,⟨⟨(R Z299 u66 66),(R u34 Z1811 34),Z2793,Z3938⟩,⟨Z624,Z2025,(R (R (R Z3120 u92 92) u123 123) u128 128),Z4058⟩,⟨Z1037,Z2236,Z3538,Z4145⟩,⟨(R Z1471 u61 61),Z2449,Z3823,(R Z1471 u61 61)⟩⟩,⟨⟨Z334,Z1874,Z2904,(R Z3960 u62 62)⟩,⟨(R Z693 u16 16),Z2056,(R u125 Z3211 125),Z4094⟩,⟨(R u82 Z1113 82),Z2273,Z3635,(R Z4161 u62 62)⟩,⟨(R u96 Z1542 96),(R u34 (R u18 Z2560 18) 34),Z3861,(R u96 Z1542 96)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u98 Z1735 98),Z2678,Z3906⟩,⟨(R u80 Z399 80),(R u98 Z1936 98),(R Z2990 u62 62),Z3995⟩,⟨(R u96 (R u80 Z819 80) 96),(R u34 Z2125 34),Z3335,Z4116⟩,⟨Z1212,Z2338,Z3719,Z1212⟩⟩,⟨⟨(R u65 Z232 65),Z1789,(R u125 Z2731 125),Z3926⟩,⟨Z585,(R Z2006 u111 111),(R u63 Z3035 63),Z4029⟩,⟨Z924,(R Z2195 u11 11),Z3463,(R Z4132 u62 62)⟩,⟨(R Z1311 u25 25),(R u63 Z2385 63),Z3787,(R Z1311 u25 25)⟩⟩,⟨⟨Z305,(R u98 Z1827 98),Z2802,Z3945⟩,⟨Z632,Z2031,(R u127 (R u125 Z3152 125) 127),Z4062⟩,⟨Z1044,Z2250,Z3564,Z4149⟩,⟨(R u125 (R u89 Z1491 89) 125),(R Z2459 u16 16),Z3830,(R u125 (R u89 Z1491 89) 125)⟩⟩,⟨⟨Z342,Z1882,(R (R Z2910 u119 119) u128 128),Z3967⟩,⟨Z724,Z2061,(R u63 Z3233 63),Z4099⟩,⟨Z1126,Z2285,Z3644,Z4165⟩,⟨(R u63 Z1568 63),(R u98 (R u82 Z2586 82) 98),Z3875,(R u63 Z1568 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u98 (R Z1745 u66 66) 98),Z2682,Z3911⟩,⟨Z460,(R u98 Z1948 98),Z2995,Z4013⟩,⟨(R u80 Z825 80),(R u98 Z2151 98),Z3363,Z4120⟩,⟨(R u96 Z1222 96),Z2357,Z3735,(R u96 Z1222 96)⟩⟩,⟨⟨Z244,Z1794,Z2753,Z3930⟩,⟨(R (R Z590 u11 11) u16 16),Z2011,Z3092,(R Z4033 u62 62)⟩,⟨(R u18 Z974 18),(R (R Z2217 u111 111) u123 123),Z3488,Z4136⟩,⟨(R u82 Z1332 82),(R u63 Z2394 63),Z3795,(R u82 Z1332 82)⟩⟩,⟨⟨Z310,(R u98 Z1839 98),Z2873,Z3951⟩,⟨Z652,Z2042,(R u127 (R u125 Z3162 125) 127),Z4082⟩,⟨Z1063,Z2257,Z3591,Z4153⟩,⟨(R u96 Z1527 96),(R u80 Z2476 80),Z3835,(R u96 Z1527 96)⟩⟩,⟨⟨Z346,Z1893,(R Z2933 u61 61),Z3971⟩,⟨(R Z748 u16 16),Z2065,(R u63 Z3246 63),Z4103⟩,⟨(R Z1154 u55 55),(R Z2300 u61 61),Z3680,(R Z1154 u55 55)⟩,⟨(R (R u96 (R (R Z1654 u92 92) u95 95) 96) u128 128),(R Z2616 u55 55),Z3883,(R (R u96 (R (R Z1654 u92 92) u95 95) 96) u128 128)⟩⟩⟩,⟨⟨⟨Z146,Z1763,Z2696,Z3915⟩,⟨(R u91 (R u75 Z544 75) 91),Z1959,Z3010,Z4021⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z2158 98),Z3403,Z4124⟩,⟨(R u96 Z1228 96),Z2369,Z3758,(R u96 Z1228 96)⟩⟩,⟨⟨Z262,(R u34 Z1800 34),(R Z2779 u62 62),Z3934⟩,⟨Z619,Z2018,Z3096,Z4054⟩,⟨Z1023,Z2229,Z3496,(R Z4140 u62 62)⟩,⟨(R (R Z1416 u27 27) u32 32),(R u63 Z2401 63),Z3806,(R (R Z1416 u27 27) u32 32)⟩⟩,⟨⟨Z329,Z1866,(R Z2884 u55 55),Z3956⟩,⟨(R Z667 u73 73),Z2047,(R u127 (R u125 Z3166 125) 127),Z4086⟩,⟨(R u18 Z1083 18),Z2266,Z3613,(R Z4157 u62 62)⟩,⟨(R u96 Z1538 96),Z2499,Z3848,(R u96 Z1538 96)⟩⟩,⟨⟨Z351,(R u34 Z1906 34),(R u125 Z2944 125),Z3975⟩,⟨(R u96 (R u80 Z806 80) 96),Z2083,(R u63 Z3272 63),Z4108⟩,⟨(R (R Z1179 u95 95) u119 119),Z2309,Z3686,(R (R Z1179 u95 95) u119 119)⟩,⟨(R u34 (R u1 Z1669 1) 34),(R (R (R Z2645 u83 83) u119 119) u123 123),Z3890,(R u34 (R u1 Z1669 1) 34)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u34 (R Z1729 u2 2) 34),Z2670,Z3900⟩,⟨(R Z378 u16 16),(R u34 Z1922 34),Z2965,(R Z3980 u62 62)⟩,⟨(R u80 Z814 80),Z2117,Z3327,(R Z4113 u62 62)⟩,⟨Z1188,Z2331,Z3703,Z1188⟩⟩,⟨⟨Z218,Z1777,(R (R Z2722 u55 55) u61 61),Z3920⟩,⟨(R u91 (R u75 Z558 75) 91),Z1985,(R u63 Z3024 63),Z4026⟩,⟨(R u82 Z912 82),Z2173,Z3452,Z4129⟩,⟨(R u89 (R (R Z1286 u73 73) u81 81) 89),Z2378,Z3763,(R u89 (R (R Z1286 u73 73) u81 81) 89)⟩⟩,⟨⟨Z300,(R u34 Z1812 34),Z2794,(R Z3939 u62 62)⟩,⟨Z628,Z2027,(R (R (R Z3122 u92 92) u123 123) u128 128),Z4059⟩,⟨Z1038,Z2240,Z3540,Z4146⟩,⟨(R (R Z1473 u25 25) u61 61),Z2456,Z3826,(R (R Z1473 u25 25) u61 61)⟩⟩,⟨⟨Z335,Z1877,(R (R Z2906 u119 119) u128 128),Z3961⟩,⟨(R u80 Z700 80),Z2057,(R u125 Z3212 125),Z4095⟩,⟨(R u82 Z1114 82),Z2276,Z3637,Z4162⟩,⟨Z1545,(R u34 (R u18 Z2561 18) 34),Z3864,Z1545⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u98 Z1736 98),Z2679,Z3907⟩,⟨(R u1 Z415 1),(R u98 Z1937 98),(R Z2991 u62 62),Z3999⟩,⟨(R u96 (R u80 Z820 80) 96),(R u34 Z2132 34),Z3337,Z4117⟩,⟨(R u96 Z1213 96),Z2342,Z3721,(R u96 Z1213 96)⟩⟩,⟨⟨(R u65 Z233 65),Z1790,(R u125 Z2743 125),Z3927⟩,⟨(R (R Z586 u11 11) u16 16),(R (R Z2008 u111 111) u119 119),Z3071,Z4030⟩,⟨Z936,(R Z2196 u11 11),Z3464,Z4133⟩,⟨(R u89 (R u82 Z1319 82) 89),(R u63 Z2388 63),Z3789,(R u89 (R u82 Z1319 82) 89)⟩⟩,⟨⟨Z307,(R u98 Z1828 98),Z2804,Z3948⟩,⟨Z633,Z2032,(R u127 (R u125 Z3153 125) 127),Z4063⟩,⟨Z1052,Z2252,Z3582,Z4150⟩,⟨Z1500,(R Z2460 u16 16),Z3831,Z1500⟩⟩,⟨⟨Z343,Z1887,Z2912,Z3968⟩,⟨(R (R Z745 u11 11) u16 16),Z2062,(R u63 Z3235 63),Z4100⟩,⟨Z1129,Z2294,Z3651,(R Z4166 u62 62)⟩,⟨(R u63 Z1569 63),(R u98 (R u82 Z2587 82) 98),Z3880,(R u63 Z1569 63)⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z1746,Z2690,Z3912⟩,⟨Z471,(R u98 Z1949 98),Z3003,(R Z4015 u62 62)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z2152 98),Z3366,Z4121⟩,⟨(R u96 Z1223 96),Z2358,Z3739,(R u96 Z1223 96)⟩⟩,⟨⟨Z247,Z1795,Z2756,Z3931⟩,⟨(R u80 (R u75 Z598 75) 80),Z2013,Z3093,Z4051⟩,⟨(R u18 Z983 18),Z2223,Z3489,Z4137⟩,⟨Z1410,(R u63 Z2396 63),Z3799,Z1410⟩⟩,⟨⟨Z314,Z1852,(R Z2880 u55 55),Z3952⟩,⟨Z653,Z2043,(R u127 (R u125 Z3163 125) 127),Z4083⟩,⟨Z1065,Z2259,Z3594,Z4154⟩,⟨(R u96 Z1528 96),(R u80 Z2479 80),Z3837,(R u96 Z1528 96)⟩⟩,⟨⟨Z347,Z1894,(R (R Z2934 u25 25) u61 61),Z3972⟩,⟨(R (R Z749 u11 11) u16 16),Z2070,(R u63 (R (R Z3247 u55 55) u61 61) 63),Z4104⟩,⟨Z1158,(R Z2302 u61 61),Z3682,Z1158⟩,⟨(R u34 (R u1 Z1663 1) 34),(R Z2620 u55 55),Z3884,(R u34 (R u1 Z1663 1) 34)⟩⟩⟩,⟨⟨⟨Z158,Z1764,Z2697,Z3916⟩,⟨(R u75 Z545 75),(R Z1979 u55 55),Z3015,Z4022⟩,⟨(R u82 Z906 82),(R u98 Z2160 98),Z3408,Z4125⟩,⟨Z1231,Z2371,Z3759,Z1231⟩⟩,⟨⟨Z263,(R u34 Z1801 34),Z2781,Z3935⟩,⟨Z620,Z2019,Z3111,Z4055⟩,⟨Z1025,Z2230,Z3500,Z4142⟩,⟨Z1447,(R u63 Z2402 63),Z3813,Z1447⟩⟩,⟨⟨Z330,Z1867,Z2897,Z3957⟩,⟨Z671,Z2051,(R u125 Z3175 125),Z4090⟩,⟨(R u18 Z1094 18),Z2268,Z3620,Z4158⟩,⟨(R u96 Z1539 96),(R Z2538 u81 81),Z3854,(R u96 Z1539 96)⟩⟩,⟨⟨Z353,(R u34 Z1910 34),(R u125 (R u89 Z2945 89) 125),Z3976⟩,⟨(R u80 Z808 80),Z2088,(R (R Z3290 u32 32) u62 62),Z4109⟩,⟨(R (R (R Z1180 u83 83) u95 95) u119 119),(R u125 Z2310 125),Z3688,(R (R (R Z1180 u83 83) u95 95) u119 119)⟩,⟨(R u98 (R u65 Z1689 65) 98),(R (R (R Z2646 u83 83) u119 119) u123 123),Z3891,(R u98 (R u65 Z1689 65) 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R u98 Z1731 98),Z2671,Z3902⟩,⟨(R u80 Z387 80),Z1929,Z2968,Z3981⟩,⟨(R u96 (R u80 Z815 80) 96),(R u34 Z2119 34),Z3328,Z4114⟩,⟨Z1192,Z2333,Z3716,Z1192⟩⟩,⟨⟨(R u65 Z221 65),Z1779,(R (R Z2724 u55 55) u61 61),Z3922⟩,⟨(R u75 (R Z560 u73 73) 75),Z1991,(R u63 Z3029 63),Z4027⟩,⟨(R u82 Z914 82),Z2191,Z3460,Z4130⟩,⟨Z1288,Z2379,Z3764,Z1288⟩⟩,⟨⟨Z302,(R u34 Z1813 34),Z2795,Z3940⟩,⟨Z630,Z2028,(R (R Z3123 u92 92) u128 128),Z4060⟩,⟨Z1039,Z2241,Z3542,Z4147⟩,⟨(R u89 Z1478 89),(R Z2457 u16 16),Z3828,(R u89 Z1478 89)⟩⟩,⟨⟨Z340,Z1880,(R (R Z2907 u119 119) u128 128),Z3963⟩,⟨(R u80 Z711 80),Z2059,Z3223,Z4096⟩,⟨(R u82 Z1115 82),Z2281,Z3639,Z4163⟩,⟨Z1546,(R u98 (R u82 Z2577 82) 98),Z3866,Z1546⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u98 Z1739 98),Z2680,Z3908⟩,⟨(R u1 Z424 1),(R u98 Z1942 98),Z2992,Z4009⟩,⟨(R u96 (R u80 Z822 80) 96),(R u34 Z2134 34),Z3339,Z4118⟩,⟨(R u96 Z1216 96),Z2344,Z3722,(R u96 Z1216 96)⟩⟩,⟨⟨(R u65 Z237 65),Z1791,(R u125 Z2744 125),Z3928⟩,⟨(R (R Z587 u11 11) u16 16),(R (R Z2009 u111 111) u119 119),Z3084,Z4031⟩,⟨(R Z938 u27 27),(R u75 Z2205 75),Z3465,Z4134⟩,⟨(R u89 (R u82 Z1322 82) 89),(R u63 Z2390 63),Z3792,(R u89 (R u82 Z1322 82) 89)⟩⟩,⟨⟨Z308,(R u98 Z1836 98),Z2859,Z3949⟩,⟨Z634,Z2039,(R u127 (R u125 Z3154 125) 127),(R Z4064 u62 62)⟩,⟨Z1053,Z2254,Z3587,(R Z4151 u62 62)⟩,⟨Z1506,Z2472,Z3832,Z1506⟩⟩,⟨⟨Z344,Z1888,Z2920,Z3969⟩,⟨(R (R Z746 u11 11) u16 16),Z2063,(R u63 Z3236 63),(R Z4101 u62 62)⟩,⟨(R Z1151 u55 55),(R Z2297 u61 61),Z3668,(R Z4167 u62 62)⟩,⟨(R u63 Z1573 63),Z2594,Z3881,(R u63 Z1573 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1751,Z2691,Z3913⟩,⟨Z472,Z1955,Z3004,Z4018⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z2154 98),Z3395,Z4122⟩,⟨(R u96 Z1225 96),Z2359,Z3741,(R u96 Z1225 96)⟩⟩,⟨⟨Z249,Z1796,Z2757,Z3932⟩,⟨(R u80 Z604 80),Z2015,Z3094,Z4052⟩,⟨(R u18 Z985 18),Z2224,Z3493,Z4138⟩,⟨Z1414,(R u63 Z2398 63),Z3801,Z1414⟩⟩,⟨⟨Z317,Z1854,(R Z2881 u55 55),Z3954⟩,⟨Z658,Z2045,(R u127 (R u125 Z3164 125) 127),Z4084⟩,⟨(R Z1071 u81 81),Z2261,Z3595,Z4155⟩,⟨(R u96 Z1529 96),(R (R Z2482 u111 111) u128 128),Z3840,(R u96 Z1529 96)⟩⟩,⟨⟨Z348,Z1903,(R (R Z2935 u25 25) u61 61),Z3973⟩,⟨(R u80 (R u75 Z751 75) 80),Z2076,(R u63 Z3269 63),Z4105⟩,⟨(R (R Z1176 u83 83) u95 95),Z2307,Z3683,(R (R Z1176 u83 83) u95 95)⟩,⟨(R u34 (R u1 Z1666 1) 34),(R (R Z2641 u119 119) u123 123),Z3885,(R u34 (R u1 Z1666 1) 34)⟩⟩⟩,⟨⟨⟨Z159,Z1765,Z2699,(R Z3917 u62 62)⟩,⟨(R u91 (R u75 Z548 75) 91),(R Z1982 u55 55),Z3016,Z4023⟩,⟨(R u82 Z907 82),(R u98 Z2163 98),Z3432,Z4126⟩,⟨(R u91 (R u89 Z1262 89) 91),Z2374,Z3760,(R u91 (R u89 Z1262 89) 91)⟩⟩,⟨⟨Z277,(R u34 Z1803 34),Z2782,Z3936⟩,⟨Z621,Z2020,(R (R Z3118 u123 123) u128 128),Z4056⟩,⟨Z1027,Z2233,Z3505,Z4143⟩,⟨(R (R Z1469 u25 25) u61 61),Z2435,Z3816,(R (R Z1469 u25 25) u61 61)⟩⟩,⟨⟨Z332,Z1868,Z2898,Z3958⟩,⟨Z691,Z2053,(R u125 Z3208 125),Z4092⟩,⟨(R u82 Z1103 82),Z2269,Z3632,Z4159⟩,⟨(R u96 Z1540 96),(R Z2539 u81 81),Z3858,(R u96 Z1540 96)⟩⟩,⟨⟨Z366,(R u34 Z1911 34),(R u89 Z2948 89),Z3977⟩,⟨(R u96 (R u80 Z809 80) 96),Z2091,Z3317,Z4110⟩,⟨(R (R (R Z1181 u83 83) u95 95) u119 119),(R Z2324 u111 111),Z3690,(R (R (R Z1181 u83 83) u95 95) u119 119)⟩,⟨(R u98 (R u65 Z1692 65) 98),Z2647,Z3895,(R u98 (R u65 Z1692 65) 98)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
