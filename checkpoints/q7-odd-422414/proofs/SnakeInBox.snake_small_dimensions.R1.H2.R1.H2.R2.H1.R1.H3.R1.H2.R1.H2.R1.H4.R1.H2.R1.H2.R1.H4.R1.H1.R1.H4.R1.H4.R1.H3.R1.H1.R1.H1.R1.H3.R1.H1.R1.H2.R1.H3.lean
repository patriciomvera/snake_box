import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s2573322 : Store4 := (node (node (node (node (node (lf 1161964990027087878) (lf 62125695688721) (lf 121510733455517) (lf 133052584837166)) (node (lf 99516339658901) (lf 4501284810151336230954) (lf 130307900334283) (lf 14630715482)) (node (lf 121506572230797) (lf 14564270279) (lf 563017031416119388) (lf 121506572230797)) (node (lf 88859811084653856798556166) (lf 16309199059) (lf 86871619387416) (lf 88859811084653856798556166))) (node (node (lf 112161729937549) (lf 12550840499) (lf 53332690018385) (lf 12482797626)) (node (lf 14429708439) (lf 68723570810909) (lf 7449960551) (lf 128658296356966)) (node (lf 3468267126078467915790) (lf 119860593524939) (lf 3350935) (lf 3468267126078467915790)) (node (lf 11879653513) (lf 1761367) (lf 86871887822876) (lf 11879653513))) (node (node (lf 113260302041231) (lf 16443154581) (lf 860261) (lf 786499)) (node (lf 7969714099905612644488) (lf 1548473) (lf 549502933931802674) (lf 7969714099905612644488)) (node (lf 53328528793625) (lf 61028331806791) (lf 3293509) (lf 53328528793625)) (node (lf 128655344107691) (lf 66526426882073) (lf 95668115193886) (lf 128655344107691))) (node (node (lf 7674638256168252833928) (lf 100617260679318) (lf 127558852821158) (lf 119861129461846)) (node (lf 12550643867) (lf 1876169) (lf 66528238960728) (lf 12550643867)) (node (lf 725166411895472272) (lf 53331750412305) (lf 86871082516496) (lf 725166411895472272)) (node (lf 61026049777679) (lf 121510733373595) (lf 14362001443) (lf 61026049777679)))) (node (node (node (lf 92919001391241) (lf 11879702697) (lf 121510666272924) (lf 12214362166)) (node (lf 47830836387863) (lf 103916399648939) (lf 129758144512170) (lf 15704342624)) (node (lf 121508719730829) (lf 15638077641) (lf 1007727) (lf 121508719730829)) (node (lf 127005875364007) (lf 16309248211) (lf 10201096216) (lf 127005875364007))) (node (node (lf 25840603766799) (lf 133603213631667) (lf 436900846807679008) (lf 12483035194)) (node (lf 2066179465188917542920) (lf 12685107357) (lf 7449927727) (lf 15436054630)) (node (lf 87421577519247) (lf 14027432139) (lf 3178789) (lf 87421577519247)) (node (lf 15637749897) (lf 423386749323493398) (lf 10469531676) (lf 15637749897))) (node (node (lf 79724190736521) (lf 279253966913945638) (lf 1941733) (lf 983107)) (node (lf 7969822190145161560200) (lf 12416589985) (lf 134156727763122) (lf 7969822190145161560200)) (node (lf 53328528777233) (lf 4058707078566841466894) (lf 3318163) (lf 53328528777233)) (node (lf 7315365933) (lf 119311441764505) (lf 113260301500446) (lf 7315365933))) (node (node (lf 1728661) (lf 66524279136281) (lf 127008761233574) (lf 126458199326806)) (node (lf 14698143899) (lf 125358554317000) (lf 8389615731) (lf 14698143899)) (node (lf 811043) (lf 101553901283135817486237712) (lf 113259361976336) (lf 811043)) (node (lf 4058562945234340462606) (lf 120960977617050) (lf 100067235512366) (lf 4058562945234340462606)))) (node (node (node (lf 109962438312073) (lf 11879653521) (lf 6510338127) (lf 12214599734)) (node (lf 47832447049751) (lf 846779546229620890) (lf 68727060930667) (lf 1015904)) (node (lf 8117414157133615939724) (lf 15638012041) (lf 909375) (lf 8117414157133615939724)) (node (lf 126456052433063) (lf 14832804051) (lf 10201333784) (lf 126456052433063))) (node (node (lf 25840603750407) (lf 1482805) (lf 106993846205060452603936802) (lf 128655343566906)) (node (lf 84122774184073) (lf 12684992669) (lf 508967238281003056) (lf 15704490090)) (node (lf 87971601793166) (lf 14832771277) (lf 3326251) (lf 87971601793166)) (node (lf 90068884478223274941366282) (lf 118761685926086) (lf 10469769244) (lf 90068884478223274941366282))) (node (node (lf 97316510998665) (lf 101717107957927) (lf 61029808136231) (lf 13825212494)) (node (lf 50029725442059) (lf 103366442483872) (lf 68727597867123) (lf 50029725442059)) (node (lf 10805829789) (lf 114363102478534) (lf 3309933) (lf 10805829789)) (node (lf 15906218155) (lf 119311240331416) (lf 15369224222) (lf 15906218155))) (node (node (lf 1466523) (lf 12416639145) (lf 66528037642281) (lf 14362280022)) (node (lf 33537319477275) (lf 127007486189767) (lf 8255332459) (lf 33537319477275)) (node (lf 1482921) (lf 114912656949392) (lf 15369109520) (lf 1482921)) (node (lf 96218744414351) (lf 53332555817045) (lf 117659421818926) (lf 96218744414351)))) (node (node (node (lf 42333143965709) (lf 11289920815357093109794) (lf 6376087583) (lf 12214730806)) (node (lf 100615985504407) (lf 102816283967642) (lf 7584211051) (lf 1876080)) (node (lf 18144022454287) (lf 120410416455883) (lf 3187075) (lf 18144022454287)) (node (lf 12416524455) (lf 16443482325) (lf 10201464856) (lf 12416524455))) (node (node (lf 113810124972175) (lf 16443154611) (lf 128658297356515) (lf 12483264570)) (node (lf 101715094446217) (lf 4228341791) (lf 67627817787443) (lf 16241328242)) (node (lf 18144022470681) (lf 14832738445) (lf 3350935) (lf 18144022470681)) (node (lf 129205167038635) (lf 118211594469526) (lf 10469900316) (lf 129205167038635))) (node (node (lf 6493974569610265067656) (lf 828762948696850582) (lf 495452590436827174) (lf 13825343566)) (node (lf 50031738740763) (lf 811075) (lf 134706483601589) (lf 50031738740763)) (node (lf 88521223381137) (lf 1712209) (lf 3187075) (lf 88521223381137)) (node (lf 15906349229) (lf 4501428942933745877018) (lf 133051511095326) (lf 15906349229))) (node (node (lf 1220629) (lf 12416524441) (lf 4501501009324950700106) (lf 126458467762266)) (node (lf 121506840682651) (lf 126457663258823) (lf 8255266875) (lf 121506840682651)) (node (lf 1876149) (lf 133605092925651) (lf 133050571571216) (lf 1876149)) (node (lf 96218677297294) (lf 68725718605853) (lf 15369355310) (lf 96218677297294))))) (node (node (node (node (lf 2617319431) (lf 62125695639569) (lf 121510733389981) (lf 11677925422)) (node (lf 117108525703317) (lf 4501284810151336230938) (lf 130307900137643) (lf 14630748250)) (node (lf 121508719730843) (lf 15638012103) (lf 563017031416119356) (lf 121508719730843)) (node (lf 100617059377319) (lf 133605361377491) (lf 95667712540696) (lf 100617059377319))) (node (node (lf 112161730035853) (lf 133603213615283) (lf 436900847076180048) (lf 113262180548666)) (node (lf 14429905047) (lf 68723570745373) (lf 7449960527) (lf 15435956326)) (node (lf 88521357615255) (lf 128656686547147) (lf 3178773) (lf 88521357615255)) (node (lf 15637815465) (lf 52232641470487) (lf 95667980976156) (lf 15637815465))) (node (node (lf 113261375783055) (lf 9002857885867424759956) (lf 958565) (lf 15435874371)) (node (lf 7969822190145161576596) (lf 12685025441) (lf 549502383035138098) (lf 7969822190145161576596)) (node (lf 53328528793617) (lf 61028331806735) (lf 3342661) (lf 53328528793617)) (node (lf 1417261) (lf 66526963769429) (lf 100066161770526) (lf 1417261))) (node (node (lf 1237141) (lf 1515577) (lf 1044962122311188646) (lf 14362083414)) (node (lf 14698127515) (lf 1745101) (lf 66528238960696) (lf 14698127515)) (node (lf 319523) (lf 62127843434513) (lf 95667175669776) (lf 319523)) (node (lf 4058562945784431853606) (lf 120410684874907) (lf 786467) (lf 4058562945784431853606)))) (node (node (node (lf 110511187435657) (lf 97318524493969) (lf 121510263619740) (lf 113261912113206)) (node (lf 30238247673863) (lf 103916399648923) (lf 129758144315562) (lf 917600)) (node (lf 6936696433977169445004) (lf 14027399305) (lf 1007711) (lf 6936696433977169445004)) (node (lf 100067236446375) (lf 1744981) (lf 113259898847256) (lf 100067236446375))) (node (node (lf 43432789811215) (lf 16308953267) (lf 436899747296051232) (lf 12483076154)) (node (lf 3246771085906328846344) (lf 103916399665309) (lf 7449731119) (lf 15704391786)) (node (lf 720663361889681550) (lf 14832738507) (lf 3326245) (lf 720663361889681550)) (node (lf 8560118009301034123400) (lf 423386199232135190) (lf 113260167282716) (lf 8560118009301034123400))) (node (node (lf 97316511015053) (lf 279253966913945622) (lf 2007269) (lf 1015875)) (node (lf 1269787) (lf 1515697) (lf 1099011914909499570) (lf 1269787)) (node (lf 53328528744465) (lf 4058707078016750108686) (lf 3162467) (lf 53328528744465)) (node (lf 11879686315) (lf 119311441666201) (lf 117658348077086) (lf 11879686315))) (node (node (lf 1269911) (lf 66524279119897) (lf 1908841) (lf 128657222615126)) (node (lf 120409073901723) (lf 1630279) (lf 8389615723) (lf 120409073901723)) (node (lf 434221) (lf 114912858316945) (lf 117657408552976) (lf 434221)) (node (lf 97318524510375) (lf 120960977551514) (lf 102266258800686) (lf 97318524510375)))) (node (node (node (lf 2885787659) (lf 797232803100295312) (lf 6510338079) (lf 15369420854)) (node (lf 10671562903) (lf 103366643826858) (lf 110016382146554406048989228) (lf 15436914790)) (node (lf 8117414155484147122316) (lf 1663051) (lf 778303) (lf 8117414155484147122316)) (node (lf 3825541159) (lf 16443416787) (lf 15369175064) (lf 3825541159))) (node (node (lf 43432789794823) (lf 7852171315) (lf 106994141352965631956762658) (lf 12483166266)) (node (lf 101715094462613) (lf 851282596235411612) (lf 508967238280806448) (lf 16241279088)) (node (lf 87971601760398) (lf 15906513101) (lf 3162419) (lf 87971601760398)) (node (lf 90068884532266470469812234) (lf 972895731106496662) (lf 15369207836) (lf 90068884532266470469812234))) (node (node (lf 114910844559501) (lf 101717107957911) (lf 495453140528414790) (lf 15369617486)) (node (lf 50031738724379) (lf 581699) (lf 68727597867093) (lf 50031738724379)) (node (lf 88521357598865) (lf 114363102478478) (lf 3285391) (lf 88521357598865)) (node (lf 12685025453) (lf 1794139) (lf 126454441230366) (lf 12685025453))) (node (node (lf 1728667) (lf 12416639129) (lf 128108541542600) (lf 14362312790)) (node (lf 33537051025429) (lf 127008023060679) (lf 8255332443) (lf 33537051025429)) (node (lf 1876137) (lf 1728595) (lf 126453501706256) (lf 1876137)) (node (lf 96768768688294) (lf 53332555817037) (lf 119858445107246) (lf 96768768688294)))) (node (node (node (lf 95118293082253) (lf 102816619602099) (lf 6376054863) (lf 133053121708086)) (node (lf 118208171548823) (lf 1548349) (lf 7584211047) (lf 16242221170)) (node (lf 3468267126628559306774) (lf 129206509478091) (lf 3195139) (lf 3468267126628559306774)) (node (lf 11342766217) (lf 14832803989) (lf 133051108442136) (lf 11342766217))) (node (node (lf 113811198713999) (lf 12685090997) (lf 133056343867619) (lf 13825065027)) (node (lf 119309428007061) (lf 4228309039) (lf 64329148424243) (lf 16241361010)) (node (lf 18144022470673) (lf 15906480269) (lf 3178821) (lf 18144022470673)) (node (lf 129205167055019) (lf 1777753) (lf 133051376877596) (lf 129205167055019))) (node (node (lf 7674566190327676371080) (lf 101167352135846) (lf 128108608643271) (lf 133054732320846)) (node (lf 10671595675) (lf 11953940565911115726914) (lf 134706416615636) (lf 10671595675)) (node (lf 10805813401) (lf 53331750412365) (lf 3219847) (lf 10805813401)) (node (lf 15906218125) (lf 4501428942933745811482) (lf 10604183582) (lf 15906218125))) (node (node (lf 1243039680132513813) (lf 833265998702641304) (lf 4501501009324950700074) (lf 128657491050586)) (node (lf 86322065875085) (lf 126458200129735) (lf 8255135803) (lf 86322065875085)) (node (lf 125356406571176) (lf 14430150867) (lf 9664659472) (lf 125356406571176)) (node (lf 1450033) (lf 68725987057749) (lf 126455514972206) (lf 1450033))))) (node (node (node (node (lf 2617368583) (lf 11879702701) (lf 121510666338508) (lf 11677958190)) (node (lf 1237015) (lf 4501284810151336165402) (lf 129207851638955) (lf 1876064)) (node (lf 103914386137229) (lf 13490512009) (lf 563017031415988284) (lf 103914386137229)) (node (lf 127005338443943) (lf 14698602707) (lf 100065759117336) (lf 127005338443943))) (node (node (lf 1171471) (lf 16308936883) (lf 436900847076180000) (lf 117660227125306)) (node (lf 118209782210711) (lf 12685107381) (lf 7449960495) (lf 133056342933606)) (node (lf 88521357615247) (lf 128657491853515) (lf 3277077) (lf 88521357615247)) (node (lf 12416524425) (lf 423386749323591750) (lf 100066027552796) (lf 12416524425))) (node (node (lf 113261375897743) (lf 1499191) (lf 1876195) (lf 15704342595)) (node (lf 7969822186296669536392) (lf 1548465) (lf 134156727894226) (lf 7969822186296669536392)) (node (lf 18143888220177) (lf 4058707078566841499718) (lf 3342667) (lf 18143888220177)) (node (lf 4094009387) (lf 66526963769417) (lf 102265185058846) (lf 4094009387))) (node (node (lf 1269909) (lf 66524279136309) (lf 1044962122311188646) (lf 14362124374)) (node (lf 120409073885339) (lf 1876173) (lf 66528238829624) (lf 120409073885339)) (node (lf 352291) (lf 53331750363153) (lf 100065222246416) (lf 352291)) (node (lf 4058562945784431853582) (lf 120960977617098) (lf 15704342563) (lf 4058562945784431853582)))) (node (node (node (lf 110512261243017) (lf 11879702673) (lf 6510338139) (lf 117659958689846)) (node (lf 47832447000599) (lf 103916399583387) (lf 129207784521898) (lf 16241279072)) (node (lf 8117288054694580748428) (lf 15638143177) (lf 1007679) (lf 8117288054694580748428)) (node (lf 126455515512999) (lf 7852433429) (lf 117657945423896) (lf 126455515512999))) (node (node (lf 43433863553039) (lf 16308986035) (lf 1859683) (lf 15369453626)) (node (lf 3246879176145877778452) (lf 103916399599773) (lf 62129856946257) (lf 133056611369066)) (node (lf 720663361889681550) (lf 15906480331) (lf 3211559) (lf 720663361889681550)) (node (lf 1400875) (lf 119311441748167) (lf 117658213859356) (lf 1400875))) (node (node (lf 97316511015049) (lf 279253966913847318) (lf 1892455) (lf 117661569302606)) (node (lf 32437673631771) (lf 1515681) (lf 133605831098546) (lf 32437673631771)) (node (lf 88521357631641) (lf 114912858300615) (lf 3309923) (lf 88521357631641)) (node (lf 12684992683) (lf 119311374647496) (lf 119857371365406) (lf 12684992683))) (node (node (lf 1466519) (lf 12416639157) (lf 66528037642343) (lf 14362214486)) (node (lf 14698373275) (lf 56630687948871) (lf 8389615707) (lf 14698373275)) (node (lf 10773348927599370633250) (lf 114912858284177) (lf 119856431841296) (lf 10773348927599370633250)) (node (lf 97318524510351) (lf 120410617757850) (lf 11677491246) (lf 97318524510351)))) (node (node (node (lf 2885804043) (lf 1466419) (lf 6376087639) (lf 126456051843126)) (node (lf 12282175639) (lf 103366643826842) (lf 130307900154029) (lf 15705350250)) (node (lf 8117414157133615890572) (lf 58829979639883) (lf 67077592039486) (lf 8117414157133615890572)) (node (lf 7046832169) (lf 14832836821) (lf 126454038577176) (lf 7046832169))) (node (node (lf 43433863667727) (lf 12416622771) (lf 106994141370980030466244642) (lf 133053390143546)) (node (lf 101715094462601) (lf 4228341815) (lf 508967238012370992) (lf 983152)) (node (lf 87421510402190) (lf 14027432077) (lf 3309875) (lf 87421510402190)) (node (lf 102816082665643) (lf 118761685926038) (lf 126454307012636) (lf 102816082665643))) (node (node (lf 114910844559497) (lf 101717107859607) (lf 495453140528414758) (lf 126457662455886)) (node (lf 32437673615371) (lf 614467) (lf 68727597867061) (lf 32437673615371)) (node (lf 10805829785) (lf 114363102445710) (lf 3309941) (lf 10805829785)) (node (lf 11879686285) (lf 67626206978075) (lf 128653464518686) (lf 11879686285))) (node (node (lf 1728691) (lf 101717107875993) (lf 128108407095464) (lf 14630518874)) (node (lf 3394471143134332141588) (lf 127008023109831) (lf 8255332411) (lf 3394471143134332141588)) (node (lf 1482925) (lf 63228026216531) (lf 128652524994576) (lf 1482925)) (node (lf 96768768688270) (lf 68725987057755) (lf 11677728814) (lf 96768768688270)))) (node (node (node (lf 112710479126669) (lf 12282405043) (lf 6376054815) (lf 12214796342)) (node (lf 118209782161559) (lf 68723570860077) (lf 7584211023) (lf 1876088)) (node (lf 3468267126628559306766) (lf 129207314784459) (lf 3293443) (lf 3468267126628559306766)) (node (lf 15637749927) (lf 16443416725) (lf 10201530392) (lf 15637749927))) (node (node (lf 113811198828687) (lf 16443187381) (lf 133056612303075) (lf 14362001475)) (node (lf 119309428007049) (lf 4228309023) (lf 549502933931933778) (lf 1015928)) (node (lf 53328528793629) (lf 1695823) (lf 3227973) (lf 53328528793629)) (node (lf 102266259734699) (lf 66526963769431) (lf 10469965852) (lf 102266259734699))) (node (node (lf 7674638256168252850316) (lf 101167352135830) (lf 127008828350631) (lf 13825409102)) (node (lf 102815008792731) (lf 1679561) (lf 134706416615604) (lf 102815008792731)) (node (lf 10805813393) (lf 53331750412361) (lf 83572547584016) (lf 10805813393)) (node (lf 8707709976289488486540) (lf 4501428942383386017818) (lf 10604216350) (lf 8707709976289488486540))) (node (node (lf 10537345173) (lf 1531963) (lf 4501501009324950503466) (lf 14630649946)) (node (lf 103914386186389) (lf 7047028745) (lf 68727732019293) (lf 103914386186389)) (node (lf 1368103) (lf 133605361361107) (lf 9664692240) (lf 1368103)) (node (lf 62125695688749) (lf 68725987057741) (lf 128654538260526) (lf 62125695688749))))) (node (node (node (node (lf 13745036271623) (lf 97318524526737) (lf 121510666338460) (lf 102266795671606)) (node (lf 30238650343447) (lf 4501284809600976371738) (lf 129758144512202) (lf 15435874400)) (node (lf 121506572181645) (lf 14564335817) (lf 563017030879117372) (lf 121506572181645)) (node (lf 127005875314855) (lf 16309215443) (lf 102264782405656) (lf 127005875314855))) (node (node (lf 17043571204107) (lf 12550856883) (lf 436900847076114464) (lf 119859250413626)) (node (lf 1253401) (lf 12685107373) (lf 7449927759) (lf 15436021862)) (node (lf 88521357582479) (lf 1679437) (lf 3293461) (lf 88521357582479)) (node (lf 15637881001) (lf 423386749323591702) (lf 102265050841116) (lf 15637881001))) (node (node (lf 1187857) (lf 34638441930775) (lf 1908965) (lf 917571)) (node (lf 7969822190145161576584) (lf 1548449) (lf 134156727894194) (lf 7969822190145161576584)) (node (lf 53328528777241) (lf 4058707078566841499662) (lf 3244369) (lf 53328528777241)) (node (lf 3020251149) (lf 66526963769369) (lf 10603749406) (lf 3020251149))) (node (node (lf 1466517) (lf 66524279136297) (lf 127558852591782) (lf 15369683030)) (node (lf 12550660251) (lf 1876181) (lf 66527433523256) (lf 12550660251)) (node (lf 417827) (lf 62128917192721) (lf 102264245534736) (lf 417827)) (node (lf 4058562945784431820814) (lf 990912328639266970) (lf 917539) (lf 4058562945784431820814)))) (node (node (node (lf 109962438246537) (lf 11879686289) (lf 6510338135) (lf 119858981978166)) (node (lf 30238650327047) (lf 102816351084699) (lf 1941613) (lf 983136)) (node (lf 8117414157133615939732) (lf 14564270217) (lf 909407) (lf 8117414157133615939732)) (node (lf 126456052383911) (lf 14564368595) (lf 119856968712216) (lf 126456052383911))) (node (node (lf 43432789794827) (lf 1089973376620331187) (lf 63229100089443) (lf 126456320278586)) (node (lf 3246879176145877778440) (lf 12685058205) (lf 508967238281003088) (lf 15704457322)) (node (lf 87971601793174) (lf 13758980237) (lf 3309863) (lf 87971601793174)) (node (lf 58827831894059) (lf 119311441649815) (lf 119857237147676) (lf 58827831894059))) (node (node (lf 114908697059465) (lf 279253416822489110) (lf 61029808365639) (lf 119860592590926)) (node (lf 50029859676187) (lf 1450145) (lf 2007157) (lf 50029859676187)) (node (lf 88521357631633) (lf 113813078204559) (lf 3342691) (lf 88521357631633)) (node (lf 11611234445) (lf 119311374549144) (lf 10603986974) (lf 11611234445))) (node (node (lf 1728663) (lf 101717107974297) (lf 66528037642313) (lf 133055269191766)) (node (lf 1286173) (lf 118211393167559) (lf 8389615675) (lf 1286173)) (node (lf 1417385) (lf 114912791199944) (lf 9664462864) (lf 1417385)) (node (lf 97318524477583) (lf 1810525) (lf 113261375242286) (lf 97318524477583)))) (node (node (node (lf 2885902347) (lf 63225878470707) (lf 6376087631) (lf 128655075131446)) (node (lf 14429659287) (lf 103366643761306) (lf 130307430383788) (lf 917605)) (node (lf 1302559) (lf 99740291179273090748661770) (lf 3162371) (lf 1302559)) (node (lf 11879653543) (lf 16443449557) (lf 128653061865496) (lf 11879653543))) (node (node (lf 96217938927759) (lf 12685058227) (lf 133606435250403) (lf 12483231802)) (node (lf 119309428007063) (lf 4228341807) (lf 1990771) (lf 1015920)) (node (lf 1318945) (lf 15906611405) (lf 3326259) (lf 1318945)) (node (lf 129204361732267) (lf 118761685827734) (lf 128653330300956) (lf 129204361732267))) (node (node (lf 114910844690577) (lf 100617327796375) (lf 495453140528185382) (lf 128656685744206)) (node (lf 50029859659787) (lf 680003) (lf 112434676543674628493180980) (lf 50029859659787)) (node (lf 10805829777) (lf 113813011087502) (lf 3252619) (lf 10805829777)) (node (lf 15906250925) (lf 4501428942933745877066) (lf 10604118046) (lf 15906250925))) (node (node (lf 945853788618670228) (lf 12416622745) (lf 1925227) (lf 15369715802)) (node (lf 3394471143134332141580) (lf 117661570236615) (lf 8255266907) (lf 3394471143134332141580)) (node (lf 1876141) (lf 120410953392339) (lf 9664593936) (lf 1876141)) (node (lf 96768768655502) (lf 53332555816989) (lf 11677769774) (lf 96768768655502)))) (node (node (node (lf 112711552966797) (lf 133602945179827) (lf 6375989279) (lf 12214829110)) (node (lf 12282224791) (lf 68723570860061) (lf 7584210991) (lf 1876092)) (node (lf 3468267126628559273998) (lf 129207314800843) (lf 3326211) (lf 3468267126628559273998)) (node (lf 12416589993) (lf 9003002018649834406036) (lf 10201563160) (lf 12416589993))) (node (node (lf 95668115996815) (lf 16443220149) (lf 827491) (lf 14630469699)) (node (lf 6789122479188201341064) (lf 4228243487) (lf 549502933931933746) (lf 6789122479188201341064)) (node (lf 18144022437905) (lf 61028331806795) (lf 3260741) (lf 18144022437905)) (node (lf 128654538801323) (lf 53332287348761) (lf 10469998620) (lf 128654538801323))) (node (node (lf 7674638256168252850312) (lf 101167352037526) (lf 127558852821190) (lf 13825441870)) (node (lf 120407194837147) (lf 1745097) (lf 134705476960436) (lf 120407194837147)) (node (lf 10805780625) (lf 62128917192783) (lf 85771570872336) (lf 10805780625)) (node (lf 1433647) (lf 121510733439179) (lf 12482723875) (lf 1433647))) (node (node (lf 12147990677) (lf 67623924949019) (lf 4501501008774590709802) (lf 133055537627226)) (node (lf 103914386186381) (lf 14027399367) (lf 68727329366109) (lf 103914386186381)) (node (lf 56628540203047) (lf 14698586323) (lf 85772107743256) (lf 56628540203047)) (node (lf 62125695688745) (lf 68725987057693) (lf 11677859886) (lf 62125695688745))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17d235fc3830761 0xd12360c56f0402 0xd161af849d0822 0x1b0e24d849d0ca9) (w 0x127c2fd803b0ae5 0xc1c17446c58936 0xd5c17f83528d8f 0x1a8c24f85fa8d93)) (q (w 0x126c25485fe8d97 0xa40f246cb8d96 0x1a1c236868e8d9b 0x1b461e385948d9f) (w 0x1ad434583c70b31 0x1b5603582948da7 0xec36bc36b06a5 0x1a9c36886868db3))) (q (q (w 0x1b6e18383d08da3 0xba236ec43708bd 0x11b427046df8796 0x19e406c862e8dc3) (w 0x1b9627d85148dc7 0x1b9e35183670ae5 0x62a374c19904b9 0x126c28a46eb8456)) (q (w 0x1bbe0be84548ddb 0x11d2378c31f07c9 0xe0c1f246f3833a 0x1bde19486c68deb) (w 0xdb417446f986aa 0x8ac12e46fb86d6 0x133237fc0950dfb 0x8a412e470180e2)))) (q (q (q (w 0x19f41fb85b88e07 0x1c1e06d81308e0b 0x4c2384c4cf0dc1 0xa52385c13300d6) (w 0x1c3e116870d81ce 0x1c462e081bb0b89 0x982389c26309c9 0x10a238ac45902fa)) (q (w 0x1c661b387178296 0x1c6e24c84a10d45 0x1c76206840f0cc1 0x19d238fc0e907d1) (w 0x1c7638e8663082a 0xd5a390c0d90239 0x104c2e646f98df2 0x10642e74723881a))) (q (q (w 0x792391c7230cea 0x15642994725835e 0xed41cb84c48a67 0x8f426f472786f2) (w 0xbfc18383b68e53 0x1cb623684568e57 0x47a397c46d09cd 0xaf40a08731810e)) (q (w 0x1cd616681328e67 0x16bc2d5831f0b6d 0x1ce60c484608e6f 0x4c239dc09b0265) (w 0xf4305473d807a 0x10542e6473f8bd2 0x1d0e15a85c48e83 0x1d1631384ed0c71))))) (q (q (q (q (w 0x1d1e07080e30c4d 0x1b7a3a4c2f506a1 0x106c33146df8792 0xf42fa474b8822) (w 0xf42f8474d8ca2 0x1d3e3a6840f0c9a 0x1d462f8840f0be9 0x1d4e348840d0d05)) (q (w 0x9823aac2150505 0xef430e47578312 0x5ea3acc6110c1a 0x1d6e34f8605040a) (w 0x14123aec03d03e9 0x824302475f89d2 0x199c0bd475b8eb6 0x14ee29d82da8ec3))) (q (q (w 0x17223b1c69f02f5 0x14aa3b2c5d7093a 0xa4a290c16d0a42 0x6d4295c29700e2) (w 0x1da6049812e8ecf 0x103c2e7476b81ce 0x1dac303476d883a 0x18a420786248edf)) (q (w 0x1dce0dd848a8ee3 0x4ba3bac03d0269 0x10dc24447778142 0x160c01e858a8ef3) (w 0x1df6074812e8ef7 0x17aa3bfc4370999 0x17123c0c5c10572 0x1e063c082bf056e)))) (q (q (q (w 0x19823a0c7410b95 0x1d063a0841d0832 0x1e0e2eb84990ba9 0x17223c2c18903f1) (w 0x17523c3c5d3094e 0x14523c4c5c90946 0x104c2e5478b89d2 0x174a3b6c76d0cc6)) (q (w 0x17523c6c6870826 0x1a223c7c5d9085e 0x1e3c209868d085e 0x174420986848f1f) (w 0x111422584c48f23 0x1e5615f81e68f27 0x1e5e1e4837b0769 0x1e66250849b0d55))) (q (q (w 0x1e6e0c1820903ed 0x18bc2e980cd0b69 0xa9410d82928f3b 0x1e86113825c8f3f) (w 0x12942ff47a3812a 0x12642fe47a58d56 0x180a3d2c7a5093e 0x1a223d3c5f1077a)) (q (w 0x19d23d4c5f5094a 0x1eae2d8869107f2 0x1eb616f82e306e1 0xa123d7c4d109c9) (w 0x16c43d8c29f035e 0x32c07580df0c52 0x9ea3d9c5130a16 0x13923dac16f02ea)))))) (q (q (q (q (q (w 0x85c14147b78782 0x18a4066829f0f73 0x1ef6248847a8f77 0x12443dfc46d095d) (w 0x183c0bf86788f83 0x1f161e384e48f87 0x12fa3e3c4910a01 0x36c09747c9842e)) (q (w 0x1f0628787c08f97 0x1f3611a823b0529 0x7a23e7c217049d 0x105c33a47d1835a) (w 0x11ac27147d38ca2 0x1f5e26885da8fab 0x142c26083a30495 0xc3c00743a38a26))) (q (q (w 0x1f5e3eb85dc8fb3 0x23edc29f0ebd 0xbea28bc5190a2e 0xf1c215451985fe) (w 0x1f7e1b384b28fbb 0x141a3e2c2690f89 0x85c14047e18922 0x9a412647e38d1a)) (q (w 0xd5c28c83528fcb 0x1f9e0d682848a33 0x102a3f4c1cb0381 0x85412547eb8722) (w 0x1fbe0be824c8fdb 0x1fc631b81af0c05 0x1fce30884110c15 0x193a3fac0eb07d1)))) (q (q (q (w 0x1f4e3e9840d0822 0x14123fbc26909c9 0x85c14347f987fe 0x7a23fdc5130a16) (w 0x111421d47fd82fe 0x1eac3ed85b08877 0x1a44073862901b6 0x5542c847ff8e46)) (q (w 0xd5a400c68f04d2 0x13441d14803863e 0x1944207864c8747 0x1d2c38e831f100b) (w 0x104420985c8900f 0x194420f85ce9013 0x1c8c18f88099012 0x20360dd81f49017))) (q (q (w 0x1642407c2170491 0x170a408c5810826 0x130a409c6110826 0x1b040f24815842e) (w 0x3a41f648178d16 0x20163a588049033 0x206e076838507d9 0x2076289850f0ff9)) (q (w 0xfb440fc06f025d 0x208e0bf81e69043 0x9a4412c0870495 0x1b7c04b83b2904f) (w 0x17d420985c08767 0x20ae07683e89053 0x20b634484130ba9 0x1a3431481af0ff5))))) (q (q (q (q (w 0x7340e981f4905f 0x20ce0cb81f49063 0x130a41ac50f08b1 0x5542c6483786e6) (w 0x66c231483984d2 0x10ae1b3842a88c7 0x79241dc2150491 0x18a241ec5130a1e)) (q (w 0x3a40738627081a 0x1a1c2068678907f 0x210e268865e9083 0xfaa422c31f07d9) (w 0x21261f2884780e6 0xee41da830105f1 0x21361c183ec9097 0x632427c4910965))) (q (q (w 0xbd41ab46e98dd2 0x214e23684e290a3 0xed442ac39505d1 0xd4a395c3310e56) (w 0x1ac1da4857807a 0x4d242dc3e910b3 0x217e050885d81d2 0x1c7a430c3010769)) (q (w 0x1ac1f448638656 0xe5c18782e890cb 0x21a603983b490cf 0xba2435c32b07d1) (w 0x1344271486d8722 0x21c60bf845490df 0x12c2439c2170981 0x124425744b188da)))) (q (q (q (w 0x21de0c5846090eb 0x1c96289850f0e49 0x98243cc03d06ad 0x4bc03886e98dd2) (w 0x21f626784e490f7 0x8fc26f487f8992 0x220e11482609103 0x1412442c46d0969)) (q (w 0x106c2f84887899e 0x221c26448898bde 0x198406985ac9117 0x17c420a85f2911b) (w 0x22461fc8506911f 0x17d221cc4450871 0x1022449c5ef0822 0x10a2203c40705c6))) (q (q (w 0xe0c1da489586ce 0x22661cc84c4912f 0xd4244dc37d07d2 0x21841dc489d863e) (w 0x227e285811a90c3 0x13241da839709bd 0x21ae43583ec9143 0x228e20e80890235)) (q (w 0x10ea452c2290999 0x87412e48a788ba 0x13ec1ba83d89153 0x22b619183e49157) (w 0xa62457c0eb0529 0x22c607583ed090a 0x1274459c35f068d 0x12642488478916b))))))) (q (q (q (q (q (q (w 0xc14008447989d6 0x46a45cc1a5116f 0x22f606c88bb8572 0x22fe11c823f0525) (w 0x230615c80cd0235 0x230e23683c709cd 0x182462c14f0e15 0xbd41dc48c78022)) (q (w 0x13b41fa83da9193 0x20ce41981f89197 0x4ca466c6cb0a29 0x8a426348cf82a6) (w 0x234e06e813091a3 0x12ba46ac0df0261 0x2341d448d786be 0x236e04283a891b3))) (q (q (w 0xd1a3f6c7ed0991 0xea2015c02b06c2 0xfdc21248dd8122 0x23862f985a311bf) (w 0x238e15e80910235 0x10a2472c4ed0c09 0xf1c21248e786ba 0x23ae1fa842491d3)) (q (w 0x1092476c3610851 0xd842b148ef87de 0x23ce09e85a291e3 0x168a47ac1410b05) (w 0x140c1fc829b0226 0xfd428048f78a02 0x23ee1ff842491f3 0x168c2e088fd827a)))) (q (q (q (w 0x133c47c860491ff 0x150c16d490191ca 0x240e27785148a87 0x1702479c8f30849) (w 0xaf42f4490591ba 0x242605183b4920f 0x1b2c485c46d08a5 0x8ac264490d8bfe)) (q (w 0x244603683b4921f 0x123c47c49138992 0x23e630284ed099e 0x24342fd49158bea) (w 0x209615e8824921b 0x1b41dc82eb1219 0x2454262842d0992 0x108a48ac5f30c06))) (q (q (w 0x2466302891787ea 0x1efe2ff86cb0f7d 0xd443d383591231 0x245444785f505f6) (w 0x11b446b488f8be6 0x123c2ff8915894e 0x145248cc5f50c06 0x4dc097491b89da)) (q (w 0x223c48c85ee923b 0xaf428a488f8bf6 0xe6403884c89233 0x223e44783ed07ca) (w 0x17d424088f90989 0x13b447b48f98be6 0x247e3d385f491ef 0x23e4490c07107d1))))) (q (q (q (q (w 0x120426284cd0732 0x9a41254481911e 0xa7c0698282911f 0x248e1ac842291f3) (w 0x180a492c9150c05 0xbac22949279216 0x24a648185ea88a7 0x12ba495c3c10fed)) (q (w 0x24642e0492d86b2 0x11d437584609233 0xb8c24b843702de 0x120421b84cd0bf2) (w 0x1bae038889a8903 0x140217cc2f90761 0x24be30284c5099e 0x17fc1a882eb124d))) (q (q (w 0x17ba493c5fb0d96 0x17ec2ff8927124a 0x249e17d8350924b 0x123c497842d1249) (w 0xfd42768333065a 0x17e424082e90c0a 0x24be11681bc924b 0x17d2498c18d04b5)) (q (w 0x8a42f44925924a 0x632499c781057a 0x17ca49ac25b02e2 0xcdc196892507ca) (w 0x24962fc848105d2 0x10dc266892f0919 0xba41968495124a 0x249a240c5f90902)))) (q (q (q (w 0x235c2f74925870e 0x12042478333124a 0x17d4301846d0d96 0x249a492c5fb0bfe) (w 0xde446b85ef125a 0x180c236892505d2 0x123c2fc85ff0d96 0x235e2fa85fb0902)) (q (w 0x32c078810f0b45 0xe92078c1370536 0xe04174492585da 0x235c24085f9065a) (w 0x24b61c485f291af 0x108a497c27104b5 0x14f416d493786be 0x24e617b845e8a7b))) (q (q (w 0x1bce22f86f308d1 0x181426384cf11ed 0xcec039807500d2 0x123c2fc82e9066e) (w 0xe0446b84370902 0x1206240892d0902 0x246a46bc40d122d 0x23d42e048f78d96)) (q (w 0x46a47ac0a1012e 0x103c211492d810e 0x90403b493b86be 0x39c05084c91142) (w 0x17e415a85eb045a 0xf42450c9190a2a 0x114c1d883b9013a 0x103427688a10bd2)))))) (q (q (q (q (q (w 0x10b42fa860308da 0x17e4174831b090e 0x5d426f48a18902 0x3b403881bd0992) (w 0x122c45085f310d6 0x17e417484810636 0x24662a082da9143 0xfd42f9831d07c9)) (q (w 0xbe41dd893707de 0x17d445085ef1126 0x17fc2fc82e90bf6 0x106428a48a18d96) (w 0x8e426f493d89da 0x249a49fc4c5099a 0x24dc2f7831b1246 0x17c420a87a707ea))) (q (q (w 0x17e42ff82e90bea 0x1e9c49b49419142 0x249c2fa85ef1112 0xc741f283ef0662) (w 0xba445089410be6 0x222630285ff0bf2 0x24a2450c0970b05 0x24a624583ed051e)) (q (w 0x250627d80d307b5 0x170249dc3f51275 0xad42f549339266 0x2516036812e9287) (w 0xe41b8494781ba 0x17a24a4c92706ae 0x251c2f582b50456 0x24cc171840902a2)))) (q (q (q (w 0x1024033839e8813 0x13241e9888911ee 0x10261ac8926873f 0x121a1cfc39f0c09) (w 0x72428249478642 0x15042a485510926 0x108c1ae835b05b6 0x17dc2f685ef1276)) (q (w 0x7261fa84ed08ee 0x109446580f10a09 0x1022078c3f509da 0xfd407884230626) (w 0x17d43d389010392 0x133c1ce83990c0a 0x17c4444838b073e 0x24c038812e8393))) (q (q (w 0x23dc49981550717 0xe5c2648605079e 0xee20e4c8890392 0xe7e48682eb0142) (w 0xe7c2e0814111d5 0x1b7c2c185f50c06 0x131421689130776 0x72444482e30bf2)) (q (w 0xf3e48385c0873f 0x1334175842d1219 0xe7c1cb89110762 0x18140e486031112) (w 0x245427f86e08393 0xbac4a4439f926e 0xc7c4948933121a 0xb8c240839f0bde))))) (q (q (q (q (w 0x131421684c90bf6 0x7242f985f50f4e 0x1b2c2ff88890c06 0xd142ff439f8c0a) (w 0xc4c2f782ed0bea 0xe7c1cc83e50de2 0x7242f985fb1112 0x1bc417c439f8be2)) (q (w 0xbe41ca892088ef 0x1bc41ca89128927 0x17cc1cf84c90926 0x11da249c8890392) (w 0xe7c24983970732 0x72644481c90be6 0x10342f9831f1031 0x72444985f51052))) (q (q (w 0xe7e15482948393 0x1bac266447781ba 0x3c2249c2e30642 0x103426284cf0f4e) (w 0x13fe17a83b081e3 0x124c18f85f301e2 0xe5c1ce83990c0a 0x10dc2438313098a)) (q (w 0x3c62fa81c90902 0x17e437982eb0689 0xba418d85ef0bfe 0xc4c2fc85f501e2) (w 0x12040e48437090e 0x726175834881e3 0x136a1a2c19b0021 0x112c26e44938896)))) (q (q (q (w 0x1376225872889b7 0x1b0a26fc44b09bd 0x111c23945418d8a 0x11d6223847488e7) (w 0x219a24bc449092d 0xe6444045518896 0x6c60b281b08bef 0xc5a26bc44309ad)) (q (w 0x5940d9431785aa 0x59e0b3821882cb 0x10ca0c0c1630301 0x5a421841b382d2) (w 0x10c60b484348433 0x1db2219c4130e65 0x25c3cb44358e9e 0x1bae20c88bc8d8b))) (q (q (w 0x19c2394c40d1195 0x13bc3d847339072 0x1e5e15a824e8e9f 0x92a3d8c2bd104d) (w 0x103c1d44827857a 0x219e20884289073 0x46a440c40d11d5 0x126c25748898826)) (q (w 0x22f620683d89127 0x1baa465c3bf11b1 0x147400048d9827e 0x147e28f80008a3b) (w 0x5b2000c51b0001 0x14fc16d416d8a52 0x146e2ac854a85b7 0x14f2000c55b0001)))))))) (q (q (q (q (q (q (q (w 0x154c16d45298aae 0x149e2a4852685b7 0x246228ec5490a39 0x14e4298453d8a92) (w 0x14de29c85368a63 0x6ca28fc5390a3d 0xb6410c41b385b2 0x10c616c84308433)) (q (w 0x8620d9c43f0365 0x10fc2184219887e 0x10f6222843c8863 0x10d221fc44b0bed) (w 0x107447144358e96 0x14fe15b874e8a73 0x23722a4c4111169 0x1054455454b883a))) (q (q (w 0x155e17583508aa7 0x14522acc4a10a29 0x1bc374455b89ee 0xa540e681be8bef) (w 0x1d3e039874b8532 0x14e2455c319124d 0xe4444c48b5819e 0x131c1c984cc9133)) (q (w 0x23ae048882691bb 0x156a480c31508f1 0x1e9428a49078946 0x244e1928350921b) (w 0x156e3d2855b0bf9 0x240248ac29f1121 0xa9c0df4901885a 0xdcc26449198532)))) (q (q (q (w 0x8ac04f825c924f 0x24ce048811e9253 0x243249dc4eb0a29 0xe1c1dc494989d6) (w 0x253627985149297 0x12ba4a7c49d095d 0x27c09744af891e 0x254e0e8849692a3)) (q (w 0x255e2438955891a 0x24924acc49d0a29 0x113c25e492586ea 0x1344370444f874a) (w 0x256e1b983a4897b 0x14524aec4f10a29 0x25642ff495f8932 0x258e27a851492c3))) (q (q (w 0x1f6a4b2c4910a05 0x22408f47db87f2 0x255e18f895692cf 0x46a4b4c0cb0a71) (w 0x1d42fb496b810a 0x45403281108bef 0x25b62fc817a8223 0x130a4b7c09b0769)) (q (w 0xdcc1eb4971885a 0xedc03783b092e7 0x25de21e845e92eb 0x25e61da807504b9) (w 0x121a4bdc437127d 0x4dc214497d886e 0x260640f83e892ff 0x3c242dc38310b5))))) (q (q (q (q (w 0x260e2fc897b05be 0xbcc36e830d0761 0x13443e3498581e2 0x18042748604930f) (w 0x240d5498992c2 0x74416e84968357 0x10dc4be848d0902 0x262e11684cc8903)) (q (w 0x2484266498d886e 0x26324c7c389086e 0x263c4c4498d8712 0x260c1ef8480931f) (w 0x11a418184609323 0x26244c8898e9327 0x26461af8428931f 0x26562fe84eb0c09))) (q (q (w 0x18124c7c961131e 0x26662f5899789de 0x22fc07882df09bd 0x22942648439090a) (w 0x238c2f4499b8452 0x168c2e0813d1336 0xf9406580e501d6 0x26244c7899907d2)) (q (w 0xa52471c9610be2 0x1324205843f01ca 0x3c411482dd05be 0x13ac27785fd0bd6) (w 0x236c09749998c0a 0x53c478886691b7 0xbb448288db026e 0x263c2fd89990bd2)))) (q (q (q (w 0x102c07285f10f4e 0x17f407882dd05be 0x17ac471898909d6 0x219e4b0860509de) (w 0x23fa46dc23f09bd 0x219a471c0e501d6 0x263c2fd82ed12b6 0x17ca433c7a70be2)) (q (w 0x258443388e591ca 0x25f4195894690cf 0xe1441548f1886e 0x180427a85eb11ff) (w 0xee2482c86712c2 0x17f4078830100d6 0x25ac1dc498f89f2 0x32c42d80f10602))) (q (q (w 0x170407285a3027a 0x26541c183e901d6 0x216c1f4898f0bd6 0x219c4b089050706) (w 0x263e1168298920b 0x3944268995890a 0xb7416f893f0816 0x181427585fd01e2)) (q (w 0x230a4ccc3830bf2 0x26644c4499b84d2 0x258448289970bd6 0x219e4b088e510ce) (w 0x1da472c223098d 0x1c412e490580fa 0x260c189897292c3 0x1d43a749738902)))))) (q (q (q (q (q (w 0xa9c0dc82968e9f 0x262648d85f29307 0x96a433c8670be9 0xc541a349978452) (w 0x26761ff84269333 0x267e201840105d1 0x121c246833712a5 0x26861af842692a7)) (q (w 0x260606f814f1301 0x6f237bc38f0ded 0x1256243848d092a 0x268e22f83011271) (w 0x1b1e1ca83310d8d 0x13324d2c22704c1 0x36439449a78712 0xd7c248894e8e53))) (q (q (w 0xcdc19683e4929f 0x26ae19882e89353 0x17f24d6c06b04b9 0x2654266493b9276) (w 0x131403a84c6932b 0x26c61148930935f 0x146e218851b02d9 0x4c22abc3130aad)) (q (w 0xf5a4d9c039029e 0x21222abc3a50aae 0xbd422f49b592a6 0xe447a8132936f) (w 0x5040a585c10ac6 0xe409848f5826e 0x26ee1ba83a49373 0x1bc24dec14b0b05)))) (q (q (q (w 0x23d421249bf871e 0x7440de48f58b06 0x270e00d810a9383 0x27161cc83930de1) (w 0xd9c4e3c149084d 0x156627885589393 0x26d24e5c2f512e9 0x267c1f549b5863e)) (q (w 0xc6c36f88f4939b 0x219c2f785f90e92 0xdd42ab48f58776 0x273e365894c8aaf) (w 0x26fa227c4d1089d 0x23d44e549bf872a 0xeda47ac8670bde 0x108c1dd83c71142))) (q (q (w 0x17bc17a88f506b2 0x228630185f510ce 0x23d630085f3139e 0x12340e8881b0379) (w 0x228421d831f090e 0x228643385ef11ea 0x219c2f784f30aad 0x267c47985c08aaf)) (q (w 0xd9c2b188490072 0x17bc1a985f90846 0x211c37848f390ce 0x23cc2ff4847863e) (w 0x17cc18f835105e2 0x219c2f786010aae 0x18122abc9230be2 0x13cc1ba894d089e))))) (q (q (q (q (w 0x256c1f6444f8bf6 0xd440de82eb01da 0x121c24681d10be2 0xd643df48f3863e) (w 0xc7c243848f11e6 0x17ec21d844f0be6 0x22842f887a70aae 0x18042fa88670bde)) (q (w 0x28c464444f8c06 0x17f4278890c8aaf 0x1d7e268875e8f7f 0x1efa450c34d07c9) (w 0x1402227c601089e 0x12b62688423095a 0x17f23dfc32b10a9 0x13b44b948f39292))) (q (q (w 0x120247ac55b0c0a 0x23d42f988f3063e 0x113c30288670bde 0xb7c071840a8903) (w 0x3c437883ed05ba 0xfb2078c383063e 0x13bc2f588e30712 0x219c2f7831f119a)) (q (w 0x1b2c47b893b0be6 0x113c2fa86050902 0x238e1c389848903 0x2422479c9210991) (w 0x3c44c448f5870e 0x113c43385ef0be2 0x3b41f640f18c0a 0x242618f88f78712)))) (q (q (q (w 0x1afc2f988e30ab5 0x17bc1dd87a705ea 0xef4078455b90ce 0x1204301855b0d96) (w 0x181449d85f5089e 0x113c240855b0d96 0xc6c36b40f18bea 0x120618d8350889f)) (q (w 0x156e16e82e30799 0x21b236bc0910dd5 0x1e943c547a78656 0x17cc1f7884690db) (w 0x17bc2fa80f107ea 0x1814300886d10ce 0x21b6423890c90cf 0xfa2471c4d109c1))) (q (q (w 0xfbc486c0e30712 0x17cc1ff85a31247 0x17d4078860507ea 0x1bc27f40f190ce) (w 0x1cc03588c890cf 0x117c18686f29277 0x2ae00380aa9293 0x158a4adc33305d1)) (q (w 0xdd41d34973912a 0x4b606d812c930b 0x262614a8067021d 0x1fda4e7c22d0529) (w 0xabc08549d189a2 0x27561fb83da93a7 0x14e23cbc2170f2d 0xd9c4ce49d78272))))))) (q (q (q (q (q (q (w 0x276e47d85a293b3 0x276c09b815d12e5 0x2644de889492e7 0x276e2168454937b) (w 0x11ea4eec0390265 0xcbc010447b835a 0x27861b3842693bf 0x125a4f1c4370de5)) (q (w 0x10924f2c4df02ea 0x22c426649e7881e 0x27ae1fa861e93d3 0x1da24f6c8ef07d5) (w 0x183a4f7c14d01b6 0x13bc276860701d6 0x27ce0d681e493e3 0x53c4fac8fb0b49))) (q (q (w 0x27e6264861a93ef 0x6ec4c749fb899e 0x181c30b861b13fb 0x13bc27584e913e2) (w 0x280644a861093ff 0x1612501c40f1129 0x280c09b814b0ede 0x18641d087590c22)) (q (w 0x51c2d24a0384fa 0x1b42c284770852 0x15940ab812f0ede 0xe843ac80e71406) (w 0x184430c835f081e 0x1c5c2c2476f84fa 0x1c5e207812f0126 0x22f43fc837513f5)))) (q (q (q (w 0x169430783ff053e 0x36c074807100e6 0x4dc44a49fb8196 0x15944fd87171407) (w 0x181c15b85e9006e 0x1d6430f850d0ede 0x18641af840f0742 0x27fc28a47178c22)) (q (w 0x103c30f80470086 0x1dbe38b833d0c22 0x1b423b89030c0d 0x103c30f80db025e) (w 0x15940ab87170c22 0xffc21147178ede 0x1d6430f87170b4a 0x18641af840f0742))) (q (q (w 0x1d6450147178c22 0x184420786190742 0x1c5c30580390aca 0x24c38c85848edf) (w 0x186420783a10eb2 0x27ec30349ff8c22 0x4ba4f8c0e713e2 0x15943b789f113fe)) (q (w 0x187c38b860b0072 0x127c39f47178c22 0x1c5e30c8717093a 0x16923b7c8950c31) (w 0x4dc0a4812f01b6 0xee41a783ec93e3 0x183c07489fb870a 0x10c4f8876f081a))))) (q (q (q (q (w 0x183405081df008e 0x36c4fa476f8e2e 0x24da4fac9f7025e 0x36c2d2861907fe) (w 0x1fcc4fa8137025e 0x1dbc2b280390c16 0x187c38b860d0142 0x18741e385848edf)) (q (w 0xed4039812f02aa 0x1c5c30680a10776 0x10a23b7c6110ede 0x1fce20883b50776) (w 0x109a49bc1bb0531 0x1fcc1c2860f13d6 0x1cfc208836113e2 0x17a405080370aca))) (q (q (w 0x184438b860d0ede 0x7260e483b68e2f 0x1cfe30e83c70851 0x1dbe2d280df0c1d) (w 0x4ca4f5c4370919 0x159438b806b02ae 0x1034074860e93e3 0x27de1e3889493eb)) (q (w 0x1dba4f3c3bf13cd 0x213a3b7c3ff07ea 0x278430c484f8932 0x27d430f876f13e2) (w 0x524308476f8c22 0x27c43b780db0b4a 0x133c26889f88edf 0x103c050860c93e3)))) (q (q (q (w 0xefc207842893eb 0xfd438f860e93f3 0x4d4037861107de 0x187c21287170ede) (w 0x16141df860c93ff 0x181a501c0930142 0x27d409a4a0589de 0x27d630887170ede)) (q (w 0x27fa3f0c4eb0fc1 0x4c409b81351406 0x27d430887170ede 0x147e06a851e8edf) (w 0x14724fac03b03e9 0xc6c36c49ff81ae 0xa5c11b82989407 0x2826309817a940f))) (q (q (w 0x25da505c49d0c31 0x185c2508615121a 0x183c2d28351063e 0xc0418683f507fe) (w 0xfbc505860b060e 0x28360a1889492ef 0x108a4bbc9770c3d 0x17a401d856506ce)) (q (w 0x182c30c850f093e 0x182c18383bb06aa 0x184418089771416 0xe5c1c788f292ef) (w 0x2322479c913072a 0xf3404b8913870e 0xb8c4794a0f87a2 0x1862507ca0f11e7)))))) (q (q (q (q (q (w 0x1312508c6170932 0x2802509c397071e 0x280630c850f0776 0x170c50081430c21) (w 0x127c30c4a018ede 0x28042b2803b0bd2 0x282c3054a0186aa 0x245a500ca01142b)) (q (w 0xeec48b4a178a1e 0x6ec14b49178a1e 0x286e21b8a129433 0xd6430889170c3d) (w 0x1b1c42349179402 0x282c30586131402 0x282e37586069403 0x284450089170c1d))) (q (q (w 0x28064dd861a922f 0x2876419818f03f1 0x287e246845d03f1 0x25dc5008a1b0799) (w 0x185417a860d0776 0x245c17586190936 0x26fc1e64a018a1e 0x28864bb8a010c1e)) (q (w 0x10ec511c9530de1 0x245c51082f5075a 0x245e500860f063e 0x132414f84cf0ff1) (w 0x1c430f85a50c0e 0xe0c42680e301da 0x245c1e6831f0a12 0x25dc500860f137e)))) (q (q (q (w 0x1fa40fc49178c22 0x245c50847e983ee 0x25de3b785c2922f 0xd5248bc9171429) (w 0xca41924a01807a 0x289611182929443 0x1234244832d0641 0xac41578a08944f)) (q (w 0x6a418888c69453 0x142c21148c780c2 0x25f421b89549457 0x268c18682e892ab) (w 0x269a4d1c4371436 0x6140f94a2d845a 0xa9c1528a08945f 0x27ce4f982989463))) (q (q (w 0x2822519c31507b5 0x47251ac27704f2 0xba251bc0cf0832 0x13bc26b4a3985e2) (w 0x8cc29a855502ce 0x14d603583ec89af 0x155628585130505 0x155410b888b0d19)) (q (w 0x21241f78691053e 0x1c4065850b0632 0x16c43b68809070a 0x1c8c076862901c6) (w 0x20a40be81f88aab 0x1fec4178835035a 0x13241a7868d0f1e 0x26fc1cb8849105a))))) (q (q (q (q (w 0x18a42aa82e9072a 0x1c407680cb0f22 0xbac49d878d076a 0xe1403583b905de) (w 0x204c3b688090e46 0x5fc3f488288aab 0xbac1a7883502fa 0x20243b6806b0772)) (q (w 0x20b4217872307c6 0x1712417c27d1016 0xf8c1f0882f1056 0x1f121f0c4130e46) (w 0x1764262882f899e 0x202c226843907c2 0x1b7c40885db07c6 0x1db439188090632))) (q (q (w 0x174a1f0c4130f22 0x20243b683e11276 0x24ec3b643e18826 0x5242d043e39012) (w 0xee439588a0906b 0xba41bb85350e57 0x1e443b688090e46 0xec436388649117)) (q (w 0x2024395888b069a 0x1db43c882e906ee 0x20241b5836d0e46 0xdde03583e6869b) (w 0x1f5c37084211125 0x1c8a210c5db08da 0x1f9c245472b87da 0xcdc29f882d0fcf)))) (q (q (q (w 0xa7c1f2839505d2 0x38c1da85c50b42 0x1cac065806b01da 0xbbc01d88290bba) (w 0x144c1c2835106a6 0x202439187910a16 0xfa2395c76d069a 0x222e1748829872a)) (q (w 0x62c264817109bd 0x224e22f8467087a 0x204c450c0a30ed9 0x1db41d883b907c2) (w 0x133421085d887c3 0xe142ee849100e2 0x226c3c784788843 0x1e3421c82e90842))) (q (q (w 0x1db43c882f505de 0x1c8c18c83130b9e 0x20b42eb85dd1012 0x1762210c72b1016) (w 0x1b42ed84bd099a 0xe141d883b90776 0x1c8c3b6844d0872 0x17742eb872b1016)) (q (w 0xc344494a3b8842 0x252421e88f3141e 0x272c1dc88a100da 0x1e441aa803b070a) (w 0x224e39188090eda 0x10844498a3b0f19 0xd361a6872b1016 0x1c8a210c3670f81))))))))) (q (q (q (q (q (q (q (q (w 0x10842eb437786ee 0x17741a685610b9e 0xdda1a6c5db105a 0x14d41da43778d8e) (w 0x1c8c1c2876c8843 0x227436383b08a6b 0x26a43f3472b8de2 0x17141ca829f05d2)) (q (w 0x168403580ed076a 0x32c39582ef133e 0x202c29a86f107da 0x142c28985dd069a) (w 0x1c8c404876d0f22 0x11fe0d6847e869b 0xeec2ed87d709c1 0x10f422f846b12ea))) (q (q (w 0xd342e982f50bb2 0x1386404880b0eda 0x9a418687ef08cd 0x20441ca881305d2) (w 0xfa404288a10bb6 0x1afc46483e10dbe 0x144c18c84e10706 0xbd42e787230f22)) (q (w 0x1db4404834d0ba6 0x1b1c1c283e687c3 0x1d24391879112ea 0xf8c404876d05ea) (w 0xd361a685d307c2 0x10f21f0c7ef08d1 0x1a3c13483e10fda 0x144c1e483971022)))) (q (q (q (w 0x228440980850e56 0xd3420982f509fe 0x1db446487910e46 0x1fdc34743e39012) (w 0x204c1dd84c9099e 0x25c408806d1142 0x23241a6841309fe 0x1d221f3c8090eda)) (q (w 0xc34174831906ee 0xf8c1f3843d08be 0xbd446484ff0e56 0x1c8c404876d0f22) (w 0x1a4425e868a86ef 0xeec1bb878d0d1a 0x104c3b683b10d1e 0x1b426643e3869a))) (q (q (w 0x1cac1dc843907c6 0x1c8c404876d0f22 0xa7c44343e386ee 0x3b403886290992) (w 0x1a441f7899f0b62 0x142c18c886b07ca 0xbbc1a684130f22 0x1c8c3b6880907c6)) (q (w 0x26fc42c884c87cb 0xf9417487231016 0x1db440483e305de 0x244446e43e78f22) (w 0xf9c21c84e19426 0xddc3c883e505d2 0x1db440483e305de 0x1c441483b487cb))))) (q (q (q (q (w 0x144c3dd43e780da 0x104c348868d0a16 0x11fc14c8813069a 0x1ac45083ed0626) (w 0xe5420083b50b62 0xd34209850b0a1e 0x1e341f2878f105a 0x1db439183e706ee)) (q (w 0x1c5628787148a6b 0x14d41f4806b0aaa 0x104c175872307ce 0x1e341f2878f069a) (w 0xf9e3b683e306ee 0xf9c40589bf0841 0xf9e404876d0e46 0x1c52210c3191445))) (q (q (w 0x10843c7853585d6 0xddc3c683e50876 0xfb4035855500e2 0xbbc1f382e90632) (w 0xd34209879107c6 0xd363b687231012 0xdde287851303cd 0x1db439183850699)) (q (w 0x1f4c1c28818869b 0xd340ef8435007a 0xc04431888a87c7 0x3a405083b50772) (w 0x1f4c0ef8435070a 0xf8c342834d007a 0xf9616781f687c7 0xf8c3e9885f1009)))) (q (q (q (w 0x20fc09a43e7869a 0x1b414a4413869a 0xd3441f81308843 0x1556050834c886b) (w 0x104e1f184130e3a 0x1c5609a82c70841 0x18a421a841301d6 0x26aa209c3e3069a)) (q (w 0x10d61f683eb0722 0x15c3d642ff85fe 0x1f3c346472386aa 0x132414f87e28e57) (w 0xfa44cf83990b62 0x1a4439181f5035a 0x1a14285851305be 0x1ac098806f00da))) (q (q (w 0xf9c209809f0c22 0x702391c34d07c6 0x1fa450e818f02de 0x1e360a8840a8edb) (w 0x1bc391834d07d2 0xf9c18c806b0262 0x1caa391c34d07c6 0xbc422e82e91136)) (q (w 0x1fa40be876d0e46 0x1a1428988070632 0x27c30880a1010a 0xf9c209827d00d6) (w 0x1bc1f683e3069a 0xf8c1a6885d00d6 0x10e41c387008e47 0x1c8c38e834d026a)))))) (q (q (q (q (q (w 0x14d41dc470187c6 0x1a34217807100e6 0x24ec420876d0e02 0xd3409a841304fa) (w 0xf9c391871d0d12 0x28841aa441387c6 0x972380c8790a6b 0x24ec0388a1d0592)) (q (w 0x4d4391871d07ce 0xf8c1a681f50266 0xd5437b83b68e57 0x1eb40ab834c8def) (w 0x1e460aa83d08f1f 0xed4099878f069a 0x4d403983b905de 0x1c741f383e3069a))) (q (q (w 0x13443ff42ef8e46 0x1334347868d0ea6 0x1cc1778353090a 0x104c09a872b00e2) (w 0xd341f183e70e46 0xf8e14f869085df 0x1c8c38e80a105dd 0x217c1a642ef869a)) (q (w 0x2843be43e78fa6 0x20143e9834d0827 0x1cae1c2884a8e47 0x13323c7c3830999) (w 0x1eee1c184c50472 0xed443583011115 0x2841c287c18772 0x8b44f483228f9f)))) (q (q (q (w 0xd323f1c0eb10d6 0x222a3f3c7d301d2 0x1f3c1a647ed90d6 0x103c208864d0ca6) (w 0x1f3e3f387d305de 0x97a215c3c70855 0x27c09a47e78312 0x1fbe1a687cf007a)) (q (w 0x19c43ffc4d10f89 0x202e0be824e9013 0x19bc404c8090ce5 0x24c2c687ef0c1a) (w 0xd343e7803d026a 0x1e323f7c2ef081e 0x13241f4886b0732 0x4d4036806f0fde))) (q (q (w 0xd343e7803d0262 0xd343e7803d10be 0x7d23c6c34d01d2 0x1f3c01e8133059e) (w 0x1cd412e47ef869a 0x1fee3fd867e9023 0x183c3b68485099a 0x32c3f781ad1022)) (q (w 0x24ec03880e70c4e 0x1f3c01e813500e6 0x10343c68661069a 0x1fea3b6c2ef081e) (w 0x1fee07386270196 0x1324409c39709bd 0x183c0c781710ff6 0x1cc038887905ea))))) (q (q (q (q (w 0xf943f781ad1022 0x4cc0388073076a 0x1db4330803d026a 0x10343c6840f069a) (w 0x1a021f2c7cf05de 0x2841f2476d9336 0x103c206878d0cc2 0x4ba177c34d05de)) (q (w 0x1f4c1a680a11276 0x6740c543e58e3a 0x4ca22fc45f08d2 0x29443d478d8142) (w 0xf9438e82ef069a 0x19f410083768f9f 0xe42b685f302fe 0xbbc3e9834d004a))) (q (q (w 0x1f3c30783e51082 0x163c3b6867c86ef 0x183c1bb81330136 0x19d41f288410f9e) (w 0x79a1bbc71d069a 0x1c2c01280390d82 0x5fc3e9850f0a26 0x184434582ef0bea)) (q (w 0xddc20688410f9e 0x115a1bbc34d07ca 0x270424343e585d6 0x3a4410476d891a) (w 0x1c8c1bb831f069a 0x4c43d986908f9f 0xd3417785f506ee 0x205a3d9c7cf0d12)))) (q (q (q (w 0x144c3a58629035e 0x1a2417785f50a1e 0x1b401c80250f9e 0x1c8c3d980e9025e) (w 0x119a391c34d06ee 0x28440447b3861a 0x13223e7c76f081e 0x1bc338866f105e)) (q (w 0x1f3c3b7840f0142 0x1f3e036834d0e46 0x25423f7c0a10b19 0x11a2094c34d0252) (w 0x4a43e747fb85ea 0x4a404987ee8253 0x4a61a68723081e 0x4a41a6877d06ed))) (q (q (w 0xd5c17f83528253 0x4a4074813085ff 0x117a094c377069a 0x55c360437785ea) (w 0x1b061778129069a 0x1c8e346821711f1 0x13343bec42d08b1 0x143c28987230f9f)) (q (w 0x48c1dc82eb0a16 0x5fc33a8129069a 0x184434882ef0bea 0xbbc37488410b62) (w 0x1c8e094834d0246 0xa7c3e787b90cfd 0x142c28785130ea6 0x10342f9817f0196))))))) (q (q (q (q (q (q (w 0x10342d7860f05de 0x1ba41dc82eb0e46 0x36c03880731082 0xbbc074893b107e) (w 0x1c8e094834d0246 0xdc23a9c6cf10dd 0x10342b647cf8662 0x10342f947ef8ade)) (q (w 0x155409a48098bea 0x1a4a2aac723069a 0x1c8e2228447136e 0x2322404c2ef1011) (w 0x1bde17a88510dee 0x2046345840d0cf9 0x1a1240bc2f508cd 0xeda410c6530822))) (q (q (w 0xf9a414c30d0606 0x6bc14043e78aaa 0x20b6248847c8aab 0x4a41a681270e55) (w 0x1fb2395c7d307ce 0x20be1dc83b505e6 0x2084395883f870a 0xf9c09381250fa6)) (q (w 0x11ca395c129069a 0xe1c21e44739052 0x49c09289fa8fa7 0xd341f3872b0252) (w 0x202410088109043 0x143c28988229023 0x1fbc4088809004a 0xd341f3872b0072)))) (q (q (q (w 0xd3c3b648599042 0x8ac03a843b0772 0x216438b86e9044e 0x4a409382ef1082) (w 0xf9c410834d0e56 0xe3c414879090bb 0xbd446489cb08ce 0x4a41a6812710ba)) (q (w 0x11a2233c3e70e56 0x1e4617a88c90fa6 0x216438b82cd04bd 0x208423387911082) (w 0xf9c3958129024e 0xe541da4467869a 0x20443f7471786f6 0x1cac1a683e70072))) (q (q (w 0x94287851303ce 0xf9c404846702fa 0x494093872b13f6 0xf9e094834d07ce) (w 0x119e1f382ef0ea1 0x16341ff87dd0ce1 0xd340a881550b5a 0x103c1f38129026e)) (q (w 0x1bc09a472b86ce 0x19ca3c8c0e90ea3 0x1cae20783e70e56 0x9723e9c84f0cd5) (w 0x1f761f68075059a 0xbfa3f7c34f08d1 0x15aa404c805100e 0x4a41a6872b02ae))))) (q (q (q (q (w 0x1c72395c40f07ce 0x78a404c3e71012 0x3a417f481182fa 0x1c74402834d1043) (w 0x1c92414c68507ce 0x1b042338829004a 0xc4c23e47258e56 0x143c0d784910e4a)) (q (w 0xe8a392c4670a16 0x1cbc34343a3842e 0xd34400868f086e 0x255a414c72b0252) (w 0xe8c3468829092a 0xf043928689100e 0x1644348868f1002 0x4a4177834d02aa))) (q (q (w 0x1cac331871d100a 0x1cac308827d07ce 0x49409387dc8747 0xd341f3871d0252) (w 0x1b243d6895a824f 0x1a141f3880506a6 0x201c24581270e56 0xf9c0d681af0d12)) (q (w 0xd340ab83a308ce 0x119a093c72b0252 0x49c39586c1107a 0x1c7441088048253) (w 0xd34395868507ce 0x1a42094c129004a 0x49c285850f105a 0x4a418f86890626)))) (q (q (q (w 0x1cac1f388050e3a 0x4a6036825a824f 0x20240df43a384be 0x6b40e681e5004a) (w 0x144c11382950532 0x1a1423382ef0a1e 0xd34075872b0d82 0xf9c38e81270ee2)) (q (w 0x207422f868683cb 0xfb418f834f087a 0xa5c1168075035a 0x3ac23382ef052a) (w 0x184438e81270ee2 0xd34402802503ca 0x1a420f2c72b07ce 0xfbc34484958fc2))) (q (q (w 0x1d41f683e9063e 0x1c74093877101d6 0x1cac1f3834d100a 0x944f981e50536) (w 0x1b04233850f0a26 0x1dc41a680eb0e56 0x7961f3871d024e 0xbbc03680eb1231)) (q (w 0x4d439586851012 0x49c3b880eb03ca 0x10841f3871d069a 0x1dc407581e5026a) (w 0xf9c38e834d024e 0x19b4207868a824f 0x1a1a093c12707ce 0x1bc26441e582fe)))))) (q (q (q (q (q (w 0xd3604687e485df 0x12321f3c06b0265 0x170a233c489065a 0x47a285c2bf0576) (w 0x79430846c1806a 0x1c7604883a683cb 0x18cc2eb80cd0b71 0x144c28689d48e4b)) (q (w 0x1dc610685788e57 0x183a3d6c0eb0531 0x170a3eec627056a 0x3a43b447438e86) (w 0x1f9615d89428ed3 0x15223edc4d10fb5 0x144c2134549862a 0x201e1ba88bc900b))) (q (q (w 0x202615e82b90c0d 0x271a1e7c50b079d 0x159c1fa85a706be 0xdc3ee80db0c46) (w 0x1c2c3b4812f007a 0x18cc3f286390126 0x1dbc15a876b0c52 0x20243a1450b8a26)) (q (w 0x17443b3817a903b 0xaf43b38a349043 0x142c1e7881d1042 0x9dc13c82c1059a) (w 0xed42e5450b84e6 0x13023b3c3bb077a 0xd8c427482986ea 0x20f62e8817a905b)))) (q (q (q (w 0x1372420c3f90a01 0x1d7a42cc4c711ba 0xfd43f0485d87fe 0x21be0c781f290c7) (w 0x24c43dc0e70269 0x222e01e818c910f 0xd8421348938266 0x14441b089989143)) (q (w 0x264c17b48f38a26 0x98403889509233 0x25d621b84609287 0x67e0cf819903e5) (w 0xfb4435803d0645 0x214e26888529333 0x26a61b083670cb1 0xfdc2df49ab884e))) (q (q (w 0x39c31449c187ea 0x144c2888348938f 0x18b40bd49d585da 0x1cd6052873493d3) (w 0x27ce2fa82b7138d 0x189a445c8c91115 0x237e28985a711be 0x144c46f82b711c1)) (q (w 0x168c0a3858291bf 0x161c0a385a691c3 0xeec46f88e1056e 0xed407480db13e6) (w 0x222c42581890a16 0x1c413087350332 0x15fa39ac0a500e6 0x163a445c5bd078e))))) (q (q (q (q (w 0x4ba46fc681078e 0x1cd639a80a5059a 0x23b2470c3630691 0x1c6431948ed8a26) (w 0x27ee461863293e7 0x283e31483f70b4d 0x5ec50482b50c59 0x28861e387189427)) (q (w 0x288e15a87350edd 0x144c4f9c3c713e5 0x288c31b850b0b0e 0x14842a781b29477) (w 0x28f606d87768367 0x28ee5118a3b0c51 0x1e3251fc3871095 0x28ec2b38157006e))) (q (q (w 0x1cd451186070fca 0x1e3607387768e6b 0x21ac19147358e6a 0xb3439a4a2387da) (w 0xe144cc885e8e6b 0x4d242fc1bb01d6 0x10c09a49998142 0xaec3074a3b80da)) (q (w 0xaec3084a418be6 0xffc4744a438bea 0x16bc1ff8682948b 0x210c32d49c19382) (w 0x1ebe1e387ae9087 0x17fa523c3c113a1 0x17c2524c6190576 0x1dba525c60d0576)))) (q (q (q (w 0xefc4c24a4d8576 0x293e28985830c02 0x16402f83350045 0xfbc3af860294a3) (w 0x4bc300806f1056 0x1f8a529c29b079e 0x8b447b874b063e 0xf3c529812f00de)) (q (w 0x4bc2108a4d0c0a 0x21fc5274421879e 0x180c2fa82690782 0x29043b782bb0b06) (w 0x2143c68a4b0842 0xf3c049806f00da 0x1592210c3cf025e 0x23a23f1c5630576))) (q (q (w 0x39c2104a41828e 0x27842b24421879e 0xffc4e449e1841a 0x175c2b085dd0b9e) (w 0x1f842ea4a4d841a 0x9f40f98711149f 0x17741ff829b03be 0x293e49b8a4e94a7)) (q (w 0x173c1ff806b00da 0x293a52ac5d70bba 0x295405f806700ca 0x20f41ff8a530336) (w 0xa942eb85dd0b9e 0x1084168829b054e 0x1604526850b0b42 0x293621085130b42)))))))) (q (q (q (q (q (q (q (w 0x2fa4f0c51313c1 0x10ec4c7806b00ca 0x66c283848f0912 0x14340dd81f3145e) (w 0x28c414d84210c3e 0x1f8430b4a3185a2 0x2784168829b1462 0x187c308813d07fe)) (q (w 0x16942c2850b0c32 0x28c62108a4d057a 0xffc49b87e10b2d 0x16642cf859100da) (w 0x39c168829b025e 0x824503817a949b 0xa52527c1ed040a 0x39c5278a4d0582))) (q (q (w 0x108407389450b26 0x1c2c518876b0afe 0x251414a4a319462 0x160406e82a9149b) (w 0x294e5188585057a 0x295641e82bd1411 0xaa416881ed0a55 0x294c2858a310842)) (q (w 0x43c19c802094af 0x88452a4a598216 0xaa416882050412 0x28c452984210a16) (w 0x296e070829494a7 0x234c51882a914a6 0x289a469ca3114ae 0x6ec2464a278376)))) (q (q (q (w 0x249e26789269463 0x4c2529c08d1071 0x207c5114a5781ce 0x297e0738a4c94bb) (w 0x1a2a3d5c9c10f55 0x26aa24ac689092a 0x15da4d5c5130296 0x15264d585750a92)) (q (w 0x196432b87e10cbd 0x1eac01284950a92 0x1a0c3f0867c892b 0x234c3d584950cf6) (w 0x297c154829b006e 0x295c01e81bb14ba 0xa6224ac0e70842 0x12560738495128a))) (q (q (w 0x15262e782bd0c21 0x22ce28985111165 0xfb44d5c0750529 0xc542e68a5d81da) (w 0x22ce2ea88b30626 0x22cc15e81410e7d 0x6ec469851306be 0x12542a484210a56)) (q (w 0xaf42eb48b3804a 0x1c642b24a5f8c32 0x182c30e803b078e 0x1582530c513057a) (w 0x17241e3803b0e32 0x144c4598a610bb6 0x297c2a4842111a6 0x1f5c27248b3892a))))) (q (q (q (q (w 0x29862ed85d9078e 0x187c30e87af0c35 0x1cc2648a61057a 0x29543e68235047a) (w 0x152445981f70332 0x108416882630f6a 0x1f3624a88d3014e 0x234c09c851311d1)) (q (w 0xaf42d2861f07fe 0x187430887cd0552 0xffc52048b3857a 0x176c2ee85a10a92) (w 0x144c3e682a91166 0x13223e6c49511a6 0x1522459c9cf00e6 0x234c28985db1442))) (q (q (w 0x1f34106856114be 0x2782474c4950842 0x152407080ed1382 0xaf42b2813f052a) (w 0x2954152822111d2 0x834102820914be 0x125446984210f9a 0x12562898a448843)) (q (w 0x67a3e6c46d08a9 0x302469c16f0382 0x3941f448e98016 0x2906186847493c3) (w 0xfd42e64a45834e 0x126c46485d294c7 0x1b72532c5d70eca 0x1682186c30d0602)))) (q (q (q (w 0x173408984ed1082 0x137c11f838900e6 0x24fc03489af099e 0x123c19b833b0bba) (w 0x1744171831b12fa 0x127c28a4841886e 0x76408985a094cf 0x123c24b891503b6)) (q (w 0x21da48ac5dd09da 0x29a60b781b708ea 0x61423081a303ed 0x1de4534883d037a) (w 0x8ac03885c5122a 0x17344aa834f045a 0x131437884d9073a 0xba444c88dd0702))) (q (q (w 0x10dc2e882f11082 0x172420b86e48703 0x20bc2e6439d8702 0x264c17b8a65073a) (w 0x174441e81bd030a 0xe762e28381086e 0x20bc19082e3127d 0x6dc43b830305ee)) (q (w 0x1b43a1839d02de 0x1d4112822b00e2 0x8b41c084370ba2 0xb741c489468607) (w 0xc0c266838705ee 0xc0e1c084370906 0xb7c49f83890641 0xc0c23383810ba2)))))) (q (q (q (q (q (w 0x20bc17b439d886e 0xe041be807100da 0x119c1ce82e911ba 0xc8421b85d10606) (w 0xe0421b830308ce 0xc8617189548607 0x24fa1bec85904b9 0x10dc2e883870642)) (q (w 0xc0e1c082f70606 0xf043fb825d0b85 0x1bc03480c50b02 0x133c49f84dd00ea) (w 0xbcc18285cb135e 0x176c18182df0602 0x2552181c4370ba2 0x674241847505ba))) (q (q (w 0xc0c36e843708d2 0x1bc12e845e8643 0x8f42e884d9127e 0x10dc18189af0472) (w 0xf5c1fa85ce8703 0xe1c2e6874109de 0xe040ef87110712 0x136449f85dd06e6)) (q (w 0xc4c21b85d1135e 0x137a190c32112fa 0x1d426383210726 0x8ac22f4381886e) (w 0xe4c1c084cc8727 0x674190883d036e 0xc0c36e843708d2 0xe060ef845e8643)))) (q (q (q (w 0x1d449f82df13c5 0xc0e21b83030ba2 0xc0c26388dd13c9 0x10dc190848908ce) (w 0xc8618f83528607 0xe4e2e284ef0bb9 0x20721cec50b0185 0x120e15a827d0ede)) (q (w 0x17461de83c10b21 0x17442ce83bf0d1d 0x198c1e3858c8e83 0x24561e385809083) (w 0x115a4a1c09f1285 0x2104338445785da 0xefc346497d8e82 0x1cd44be49e38b36))) (q (q (w 0x25e6052897893cb 0x16042ed83c70b9d 0x27944bc897c94d7 0x120c15c8a6b0776) (w 0x554033839c92f3 0xeec3b7809904ba 0xad615a89790a16 0x56c2b089d90b41)) (q (w 0x174a1cec13702be 0xbac0be81890e5a 0x172c04e83b704be 0x173c2ed85d7077a) (w 0x142c15a87430f02 0xeec28882b912f2 0xabc41e42b584fa 0xe143b3472d8562))))) (q (q (q (q (w 0x1d0e1de85cb012e 0x7da3b3c3030bb1 0x1b220cec1a3033a 0x24b20d1c2dd064a) (w 0xbb441c43258272 0x10e40c2817a925b 0xfa43d54979888a 0x13f428a49d987de)) (q (w 0x14c42a244fd8846 0x104427e84b28a8b 0xc1400744b386be 0x27961db80c709fb) (w 0x252449f83ad0799 0xeb621b830d1436 0x12ca45fc1bb117d 0xd7c30544b3893e))) (q (q (w 0x8445044a6d8c32 0x33429f4a09841e 0xa7c06682828a7f 0x29c604080c894df) (w 0x90a539c0350c15 0x141403c8215099e 0x13bc14f80f50506 0x3d6252851480f3)) (q (w 0x28d2404c4211011 0x17444204a3584e6 0x12e625c84d68ba3 0x261226bc41d0e39) (w 0x13b447c471d882a 0x106620c87209083 0x24ca390c4171249 0x143444f48f9883a)))) (q (q (q (w 0x24963c9893e913f 0x261a465c40f1195 0x52c215493389e2 0x22ae16e88aa8857) (w 0x259a49fc41507b9 0x106c1d2441d883a 0x12b628784ac874b 0x1062287c40d0849)) (q (w 0x10544dd44198572 0x259e15e88f8882b 0x22ca4c3c4111341 0x10444c848b3845a) (w 0x256620889589343 0x1c02483c417120d 0x5541ce4701807a 0x26ee15284de873b))) (q (q (w 0x29d6348813d0b7d 0x29de46e84df098d 0x2962485c49b1215 0x1fe157807f01b6) (w 0x201a53cc23f02f5 0xbfa403c50d01a6 0x144c47d4a7b863e 0x197c1b0857c94fb)) (q (w 0x157c1b085aa94ff 0x2a0e15a8a7c9503 0x9c4542c26d02f5 0x2a2614f875e950f) (w 0x108a545c09f1151 0x11244a34a8d8a26 0x212a4a3c44505ca 0x1cd4547c25d00ea))))))) (q (q (q (q (q (q (w 0x9c4136896c9523 0xe9617683a49527 0x2a5632f82ed0d51 0x25423fcc50d0ff1) (w 0xbb44704a9781b6 0x27c115826091c3 0x2a6e09b88ec9533 0xbea548c0a51521)) (q (w 0x29e254ec7010346 0xfdc4034a799062 0x2a7e39a8960900f 0x11d249fc313127d) (w 0x10f2550c4611326 0x111454381b70456 0x97c13082711542 0x21fa551c1f30906))) (q (q (w 0x10f415c85db056a 0x9b441e8aa1036e 0x27c037826304e2 0x7cc551806d04b6) (w 0xe8a551c4830572 0x1cbc2e94aa5950e 0xad415c85d70bb6 0xad43974aa784c6)) (q (w 0x1a1a555c2631553 0x984038812f12fe 0x15cc32a809f06c6 0x120c15a85131556) (w 0x19c4470857a92ff 0x14444bf865d0d4e 0x238639a80250a26 0x1c40978a9b0d15)))) (q (q (q (w 0x15dc32c809f04c2 0x2a9c01b803d11c2 0x7dc5518483056a 0x23b2470c4830746) (w 0x176a4bfc137056a 0x6242e985d71552 0x2a6e15c848311c2 0xd4c02e832f0045)) (q (w 0x17242b0803b1062 0x173c1ac835f06ce 0x17742d083ff0846 0x98c168872d0b9e) (w 0xae428985d71536 0x120c4708183056a 0x2a6e545817a865f 0x2a8e354846d0d79))) (q (q (w 0x2a9e04f896112a1 0x1942554c32f0906 0x1b3c343866308ae 0x198c4ea865088af) (w 0x224c09980250d0e 0xcbc55482550e6a 0x238424181830312 0x36c3d5842293ab)) (q (w 0x9544ea812f01d2 0x238415a85131552 0x1a3a4eac32f0906 0x2aa635a865d06be) (w 0x15dc555c0370e15 0x19643458361155b 0x98c15a872f155f 0x6240c188931552))))) (q (q (q (q (w 0x120c4708aa704aa 0x1a1a397c32f13aa 0x1cbc557865506be 0x275455382551126) (w 0x23840c48183065e 0xf94500432f8906 0x15bc1b1865107cb 0x5f428886cf0d0e)) (q (w 0x55c24188e10312 0xf92397c359065e 0xd9c2bd856908da 0x144439786e706be) (w 0x120c470818902fa 0xf961ac832f02ae 0x6dc3598a871251 0x19b433e81a3100e))) (q (q (w 0x1dd454f80e905f6 0xf450081f5013e 0x16e434585771352 0x6241ac83e50d32) (w 0x55c0a8848311c2 0x10a434543e5865e 0x144c1978137056a 0x1054346472f87ca)) (q (w 0x24a421486630cea 0xb840d181b7150e 0xad428982eb05f6 0x3a41f2832f026e) (w 0x7d404f8135153e 0x120c4708189007a 0x5ec5438a8a8347 0xca41b881b705c2)))) (q (q (q (w 0x14640d18a010e02 0x27c09a8a9f01d2 0x6240c1803d03ea 0xcbc0ab848311c2) (w 0x10a428884568347 0x5f415a85131522 0x4dc24188e10312 0x68c39783e5065e)) (q (w 0xbee09b8a828347 0x56c2b087190b01 0x177417d85a102ba 0xcbc15a85130b9e) (w 0x68e15c81a30bae 0xe417dc09f0265 0xd7c1b385ef0ac6 0x144c2128423026e))) (q (q (w 0x9f43c08483056a 0xca615b81a30bfe 0xfd42d189810be5 0x2542197c3ef07fe) (w 0x17cc0a880df81be 0xf961ff83f50b46 0x9f43c085f50652 0x181415b84830346)) (q (w 0x12220d1c2b70346 0x55c3854329837a 0x17bc2b18039082b 0x115e2fa835f06ce) (w 0xad454645ef8846 0xcbe19786048e5f 0x84c0cb89bd04bd 0x1e0415a85131526)))))) (q (q (q (q (w 0x158c24181a304fa 0xf943ad4807856e 0x1cbc197880702ea 0x1e040d1848308ae) (w 0xadc2ff82b704fa 0x1582197c2b70bea 0x83416582cf154e 0xcbc0d184830572)) (q (w 0xb2454d445786ce 0x1d34342809f0266 0x15bc1b182050412 0xcbc0d18483056e) (w 0xcbc0d1820d08ae 0x15bc1b18650856f 0x1cbe13682588593 0xae422b82b70b9d))) (q (q (w 0x115e10e825a856f 0x14440c488850ba5 0xcbc0d181fb0906 0x115c15c85db056e) (w 0x120c102883d04da 0xae419781a30412 0x12242338496856f 0x814104817a88af)) (q (w 0x1d3634e817a88cf 0x25823c0c91908d1 0x201e04f8775013e 0xb3c12f81ef0265) (w 0xcbc0d184830596 0x13443394885856e 0x27c44248938cde 0xe8a15bc483056e)))) (q (q (q (w 0x8141048699150a 0xcbc0d184830312 0x9b44034885856e 0xcbc15b869908ce) (w 0x1a2a470c4830346 0x8342bb813112fe 0x68c19788e10cb2 0x8743974919856e)) (q (w 0x24640f7809f02f6 0x1a6410482050906 0x1cbe15b81a3065e 0x19b433e87210d65) (w 0xad454880e91252 0x238432c88850d46 0x1a64397846704da 0x120c0d1832f056e))) (q (q (w 0x68e15c82b70bae 0xad615382a502f5 0xade0ba81bf0f3d 0x216215cc09d04b9) (w 0x61c21c432f8452 0x8a44cb848394ee 0x1cbe36383e88e43 0x65e4d88197132d)) (w 0x1a7a442c445150d 0x1a7e34e869b09a2 0x8e182f6 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1769950939722104838),(21,33249039131134402605867025),(60,31240590312484671468248254063212470298),(63,6678496061790367228048),(85,26597548735744645909323783),(111,986388934446801053),(120,95663820357678),(122,549497984720027695),(136,990895282853224588),(147,95),(148,101167352037527),(150,720663362091008142),(178,10994736881380184383498),(179,1378164162030895155),(182,14315123789751604543522),(192,10847144907794660253702),(203,73450729886136926427553966),(206,128104850071694),(207,101716571013289),(209,516155),(213,70124486732194071539032209),(216,10994736874783114616842),(217,282281160255261575416230772770),(228,534855082268607234828854222862),(242,1035927976296177703),(268,194620672491619),(346,125357010673832),(347,1053945129424298158),(348,968375087236792473),(356,927820695659610193),(365,14794739153262386675778),(375,134156727500951),(380,8486475169637500305608),(381,100616052662414),(383,8412701699742960402574),(385,1094503917570736158),(390,1094503917571219657),(395,12175328513094859710474),(400,1058466322915647630),(402,28412044404923949471973401),(404,8707921672960638042284),(407,1094498966815842487),(418,109962371203209),(422,4464503913093844484121),(443,8523413693780991590574),(446,1094498966547349654),(448,1040455772025569327),(453,98417029406873),(457,102265185591326),(462,48664909506187461743329310),(463,102816283861146),(465,12349530278),(466,463919145969926223),(470,1094503917571309785),(473,8412683686993852940441),(487,100067236364351),(496,69823804902812966394978326),(497,52780652257309),(498,55314776430448002405736494),(499,87971601801358),(515,14832844956),(516,8486466158039662133329),(521,120410952958111),(522,10671497358),(524,409860003831472142),(526,3210012709596625575950),(528,102816552321087),(533,4464621025928092524561),(536,194621209395299),(537,436879402505281550),(538,8412701700842472407194),(540,15705358563),(541,16242229475),(542,16242262243),(543,16443482301),(551,1058459725644046478),(553,896276805966422114),(555,129207784276138),(559,1040455772025569454),(561,8560329705973257412745),(563,125356406612143),(569,128108541436054),(570,15638003880),(571,102816283877533),(572,563012083009732682),(573,6309335972843594014818),(575,6309335972843526832202),(576,1058460275534569670),(577,73450877442072918235619495),(585,16443654356),(586,37783396411906800039993369),(587,15906472108),(598,2535603294400293739227754827317336),(599,1067415241476603984),(600,4464621033075992485936),(601,309519165554813892500698562607),(604,1819521877275213875),(606,4612231017211802476632),(619,396364601467789343),(621,16443654324),(622,16443408569),(623,16443408564),(624,1094498968695120082),(638,109412682432649),(639,1040450275608510671),(645,12416393279),(647,436899747497443360),(651,1751936541212622854),(652,1035945575932575886),(653,282282369181081190045405478946),(654,1823994135250550790),(655,123615100291544634567647238),(656,15089887040847405711394),(659,3318037),(660,14647165200672710262850),(661,12617998506),(664,3350827),(665,3186995),(666,8634058125027915120782),(667,3350835),(668,391843406298734618),(669,14315123807345938333762),(670,14942313105852063088706),(671,4612167936026263937053),(672,1035906536960811024),(673,15052993570294320398402),(674,2711851),(676,100066162114623),(677,396364600662482975),(680,134704738697353),(681,4243165518152532975642),(682,36876185380734129878220847),(683,1040449725517127863),(684,517972787932676158),(685,14564376781),(744,117657945710681),(759,430851192642043078680024645678),(763,126457998663854),(847,16242221173),(863,1094495120471548102),(864,28412671625756449282711574),(865,126457662546031),(866,14430150809),(867,125359158403281),(868,113813011112078),(869,15436464239),(870,33247747651866065744683025),(871,126451421356128),(872,126454038577241),(873,10201464921),(874,103366643826839),(875,3357699267022003896351),(876,932357836364963985),(877,119311240405144),(878,1094503917638443206),(879,1026940026482163865),(880,544999334170386520),(881,8486484160886587252763),(882,495447642164674619),(883,1035907085978312785),(884,1035928531555958934),(885,409860003831472150),(886,549501283859152958),(887,752161617890566242),(888,1058466873409683663),(889,1040456873416392902),(890,1094495670428688586),(891,8523422700980246069390),(892,8412692695292820635790),(893,1026937277300465809),(894,133603012305046),(895,133603012305049),(896,8634058125027579388063),(897,1094477526137757846),(898,981870488190722141),(899,87971601817742),(900,1103448436743397464),(901,10738720910),(902,103366643826847),(903,133603280773279),(904,8670739917045080899614),(905,101712946692184),(906,842261651675889806),(907,121510465020054),(908,4169401061505165893649),(909,15435948139),(910,517963990832963606),(911,120960977617055),(912,73450877460089516103991465),(913,125908511481958),(914,837756402579406875),(915,1094498968695120022),(916,4612122917623988445215),(917,3579078218551902052378),(918,851272699154243614),(919,8412701705241055862938),(920,28412044404924499361996814),(921,7895931630504640978999),(922,118209916428351),(923,7490080713748104462364),(924,1044962122311065775),(925,968361891486441614),(926,932341340871843994),(927,55009703884198276164223001),(928,10201276503),(929,66194518484145509484929054),(930,119859250683962),(931,86322065391674),(932,1040449725382910154),(933,1053945129088696474),(934,98967590600824),(935,128657021952174),(936,116009148301454),(937,69517846858858389348024376),(938,6604483851631446155290),(939,1040432131183337622),(940,117659958714422),(941,98967925784622),(942,932341891634380959),(943,563016481593065532),(944,963869287847886934),(945,98967590600828),(946,113260301770782),(947,1058472916629209118),(948,120407261962393),(949,102815075917977),(950,1058470170803519662),(951,12215115830),(952,1089968428347703312),(953,1062978718233223343),(954,932341340804694166),(955,118208238706842),(956,1094504467595583658),(957,5866749241203313983512),(958,1022377595465416742),(959,1094503917571162290),(960,1040455773099507878),(961,128653464559646),(962,1040432130981970062),(963,1035941174596984862),(964,1053955573106466846),(965,563013182722654270),(966,118210050654367),(967,1094498968963571890),(968,120410684514446),(969,16309330130),(970,4058499894839288782862),(971,517946396431925270),(972,15704383591),(973,100617059377294),(974,8486340030308973068315),(975,102816619602090),(976,102816686727318),(977,102816686727321),(978,15704899695),(979,1026942225236975816),(980,128654538301536),(981,14631010397),(982,986391134678106271),(983,4612231017210728349721),(984,544965794837291033),(985,1040450824424702118),(986,101717040799896),(987,544999332425170969),(988,36876480528639309231087642),(989,1094498968963571893),(990,37783433377478385054007338),(991,1026942225639629000),(992,8412701704141543784598),(993,8486484158686758821927),(994,544999333096251417),(995,4612235521361185693788),(996,4501528034770401321015),(997,87971601817750),(998,4464621033075656900646),(999,121510062260368),(1000,6309281903255692296206),(1001,70730056216931436008702000),(1002,128101225758776),(1003,86869271273502),(1004,119308287082633),(1005,4612231017210325721117),(1006,981886985562701887),(1007,4169459615997507272721),(1008,563012083009683516),(1009,819750799357239312),(1010,102266258841655),(1011,1040432681274695830),(1012,1053944579131490446),(1013,121510196510876),(1014,8412701705241055789210),(1015,8523413689382676512911),(1016,837765196256469035),(1017,64987511112390551941013536),(1018,990912328639144095),(1019,544999332492271641),(1020,4612208489314705178653),(1021,1040455773166624934),(1022,33249260347934903093248014),(1023,4612231017210728341529),(1024,725166957623975991),(1025,1058466322848465038),(1026,436899746759041056),(1027,932346290217803935),(1028,100066296061983),(1029,752135226322731030),(1030,1058448728581857422),(1031,4243030392569445408806),(1032,6161707950666083065898),(1033,16443449524),(1034,4501523521823851372599),(1035,1044962121573064870),(1036,120410617757855),(1037,120410953302203),(1038,102266796490815),(1039,116009215451290),(1040,56826413414915290053197854),(1041,33249260347934903160397838),(1042,252231819058208793),(1043,252231819058208790),(1044,4501528034769931788338),(1045,120960977617083),(1046,4612194984014454849553),(1047,69823878784448976383066262),(1048,103915594293390),(1049,96218677321870),(1050,5829873742162616893457),(1051,950326599302791218),(1052,436897548205604886),(1053,806178421918326822),(1054,810742502202261534),(1055,8523422703179806228630),(1056,4612095880082298912797),(1057,1089984367642452046),(1058,1058466323049865370),(1059,129207382008015),(1060,14765744330),(1061,1035946125889749142),(1062,1094495120404332698),(1063,563012083009585200),(1064,1040449725315760270),(1065,4612231017211802476600),(1066,1026942225639637192),(1067,936862535503962271),(1068,133605830893746),(1069,1094495670428696791),(1070,4612231017210728382493),(1071,8080642281020750913695),(1072,118211594494102),(1073,4612194984015663161404),(1074,120960977617047),(1075,1040450275608486039),(1076,118761685475478),(1077,120410617782426),(1078,66499000685049677957808190),(1079,8486322025807343861928),(1080,4058752127208773836847),(1081,4501528034769327579191),(1082,4612194985665601798224),(1083,8560329705972183711912),(1084,932356186829086879),(1085,102815008735374),(1086,134698295296056),(1087,8966063473609245655096),(1088,563003285842886688),(1089,1094477526070509718),(1090,124806986391724),(1091,102815008759950),(1092,3578947591070816616470),(1093,702645111263797276),(1094,8043744272225300602907),(1095,4464391319254533873686),(1096,4612235516961662402589),(1097,1089988765688963158),(1098,4169401061505165950993),(1099,1094495120471548054),(1100,133605831188693),(1101,1094498968963555482),(1102,1058466322915647686),(1103,553960348433203222),(1104,3579091739247462580241),(1105,3210012709596625584153),(1106,1094498968359362743),(1107,133056142303399),(1108,101167352160406),(1109,8486488679886492393677),(1110,8634067138824709456076),(1111,986391685037965471),(1112,71032767710572707816292511),(1113,134156727582907),(1114,3357699264821437128733),(1115,109412682498185),(1116,109413823348873),(1117,3468253615829677195286),(1118,4501442453732627988506),(1119,1103511113872875695),(1120,3468253615829677219862),(1121,4464621029226963206169),(1122,87421711687822),(1123,70427603630808318149271692),(1124,1040449725517127830),(1125,436896997308817433),(1126,1035923579994882110),(1127,716156463458951310),(1128,1099011914909311159),(1129,1053944579802652841),(1130,986376289995956366),(1131,563003285842886736),(1132,3357573150837261385745),(1133,16443408573),(1134,133605831123122),(1135,981868288160776281),(1136,1089970077414260853),(1137,563016481593163864),(1138,1099011914909311157),(1139,3579091737048439660576),(1140,65289410570967669760229521),(1141,391843957598208031),(1142,3579064710501799034897),(1143,995348850271780896),(1144,73450951463264434129682638),(1145,32342344752912631104413710),(1146,133605160050871),(1147,133605361270971),(1148,3210012722241076453390),(1149,4612122919274195189789),(1150,4612122919274195181597),(1151,120960977658043),(1152,8375384821547146109007),(1153,563010432869580859),(1154,7748434238013682426006),(1155,58829979639870),(1156,1094503916765831355),(1157,544997684231815238),(1158,133605428519069),(1159,134156727763127),(1160,118761685926067),(1161,1094501717474140310),(1162,5829855740962542395422),(1163,119309226336310),(1165,563010432869818430),(1166,87421510402081),(1167,117659421843502),(1168,120960977617075),(1169,133605360902237),(1170,133605831114962),(1171,133602609111123),(1172,133603012305055),(1173,544999332425162777),(1174,3800466176732373311510),(1175,100617260703910),(1176,8486331036855090659496),(1177,4612231017211802509404),(1178,8486331036855292018862),(1179,1058448728716075162),(1180,8560329705974331457736),(1181,127008023109787),(1182,563010432668254239),(1183,7489927583114235363354),(1184,3468402267055859392541),(1185,100616455323807),(1186,98417029406874),(1187,129207985979598),(1188,1040456873416532166),(1189,133605092802710),(1190,517974436596113470),(1191,4612194984016132972623),(1192,100616052662426),(1193,129207784677578),(1194,1094503917571113162),(1195,1058470171944542412),(1196,549501283456376894),(1197,1067478470241165512),(1198,517974437468553278),(1199,549501284127588414),(1201,517974436595875899),(1202,4612235521361185693756),(1203,391843406298734606),(1204,698105774689484831),(1205,5571340082712265613338),(1206,810743601982406702),(1207,972895731106177177),(1208,1022384193340588082),(1209,3529537925511141810234006117400608),(1210,1094503917638443174),(1211,12214255646),(1212,8634098642579275219111),(1213,8966176092744169717970),(1214,14362542169),(1217,129205167038618),(1218,4243174525351855054870),(1219,508960090381475872),(1220,8117414171977224265882),(1221,133605831098555),(1222,1094503917571236027),(1223,133603213525146),(1224,4169401061505166336032),(1225,127008761258150),(1226,73450914457170900581499034),(1227,1094477526137757862),(1228,118208171557006),(1229,4464621029226963197977),(1230,4612122919273658318877),(1231,1026942225773822109),(1232,508960090113040416),(1233,601709892008019875145216278732),(1234,102816619479190),(1235,133605831172274),(1236,113256207884305),(1237,116011094728858),(1238,101167352135835),(1239,16376553698),(1241,932332544577454225),(1242,129207784661199),(1243,1044962122311327951),(1244,932333094467485841),(1245,134704403030203),(1247,1058466323519676623),(1248,119857237205085),(1249,56825896815999337094086801),(1250,1103511116020621519),(1251,87421577068602),(1252,4169401061505434361873),(1253,127008090284239),(1254,8412701696994047139994),(1255,133603280773274),(1256,4612231017210124361753),(1257,6678442016945235722380),(1259,3209981183849343959065),(1260,115459191160925),(1261,1022377595532795942),(1262,932333094467453073),(1263,111611974123661),(1264,990912328639144093),(1265,1089954680358510679),(1266,534855083523247076908274466960),(1267,436899747228549145),(1268,837768498281513018),(1269,1094503917571096746),(1270,66196141802114401211973664),(1271,10671595673),(1272,63475320946320323218677814),(1273,56219515161046939129290769),(1274,932341891634380945),(1275,36574175444404033942659089),(1276,436896997979717657),(1277,56219515188070186161209369),(1278,1094503914618085530),(1279,122407096840658888262115334),(1280,936862535235526815),(1281,1058459725644292241),(1282,837769594638655542),(1283,102816485294234),(1284,819754100107386934),(1285,56221765636780341953028118),(1286,4169401061505165942801),(1287,837755298839748666),(1288,128655075172406),(1289,6863008549519725232191),(1290,113261912383542),(1291,4612185971318447603792),(1292,1058449279075868826),(1293,1094503917571219669),(1294,1035927981598785678),(1295,71032915207958055708082318),(1296,4464621025928226742289),(1297,1053962723422486682),(1298,1094478076094881962),(1299,8670987648019868377263),(1300,851280396406726710),(1301,553996086655254608),(1302,133605831172283),(1303,1040428282691272873),(1304,1058470170803527855),(1305,36876185524866912287842330),(1306,101716369547318),(1307,3357586662186302021646),(1308,8523422699330979070151),(1309,7600864798369817772176),(1310,118208238706845),(1311,1094501167718318230),(1312,15638143144),(1313,100067235856447),(1314,15638143161),(1315,4612231017210057252889),(1316,100067235987519),(1317,963870387493060671),(1318,846779545021571226),(1319,8412557568060398190735),(1320,53199082463666751791022216),(1321,3579064714900315496473),(1322,6715425585332479049791),(1323,102815075917966),(1324,56825859922511189674983568),(1325,103366643826845),(1326,120410080772283),(1327,100066162245695),(1328,8928935753746619809817),(1329,8043492053604476100638),(1330,7933045794488340832286),(1331,549501283254911023),(1332,71032915316044996990574763),(1333,86871619870750),(1334,927841585306673206),(1335,37783433147766762685849629),(1336,65288783476248604570755208),(1337,7600878243190485016591),(1338,85770228736031),(1339,133605830852786),(1340,9039931520748315017358),(1341,8670996655768945770638),(1342,4612122915973982584861),(1343,927820696397815889),(1344,7600761199081552486428),(1347,125356742205612),(1348,4612231017210392829981),(1350,436899747296051263),(1351,8486470661088325591190),(1354,1035941172315086919),(1355,100616052662429),(1356,133602945056927),(1358,579425459663930110099156361358),(1360,127008760987814),(1361,126452159619177),(1362,125356607897766),(1363,101167351988383),(1365,96218006151313),(1366,788217906391285776)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2573322,get4 s2573322 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2573322 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5ea48cc44502f5 0x134435949618436 0xfe433f497f8d6e 0xaf42d249818b76) (w 0x26ac4f049b18b42 0xfbc1fa860f01ca 0x108409b8513084e 0x297c2b283670536)) (q (w 0x10844d8854902ba 0x4dc40249ab903a 0x26ac15e856106ce 0x10844d8854902ba) (w 0x44a402ca5f103a 0x6d41f589df00ce 0x17340728297052a 0xaf440283ef07ea))) (q (q (w 0x26c40ae85491356 0xa6c40e8421079e 0x173415e860e900b 0x26f61ff85489357) (w 0x134430e4805900a 0x1f5c2ec49d58c36 0x27564ea82bd1507 0x2072542c1bb0a55)) (q (w 0xa6c26789d51166 0x2016402850d0a02 0x22ce2ea82bd0c2d 0xa6c4028491150a) (w 0x201652f83cf103a 0x26aa4eac52b1039 0x32c07685490e56 0x26c4517843b131e)))) (q (q (q (w 0xa9415482c314aa 0x6ec2448421054e 0xf3c40e87730626 0x124445981bb0a56) (w 0x297c40e83cf091e 0x2a4616384209517 0x207421082c313a9 0x3b444889aa93ab)) (q (w 0x26c4517843b131e 0xa94154845714aa 0x14344ea852b054e 0x2a2c402881d079e) (w 0x22cc40287e09123 0x26aa4eaca5f1122 0xa5c2a480e510c6 0x201452f881d0552))) (q (q (w 0x297a448c8911166 0x26ae45988050fc2 0x22444d889bd13a9 0x27561ff89869123) (w 0x207444881bb1355 0xd9c39f49ab879e 0x5740ad85650b0a 0x144c4d583ff1362)) (q (w 0x207452f8421026e 0xe742a4473f8a92 0x297c40e84210a26 0x22521cec73f057a) (w 0x5742b0854914d6 0x297c21081370a26 0x29c39f82bd103a 0x26c44de87e08a93))))) (q (q (q (q (w 0x22cc4028a5f0a92 0xf3c40e88910376 0x15241ce85808a93 0x27221cec73f057a) (w 0x1e8c1ce45498a26 0x160428581a30b8a 0x83c10889608e7f 0x22461148292900b)) (q (w 0x28c2e583bf14f9 0x20f40a3827104ba 0xaa415282a70b42 0x68c2e2839d044e) (w 0x29841e3887e9167 0xe7412e82630bb6 0x173c14a807300d6 0x17141ce82270e7e))) (q (q (w 0x1cfc2e788b30346 0xc0442a473f8bba 0x1182459c3b50772 0xe742ee47d58faa) (w 0x26f60a38a7c9357 0x12224e4c06b0531 0x24ca52fc45703ae 0x89c14a493387f2)) (q (w 0x29f6051825c94c3 0x97412f818712c1 0xf6449385049517 0x174c51785c0924f) (w 0x2a6e3af85da9527 0x126c24f87111525 0x2a4e16285d70f06 0x174a54fc209145d)))) (q (q (q (w 0x9f45494aa98936 0x2a4e15382a5107a 0x1732557c2ed0b91 0x13ac27685d51212) (w 0x1cfc3af85d90a2a 0xaa42d083ff0bb6 0x29aa484c29b0bba 0x13b451585cd0e86)) (q (w 0x24242e4835f0a2a 0xffc093873f0bb6 0xaa42d085dd0b9e 0x17523a1c5d71526) (w 0x13ac484c5d90606 0x6ec54f4a2b89d2 0x2ac60948a8a9527 0x2ace0c38461034e))) (q (q (w 0x2ad60d184210b0d 0x1dea55bc29b0ebd 0x5ea3bdc49f093a 0x1a540bd4ab98b26) (w 0x2af648c8a769577 0x194c0bd4abf84e2 0x19540bf860a9583 0x2b160d182849587)) (q (w 0x2b1e25484a50d41 0x2b2607881a30bd5 0x2b2e0d182bb0c0d 0x1c723dcc4f50f71) (w 0x196a566c08d077e 0x13c43184acf805a 0x21c2c64ad189ea 0x85c1254ad38122)))))) (q (q (q (q (q (w 0x5240a3855c95ab 0x203e0d1880e95af 0x183256cc0cf0b4d 0x2b4e56985850112) (w 0x4fe09f81410add 0xd1a56dc68502f5 0x1a4c0bd402d805a 0x2b7e093851495bb)) (q (w 0x13223e0c3830f81 0x107c1a54ae180da 0x240e0d1890295c7 0x2292572c4ef0d21) (w 0x23dc1c48299090a 0x6e44484ae781da 0xb041368abf15d3 0x2bb60bf834c95d7))) (q (q (w 0x3b447b83891329 0x19d43468689045a 0x1a4427684e909d6 0x6c24cacae50c52) (w 0x68c1408283002e 0x8ac177825c802f 0xbbe03682ee8507 0x1942572c33b092d)) (q (w 0xd43ca4aef806a 0xe5c24947958956 0x42c00e840495e3 0x12a428a4af3821e) (w 0x1a443c5868c95eb 0x21ce1ba887295ef 0x195a57cc2bf0e7d 0x7ca57dc4ab094a)))) (q (q (q (w 0x188a128c29304a2 0x132257ec1a30842 0x1d44884aff8452 0xbb425383489223) (w 0x2c0e27d83da9603 0x2c16291807b0159 0x2c1e06c80290239 0x24d642c893514ed)) (q (w 0xd7c32688ab12ad 0x78a455c66d06b2 0x5fc0ef8a4b0952 0x20ec53b4b098c1a) (w 0x7f4290823104ca 0x17843328b0903fe 0x18340bf81df1496 0x8a449a483b8ce2))) (q (q (w 0x13a4277866f0c4a 0x22fc47249358ce6 0x13a4277866f0c4a 0x134426a851a917f) (w 0x239654286248a37 0x1894584c22d14ed 0x13a427788bf0cde 0xfec29e48bf8ce6)) (q (w 0x49c376866c8a7b 0x6b425784889617 0x22fc2f889351076 0x10c4330854f1156) (w 0x2c2c27484ed0cde 0x113421686630ce6 0x19b4236849b0cd6 0x76429544318ce2))))) (q (q (q (q (w 0x7660dd848908ae 0x15ac01c815705f5 0x12d41af83670c9a 0x234444942fb8cc6) (w 0x1e8c4be44af899e 0x11b427186e104c6 0x37c2d6483b8ce2 0x37e1fa83ff0cc2)) (q (w 0x76452584af1075 0x10c40d186250ce2 0x10c6216866b0cda 0x2b7a41dc1cf0381) (w 0x234633988ab89d6 0x2292585c4310942 0x1082452c70300de 0x12bc4be839d02aa))) (q (q (w 0xe743998420961b 0x189413188a50c1a 0x139a399c6730346 0x189433884e3161a) (w 0x1ccc586c6730346 0x19bc585866d08da 0x10b43388431085e 0x5600a81648863)) (q (w 0x150a0b2c49b15bd 0x115a1fdc3fd07f6 0xa04399c1c3035a 0x4a43f34017802e) (w 0x115a585c1890253 0x540f34b0f837a 0xcbc452401583c6 0xf161e288e683cf)))) (q (q (q (w 0x6ca29ec3fd0a79 0x2aca0d9c4d109aa 0x22960c48aa102de 0x239e07082210529) (w 0xf42b581430b95 0x6745504b118076 0x30c569419d88c2 0x29dc42c85cb0482)) (q (w 0x8541d68133098e 0x934124866f010a 0x5f40c4860d101e 0x199c09b8b11033a) (w 0x198c2188669085a 0x127c2f884990cd6 0x13bc28a849d0c9a 0x90633681270ce6))) (q (q (w 0x254c42484190cc1 0x9401e834f0b96 0x10c43348469033a 0x23c4ff43ad885a) (w 0x1dd41fa85cb07b2 0xdcc1c480730cc2 0x19bc0428215099a 0x1834407824d0492)) (q (w 0x9041d6817d0312 0x19ac33185e10c7a 0x193424c82190a9a 0x145424f85f1093a) (w 0x19b4093867309de 0x90621684310cd2 0xb44337823f135d 0x1d8400b81eb042e))))))) (q (q (q (q (q (q (w 0x14840e1829d08ae 0x624306826704ca 0x4dc588819d030a 0x19c433185e10cca) (w 0x17c4335867309de 0x153c298842d0cd2 0x27fe13184310432 0xe24168815b1119)) (q (w 0x19bc4d784cd047e 0x7ac10a8217050a 0x115c3b08017035a 0x14842c681c3053a) (w 0x1834133826504d2 0x27fc1d681850312 0x153c298824104c6 0x19ac10c85f10c9a))) (q (q (w 0x145424c849f093a 0x19a421685e10cca 0x19c433681270862 0x148200bc67309de) (w 0x14020e1c26704ca 0x5c458442418a7a 0x10b421886691542 0x9240b5816684cb)) (q (w 0x1834132817d002a 0x1454274866f03ce 0x14dc2988673024e 0x127c21882190a9e) (w 0x189433581d90be2 0x56336842d002e 0x49c0b5c4eb12bd 0x19b4142c67304cf)))) (q (q (q (w 0x70c39981e2853b 0x79c132860d02fa 0x199428a84e90cde 0x19c433981270bc2) (w 0x10c410c854f002a 0x19ac0ec85f1093e 0x10b400b8625053a 0x5c31240158cda)) (q (w 0x127c33585f103b2 0x78e336842d0932 0x854124817d0fa9 0x148428d823114ee) (w 0x17c430681ff03fa 0x19bc0ec854f03ce 0x13a4312866b0432 0x199428a801709d6))) (q (q (w 0x10c4334842d0bc2 0x19c43368673024e 0x70a118c1e3002a 0x153c2f8860d03fa) (w 0x86433781d903ce 0x13ac27486250cd6 0x199428a80170462 0x49c218842d0bc2)) (q (w 0x54338866d0ce6 0x9b4545401583c6 0x6e4559809f0ec2 0x19a421686670912) (w 0x292c0d186250862 0x5e00a85f115f2 0x70e00a842d1619 0x70c0f1c46f0481))))) (q (q (q (q (w 0x19c42578017091e 0x18f40ec8a4b0cc6 0x1894286842d0cca 0x153433580150346) (w 0x14020e1c4310432 0x37e2b5815701be 0xbea0e1c1c30ce5 0x292c2f88af90a22)) (q (w 0x68c312866b03b2 0x18f40f1842d002a 0x1534339850d0cca 0x5c24784310432) (w 0x292c33884af0cc6 0x68c312866b03b2 0x2a2a00bc42d002a 0x16341688099054e))) (q (q (w 0x14842b5826b02ae 0x7ec0ff81fd0402 0x19c40e18263002e 0x153c2f88a4b15f2) (w 0x1994335821903b2 0x19a421685e10cce 0x540d186250862 0x1634510856a802f)) (q (w 0x10840aa81570387 0x68c3128513073a 0x189428587a283c7 0x288406f41fd8346) (w 0x17c457c81fd0b1a 0x199c0f188a5095e 0x14342188669085a 0x540d186250a26)))) (q (q (q (w 0x19cc00b84910ce2 0x19aa00ac66d0cc6 0x69c094401782d6 0x37e39c81891542) (w 0x24da094ca670be1 0x224c3e4416b80d6 0x78e33984ef0cde 0x19342b5803b0641)) (q (w 0x7fe1ac835f06ce 0x17c210cc3891055 0x126c24f86691616 0x9060f1860c8463) (w 0xbda132c0370261 0x7dc4c984690076 0x198448685ac84d7 0xa761f783f507fe))) (q (q (w 0x224c28142fb884e 0x10c624c8902875b 0x19c4237c01503c5 0x3644d985ca891f) (w 0x198458180cb111a 0x280c4aa89570626 0x198c339829d024e 0xa744ac864c853b)) (q (w 0x123c331867309de 0x19aa14ec0df0c1a 0x19cc093829d0862 0x12be248847a891f) (w 0x19ac295849909d6 0x123c31281d9056a 0x54333826b030a 0x22fc335426b8ce6)))))) (q (q (q (q (q (w 0x172a247c67309d6 0x4dc58881430e16 0x140417d846e8a03 0x49c17dc49d0c9a) (w 0x37c30686710ce6 0x19a4135856b06ce 0x1454331848f02ca 0x764312848f024e)) (q (w 0x15ac1b3884f0cd6 0x19a4339866304d6 0x1f4a135c48f02ca 0x15ac0f5836714be) (w 0x9ac104820d1542 0x198c24781650cd2 0xad4295426b8ce6 0x902237c1bb1526))) (q (q (w 0x199c0f981b7154a 0x14063128671002a 0x5428081890481 0x11bc31284370ce2) (w 0x49c00b826b0cce 0x8c412045018ce6 0x10dc1658671002a 0x13a428a82c511ca)) (q (w 0x19cc09384370cde 0xd9c3e9850104d6 0x198c280820d0ad6 0x7fc25a42318ce6) (w 0x11b40b284ed0cc2 0x8c433484390936 0x19c4339866304d6 0xd9c17d867283ff)))) (q (q (q (w 0xa74306856b0a2a 0x19c4331812701be 0x199c237862509de 0x6dc54342318ce6) (w 0x8540c4825b03e6 0x224c0f184bf0c1a 0x13bc11884370cde 0x54333846f0c4a)) (q (w 0x7fc0fd86710ce6 0x5e3398127002e 0x126c093848f0a29 0x19a20f1c0170cd2) (w 0x263a0ffc01702ca 0x18940dd823181da 0x7fc27684ef0cc2 0x5c33981e30876))) (q (q (w 0x78c468866a83c7 0x5e00b86690936 0x19ba094c1270252 0x13bc31284e9131a) (w 0x19cc09484ed0cc2 0x24d4438860c83c7 0x17c424f80150252 0x19c4334846d002e)) (q (w 0x8a4575899683ff 0x11540be817f0c1a 0x10ec09484ef0c4a 0x78c334846d03fe) (w 0x127c3388673002a 0x16b200bc0170be2 0x19aa094c7e107fe 0x5e3368285002e))))) (q (q (q (q (w 0x1c0a0f1c2c70a55 0x8a4575893700d6 0x7fc237843a83ff 0x6ec0ec81e30842) (w 0x2bac04f870283c7 0x54452641ff8452 0x16b4120c2a901ba 0x7fc44987f904d7)) (q (w 0x78c2f88a4b15f2 0x5c0d186250cce 0x4a20f1c6710cc6 0x18941ce842102a2) (w 0x7ca094c6630346 0x29dc16282a712f2 0x11ec114879f1122 0x1894288850d002a))) (q (q (w 0x19ac09484910346 0xeb400b866d03c6 0x78c33584910a1a 0x7fe00b866d0ce2) (w 0x16342e889bd04d5 0x7fc2f88af903fa 0x19c40f1866b0252 0x68c31286630cda)) (q (w 0x70c3384129802e 0x55c0aa86630cda 0x1894289839d0842 0x70e33980170346) (w 0xa540da8a871359 0x68c31286670526 0x19cc094829b002e 0x224c25f41e38386)))) (q (q (q (w 0x7f610a82290cde 0x143400a867103c6 0x70c00b81a30c4a 0x68c386862483c7) (w 0x2be433981290536 0x7f400b81e30be2 0x143431281c30ce2 0x5600a80170346)) (q (w 0x240a094c0d50a2d 0xfbc28241c38936 0x7f60d1851483c7 0x4b20ffc0cb0ee9) (w 0x23c28b412d8126 0x13bc0d18a6e811f 0xa160ea810a84d7 0x1ee214ec49b0cd1))) (q (q (w 0x1f3c1a942fb8346 0x68c14043ad8d92 0xbea237c2170503 0x13bc562448f819a) (w 0x3d60d180f4896b 0x172a25fc03503d1 0x364493450195a6 0x1e02281c4ef07ea)) (q (w 0x1d54281451b886e 0x140e27781a301b2 0x75e0e581d70915 0x1bb2290c1a312c5) (w 0xd420c45318346 0x60c1d145378c9a 0x153618580c08a7b 0x16fa2a7c1a3160d)))))))) (q (q (q (q (q (q (q (w 0x1a822b5c5bb09a2 0x196a2c6c71b0f32 0x19ea2e8c6ad0946 0x19fa2f0c4eb09da) (w 0xfd434045f189d2 0x2204307460d8d7a 0x19963d584248c9b 0xeaa333c56b09c9)) (q (w 0x2aa21d5c2d305ae 0x1c363c185d70606 0x14161fa84ed0a09 0x1ab22f8c4ed0be1) (w 0x1e1a38dc4eb09d2 0x259a181c7890606 0x126433e4733806a 0x1d5601289668e73))) (q (q (w 0x1e1e25184990cb1 0x175c38684ad0bb1 0x1e7e188800e8f13 0x26a42b4835f0aed) (w 0x26ac15e861e8f73 0x13cc35d47c9873a 0x19522f8c5f10d06 0x1ad23e7c4ab0952)) (q (w 0x109c2128367077a 0x1f561ff85488fa7 0x187a446c4eb0d11 0xd8432748a589d6) (w 0x109421483f5117f 0x239610381f491a3 0x1602493ca730b85 0x24d61d08ad3011a)))) (q (q (q (w 0x1b02326c64d0c3d 0x12a4411495f8112 0x258e3c9869a9047 0x1a224c6c69b02f5) (w 0x127c32c49ab920e 0x14e430c49ff8956 0x15f41fa856c9443 0x298e53185dc9497)) (q (w 0x29be2dc80cf0cf9 0x20a2539c6d70ce9 0x13bc3414a878a12 0x2aa60c383a2954b) (w 0xf5621283d5113d 0x16244fc4ed0c3d 0x10dc3d24ab38012 0x13bc3194b078d96))) (q (q (w 0x3643034b098d6e 0x2c461cc810e961b 0x2c4e20080830219 0x1aba552c4fb1549) (w 0x87c15c47f18fe2 0x117421c4b1584de 0x2c6600480be962f 0x1ac258dc06d017d)) (q (w 0x17862f0868309ee 0x2c7635584f70cf9 0x19f2111c2230529 0x130a58fc6b709da) (w 0xfd433d4b2186ea 0x4f445a4b238d62 0x2c9609e85a6916b 0x2b4431a84f90d59))))) (q (q (q (q (w 0x13c627886b095a3 0x2c9e17683bd1071 0x2ca62ea84f90b89 0x2cae09e81430abd) (w 0x2cb635784f70d01 0x159a597c4ef0c61 0x13ac31c4b318286 0x29d42ee4b3389f2)) (q (w 0x2cde2f08514966b 0x2ce62ea84eb0bb9 0x20d659588350ac1 0x2cae31180350b89) (w 0x5542108acb1591 0x13d42ec4b3b879e 0x1d165528744967b 0x1732552c44902f5))) (q (q (w 0x1d8a59fc5c509f6 0x1aea5a0c9e909de 0x18d25a1c4f509de 0x2d0c31c8b4589d2) (w 0x2d264ff8514968f 0x19e25a5c1430ae1 0x4ec2d84b4d89da 0x153e0a1854e969f)) (q (w 0x2d4627984fb0c69 0x2d4431384f50cfd 0x163c27d858696a3 0x14541df83d496a7) (w 0x4f42bf43d58112 0x51c2d04b558282 0x5ea5abcb550b02 0xd420e4b598d32)))) (q (q (q (w 0x162c1e3865c96b7 0x13de27b8a3296bb 0x28ce34080d90c6d 0x18da5afc67702f5) (w 0xf1c2ae4b61878e 0x109c5ae83610af6 0x15c40bd4b63884a 0x15fc0a5855e8ae3)) (q (w 0xf1c35e4ad795ae 0x2d842c34b658b3e 0x2d9e1ff85bc96c3 0x10a421283f514fd) (w 0x1adc1ff85b896d3 0x2d8c1fa8b6496d7 0x167c1df867296db 0x2dc61078b5896df))) (q (q (w 0x2da25b3cb670d79 0xd7c3694b6996da 0x2db6212842716ba 0x2dce0a1814b0b01) (w 0x2dcc2b081410ab9 0x162c0a385aa8ac3 0x16640a385b896eb 0x1e6066807896ef)) (q (w 0x2be431184ef1691 0x2be44af85d69693 0x2d262148b4906be 0x5745bcc20f05a1) (w 0x2df6157898c96f7 0x299a597cb33165d 0x248c2d385b909de 0x1db2491c3ff15f2)))))) (q (q (q (q (q (w 0x2be428a476d863e 0x21b45a18b4496ff 0xfbc57c81df1246 0x127c2eb486d9692) (w 0x5042e289031247 0x2d16212886d90da 0x13bc2ed87891205 0x21b45a281410b8a)) (q (w 0x504360865e8f13 0x211c358486d8112 0x127c47785151666 0x17740a0886d0d6e) (w 0x193a3c4caf90f12 0xabc5af48ef92be 0x1bac3274b458562 0x299c33e4b498c46))) (q (q (w 0x1e2457c874507ea 0x5044af865a9703 0x2e0e3608b4892bf 0xf542128b810d05) (w 0xefc3c4814115f2 0x19f437586329703 0x5043c48b81093e 0x79a3c4c089077e)) (q (w 0xa9c5744b81886e 0x2e1e1148ae6970b 0xa545c4c0cb1111 0xadc53b8919054e) (w 0x2240a08af9170e 0x2e1e0ef87890452 0x8a45c08aeb1261 0x2e2c3d28b369717)))) (q (q (q (w 0x1e2457c81df170e 0x257c4ff878a966f 0x13c435d486d90da 0x1c6e28a84f18e36) (w 0x258454582a50da9 0x260a4afc4451232 0x257e4af8b879712 0x257c1368b871231)) (q (w 0x1c6a4afc9b50876 0x21b44af871b8f4a 0x2240a08af903be 0x1aa24afcb370f12) (w 0x2e2633c8b879102 0x2e2e33e89850d65 0x257c5c6c5f114ce 0x2241df8af9166e))) (q (q (w 0x27fc1ea88ee92bf 0x2cbc35843d58282 0x1454597cb3311df 0xb7c2048428966f) (w 0x1b5424283d51376 0x1ac4c78ae705de 0x265c0c38a770e42 0x50457c82290e06)) (q (w 0x9c40b883bf0742 0x2ac21eac78912be 0x5bc4da843b030e 0x2e34138871b02e6) (w 0x2be40ef83d510da 0x1e244af8089077e 0x1c9c12b878e87ab 0x1e4c21b8aa112f6))))) (q (q (q (q (w 0x8ac53e42578706 0xb7c1cb82f88813 0x2be420480168e37 0x1c6c26e478987aa) (w 0x1324129884a8e37 0x21b61c1871b8e36 0x137417183991159 0xe0c4368257121e)) (q (w 0xf5457c8789002e 0x21b4138878890db 0x6344b5825e8f13 0x271426e486d8196) (w 0x213412b886d121e 0x1e3a12bc383063e 0x10e4492872700da 0xe0c12b85570e4f))) (q (q (w 0xa0c4e284de84af 0x5c413885570e4e 0x1e2400a838304ae 0xf540a08af903be) (w 0x198429b862484af 0x155e1fa89868a6f 0x2d7c3b1872913d1 0x1c9e3d58b6c8cc3)) (q (w 0x2b0455d83150cc1 0x237c468466196be 0x2d8c5b48a4b0d06 0x1e2606c88bc8e53) (w 0x1d8c4f4886d87ea 0x1982456c74516be 0x7ec16882b1055e 0x1ca40ae8b490f2a)))) (q (q (q (w 0x97412d808502fa 0xf541c385368cc3 0x1c9a3cac14104ae 0x198626684370cc2) (w 0xee2468c2b116f5 0x243e12f88df88ba 0x1c9e39388d10e51 0x198410f895f82f6)) (q (w 0xe5c47a46618f26 0x198411584c909ba 0x95c29b80a70f2a 0x22b2330c14107aa) (w 0x1c9e0a080a70e4e 0x1c9c1b9879312bd 0x29c0ef8931043e 0x1c9e330814104ae))) (q (q (w 0x198439387950e35 0x5041ea82570a6e 0x2be40428b828a6f 0x132e1cb84ca8cc3) (w 0x14dc13886610df9 0x1a0a12bc2570282 0x5229bc63901b2 0xeda330c3d50146)) (q (w 0xc3c1db46fd9292 0x1ba238dc0111172 0x10e2393c37d086e 0x8ac1be87271226) (w 0x2be40ef80170146 0x5a12bc25707aa 0xb8c1e847278146 0x5c4241892e8f27))))))) (q (q (q (q (q (q (w 0x1e561368abe8907 0x2e143ca8a7d002d 0x11744a548ad8452 0x10e4441c0a31106) (w 0x22b415b801714ee 0x77c12b88ad8452 0x16f212bc3d515f2 0x22e631b86bd04d6)) (q (w 0xa431984190cf9 0x10942148a4b06ce 0x19a444986e08833 0x19a6338897d0cda) (w 0x224e35b878b0d65 0x244e32d878b0cbd 0x1bf617a87230df9 0xbd4391894910cd))) (q (q (w 0x5044d04723889a 0x2274436868090cf 0xdcc1db838f0db6 0x219c32e88c905ea) (w 0xd7c1a44867814e 0xbac17a8b5d006a 0x2d0c43383bb076e 0x29c31b86bd0d6a)) (q (w 0xb2c38d805e8693 0x2b94194471b859a 0x22dc0ae88d100b6 0x1c448783b913b2) (w 0x1ee438d825d00ea 0x114212842906b2 0xf1c0a080a703be 0x95c00b86610692)))) (q (q (q (w 0x1992433caf907aa 0x97416682c1021e 0x101449d807500d2 0xe3c36d889d0902) (w 0x219c46482f5076e 0x5040538349078e 0xf5457c801704ae 0x21b433e43498cc2)) (q (w 0xedc1c786db113a 0x18cc46482f506e6 0x142424f89ff0d6e 0x2be400b80a70692) (w 0x17a1a4c66107aa 0x22dc0ae810f058a 0x1c403383b913b2 0x1ee438d825d00ea))) (q (q (w 0x109421483ef06b2 0x19840a080a7008a 0x77c1ea8af9002e 0x120622686fc808b) (w 0xf1c5ae87f1097d 0x2a840be8481008a 0x77c1a4843d0f4a 0x2be400b8257014e)) (q (w 0x2dfa022c66107aa 0x77c3658349968e 0x97c160810e897f 0x1ba40c6807100ce) (w 0xfbc20c87ab02ba 0x1ba220cc1df084a 0xfbc20c85f71242 0x1143308141084a))))) (q (q (q (q (w 0x17dc1da441983be 0x198402284190776 0xf5457c81df002e 0x9c455484be808b) (w 0x224a022c257008a 0x2be44ff89131322 0x14aa20cc14104ae 0x1b6c1608351090a)) (q (w 0xedc21e838f0f42 0x5c17a84811192 0x29c57c84190e4e 0x1066022825707aa) (w 0x258447086e10d25 0x12fe10d8b590e9a 0x17de05182270dd1 0x2be40ef8419002e))) (q (q (w 0x224a022c04507aa 0xb4220cc91306be 0x1e82330c2a902ba 0x2140e446e98146) (w 0x2d7401a835f0d82 0x2be44ff897d0d6a 0xf1c1dd8141014e 0xbd41db41c9808a)) (q (w 0x7244be87270dfb 0x1141dd80a715f2 0x1e2c35c41c987aa 0x77c0e486cb16ca) (w 0xf1c12b80a715f2 0xc041e84045808a 0x18ba0e4c3b50772 0x189a12bc63713f6)))) (q (q (q (w 0x57408743d1941e 0x1c6e2778b7e87ab 0x17142eb849f0bba 0xa523f8c0450e4f) (w 0x219e1148743135a 0x175c436c49f0f15 0x219c2ec889395f2 0x243e02285dd0fe2)) (q (w 0x224421684af0ba9 0x1e2c2ec832f1702 0xa9c57c85d7093e 0x1fc4138826d107a) (w 0x1142ee8a2b121e 0x2ba421c832e895f 0x12a43c585d91227 0x20f415384af0ba6))) (q (q (w 0x1774487826d04e2 0x1163f8804515f2 0x2d5a257c8950af9 0x2c3a3f8cab9055e) (w 0x854135490f886e 0x5d44688a770afe 0x10dc44a855d121e 0x16642cf858703be)) (q (w 0xfd4486858e9243 0x14fc212857f07de 0x167c2c389210b2e 0x6bc408453f808a) (w 0x87c2cb81fb04b6 0x1fc455c890f05a2 0x127c2c38af903be 0x234409b80450b32)))))) (q (q (q (q (q (w 0x15542cb41af96ae 0xb4410a829b121e 0x6bc0c3821104b6 0x50c5ab855d11a2) (w 0x167c277853f026e 0x11457c81df0b0e 0x18cc13585b8830f 0x1bfc0c341af8d6e)) (q (w 0x1664436859a830f 0x2d1c28a453f8b3e 0x2046071810e8aab 0xac448c8aa50651) (w 0xc7c33e4329855e 0x84c2bb81d70a9e 0x14c190421383be 0xfd408a867d0096))) (q (q (w 0x2dc4040842507de 0x27fc35b86330426 0xca41688555093e 0x14fc0ad81df1552) (w 0x84e57c8045030e 0xd222a7c0951151 0x153c5b84349830e 0x50c1a4849f0aee)) (q (w 0x56c19482d10426 0x61c29f8aa903be 0x16e2109caf9008a 0xd2424f86b711fa) (w 0x1e942aa42138426 0x84c57c818703be 0x84e04e89e4830f 0x127c2c3871b0b3d)))) (q (q (q (w 0xd2602283298b32 0xae229fca670d69 0x1bfc1a4471b9222 0xef438d801690db) (w 0x61c1a483bb0a7e 0x5e4368b4715f2 0x27415c80670185 0x16542778af4830f)) (q (w 0x11457c85870b3e 0x23321a4c6ff002e 0x2be40ef8349168e 0x9ac2da4017802e) (w 0x1c9a1a4c62f0d52 0x9cc1944017802e 0x16ba00bc045002e 0x296a194c8c10dd6))) (q (q (w 0x1e2c2cd453f8452 0x5c154853f0e37 0x1142cc849f15f2 0x22b43a084248e4f) (w 0x1c6c00b8af903be 0x127c393857f07fe 0x1142cf8af90b32 0x2d54154853e8e4f)) (q (w 0x201436a8a8a8a7f 0x1d0615482d111a2 0x127c2cf853f0e35 0x11457c87270b32) (w 0x1e8c00b453f802e 0x1d8a29fc53f04e6 0x16cc0bd471b89d2 0x201627486728e4f))))) (q (q (q (q (w 0x21b6154815b05a1 0x1ad2454c2a716f1 0x17723efc57b0fbe 0x9cc43385d91126) (w 0x14fc00b80450b02 0x1160fe89e8802f 0x161c2b389f30c6d 0x19b2433c1a30a7f)) (q (w 0x16e2449c599077e 0x1892456c55f06ce 0x22b2487c587077e 0x1ada456c42911f6) (w 0x2486456857d112a 0x24be2bf83bf0b59 0x5a498c97d1241 0x2b5c49049299252))) (q (q (w 0x5c0a88a969293 0xbd43dc899c9297 0x222c4be80a5076e 0x5c49083bb16ca) (w 0x77c466894b15ae 0x219e4338929168e 0x10945bb895916e9 0x25f43d58745119b)) (q (w 0x24a60ab8a969243 0x219c00b8157154d 0x219c0aa8aa690cf 0x95c2c34867802e) (w 0x25224afc1a304af 0x219c139897d1296 0x72422e84ca9293 0xb34433445d8772)))) (q (q (q (w 0x4cc49d80428997 0x77c4a480a5025e 0x250a4a4c4cb002e 0x132c4a4818d831a) (w 0x219c138801703be 0x55c07489508997 0x68c27286369293 0x132401c84cf1242)) (q (w 0x8ac4a880730266 0x25240ab8263013e 0x25f400b84cb1252 0x42490c86704e6) (w 0x4602c805d0616 0xe1c47a845d1285 0x9cc49080a50456 0x5c265815710ce))) (q (q (w 0x77c2658157031a 0x11764338271002e 0x18e431a87af0c6d 0x23323d7c1a30b0e) (w 0x3a409987ab0072 0x55c5a3809f12a2 0x5c26589290f5e 0x219c139897d04c6)) (q (w 0x1064211492188ba 0x24ec1da89ff0776 0x104c3d5818d00e6 0x1ebc49080a5025e) (w 0x117426581571252 0x219c131827304e2 0x15e20c6c01703be 0x76c5724419959e))))))))) (q (q (q (q (q (q (q (q (w 0xaae15588e683b7 0x2dc222ec2451269 0x68c14344cb8422 0x21060d18840850f) (w 0x2c02433c69308cd 0x534096441b8836 0x53603686d4825b 0x1fa192c2bd0649)) (q (w 0x10441e2407f82ea 0x5a60b481b2878b 0x2baa0d9c4f310e5 0x13e407a44118452) (w 0x13ce15d882281eb 0x1f4a20fc41f0d81 0x10344c2440f881e 0x1f4e15d824e8d83))) (q (q (w 0x12ca390c1710e41 0x103428148238346 0x140e21b84c4881b 0x1fa289c5131675) (w 0x68c56a407f82a2 0x12c624d84b090e7 0x5a220bc41709ed 0xafc5ad41698886)) (q (w 0x12b628484ac8887 0x28da27bc2bf083d 0x4dc49848e7827a 0x5c0a8815502ae) (w 0x24a607389509243 0x2486490818d002e 0x5c16680a50f41 0x6343c68921031a)))) (q (q (q (w 0x157a00bc0171242 0x5ea052c56d07ee 0xb343d0418d83a2 0x127c4818629013e) (w 0x5c34580170d22 0x2486481862883a3 0xe7a49ac1fd0c51 0x127c345494381ca)) (q (w 0x2be44ca85149293 0x74600b894903a2 0x188a4a5caaf0ba5 0x1eda176c62f05da) (w 0x1244258496b84c6 0x16444b58aa68963 0x1a3c34884d103a2 0x2a9a331c0170cc6))) (q (q (w 0x744346866304e6 0x2d1c0224663802e 0x1a443d5875e808b 0x1124b5c68f0d1a) (w 0xac43a6404584e2 0x175c09c85b8930b 0xa9c152874c9323 0xa9c152898c935b)) (q (w 0x2be400b8af69377 0x198e00b89490cc6 0x1a424e2c2af05a1 0xd8c20d49e59242) (w 0x65c5c081be86c7 0x1ef20cbc2cb0396 0x1044216868909d6 0x6b40cb82d1065e))))) (q (q (q (q (w 0x252434881df1122 0x1a2c4a48921002e 0x198c0e880170d22 0x6fe1d5863c832f) (w 0xa9c152872115b5 0x1a2427589350582 0x276a0e8c0170d22 0x79c0be86870d9e)) (q (w 0x5c4a489971702 0x1a2c4a481d113ca 0x5c33181970582 0x173436085ce832f) (w 0x1a1a0e8c11f0bb2 0x1a44346868b097a 0xeae0c48aa0865f 0x18cc2b388950c51))) (q (q (w 0x126c5c446638346 0x16640448b8a8d9f 0x54428a86cf0bae 0x25f45a381370cca) (w 0xef431446698cd2 0x68c33186258c4a 0xef414e866c8e43 0xa765a385150cca)) (q (w 0x19d431487db0b61 0xa7614e86910d1a 0x1b0c35184a70cb1 0x26d4361c5150ccb) (w 0x1ad429886a69243 0x248433449358c6e 0x1c72334cb470876 0x12c43174921877a)))) (q (q (q (w 0x279631886390c66 0x27ce35a86ed0d4d 0x18a42b387d50b4d 0x27ee0d186390c66) (w 0x23843b187f90a29 0xa941538adb0e4e 0x169a507c29b0552 0x18e431a862910ba)) (q (w 0x68c2868511141e 0x6ec22b485d8536 0x25945ac4a0f854e 0xa9c55d88e10ec6) (w 0x2596278829b054a 0x25b251bc9b50cc9 0x25b656482a5054e 0x292e0d187af0c51))) (q (q (w 0x296e35684a10d49 0x2b5c28a8a370539 0x10ec5a389fb065e 0x15bc5a785ce865f) (w 0x126c56e4a37906a 0x9c40228a6796b2 0x1a9c0e18636808b 0x175a545c6bd0d6a)) (q (w 0x1adc31985b900f2 0x1a441de867280f3 0x2a964c885988ce7 0x1a42554caa716fd) (w 0x13a435b47538ea6 0x1ae427486bc955f 0x4e609c85b09563 0x1a3434587530d1d)))))) (q (q (q (q (q (w 0x10e415b8a768ea7 0x230c2cf4abf8452 0x2d62560c6b70d52 0x7ec4338abb0962) (w 0x2b72258c2050412 0x2d6447084e308da 0x77c258875a89c7 0x27960d189e48963)) (q (w 0x18d431988530c5d 0x1482429c1a30c72 0x1bb43434acf8936 0x18a44fb856695ab) (w 0xfd425649f78b0e 0x2b9e440867c95cb 0x1b32240c7230901 0x5c34846cd8402))) (q (q (w 0x128c32a47238c0a 0x2bae138853c95d3 0x175c2ed86e10ba5 0x68c390863695eb) (w 0x18cc24d862e8e43 0x1a2c24d868695ef 0x7060e081f29603 0x1d843a683bd15b5)) (q (w 0x2cee59e85c4961f 0x2cf631484f50d19 0x1a1c5a1c7190ae5 0x29ea5a4c49b0b2a) (w 0x47c065867d004a 0x22434c88a311b2 0x18ca451c5990aee 0xef434548d989ea)))) (q (q (q (w 0x188a5a7c6b50cda 0x18da5aac629125a 0x13e434446258c4a 0x34c20b4b5b8c52) (w 0x17fc25e860096bf 0x247c25ec6030bf6 0x160a5b2c723032e 0x25cc2fa4495892a)) (q (w 0x1c8c0cb891f0bfe 0xb343744973826e 0xf942f7497392e6 0xf962fa85ff0e46) (w 0x28342b187130e81 0x23f42d184d10bf2 0x170430185ff0c02 0x247c2fa8b6507ca))) (q (q (w 0xf964b98723032e 0x265455482630ea5 0x1cd455345ef802e 0x160c13981868ea7) (w 0x12f40c3c3bb078e 0x1b2c2f786030bea 0x12f61f289730e46 0x127c274878d16fd)) (q (w 0x1c8c00b868b0d1a 0x158a2f7c3e512e6 0x17fc2fc8741141a 0x3c43a985c10bea) (w 0x17d447e85a30e26 0x1704391860109a2 0x17d40c380f10ea6 0xf9425e85ef0c06))))) (q (q (q (q (w 0x10b4377418792e6 0x10440f3846d132e 0x17fc3018abf0bf6 0x10b423d41e78a22) (w 0x25b453b84911122 0x2e0424182b70bfa 0x17fc286851103ce 0x8a4391819701e2)) (q (w 0x28c3814197830e 0x65c0c38abf0822 0xadc4418a7683cf 0x8a40cb81e71702) (w 0x127c4814187830e 0x2b2400b86290d16 0xb420c3c723030e 0xef457a41978422))) (q (q (w 0x79e2ed85d90fae 0xb3415bc14d0f41 0x104649483e5858e 0x283c0dd8a5f05a1) (w 0x1e8c51b893088f7 0x60c4b244118822 0x104410682d10746 0x61c21d83e508f6)) (q (w 0x96c0f582928823 0x86c58784be88f7 0xb44102820908f6 0x61c1f284110552) (w 0x6d4271874c8437 0xb2c13882c104a2 0x86c1f2c26304da 0xa9c55e421b830e)))) (q (q (q (w 0x265c0c186d5054a 0x1e52208c2290e06 0x8a420882c11226 0x8a4374821a8453) (w 0x8a41f2421b830e 0xadc29e82b48453 0x61c114821b0d0a 0x22140da82508437)) (q (w 0x37c58582cb0582 0x18da06fc1870436 0x1f7a10dc1a313ca 0x8a635e86af0922) (w 0x86e2c6821b0a29 0x9460a08b730ab9 0x86e0f584570435 0x61c10281fb04be))) (q (q (w 0x1b421d80df168e 0x8a611486b487cb 0x7ec1f2821b04b5 0x37c5a38187040a) (w 0x2a0c57a421b8876 0x12c43a643e594d6 0xe9a208c209040a 0x2141b98229077a)) (q (w 0x104410f837d099a 0x61c10681fb002a 0x8a62c684390436 0x14fc0d1858d166d) (w 0x37c1148411162a 0x8a610d8187041a 0x1d6c43381c316b1 0x8140ef821f13d2))))))) (q (q (q (q (q (q (w 0x26439f41c38412 0x1c842b3853f0286 0x1b8435440998346 0xa0c27784cf0d6e) (w 0x1bfc00a83bd0a7e 0x97410680990a2a 0x61c06f821b0386 0x1eac5a480788133)) (q (w 0x18c386810b04a2 0xc7c4ef86ff00d6 0x14443328519013e 0x83416783bd0132) (w 0x24640f7825d002a 0x70c12d81eb08ae 0x81411480df0436 0x37c54581870412))) (q (q (w 0x1e40e18a7c80f3 0x1e606f81870436 0x18cc4fb815b13f5 0x26609b81a30c6e) (w 0x4dc334815b0539 0x126c35341c38132 0x26d40e181eb8d6a 0x26428a858d0cca)) (q (w 0x244204cc43b168e 0x159c1b384290776 0x2640fe81c38c66 0x2d1c03c82d1026e) (w 0x76c24441ef81be 0x1c5c0bd8113036e 0x44e0b081c905ce 0x56c1a4849b035d)))) (q (q (q (w 0x1c410e8a650226 0x201c036807500ce 0x2640f7858d0cca 0x37c575807905a2) (w 0x44e10a843b030e 0x68c31c88fd0b4d 0x126c28a81a316c2 0x57c1f28349035e)) (q (w 0x854089815d02ae 0x37c5a3807905a2 0x18dc4fb86328227 0xb4453e809882c3) (w 0x26608980df00f2 0x1bc03589d90849 0x57c53e81ef92fa 0x44c12e809902ba))) (q (q (w 0x26603c82d1026e 0x1bc1f641138456 0x22b45aa8747063e 0x5404286390c5e) (w 0x13bc257421b87a6 0x2cbc1de821b043b 0x4dc39085150e8a 0xb44089825d002a)) (q (w 0x145458480df00f2 0xb4409b80df0e42 0x2d24451421b80f2 0x201c37f821f8e1a) (w 0x14442c6866515ee 0x61c06f83bd0436 0x26403c82d1026e 0x29f406f8a8b002a))))) (q (q (q (q (w 0x57c0f741138226 0x44c0ae822b04ba 0x1e416881370132 0x1e604c822b14fa) (w 0x26615882af02f5 0x44e0d1885d0c5a 0x7be5a38af70a29 0x1acc1fa83750f11)) (q (w 0x1b3c14e8b450d6e 0x199455389b503ce 0x44c0f785150b1a 0x2d1c00a82c7077a) (w 0x18da0f7c43b15d6 0x1ad435386b9159e 0xabc2b841ef83de 0x79c51b81430562))) (q (q (w 0x37c57581ef154e 0x540c38079058e 0x145437f8b4883df 0xfbc486867c8437) (w 0x1adc45684251102 0xef406f86630436 0x159a10dc1ef002a 0x86c584821d112a)) (q (w 0x2a2c00a80df077a 0x2d2c0bd421b81be 0x158210ec1830e5a 0x7bc553821b0dfe) (w 0xae20f7c079058e 0x19e20b0c1610386 0x1c41f783f507d2 0x1a9453e84ad00ea)))) (q (q (q (w 0x2d1c28a849b0d52 0x37c0f781610346 0x84c37685948387 0xb1c0e183bb078e) (w 0x5840d18aeb168e 0x61c06f807903de 0x84e158817a8387 0x29f410a8237035e)) (q (w 0x2a9c0e186990bae 0x2bac03c82c703de 0x68c4f9818701be 0x7bc06f8b4702c2) (w 0x97a0b0c1ef0812 0xac4157809d043a 0x2a9c0b08a370ac2 0x1e4163818703de))) (q (q (w 0x25fc282867c813b 0x19944da86cf0d6e 0xef408985550b1a 0x2bac49a843b0536) (w 0x61c03c80df168e 0xac42d34113802a 0x133c11f87f913d2 0xa6c0d186390506)) (q (w 0x9720b0c3a30306 0x8ac1c4843f10ca 0x29e20d7c7450506 0x1994141803b0896) (w 0xe8c0c181610a2a 0x1e404e8113035e 0x2d62089c18701be 0x5864708add0dc2)))))) (q (q (q (q (q (w 0x2a3c1dd803b1062 0x28c53e82371222 0x27408983a30306 0x22e20d7c18700f2) (w 0x85411b874d0562 0x37c0d785db14fa 0xe8c0c182c7154e 0x10240c380790226)) (q (w 0x153c0b041138226 0x1b842dc41618fe2 0x584158856b0b6a 0x2a9c0f38141027a) (w 0x2bac0898079058e 0x58600a83bd030e 0x16742de854f1309 0x2a9c0f38141027a))) (q (q (w 0x1e41638aeb02c2 0x58600a8113030e 0x112c11f821316ad 0xe8c0c182830dfe) (w 0x1e41638161154e 0x1d32089c113030e 0x238456e8b590dc2 0x2a3c1dd803b1062)) (q (w 0x28c53e82371222 0x44c20483a30306 0x1e60c38079013a 0x13bc34385310d15) (w 0x1e434880df0c52 0x1e4585818680f3 0x744044859880f3 0x942b083e51692)))) (q (q (q (w 0x6dc19781f5152e 0x14542c68665136a 0xb3413182570346 0x2d1c139897d002a) (w 0xb2c13680450876 0x27603c80df030e 0x1e413180df10a5 0x19940db89f48227)) (q (w 0x27408985150b1a 0x37c0c38b47008a 0x11603c82cb04da 0x199401e8561043d) (w 0x14542778ac0813b 0x7d44af8257013a 0x1e5442c8439036e 0x544be82cb0456))) (q (q (w 0x37c03c826304e6 0xe2443f409d830e 0xec33285150e8a 0x6dc0fa895f013a) (w 0x8ac42c87950872 0x37c0c3897d008a 0x1e413982cb04c6 0x1bb45a18594808b)) (q (w 0x2744bf84e4813b 0x1b4424d86d2813b 0x7d40db8a668227 0x1994089809d0076) (w 0x2d1c52585150b1a 0x9b413180df030e 0x1e413882730596 0x13241cb81c8813b))))) (q (q (q (q (w 0xe1c47a822b0146 0x9cc022809d0227 0x73c008404580f2 0xd7c20d409d83ea) (w 0x37c0228a8a82c3 0x25f443e82ee808b 0x98c115811304c2 0x22140db843d04e6)) (q (w 0xeac165818903e6 0x1e41388187008a 0x1abc24c87bc8227 0x2cbc08986bd0d6a) (w 0x10b444281ad036e 0x1140c483ab03e6 0x9c416580df030e 0x2b54345404580f2))) (q (q (w 0x18a40d1869109de 0x1a22089c0df008a 0x6240f981b70862 0x1a2c3148adb0226) (w 0xb2c13880450d22 0x61c06f807904da 0x1e60a9876a808b 0x2fa06fc037119d)) (q (w 0x52089c07d02b2 0x54e1dd83bd076a 0x2fa0d7c1590215 0x19f20e1c0c30fb2) (w 0x1af20e4c63309f6 0x14620e8c68109da 0x13ac35e41e7863e 0x2ba435041ef8d5e)))) (q (q (q (w 0x2a5427782ec8427 0x128425386568437 0x22fc2b642138426 0x1c403984cc843b) (w 0x8a6277865e843f 0x9461c98b2b006a 0x7f212bc8990809 0x10d444e425f8e8a)) (q (w 0xcb44244261863e 0xa7618e88488507 0x249215cc45d0a01 0x254a166c899070e) (w 0xbb644c89250f4e 0x25ea196c0eb1499 0x26c06f432f870e 0xdf634c82e88693))) (q (q (w 0xe8e3c3849d0d55 0x173a194c1270651 0x4fe2b08591027e 0x7f21d3c1271281) (w 0x49c48141fd824e 0xf9609384248757 0x246a1f0c26907c1 0x1012204c1270346)) (q (w 0x2282208c2dd05be 0xb42be441b824e 0xb6093865f14fe 0x23c421b833704ad) (w 0x49c13e825e84af 0x109610a882484bf 0x115e3c383a30cad 0x97a22ec127084d)))))))) (q (q (q (q (q (q (q (w 0xd7c33e425f88ae 0x19940fe447b8c9e 0x97c12b827d0e8a 0xf6609383d884bf) (w 0x1a22241cb5f0b61 0x46a257c6510946 0x25c060411b824e 0xd7c2eb44b180fa)) (q (w 0x49c45d44bd8b92 0x19d42418650897f 0x2b8445944838d12 0xae093802a89c7) (w 0x472280c1270e51 0x1f4085411d824e 0x14c6116874a8a0b 0x273a1ebc12707ad))) (q (q (w 0x10b4166453d81c2 0x18e4319831508f2 0x14f2166c6230c62 0x97c166853f8552) (w 0x14fc31342cd880e 0xb36203825f059a 0x21b229fc0cb0239 0x49c022454f84f2)) (q (w 0x10ac4f785868aab 0x18cc0a88aab0ace 0xe7449e442b8c52 0x127431c842b0b8a) (w 0x101c1f780450c66 0x49c12f86370c46 0x5c5658514808b 0x11456484ab0c52)))) (q (q (q (w 0x49c12f86230e8a 0x14f4081898e802f 0x11616681bb080e 0x40e19b832b0ee5) (w 0xbe61c8839505f1 0x1b0a022c045002d 0xe760938241079e 0x8b401a87d10525)) (q (w 0x1aa430f85dd02fe 0x19941ce84ed0cbe 0x3c415482cd04ae 0x101c00b8241079e) (w 0x17da1cec127008a 0x2bfa203c2cd04ae 0xe721c8c3910732 0x5e00b8045080e))) (q (q (w 0x101408188710be5 0x19e417c846d085a 0x95c332867d05da 0x19dc16686810822) (w 0x5c307825f0c4e 0x10140818406808b 0x97c31380450722 0xc9200bc017059a)) (q (w 0x2cc0854045824e 0x95e09387308207 0x19d212fc09b1095 0x210c32e42cd9356) (w 0x197425186ae85db 0x49c19f842685f3 0x47a192c12707b6 0x49c214411f824e))))) (q (q (q (q (w 0x4860938120867f 0xf6a1c8c1270e31 0x49c211439d824e 0xea609383a887b7) (w 0xd1a1eec12707b9 0x49c1a54347824e 0x1016093878a8697 0x2302203c1271129)) (q (w 0x49c4a64423824e 0x10a6093899c884f 0x3c2215c1270a41 0x49c2ac40f1824e) (w 0x1486093895c8a2b 0x246a2acc1271605 0x49c218455d824e 0x3d609380f48863))) (q (q (w 0x2d8a2b0c1270dc9 0x49c5b44563824e 0x15b609388fa8ad7 0x6fa2e0c1271199) (w 0x49c0c341bf824e 0x49e09389ec830f 0x4722f7c4a115bd 0xae42e145f7819a)) (q (w 0xfe41d342b995a6 0x17f604683a88bf7 0x1f4a2ffc2eb0751 0xc542fd466382fe) (w 0xd1e18983468bf7 0x19a608d86eb15b1 0x2322342c025023d 0x127c56f46c3870a)))) (q (q (q (w 0x1b563e585ba8d9f 0x2d1a370c4ab15bd 0x196c3598959052a 0x2d1c56f46e59366) (w 0x12ac15d86e50552 0x26cc32d80370c02 0x27c035861b0262 0x166c0a5857900da)) (q (w 0x1802372c1370126 0x1ba60fa8adf093e 0x16ec0a380930b35 0x8444c646e58dca) (w 0x2cc040805911a2 0x9dc4c646ed8162 0x1bfe4ac865a8ddf 0x19fa377c2790ddd))) (q (q (w 0xd641dd83e911ae 0x2402f80c900de 0x414084898d0d76 0x6c37782d1055e) (w 0x1be4259865a8e07 0xe5417483010d76 0xabc53883d50776 0x1acc4c682bf0102)) (q (w 0x83410880510c02 0x74377870303f6 0x16ec2ec869b0036 0x26341088ab28967) (w 0x1bb408582b1055e 0x322259c5bb0966 0x18c376c10d0d8e 0x482381c69b00c2)))))) (q (q (q (q (q (w 0x1bc1f4867f01b2 0x263400487030212 0xb4431a82af0346 0x1bbc01280850cc2) (w 0x263404089d28e07 0x1c0e381804b0422 0x6c158810311a1 0x16ec03584b30e06)) (q (w 0x50c09e859b0af2 0x4dc37285d90282 0x6c15885048207 0x1acc1b586fe8967) (w 0x68c1838b4705d2 0x2431a80c700c2 0x2044c682110a9e 0x12cc377869b0106))) (q (q (w 0x42c0048b7c8107 0x12cc3778083017e 0x65e0cb898c8107 0xdae3778081020a) (w 0x2402889c51319 0x1bbc041836b017e 0x4f42bc85bb0966 0x4dc09785d90286)) (q (w 0x14405f40838206 0x3ee07f80fb05a2 0x17c432d880912b1 0x267c3df8353030e) (w 0x454106804d00aa 0x2c4c682af05a2 0x1a6c05f80c30012 0x65a0c3c6ef0d66)))) (q (q (q (w 0x3ec0c380fd0102 0x1b1c03040fb8dde 0x6dc35640fd8182 0x1ba424f849901e2) (w 0x13e107804f15be 0x13c02e80250241 0xed42f8866f0122 0x3f400580bd133e)) (q (w 0x186c03e811500e6 0x234428582730d66 0x3ec107801b0562 0x2632027c0cb0d36) (w 0x13c2dd40fb9632 0x4dc0a1813d0af2 0x1aca027c0830206 0x18d45a881a312b2))) (q (q (w 0xe432d80e701d2 0x36c2dd81490af2 0x20c02785d90266 0x1762027c103026e) (w 0x166c0a081470daa 0x13e09b8103009e 0x452041c10100b5 0x127456f410180a6)) (q (w 0x61e24c8ade8207 0x36433f41978d5a 0xdae03e80c084e7 0x2632027c04f0d19) (w 0x55409744b384de 0xc1c180889c8dab 0x2be424f86cc8dcb 0x89c4e446cd822e))))) (q (q (q (q (w 0xd5e29a83568dd3 0x14d6076806f1445 0x287237fc4cf0f6d 0xefc4de47038376) (w 0x1c5e0c484688e27 0x23aa38cc06d0269 0xa408e4721842e 0x1a1634281f68e47)) (q (w 0xca619486690c4d 0x156606983130ab1 0x1aa2334c21315bd 0x15140d84729969a) (w 0x10dc33241b1862e 0x6dc472431788ae 0x1cc61f783e48a8b 0xa5a3a0c0250239))) (q (q (w 0xa9c29547538552 0xfdc22e4773836a 0xd5418c8a388f13 0x2b7a3c5c6fb06a6) (w 0x129456f44a38946 0x181a3d1c4eb0f2b 0xe9a3d3c1a30842 0x129c56f43a787ee)) (q (w 0xd5418087be8f6f 0xa8c0b647bd86a6 0x163456f416d8542 0x2d6411d825c8543) (w 0xa9c0c1869912c2 0xa4c0388a6104bb 0x1e8212ec25d036a 0x60c12e8b5904da)))) (q (q (q (w 0x67c0e98b5884bb 0x269211dc23b03e6 0x9c45ac425d84ba 0x8ec149426d84da) (w 0x954129826d036a 0x1ba412e423b84ba 0xa943cd817a84a7 0x95612981b50d32)) (q (w 0xa2412a81f104b5 0x8ec15b82530476 0x94e24d81fc8477 0x186c2ec804f12cd) (w 0x19f406c863284ab 0x9762aa8a9084b7 0x1b4035826d852a 0x9c44ca8ade84e3))) (q (q (w 0xf042fe42718c52 0xade18383708547 0xf921b8c31d1399 0x1bdc33743c1877a) (w 0x1ba604280250bfb 0x1a6c04280910bf9 0x1e6e15e873e8bfb 0x68c3568ad1030d)) (q (w 0x56447447a18c6a 0x1f462fe86a48f97 0x21523e9ca2f0875 0x1f6605f80c3061e) (w 0x20a3efc0e10215 0x15c080408381f2 0x2cd43b4859e81f3 0x1a442df8137028e))))))) (q (q (q (q (q (w 0xfac3f583ec8203 0xafe15f811e8fd7 0x2b7a3f8c5f115bd 0x5042ca47f98d96) (w 0x166a403c5d30d0e 0x1a2a404c59f09d2 0x298c2e748319126 0x1ee4164868a9087)) (q (w 0x214e0dd84888593 0x1b0433e48558d2a 0x19a659786688d83 0x1aa2166c2cd0ca1) (w 0x2b7a42ec62f09de 0x120c31448658cca 0x1e6c09044838f56 0x2843ba4867822e))) (q (q (w 0x5243fc0e710e3 0x19d42c7887f1196 0x68c313842102aa 0x21fe43c82eb048a) (w 0x220e01e87911031 0xf9e01e83e70e79 0x5441e8845d0c51 0xd640d183e7026e)) (q (w 0xf4639f888310ae 0x5441c8789125d 0x4dc17580850142 0x914210815502a2) (w 0x21e401e887b0e7e 0x220c43f885706b2 0x68c4e347898e7e 0x21fc138877490ff)))) (q (q (q (w 0x14440d183d10f12 0xb1c0a642718e7e 0xf443d82450842 0x3a4395862687a3) (w 0xcfa395c1a30196 0x1cac3ba80a1121e 0x1cac1b386328e57 0x5440aa85670b4e)) (q (w 0xf9c314813702ae 0x68c138831307a2 0x48c43d42718e7e 0x2d7419f4123824a) (w 0x19440ab81370f72 0x9c41228afd02aa 0x144c24a42718e7e 0x17d40a885a3026e))) (q (q (w 0x9140d185eb0842 0xaec30182bb0c0a 0x15543b7873f04e2 0x39c3ba42718e7e) (w 0xdd61ba893e87a3 0x1f2224ac7ab07c9 0x9c408b85eb8aaa 0x17d60ab89dc84e3)) (q (w 0x54395c3bd067d 0x636224818c8f13 0x10e237fc6ff098d 0x1ee63c7838311be) (w 0x21fe108827905a1 0x1d6c10484eb1575 0x4f4344475b83be 0x2ce459a84eb0b6e))))) (q (w 0x4dc14a832d01ca 0x2ce2196cb2f0bc2 0x51c09e85970ed2 0x178409b85b70d12) (w 0x220c27581009107 0x1784597832d0552 0x65b 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1769950939722104838),(8,53198934889711963091353740),(10,1753174),(11,1094496220117393614),(21,4058720588815631900689),(22,62264992930953464291868719),(34,247715023881977881),(39,16241279009),(60,102815008759953),(63,99516473909392),(65,66800826086393288456257672),(71,117570471175457090184601610),(76,125357010518173),(78,435807790716392139002920181902),(82,8043483056850581823504),(85,26597548735744645909323783),(111,788217356233130129),(120,11677450286),(122,7181131823),(124,66498631664601462463430801),(125,40212879281571180919325734689263722610),(126,37887480728195765903539943364824760456),(128,120406993240097),(129,67077793243198),(136,990895282853224588),(137,6789108968389319205000),(141,279240771163602966),(142,279240771163602958),(143,279240771163570190),(144,279240221072211982),(145,102815143026843),(147,8080583716078418067488),(148,117570471193471488694116358),(150,87421711753358),(156,702614320642777113),(159,86871620321313),(166,12617998487),(169,945838393240854617),(176,4169428084752130891790),(178,67077793439806),(179,1378164162030895155),(180,37783396502000237560561704),(181,1058448728716075159),(182,117270416639030957860732957),(192,10847144907794660253702),(195,67077793472574),(198,130304208887976),(203,8929278041066088308798),(206,1040455770481934478),(207,101716571013289),(209,516155),(213,70124486732194071539032209),(215,56825306493165181198278796),(216,262466865186225998015146319882),(217,4280162589091381600311),(223,14361845782),(224,8633913992795529773222),(225,55616786528941771532173456),(228,119859250684016),(232,14630740088),(235,129206173704365),(236,129207784399023),(237,1941645),(241,995364245313847356),(242,1035927976296177703),(243,8671005662968670707854),(245,15436021871),(247,15704481912),(254,8188182587),(255,932341340804661275),(265,128658297176175),(268,133605428519099),(269,8486430117692468551751),(270,8043708236831950323793),(271,16309305499),(273,1094478076094881946),(276,113257952690235),(280,133605361148074),(285,102816619552880),(288,12550660253),(296,7600896314768699547663),(297,67077793439803),(298,8929043873676674129934),(299,2287643980713756401678),(301,981886980864598043),(302,12685107263),(303,8486470663288825045145),(304,71032804604059206840533146),(306,788217906391629969),(307,68727060914238),(309,562982392370028573),(310,102816283836479),(312,639039),(313,8929205979070312210459),(320,549472143847866410),(321,130306893635789),(322,56826044448500371395133588),(323,549471593488007194),(334,129207382008013),(336,128658296487998),(337,544983388365709337),(341,12550840477),(346,125357010673832),(347,119311039037584),(348,963870386419859479),(351,211686776753012750),(356,13825605713),(358,1053962173397336126),(365,14794739153262386675778),(374,133054732345422),(375,16376553623),(380,128656685858927),(381,517946946456313882),(383,8412701699742960402574),(385,1094487969752801310),(390,1094503917571219657),(395,133605898174575),(400,1058466322915647630),(402,302090920856209824533436432410),(404,65893320060388338852683798),(406,128654806835233),(407,8966176092744169742548),(415,53332220182560),(418,109962371203209),(419,914291202865094670),(420,968370137823649937),(421,495439394686681102),(422,4464503913093844484121),(427,1053962173465280654),(433,4169428079254035374094),(437,7969714102104837243016),(440,71032804604058107328569498),(442,7489927596308643373082),(443,8523413693780991590574),(446,116561924391024),(448,1040455772025569327),(453,98417029406873),(456,508960090112598033),(457,102265185591326),(462,549489738181591066),(463,102816283861146),(465,128656685785167),(466,463919145969926223),(467,436899196600541213),(468,48384350666774),(469,8389509179),(470,995409330659524750),(473,8412683686993852940441),(480,544988887400505376),(482,544988886527975456),(487,100067236364351),(488,932347938948243606),(490,8117414155484147122321),(491,549489738181656650),(492,549489738181656602),(493,53332488683600),(494,549489187821797402),(496,571996609764109536384212213782),(497,52780652257309),(498,53332488683552),(499,113811198836895),(509,123315045737123898500644930),(514,68727195156542),(515,508960090112655377),(516,68726859456571),(518,73446855664506345412321311),(519,436899747228549137),(520,14832845001),(521,120410952958111),(522,10671497358),(523,481935743771074586),(524,8929151952371149299727),(525,436899746691678225),(526,3210012709596625575950),(527,2914864812663677116438),(528,102816552321087),(529,265729972281516054),(530,806175123316138009),(531,63229301317694),(532,563003285104230429),(533,7718420539),(536,68727060914235),(537,436879402505281550),(538,8412701700842472407194),(540,15705358563),(541,16242229475),(542,16242262243),(543,16443482301),(545,3210089279036695240729),(551,1058459725644046478),(553,896276805966422114),(555,15705161839),(558,53332488618016),(559,1040455772025569454),(561,8560329705973257412745),(563,125356406612143),(567,4501523500931586908202),(569,128108541436054),(570,15638003880),(571,102816283877533),(572,563012083009732682),(573,981897974974726225),(575,6309335972843526832202),(576,127008761372879),(577,8634058124477018112096),(583,4243021385370123362333),(585,16443654356),(586,981870487184015392),(587,15906472108),(593,67077390590014),(598,309521584070648515997811310680),(599,128656685785184),(600,7969961801733878521992),(601,73146838206245638688153714),(602,562982942729912346),(604,1819521877275213875),(606,927828391167139870),(607,265729972281491478),(613,98967925956720),(619,396364601467789343),(621,16443654324),(622,16443408569),(623,16443408564),(624,1094498968695120082),(625,73753441141054428004630732),(632,16242262139),(633,463901001410535438),(635,355810211233259542),(638,109412682432649),(639,1040450275608510671),(640,8043708241233151008800),(641,1099011915513651410),(642,6936696433977169485964),(645,12416393279),(647,436899747497443360),(649,100067236323391),(650,63229100089406),(651,1751936541212622854),(652,1035945575932575886),(653,8966176092743230144678),(654,1823994135250550790),(655,123615100291544634567647238),(656,63229301448766),(659,3318037),(660,14647165200672710262850),(661,12617998506),(664,1094503364862263450),(665,3186995),(666,1053962723153895575),(667,981886981669904411),(668,391843406298734618),(669,14315123807345938333762),(670,133603280773277),(671,698092029250625550),(672,1035906536960811024),(673,15052993570294320398402),(674,1058442131310518414),(676,4169401060403976577041),(677,396364600662482975),(678,65289705903524282327285908),(679,842269898684211353),(680,134704738697353),(681,4243165518152532975642),(682,183),(683,4612194978517702271008),(684,914281307998478365),(685,14564376781),(686,68726859456574),(688,60479246942267),(689,7600743184683043094560),(693,7600743184683043086368),(694,563003285641101341),(696,810742502202146832),(710,15705358447),(736,510078449900901334690984296510),(744,1089999766509469807),(752,15705260155),(757,1294399),(759,67077390786622),(760,16242131067),(762,113810125013137),(763,2287661995112265916430),(765,4612167953620597694493),(766,599232802117798418224710410263),(767,109407313256470),(774,119854821285981),(786,117660227149882),(806,8043600124601765904416),(816,842274297200484497),(817,463901001544753174),(818,15436726383),(819,8928926759743652298780),(820,1053968770467840062),(825,117656066662489),(834,53199193171101107181838358),(847,16242221173),(863,1094495120471548102),(864,65890700424590733704093718),(865,1040451924875927702),(866,14430150809),(867,125359158403281),(868,113813011112078),(869,15436464239),(870,508932599234945041),(871,67077793103919),(872,126454038577241),(873,10201464921),(874,87421510426774),(875,3357699267022003896351),(876,932357836364963985),(877,119311240405144),(878,1094503917638443206),(879,1026940026482163865),(880,67075511402543),(881,8486484160886587252763),(882,1058466323519627465),(883,1035907085978312785),(884,599232802892854403298370969615),(885,409860003831472150),(886,37887237359087562859652910133361606792),(887,1089972826193207410),(888,1058466873409683663),(889,1040456873416392902),(890,1094495670428688586),(891,8523422700980246069390),(892,8412692695292820635790),(893,1026937277300465809),(894,1040450275608486038),(895,73450582271617299045089305),(896,8634058125027579388063),(897,8671005645374336917646),(898,981870488190722141),(899,87971601817742),(900,1103448436743397464),(901,10738720910),(902,133601266884638),(903,133603280773279),(904,8670739917045080899614),(905,4612122915424226746393),(906,842261651675889806),(907,1040455772025577647),(908,98416962257038),(909,810742502201974899),(910,517963990832963606),(911,120960977617055),(912,4243142982560129671199),(913,2287607951916737445905),(914,837756402579406875),(915,810742502202245148),(916,126458467934310),(917,544988887064903712),(918,851272699154243614),(919,8412701705241055862938),(920,121502545149984),(921,3210089283435748392991),(922,118209916428351),(923,7490080713748104462364),(924,119854217388122),(925,968361891486441614),(926,932341340871843994),(927,10603716638),(928,644048833722179610),(929,103916399476766),(930,14631256187),(931,86322065391674),(932,1040449725382910154),(933,1053945129088696474),(934,98967590600824),(935,128657021952174),(936,116009148301454),(937,102815746990234),(938,644062579161038879),(939,1040432131183337622),(940,117659958714422),(941,8633886971747521364091),(942,932341891634380959),(943,563016481593065532),(944,963869287847886934),(945,98967590600828),(946,113260301770782),(947,1058472916629209118),(948,120407261962393),(949,102815075917977),(950,8670987648569691291822),(951,12215115830),(952,1089968428347703312),(953,12550791341),(954,932341340804694166),(955,118208238706842),(956,1094504467595583658),(957,5866749241205663326232),(958,1022377595465416742),(959,1094503917571162290),(960,1040455773099507878),(961,128653464559646),(962,1040432130981970062),(963,13825335403),(964,963836847220981792),(965,69823878784447326914224270),(966,118210050654367),(967,1094498968963571890),(968,120410684514446),(969,119310770569368),(970,67077390450735),(971,517946396431925270),(972,15704383591),(973,10603716663),(974,8486340030308973068315),(975,128104380104841),(976,1089999765167292529),(977,68726657892399),(978,15704899695),(979,100066296062006),(980,128654538301536),(981,14631010397),(982,986391134678106271),(983,8929061884775507681336),(984,544965794837291033),(985,1040450824424702118),(986,101717040799896),(987,67077122154558),(988,73450877604221746274427030),(989,1094498968963571893),(990,8412710712440176369806),(991,1026942225639629000),(992,8966144560948835467414),(993,8486484158686758821927),(994,544999333096251417),(995,4612235521361185693788),(996,12215107647),(997,65289410557456870878118033),(998,4464621033075656900646),(999,126457662529583),(1000,599225546164677893480784322583),(1001,8929246545559604773033),(1002,4612194978515822813201),(1003,86869271273502),(1004,564567458592767445992035500180),(1005,4612231017210325721117),(1006,981886985562701887),(1007,6936818032816577216652),(1008,563012083009683516),(1009,819750799357239312),(1010,102266258841655),(1011,1040432681274695830),(1012,1053944579131490446),(1013,986400482137440410),(1014,8412701705241055789210),(1015,8523413689382676512911),(1016,133055537594430),(1017,64987511112390551941013536),(1018,990912328639144095),(1019,544999332492271641),(1020,126455515136062),(1021,1040455773166624934),(1022,33249260347934903093248014),(1023,4612231017210728341529),(1024,725166957623975991),(1025,1058466322848465038),(1026,117655999504470),(1027,1035914785915191329),(1028,133051108515864),(1029,752135226322731030),(1030,1058448728581857422),(1031,517946396499173414),(1032,8117553784115428565140),(1033,16443449524),(1034,4501523521823851372599),(1035,1044962121573064870),(1036,120410617757855),(1037,120410953302203),(1038,102266796490815),(1039,116009215451290),(1040,56826413414915290053197854),(1041,309519165554813892500497236015),(1042,252231819058208793),(1043,252231819058208790),(1044,4501528034769931788338),(1045,120960977617083),(1046,4612194984014454849553),(1047,69823878784448976383066262),(1048,117657945636953),(1049,96218677321870),(1050,711654512695975969),(1051,950326599302791218),(1052,436897548205604886),(1053,128655344099469),(1054,810742502202261534),(1055,8523422703179806228630),(1056,562999985160208413),(1057,119857371389982),(1058,1058466323049865370),(1059,129207382008015),(1060,14765744330),(1061,1035946125889749142),(1062,1094495120404332698),(1063,563012083009585200),(1064,1040449725315760270),(1065,1062978719843836079),(1066,8707894651362940936298),(1067,936862535503962271),(1068,133605830893746),(1069,1094495670428696791),(1070,126456320450662),(1071,8080642281020750913695),(1072,118211594494102),(1073,4612194984015663161404),(1074,126457662619710),(1075,247715023680618510),(1076,118761685475478),(1077,120410617782426),(1078,842274297200484505),(1079,8486322025807343861928),(1080,968387731083485338),(1081,517946396499173398),(1082,4612194985665601798224),(1083,8560329705972183711912),(1084,932356186829086879),(1085,102815008735374),(1086,134698295296056),(1087,846769649416872081),(1088,563003285842886688),(1091,102815008759950),(1092,3578947591070816616470),(1093,702645111263797276),(1094,128651250065504),(1095,4464391319254533873686),(1097,963853890657984601),(1099,1094495120471548054),(1101,1094498968963555482),(1102,1058466322915647686),(1103,100063813263414),(1106,100063813394486),(1107,133056142303399),(1108,842274296999182481),(1109,68726859587646),(1111,986391685037965471),(1112,71032767710572707816292511),(1113,8412710711340798935190),(1114,3579078225698190778397),(1115,109412682498185),(1118,4501442453732627988506),(1121,4464621029226963206169),(1122,87421711687822),(1123,70427603630808318149271692),(1124,1040449725517127830),(1125,436896997308817433),(1128,101166680875153),(1129,1053944579802652841),(1130,986376289995956366),(1132,102262836715632),(1133,16443408573),(1134,133605831123122),(1137,563016481593163864),(1139,3579078211952684802062),(1141,391843957598208031),(1142,3579064710501799034897),(1143,128655343706218),(1145,32342344752912631104413710),(1147,133605361270971),(1148,3210012722241076453390),(1151,120960977658043),(1152,8375384821547146109007),(1154,7748434238013682426006),(1155,58829979639870),(1156,1040418382992457758),(1157,544997684231815238),(1158,133605428519069),(1162,5829855740962542395422),(1163,119309226336310),(1164,124806650757288),(1166,87421510402081),(1168,4464630033127280664598),(1169,86868868063262),(1170,133605831114962),(1171,7600878300365559554063),(1173,544999332425162777),(1174,3800466176732373311510),(1175,7895909108658951888924),(1177,37783396492999086157029405),(1179,1058448728716075162),(1180,8560329705974331457736),(1181,127008023109787),(1182,563010432668254239),(1185,120409074057373),(1186,98417029406874),(1187,129207985979598),(1188,7449870383),(1189,8486430102296889712670),(1191,4612194984016132972623),(1192,100616052662426),(1193,129207784677578),(1194,1094503917571113162),(1195,1058470171944542412),(1196,549501283456376894),(1197,1067478470241165512),(1201,15369650290),(1203,391843406298734606),(1204,698105774689484831),(1205,1089990967060856892),(1207,972895731106177177),(1208,1022384193340588082),(1210,1094503917638443174),(1211,12214255646),(1212,8634098642579275219111),(1213,8966176092744169717970),(1214,14362542169),(1215,133049028092016),(1216,8929206002164486258781),(1217,129205167038618),(1219,508960090381475872),(1220,8117414171977224265882),(1221,133605831098555),(1222,1089970077414260850),(1223,133603213525146),(1224,711654510547968025),(1225,127008761258150),(1226,1007712),(1228,118208171557006),(1229,4464621029226963197977),(1231,1026942225773822109),(1232,508960090113040416),(1233,601709892008019875145216278732),(1235,133605831172274),(1236,113256207884305),(1238,103916399558776),(1239,16376553698),(1240,819742004069523484),(1241,932332544577454225),(1242,129207784661199),(1243,1044962122311327951),(1244,932333094467485841),(1245,1089975026223218802),(1247,1058466323519676623),(1248,119857237205085),(1249,56825896815999337094086801),(1253,127008090284239),(1254,8412701696994047139994),(1255,133603280773274),(1256,4612231017210124361753),(1258,4612194978516896579613),(1259,3209981183849343959065),(1260,115459191160925),(1261,1022377595532795942),(1263,111611974123661),(1264,990912328639144093),(1265,1089954680358510679),(1267,436899747228549145),(1269,1094503917571096746),(1271,10671595673),(1272,63475320946320323218677814),(1276,436896997979717657),(1278,1094503914618085530),(1279,13825335343),(1280,936862535235526815),(1281,1058459725644292241),(1282,837769594638655542),(1283,102816485294234),(1284,819754100107386934),(1285,56221765636780341953028118),(1288,128655075172406),(1289,6863008549519725232191),(1290,113261912383542),(1291,4612185971318447603792),(1292,1058449279075868826),(1293,1094503917571219669),(1294,1035927981598785678),(1295,71032915207958055708082318),(1296,6715119293819445829658),(1297,1053962723422486682),(1298,1094478076094881962),(1299,8670987648019868377263),(1300,851280396406726710),(1301,1040418383730794526),(1302,133605831172283),(1303,1040428282691272873),(1304,1058470170803527855),(1305,981886981401468955),(1306,101716369547318),(1307,86871888756769),(1309,7600864798369817772176),(1310,118208238706845),(1311,1094501167718318230),(1312,15638143144),(1313,100067235856447),(1314,15638143161),(1315,4612231017210057252889),(1316,100067235987519),(1318,846779545021571226),(1319,8412557568060398190735),(1320,53199082463666751791022216),(1321,3579064714900315496473),(1322,6715425585332479049791),(1323,102815075917966),(1324,56825859922511189674983568),(1325,1089999768120082543),(1326,120410080772283),(1327,129207784317098),(1329,981871586695684126),(1332,71032915316044996990574763),(1334,927841585306673206),(1335,981870488190181403),(1337,65889999335705049120899103),(1338,85770228736031),(1339,133605830852786),(1341,8670996655768945770638),(1344,7600761199081552486428),(1346,129205234262191),(1347,4280162600086766542898),(1348,4612231017210392829981),(1350,436899747296051263),(1353,1058472918575866025),(1354,1035941172315086919),(1356,133602945056927),(1357,5829734140473732726814),(1358,579425459663930110099156361358),(1359,127005338452137),(1360,127008760987814),(1361,126452159619177),(1362,711654513232969761),(1366,788217906391285776),(1367,8255332464),(1368,16241352824),(1370,819743103312715800),(1371,851249057170874460),(1372,810742502202212376),(1373,1053941280395296874),(1377,8486430115490425069607),(1378,549472143847800858),(1379,128658296397871),(1382,4243188036150669795353),(1387,702645114417979425),(1389,98967590600800),(1390,1035926881885814886),(1391,8188182590),(1392,134156727763095),(1393,4058639521273291726862),(1394,309521584070648515997811302488),(1395,8043343427669947252768),(1398,36573806464468972835561497),(1399,927794302950825999),(1400,16443654361),(1401,539805937133561809179447034001),(1403,126456320352314),(1405,128656685785135),(1408,15435948128),(1410,7869792829053270832868158572011542),(1411,133605897912431),(1412,12483256432),(1414,6863008500583537827867),(1415,963869287847886937),(1416,74054565611136138632970388),(1417,66196547657538609962229900),(1419,128658095792295),(1421,6789208051429613404296),(1422,128657491189872),(1423,14630740080),(1424,4501523521824455581746),(1425,1053962166686457949),(1426,6862891410292029530143),(1427,4464575989931483717654),(1428,1053944577990287390),(1430,128657491189880),(1431,15704998011),(1432,6862837367096501084191),(1433,12483256427),(1434,86871888592929),(1436,128653464657950),(1437,1089973375009251358),(1438,133053390217312),(1439,981886983952359454),(1440,837768498281513083),(1442,981888633891168346),(1443,16241868923),(1447,14362214489),(1449,981886983549706264),(1451,711654513232846881),(1452,98967590600816),(1453,128655343706208),(1454,927825092632322126),(1456,837753100084912186),(1459,85769960824925),(1461,85769423954013),(1463,963853891463290969),(1467,702645112270495777),(1475,8485961694400807108640)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2573322 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21fa1d1c33d0745 0x68c2fb487f82be 0x220e47982708bef 0xa0a442c8ed04e1) (w 0x20b41384283866e 0x1ff625487fc905b 0x107a448c03d1539 0x5bc04e42bd857a)) (q (w 0x107e15d87fc813b 0x2cba04ec2070139 0x185a103c5e101da 0x10fc1f447fd914a) (w 0x13c42648895852a 0x135a44cc5e1165e 0x22641b983a10ce6 0x15543fe82070d7a))) (q (q (w 0x2cbc103874a9133 0x228e5b789a09143 0x2282399c7330cbd 0x269c27848a183be) (w 0x1a12452c4390bc2 0x5ec3ad88a5030a 0xa5414c81cd054a 0x13ac34a88a101e2)) (q (w 0x143410380911132 0x15543fe8b2f065a 0x13240768894839b 0x2cbc27885e10706) (w 0x1a420e6c1cd002a 0x10fc2644207911a 0x2cbc45784f10fea 0xe242f081cd1672)))) (q (q (q (w 0x18820e6c5e109e2 0x1872196c64509f2 0x268430846858a72 0x256c1a9475b8c32) (w 0x34c2d846c98d92 0x18a420486748feb 0x13bc31444098d22 0x13c456f488d8d22)) (q (w 0x2dbc1fa858e9133 0xe8419f845d077e 0x2d5c09c85909143 0x229652f81f48273) (w 0x314061815f001d 0x22be0db886e915b 0x13da45cc3871315 0x73456f48bb810e))) (q (q (w 0x230636984e4917f 0x197434789a10d69 0x233e2aa881c919b 0x44a46bc74515bd) (w 0x1b7c25848df812e 0x238657785ce8963 0x1962472c3f50cbd 0x1a42474c5d7006a)) (q (w 0x1f0a476c67509da 0x1f0e394817f113e 0x227e2e684ed0bb9 0x1a9a472c8e50c9d) (w 0x107a478c65d094e 0x1b2407881ad004a 0xb8c2438a31091a 0x634246441f8636))))) (q (q (q (q (w 0x126c354418d890e 0x260435d46c98d6e 0x23d60a0844291e7 0x161a47dca050c3d) (w 0x188a47ec59f09de 0x38c42242298452 0x159c277857c9207 0x169c27785be921f)) (q (w 0xcfc1ae83fa9223 0x1cfc56f435d87ca 0x244e3a1887e87f7 0x1e0c202853d0bb1) (w 0x1cfc54285cf16ae 0x2d5a39fc9130bba 0x9ea48dc5cf0552 0x4dc2aa82d10556))) (q (q (w 0x1cfe106891b0e7e 0x1cfc48dcb570b9d 0xb4413b88208e7f 0xa94153883c923f) (w 0x244e1068913123e 0x1cfa48fc76507f5 0xfea39fc1371226 0x1f43ef43fb9672)) (q (w 0x244e10b88408fbf 0xb42349c49b0d25 0x1264318492984ee 0x34c1ce49318c66) (w 0x24fe586860e926b 0x250613485550b49 0xcfc54083f70439 0x25042bf421d87ca)))) (q (q (q (w 0xffc4c3857687ef 0x128a4a0c1370ade 0x15544a0842109d6 0x128c2fd85668947) (w 0x17ee21b821e8947 0x25061bc83c90769 0xba21bcc37909c1 0x1012270c9bf0dca)) (q (w 0x226c492494d8956 0x5fc254845892b7 0x1df6254877c88b3 0x2892111c2a50445) (w 0x6a43cf495d854a 0x134410b8a868f3f 0x286c18682e892bf 0x25861e3833e861b))) (q (q (w 0x13c240fc0db103d 0xf724b2c1cd045a 0x77c3fc496d81b2 0x260608d85d892e7) (w 0x26162cc89f90cd9 0x262e2c784ed0b3d 0x265e037806b1089 0x232a4cec7a515bd)) (q (w 0x1cdc47b49a585d6 0x13a427685bb0b5e 0x157e20d855e8e6f 0x256e10f838912b5) (w 0x269e2db84990b71 0x15fc36a84d70b41 0x16942d8892b077a 0xdcc10f85bd0aaa)))))) (q (q (q (q (q (w 0x133c1c385ad00de 0x1c9a2d6c075098e 0x7d40fb8a69030a 0x1bcc4aa834f08ce) (w 0x126c2d585a30b6a 0x16cc4d3849d093e 0x137c17182df0456 0x16b42668225098a)) (q (w 0x13ec0d18adf0b72 0x256c2d7822d0b4e 0x2a82115c5ad099a 0x11d2230c461034e) (w 0x63a188c3110352 0x244223ac19b0aaa 0x21243d545a38e6e 0x168c0b245ad87de))) (q (q (w 0x99c2db84370b6a 0x23dc48845a38456 0x8c22d9c4ed0b5e 0x13b42d785b3090a) (w 0x127456f822b1222 0x22ac2db422b8b46 0x16fc2d1849d0456 0x10840aa89b08457)) (q (w 0x8c60d185a70aaa 0x155412e870f1361 0x16e411581a30b4e 0x16d44e585aa8457) (w 0x168449e849b093a 0x16e411886d50b7e 0x25c1c280730b5e 0x222c00a809702a6)))) (q (q (q (w 0x16c41dd85bd077a 0x8ac1fb866684bb 0x8c6118825d0b7a 0x16dc3d5831f0b59) (w 0x127424c84ad0b56 0x9742de85b10b72 0x101411585bb0b7e 0x8ac2dd82310b7e)) (q (w 0x8c61bc832e8457 0xa1a12ec09b0da9 0x265c21c432f835a 0x116c03683b88b47) (w 0x1e9a22dc4c50992 0x1f8a262c4210fca 0x55c52187ab0836 0xf4c262813702a2))) (q (q (w 0x16ce2aa82710bd6 0x1332333c14713cd 0x4aa1c5c4370716 0x32c24681f100de) (w 0xdcc1eb83d90626 0x5543c084370716 0x10dc1d081a30b0e 0x289a095c271067a)) (q (w 0xe2e21b8271067a 0xf4c1c586670255 0xfd42d985eb09da 0x159c0a483e48257) (w 0x16cc38e808501be 0x68c1fa86670b0e 0x68c31a86250bd6 0x48c14b43d78742))))) (q (q (q (q (w 0x6ec5498947056a 0xf4c09583d70842 0x1554138833d0bd6 0x199c2ca41238b66) (w 0x48c317842102aa 0xfd42aa85eb0346 0x55c0aa856a8247 0x9c419e8421026e)) (q (w 0x161a095c5eb0aaa 0x155430381550f8a 0x2ad413487ae87af 0x15ae0d186370c0e) (w 0x159c03981490fe5 0x15ac04d83490daa 0x18cc268835f07ae 0x17ac2aa82710c6e))) (q (q (w 0xd262d981a30c6a 0x18bc1a484370461 0x48c00a812b0c5a 0x2b342dd41238346) (w 0x16d42d2857f0716 0xf4c210815102aa 0x1c72118c5550bd6 0x189426884e5048e)) (q (w 0x155430380150c6e 0x91e0d186350346 0x207c097806d0efd 0x18bc0a8824701b6) (w 0x68c00a82310b4e 0x8c609185b30bd6 0x169c123c1511479 0x48c118812b0693)))) (q (q (q (w 0x212a091c5eb0346 0x9c419e813500e6 0x106a095c5eb0142 0xd2413883f50292) (w 0x68c09580370ace 0x48c22685b30bd6 0x4d601b84148257 0x159c1b086251519)) (q (w 0xfd42d985eb026a 0x4ae138812b0346 0x119c452895d0875 0x27f2118c1bb101a) (w 0x8c4513843b024a 0x11340958421128e 0xcf42f583d30246 0x48e2d9855504e2))) (q (q (w 0x263c52787d30569 0x6ec0928a271432 0xb0c295412b928e 0x10840dd812b101a) (w 0x1554138833d0bd6 0x68c1e981230c52 0x253c31441238b66 0x68c091863104e2)) (q (w 0xb440b483d68257 0x11f4431829b038a 0x18a4236847108f2 0x17ac28884ed0256) (w 0x124431b8271062a 0x4ae0d181230c62 0x7ec106882d0acd 0x48c31885b30256))))))) (q (q (q (q (q (q (w 0x4ae0d186330346 0x18d431889010dfd 0x234c13d8235148e 0x161c13182710c66) (w 0x17ac39a80150c0e 0x16cc09181a30c6e 0x4ae09585550a16 0xb24091884f0d11)) (q (w 0x1084138833d02ae 0x5a62f585550256 0x1a240e2c3c70d5d 0x22c00380a88587) (w 0x344079816d0a2e 0x5a410184170a0e 0x16c430885e30c82 0xb0c24889870ade))) (q (q (w 0x48c13884ed0882 0x5443d58157026e 0x17ac2aa812b0842 0x144443a400787a6) (w 0x9c419e81570592 0x17ac2aa812b0842 0x1a242a485748153 0x2a605482038b6e)) (q (w 0x5443d581570246 0x17ac2aa812b0842 0x200430842c387a6 0x9c41618007130e) (w 0x10840a887ab026e 0xf4c2f585550256 0x4dc22e8590800f 0xf4c0a887ab02aa)))) (q (q (q (w 0x9c419e81570592 0x17ac2aa812b0842 0x145c04580aa8587 0x65406880f302da) (w 0x19040b484170a0e 0x15bc2d886110bc6 0x9c42768491130e 0x5443d58157026e)) (q (w 0x17ac2aa812b0842 0x1104161800707a6 0x5443d581230406 0x4ac210815707a6) (w 0x48c05485eb0aaa 0x10840a887ab02ae 0xf4c2f585550256 0x9c42518574800f))) (q (q (w 0x4ac21081570246 0x9c420d85eb0aaa 0x10840a887ab026e 0xf4c2f585550256) (w 0x55c09b82710abe 0x4ac21081510f56 0x1a2c1e985eb0aaa 0xd34347408b800e)) (q (w 0x1092054c6110b22 0x40c35940ab84d2 0x2a4c4dd852a81a3 0x3ce0ec843b0376) (w 0x48e0d1826d0c69 0x180407980751445 0x19fc2aa861b0576 0xcf409186bb000e))))) (q (q (q (q (w 0x1e0d1863504e2 0x3ac33f808b0d75 0x1c2aa861b0f36 0x1e35981a30c6a) (w 0x21142f8412395be 0x3ac4a2416989e2 0x3ac51d416d8be2 0x5b60b681570be2)) (q (w 0x5b40cac07502d1 0x48a0b6c5f101d6 0x80e30086b3093e 0x13cc3e8416d82da) (w 0x155430d8007023e 0xaa100c2010052 0x239c33f83ed0626 0x21c2cd815b0b76))) (q (q (w 0x155430d800709ee 0x1a3424f81370052 0x176430082010cb6 0xfc2bc807500e2) (w 0xa6359813702da 0xae02782010d65 0x8062aa88bb0c35 0x21b43f6821d0d19)) (q (w 0xc3c1dd800f0342 0x87634d80bf0186 0x87437789831131 0x12ac02782010b36) (w 0xfc014802b0cb6 0x176430080070af2 0x1d4036807102da 0x13c44ce402980ce)))) (q (q (q (w 0xae00386ef1306 0x57c01588a901f5 0x21c003824a8057 0x3ec13486b881f7) (w 0x19c014802b0b36 0x186c038806d0442 0x5b42ec82150aaa 0xae1de856c8053)) (q (w 0x6aa07dc13b0e45 0x4ee4dd82c1058a 0x4ec14a80ed0fe1 0x196c37b84730322) (w 0x9401a866f010a 0x47429c811b093e 0x3ec2bc804f0d66 0x186c30080070d36))) (q (q (w 0xe7a07dc0290aaa 0xa407d85bb01c2 0x1b7c1c2886a81f7 0x47c3378085018e) (w 0x45c003869b04aa 0x245288025009e 0x1b3406785790cfe 0xb1c16082c5035a)) (q (w 0x1acc2dd82a71376 0x32c1cf82950532 0xa42aa860101f6 0x3ee04986d4819f) (w 0x176410185f101d6 0x1c12b40cf819e 0x4ee2cd85550c36 0x11dc2dd856d0d75)))))) (q (q (q (q (q (w 0xa435c868d078e 0x33c09d85d90b36 0x55c20c40cf809e 0x17c4075813114f6) (w 0x48c012869b09e2 0x33c30086b3093e 0x57e2f882028277 0x57c0768a7b0e95)) (q (w 0x196c01280290d36 0x33c09d85d9006a 0x127c1d540298c02 0x18d435986bb019f) (w 0x19fa014c6010052 0xd1c1f6413b908e 0x1264359415f8a7e 0x1c56f816d8d5a))) (q (q (w 0x1b40b5419189e2 0x1aca0b5c0290322 0x48c0d5c6a50936 0x196c2fe84228403) (w 0x155430d86b3093a 0x2d1c09b81230402 0x80631a85bb0bb2 0x176410080250bed)) (q (w 0x80631a85bb026e 0xc8433f88f31269 0xa401e83530626 0x16ec09184990d5a) (w 0x34c53d867e8407 0x6c210ec69b0196 0xe740e380130032 0x29ea009c0f7158a)))) (q (q (q (w 0x1a6c009867f01d2 0x87419e813703be 0x4e014803d0d5a 0xfbc47987910de1) (w 0x80c02b85790026 0xa7c09184990d5a 0xa401e86bb0b76 0x2b1410e87a08027)) (q (w 0x1acc00981f5035a 0xa7c5a38029007a 0x80435d86350b76 0x196c00380d08027) (w 0xf408e85d88033 0x15e0148007004a 0x4ea00cc4ef0031 0x46a068c3ef07ea))) (q (q (w 0x3de02b80070bfa 0x213c35680d108b9 0x7ec3b886b306ce 0x34600c868d0052) (w 0x73c0d286ef116d 0x17c16881f506aa 0x15e40ae803b00ba 0x1174014835906ce)) (q (w 0x12d414d829f0b76 0x34600c80d10d1a 0x1c34d8a7b032d 0x16ec33f80e300ae) (w 0x13bc06883ff07ea 0x1aec35980190d1a 0x34613a84b28033 0x24dc51782371319))))) (q (q (q (q (w 0x1f9a09dc0290376 0x2442cd861b01a2 0x34601480850112 0x1e120cbc0190c69) (w 0x344012861b036e 0x1c4c0811d0122 0xa2068c1170052 0x48c2788b4701e6)) (q (w 0x48e1af86b281e7 0x12320d8c2091319 0x19fa0e3c879114e 0x71c189831f074e) (w 0x71e014803d03f2 0x73e32d849d0d65 0x3cc0b680f3038e 0x83403f8466838f))) (q (q (w 0x71c2dd80290d36 0x1fe0278019035a 0x1acc24e83d10cb5 0x71e014816b01e6) (w 0x1cf410e81510b75 0x1fc0658029007a 0x8060c881c70c6a 0x80432d8123067d)) (q (w 0x24c050866f13c6 0x1dd40e74123809e 0x32c07980290246 0x1fe0e3863500fe) (w 0x1cf2091c1510e79 0x9f400c80cb0026 0xa43ae81ad009e 0xa40b583d08027)))) (q (q (q (w 0x4c065812282d7 0x6b40b586350032 0x1fc02780290eba 0x73a009c0f3039e) (w 0x18d406c867f14f6 0x14e412a8025101a 0x3cc02780290d36 0x186c0c880130bb2)) (q (w 0x3cc4e581ce8033 0x20340d6819680ff 0x1fc337412383ea 0x1dcc09d407f8032) (w 0x4ee0c88029150a 0x3642dd83710cfd 0xf2c09d8635019a 0x474219859b0dbe))) (q (q (w 0x176402780070d36 0x19bc30d81910026 0xcfa00cc07f0032 0x4ee079804f0686) (w 0x1a6c53d827301ed 0x4ec32d416b809e 0x94406863502d6 0xa403f83bb0032)) (q (w 0x186c0c880130bb2 0x6607981ab0aaa 0x1fe02781230051 0x296c253865b00ae) (w 0x64065804f0d4a 0x3dc30d405781e6 0x13c03580710eae 0x6406580130bb2)))))))) (q (q (q (q (q (q (q (w 0x1fa02bc0570052 0x32c02b85d10e82 0x3cc02780070032 0x1ba200cc0130bb2) (w 0x1a6c08e898101a2 0x4c2ec804f000e 0x126c352849d0cb6 0x75a003c0f30d66)) (q (w 0x18d406c867f063e 0x176401481d31432 0x1c06580190026 0xa6411b81b0809f) (w 0x6401481bb1432 0x15e02780070196 0x7b420184970915 0x19fc18f8a7b07d6))) (q (q (w 0x18d406680d90b76 0xa434d804f00ae 0x32c00c80130bb2 0x5b407981cf000e) (w 0x10aa003c68d01e6 0x15742cf4013893a 0x163c2cf808b0b1e 0xa647e8ade8033)) (q (w 0x14ea027c0db1365 0x2b7a02bc3f107e6 0x1e3c003407f956a 0x834067858281a3) (w 0x8f44a182d10b0e 0x33e2cc859f0472 0x33c079c90d09b5 0xabc07940cf826e)))) (q (q (q (w 0x2c1c01440cf819e 0xb443dd8943041a 0x137c26e84930472 0x2ad40678401087e) (w 0x138a067c1370aaa 0x162a079c5930706 0x38c1c288450206 0x202426887c70b2e)) (q (w 0x167c55a80f3000e 0xfbc2aa859d0b32 0x4dc03f40f38806 0x214203fc8090aaa) (w 0x16542c5803b063e 0x126c24e85830b2e 0xa207bc49f0932 0x3cc03f838313c2))) (q (q (w 0x3dc0678555156a 0x4fa014c1370b32 0xa609b80290826 0x4dc014841316ad) (w 0x1b842c540298b22 0x4cc01b80390b06 0x2d5c3c680a116a6 0x164409b8555156a)) (q (w 0x1034003407f8052 0x163c55a8560819f 0x3ce2aa81370052 0x176c2bd81430d1d) (w 0x48e4228a3a81ef 0x1862054c1e50151 0xf92099c599011a 0x1b02052c407014a))))) (q (q (q (q (w 0x1ada09dc68b0266 0x1334003416b84d6 0x170c505860e82db 0x65e29c80148323) (w 0x176c19e82710e81 0x6ac2aa8a1c8357 0x6ae07380cb089a 0x6c62de813d0d1d)) (q (w 0x38407385db0356 0x1d5c34286708357 0x6c40d586a71276 0x1c407380e10bb6) (w 0x176a0d5c0cb00d6 0x9c4012803d023e 0x89c14841c7867a 0x7e20e7c9ad0356))) (q (q (w 0xcf413881c71016 0xa4410a81cf0c3a 0x7ca0e3c1ab135a 0x20cc34e81ab149e) (w 0x1abc2508426839f 0x1b7c435841f0d02 0x21c338859d018a 0xcf4138869d0122)) (q (w 0x1b4127806700ea 0xcf41388299042a 0x1c01e85db033e 0x10ec353819b02fa) (w 0x20cc0d5898f030a 0x3160e781830c3a 0x23240e380910ce1 0xab42ed886f0362)))) (q (q (q (w 0x1d3430e877503a6 0x281c113806d00ea 0x3140d5852b0532 0x60e1cb88da818b) (w 0x2ac406288f115bd 0x2d9c2b1419f931e 0x55c15481550d1e 0x67c210879b026e)) (q (w 0x314113861d0a56 0x22c2ae419f8532 0x6ec4d682968357 0x71c549819e838f) (w 0x74456f419f8376 0x197435a849d01da 0x17ac0cf81bb018a 0x18720cfc19f01ce))) (q (q (w 0x199a0e3c79b0aaa 0x288c1c2867116ce 0x16f42ce88830d02 0x10840a881550d1e) (w 0xcf435780250aaa 0x39c2bd81c704e2 0x71e0cf81c7006e 0x73e17c89cf1131)) (q (w 0x71c0e78289117d 0x67c01e82f901ce 0x288c03a87ac839f 0x74c483868083a7) (w 0x39c0e386af039e 0x73e0cf803d0cba 0x288c1c48521000d 0xbe40e386af01da)))))) (q (q (q (q (q (w 0x263c00341d7833e 0xbe40e38ade83db 0x75e0cf81d7165a 0x5320fcca3f000d) (w 0xec41dc84c90306 0x273a0a6c22d070e 0x87c26388dd11b6 0xe7c0d84183845a)) (q (w 0x1874062828d12ce 0x472100c6710aaa 0x273c29e80cb0362 0x80611685db0402) (w 0x80417a84391171 0x73c0e3819f004a 0x32c1cf420183ae 0x24408f88670362))) (q (q (w 0x8b42ed85550c3a 0x94100814d0ce2 0x5ea0a6c1cf038e 0x89c12c827504de) (w 0x244044861d0b3a 0x1a9a044c0850d3a 0x22433887fb0bde 0x73c2ed81c70d5e)) (q (w 0x259406281f1036a 0x67c0a6843d03ae 0x176c07b811e8113 0x73c0eb803b0112) (w 0xf92044c025038e 0x24dc078414d82a6 0x165c275859e833f 0x197c2758656838f)))) (q (q (q (w 0x1f740958638839f 0x1364281412b8346 0x1de400341d792f6 0x80e276865e8403) (w 0x176a10ec2ed09c9 0xe0c0034239922a 0x89611280068497 0x1a12ac4d9000d)) (q (w 0x13240034257898e 0x9b621b800684b3 0x1a137c4b70925 0x12dc21e422d845a) (w 0x9d61c4800684e7 0x8ba13ec387000d 0x2134003422f896e 0xa5e25b843a8523))) (q (q (w 0x1a161c89b000d 0x25ec00342f9924a 0xc5636e8006861f 0x1a1a3c6bf000d) (w 0x23dc0034349935e 0xd9e486800686c3 0x1a1b8ca2d000d 0x273c00343839346)) (q (w 0xe2642c8006870f 0x1a7a1c5ca77000d 0x12dc4bf439d896e 0xeae44b8006874f) (w 0x1a1e8c7c1000d 0x27ac00342ef85de 0x86610c800687af 0x1a181c303000d))))) (q (q (q (q (w 0x2c1c00344038e1a 0x105625b896a881b 0x2cf220bc4b7168d 0x12dc59d4419896e) (w 0x87e10f80068837 0x1a00bc017000d 0x1bd4003441f8a7a 0x10de2988006884b)) (q (w 0x1a176c4b705d9 0x25d4003443b8efe 0x110625b8af0887b 0x1a233c4b71131) (w 0x12dc2f844718f72 0x11de25b84f088e7 0x1a23ec4b71011 0x12dc3f8449190b6))) (q (q (w 0x88e11180068927 0x1a251c95d000d 0x116c00344b38bf6 0xc36186800688b7) (w 0x1a25acae1000d 0xde400344c793fa 0x13264a0800686f3 0x1a0b4c4b702d1)) (q (w 0x2a6400344cd92b6 0x65625b819489b3 0x1a26dc51b000d 0xc5c00341838306) (w 0x1e0eb8006862f 0x2b7a0ebc4b70439 0x1a4c174421d93fe 0x19940c6831b06fa)))) (q (q (q (w 0x1274204418d8b1a 0x22c348437d8d16 0x12de28084098cea 0x24645498297098d) (w 0x6ec0738a070ee6 0x187a278c1d909c7 0xe1a279c60f0116 0x16342334503858e)) (q (w 0x13c442f81d28a0f 0x142c25b85068a17 0x55c09b84f110e2 0x12da283c50302aa) (w 0x142c0ab8155026e 0x13c413985070902 0x120422b8adf0a06 0x140c13984770a0e))) (q (q (w 0x12de073878d09e2 0x20fa281c5550edd 0x4dc51e450781d2 0x144425280f08a17) (w 0x3c404585f28a23 0x1ce433d451b8c0a 0x16dc09e85d48a43 0x14ee1dd87308a63)) (q (w 0x184229ec1470ad9 0x245c202453f87ca 0x157e16e87928a93 0x187a2b0c3ff1511) (w 0x25da2a4c7a70a92 0xdc0fb45638282 0x25da105c1850416 0x170a2b5c6110286))))))) (q (q (q (q (q (q (w 0x16943b78611027a 0xb8c1cd87d88af3 0x181c411860a8b27 0x186411185e906aa) (w 0xba4504820d0602 0x3241dd83950a92 0x7ec30f8083020e 0x16c00e861100be)) (q (w 0x16e30981370af2 0x844514806b07a9 0x20e2bc8137017e 0x20c083c0811411) (w 0x15e409b805f00b6 0x20e03e857880b7 0x183c16880ff0e5d 0xc1c174855d071e))) (q (q (w 0x184c04180c9122e 0xcd430f81370f4e 0x2822029c0530af2 0x1b1c07c81fb855e) (w 0x15e409b86130192 0x16c0298059020e 0x2fa02cc579026e 0x14c04186ed00d6)) (q (w 0x14e2bc81370c26 0x4dc03081fb035d 0x1524067405b8af2 0x183c2e1861f026e) (w 0xa6c084860707d2 0x16c02582d10cc2 0x24c037806b0c22 0x2fc06480530af2)))) (q (q (q (w 0x15e403e8059026e 0x28a407e81148097 0x184c13b82791412 0x2ec05b8579026e) (w 0x166038825880a7 0x14a02dc8fb15bd 0x12c2bc8a350036 0x15e400d8a3480a7)) (q (w 0x1ac08540838096 0x4dc13c8a290177 0x12c04180b30af2 0x15e4029813706d6) (w 0x15e409b85048097 0x1392029c5791452 0x2f41da89f10eb2 0x1c451482d104c6))) (q (q (w 0x1874029806b00e6 0x242bc861f026e 0x1260258049009a 0x12c0048a290af1) (w 0xb4402880ba80a7 0x14c09b80b50162 0xf6a041c04b0af2 0x1741da83590eb2)) (q (w 0x1cc0618a35041e 0xfbc30880490a92 0x14c2bc810b0106 0xe6402c40b1826e) (w 0x83c02e833105d2 0x17609b8613146a 0x17445685930799 0x15e4085861300e6))))) (q (q (q (q (w 0xcac1a9405d826e 0x5c26482e90df6 0x12400480b100ba 0x184c2bc899f00a6) (w 0x126041804b0016 0x7400d8a350fb1 0x15e409b86130092 0x282416840498106)) (q (w 0x15e409b80810172 0x14451a82d080bb 0x17402481150036 0x15e409b804b00a6) (w 0x1242b585648093 0x16142b186108093 0x1bf415c40498092 0x9b40ec404b810a))) (q (q (w 0x1762578ade80a7 0x1712041c9670029 0x169c3138629116a 0x1fd433a40b1802a) (w 0x2d615d8ade8167 0x5ea05cc3bd0029 0x2ee3ec827704f2 0x16c207cc3010f65)) (q (w 0x2b5c2b78591028a 0x7ee10e80f0820f 0x8762d7813d0ce9 0xf42183c4f50d9d) (w 0x87e068821f00da 0x1fa42f4436b8c26 0x11c45718025124e 0xba418c831d0c16)))) (q (q (q (w 0xbac1808917072e 0x170c1dc83ab04b2 0x864074806b00e2 0x184c21283e90626) (w 0x12429f43018496 0xe3e18083ef0776 0xdac12584ff0b45 0xeaa1cac38f0756)) (q (w 0x16a1cbc38f00d6 0x13dc2f484c7119e 0x185425380850092 0x170c1ca826d0c16) (w 0xeac1cb836b0142 0x1ff40f1405b871e 0x187c4cf85a5053e 0xd1c1b5843905e6))) (q (q (w 0x78e1808613071e 0x181c0f184cf0969 0x16c1c783ab0496 0xe3c1d5805b0a6a) (w 0x8dc117405b872a 0x8de24e863283c7 0xb32180c37d0ca1 0x111c49c42cd8812)) (q (w 0xaec279434785c2 0xdf60eb865c86d7 0xe3e31181030c65 0xe56024875b0c15) (w 0x23438e84050d05 0x162c4a6859e872f 0x1974176892a879b 0xe521cbc3970956)))))) (q (q (q (q (q (w 0x11141a343958eb2 0x8c16e834487ab 0x7dc04e801114a2 0xb76306868e8023) (w 0x6760ce803d0f01 0xf41f380e70e29 0xb3e1678a56868b 0x4c416681371141)) (q (w 0x21ec16480e70a6a 0x421edc80d002a 0x6141ed8157118a 0xb3c1a281f7110e) (w 0x614139819c859f 0x24641a3419d9526 0xa941a2819d02f6 0xd1e2718272833b))) (q (q (w 0xd1c3c081f10a55 0xd1e4d0827083e3 0xd14167819d03e1 0xb3e0aa876883e3) (w 0xdc10580db0021 0x11141a44011841a 0x36417d420b8896 0x111418f8486868b)) (q (w 0xe9456e43498892 0xf6e07a80f0874b 0x3c443b84a915b9 0x5dc0b9844502f2) (w 0x2152212c555088e 0x112422284250932 0xe92212c69915be 0x1d84587865307aa)))) (q (q (q (w 0x1a541b983850692 0x13b427589630cee 0x5cc3b184250e36 0x1faa1a4c17902ee) (w 0x54442980eb0646 0x108419e85f90cee 0x9c452a82bb0116 0x184c22482e5088a)) (q (w 0x5dc0b987630aaa 0x1d8a045c34902f2 0x5dc509869904ce 0x1554045817302f2) (w 0x26dc0c6842a8647 0x18b422382e705c2 0x5cc222808b0416 0x20a43b0418d82f2))) (q (q (w 0x11144ab8677031a 0x5e40bb8b4105ca 0x18b4309821702e6 0x82c1ce83230d2a) (w 0x194a0b9c5550116 0x18b410581730026 0x1af2009c6990116 0x126c33c408b8ce6)) (q (w 0x56c08641738cfa 0x17140a0858682ef 0x17340a0858e82f3 0x82e2068ade831b) (w 0x4c1d783c90df1 0xb96598862885c3 0x1842173c41715bd 0xf341cb80490c9a))))) (q (q (q (q (w 0x2c8c287432386d6 0x4c17443498cf6 0xe5e00986de85d3 0xc3a1cec0130765) (w 0x4c0bd430f8026 0xe9600986c682f7 0x1bda1d7c013133d 0x4c21a43b38026)) (q (w 0xbfe00982fe8793 0xe0a1e6c013105d 0x4c3df43838026 0xad600982b487ab) (w 0xf42212c0131165 0x4c4e643d18026 0x9860098260886b 0x1bb207ec01301f9))) (q (q (w 0x4c3de44458026 0x112600987d8888f 0x1e2a225c0130df5 0x4c53d44718026) (w 0xc36009830c894f 0x8c204cc0130131 0x4c27042318026 0x1e0098006896b)) (q (w 0x12c2270c0130a0d 0x4c05d44b18026 0x4e009821e8177 0x2b7a10fc2350711) (w 0x126431481a316b6 0x39c271c6890d16 0x10844b28ade89d7 0x1cf4257855509c6)))) (q (q (q (w 0x99c34844af89d6 0x1a24345833d04e2 0xb343a88a2289d7 0x13cc07582cc89e7) (w 0x1a1a166c4e309d6 0x9d40da81f106c6 0x1742048a2303a6 0x1a2c27184b7002a)) (q (w 0x13ac32881570ade 0x12bc0928025040e 0x123c314405d859a 0x1e6c1038ade824b) (w 0x12642aa861100ba 0x820e9c6890d16 0xb440878339041a 0x32c14d807d0216))) (q (q (w 0x6b40db82870502 0x20452c402182b6 0x834102883d0e5a 0x1cb2140c15b0412) (w 0x70a143c2d1145e 0xa0441e808100d6 0x82410682050503 0xf02143c15b050e)) (q (w 0x5442483ef146e 0x1b0c2e785db0076 0xb3601e831f132e 0x304178830b1139) (w 0xb340ad807d075e 0x122c14184b51092 0x223a166c31f132e 0x85c16685810096))))))))) (q (q (q (q (q (q (q (q (w 0x12d419e82710b8a 0xc7c1eb848b0506 0xf42ed85550b86 0x2a4c15a8a5c8097) (w 0x200a025c31f0096 0x12e18f804b143e 0x6fe31e8091037d 0x171a141c43f04b1)) (q (w 0xebc40842cd837e 0xb6427a88148617 0x13bc325436385ae 0xb5c16a896c87af) (w 0x123e25088aa887f 0x171a21fc4fb087d 0xb5421f83dd03fe 0x11642f641ff85ae))) (q (q (w 0x16a21eec2d905a6 0x18f432585890e26 0x12dc0aa81510c82 0x242c324443f8f36) (w 0xb6416a847888b3 0x2d216ac64b0c8e 0x101432540b5893e 0x11e6323849f0576)) (q (w 0x17b2250c4e90c95 0xdc431f447988f2 0x190c136864b09da 0xb54322847907ba) (w 0x191c05a85ec85ab 0x2d216ac2d5016b 0x2d616a862107ae 0xdda16ac26d0ed9)))) (q (q (q (w 0xb4c22c437184da 0xb4e321864705b2 0x2d4122843f0841 0x14c1eb862087bb) (w 0x8b40e643d7816a 0xb4c25083d7065a 0x68c1ee8620865b 0x1bc036843a87af)) (q (w 0x18fa21fc77507bb 0x7fe422806d03fe 0x5b20dfc27d037d 0x10fc2e381bf03fe) (w 0x2d413684b3065a 0x1914169849d0c76 0x2b7c1b186470932 0xb320dfc3d7065a))) (q (q (w 0x127431d80e71276 0x14c2618215126e 0x191416b82d905a6 0xf5c1968adf0932) (w 0x2d40df86210c8e 0x2d42aa8608816b 0x272c1d28748816b 0xbc06b811c837f)) (q (w 0x1d421288fe805f 0xc7420b829900da 0x105c076847708e6 0x11cc20b881b08e6) (w 0x16fc02285dc83ff 0x11cc06580e501d6 0x7a2022c41709d2 0x11ca0f4c5090a1a))))) (q (q (q (q (w 0x1aa2166c4171036 0x7a40be817f08d2 0x187c284834b05d6 0x121418981ad0aaa) (w 0x7fc0dd80f1006a 0xc7c32f850d082e 0x13a423b8473059a 0xe14270884a83d3)) (q (w 0x11cc23b82cd063e 0x28427481e90bba 0x7a627481e90bba 0x22ba0ffc31f0521) (w 0x61c35a42cd82de 0x152c00a41878d5e 0x1a42169c2eb05ea 0x1dda16bc5bf028e))) (q (q (w 0x3763a2813701ba 0xb662ee81410d21 0x2cba06ec2d701ba 0xde418742d792ca) (w 0x146a187c26d04fa 0xaec2c2432d86d6 0x18721a5c5130b06 0x1f5430243638576)) (q (w 0x290c115876f0576 0x13140ab81510fc6 0xaee2aa83cf1492 0xaee15d84b70bd5) (w 0xdae2aa82cf1039 0x18a431b8b6113a1 0x181c31c836b0b0e 0xaee2aa81a30576)))) (q (q (q (w 0xdae15d85550255 0xdac2f584b70659 0x18da15dc5550576 0x542c38639148e) (w 0x15540d186070576 0x17ac2aa812b059e 0xd1c4ea892e865b 0x20c4442434784e2)) (q (w 0xd1c451436b8aee 0x4dc138805d06d6 0x10840a8815502ae 0xaec2f58555065a) (w 0x260c0ce8296868f 0x3ac1a381d91432 0x67619682bb0bd6 0x1f8c52183bf0721))) (q (q (w 0x540ce8a490696 0x1554196842102ae 0x10220cec2bb0bd6 0x554164819d1142) (w 0xcb4210813702ae 0xcf415d85eb002a 0x2dba0cec55504e2 0x4dc19f892f0852)) (q (w 0xcf4164815102aa 0x12dc210815704e2 0x1f24278805d0aaa 0xd8c301405d8aaa) (w 0x55c1648a4312c2 0x4dc02e83cf0696 0x1554138833d0842 0xaee13684cc80bb)))))) (q (q (q (q (q (w 0x9d4511432d833a 0x3a40ce8271067a 0x155402e881d065a 0x9a44618628833b) (w 0x181c31982cf0b0e 0x207431b819d0c5e 0x68c02e85550256 0x84c095cadf00bb)) (q (w 0x14ac217847e833b 0x20c409341a3870e 0x7fa109c68b0742 0x9c65578b1f01da) (w 0x23a41cf8aa5057d 0x25c2eb893701e2 0x7e404280a100d6 0x9f40b6826d04e2))) (q (q (w 0x11cc116805d155e 0x1c141f24271963a 0xb3e255812a857f 0xab615681b90a55) (w 0x3c2196c31d1035 0x1b0c2c643478eae 0x21c25f434b88ae 0xd8e31985d71322)) (q (w 0x175a1b5c5390cd9 0x18cc10b85b902d6 0x186407480ed01c6 0xde646c8ade82d7) (w 0xcbc246439180ba 0x1634332831f065f 0x18cc10b88d90196 0xa5c2aa861901da)))) (q (q (q (w 0x17407688d915be 0x1bc419883208743 0xeac0fc8439096a 0x1cc038806b01a2) (w 0x32c012836b01a3 0x155430c80e90bae 0x175c065811d0742 0x1a2a190c05d01d2)) (q (w 0xcc62dc85d7027a 0xc8607480e30642 0x1d5c1d0ca210cd9 0x32c25987a50696) (w 0x3a42eb807100d6 0x1d5c0b543a58642 0x5ae190807100d6 0x27fc2aa86c30741))) (q (q (w 0x1ac065816b01e2 0x17419080e90bae 0xcc456f816b874a 0x12cc0e680e901c6) (w 0xde402e80710642 0x38c198816b01da 0x4aa0b5c05d01d2 0x8ec3a54321839a)) (q (w 0xeec3fb86b48477 0x9a446086b486f3 0x1a2a1d0c5990d6a 0xe821d2c5d70282) (w 0x25c0368259099e 0xe8613a816b07a2 0x32403684dd04b1 0x2c03e815d0f96))))) (q (q (q (q (w 0x2d6400d80fc877f 0x9dc13c80b70996 0x204c12c40b782ba 0xbe4106820a879f) (w 0x1b41e782af05a2 0x2c1df80b70892 0x2de02e815d00fa 0x5761f783a50781)) (q (w 0x2dc2bb8143081d 0xebc584815d0b32 0xfa41f7886b0802 0x175c35a827502d6) (w 0x2de1d0868b0cda 0x82e2dc83310845 0x175c0488633016e 0xf0205bc3a10cda))) (q (q (w 0x9d40b583e907de 0xe8434586b50cda 0x10ec35143a18c32 0x17432c8a230f6e) (w 0x21141f3899c874b 0x17413a816b074a 0x5ac097806d1612 0x9141d08137016e)) (q (w 0x96205bc5550c32 0x9d405b822d112a 0x17443240b782d6 0xb245b5845c848b) (w 0x70c0ad81370d16 0x56421185b88743 0xc2c1054159826e 0x19c0ac80bf0016)))) (q (q (q (w 0x175c04885d700da 0x1b403383a101be 0x5c40f186190c66 0x7ec05b822f046a) (w 0x19b405b88d90aaa 0x223c35a415980ba 0x1864099805d0b32 0x15540ac866d042a)) (q (w 0x1b41e6866482b3 0x56456f81e380ea 0x17405b88d902d6 0x1b41a58ade82b3) (w 0x56442280b711b2 0xd2e02e807502d6 0x2dc42288d90541 0xa8602e816b00ea))) (q (q (w 0xe863f3818908c1 0x2114355863307b6 0x3d431943a580ba 0x56c22440f58d56) (w 0x1a2c35a815d0b32 0x82c2eb415d8cda 0xfa4435863302ba 0xe9430c85d70122)) (q (w 0x3d407887750cda 0xa841d2822f046a 0x2114139806d00ce 0x2dc03a816b02b2) (w 0x26720acc05d0696 0x5ac422815d80ba 0x6143f781f68417 0x16340d1422f8412))))))) (q (q (q (q (q (q (w 0x1aac189822f0d46 0x28bc24786a28347 0x2d6410481a30512 0xfb435b820b0ee6) (w 0x1aac0ac8221032a 0x1d40b5884504e6 0x10920cac05d016e 0x1d4435882b00da)) (q (w 0x4ba0d1c15902d6 0x1d4036812302ae 0x288c0dd81fa8247 0x7ee02e816b00ea) (w 0x175c474833111f1 0x1740b580f10246 0x122454982968247 0x125c0fd87530246))) (q (q (w 0x88405b898316b2 0x288c113861910d6 0x5640ca816b00ea 0x2dc55781a30cda) (w 0xe8c255819e8247 0x2d3c26b419f80ba 0x1d3a0d1c66d06e6 0x1db20fdc06f0eea)) (q (w 0xdcc05b88d912e2 0x89e113823a8417 0x5ac422858d0855 0x1fa2117c633016e) (w 0x267438b8189069e 0xfb40b48227045e 0x2dc0b5884504e6 0x3d4078422780ba)))) (q (q (q (w 0x82c42240f580ba 0x18cc10b816b01ea 0x50c34540f5816e 0x175c1c2866d12ce) (w 0x15dc037816b0eea 0x129c238858c8417 0x5ac1bf820b0076 0x8be1ef82fe8417)) (q (w 0x119211dc80b0fd1 0xd54127830902fa 0xfac18c82e905e2 0x129c139858d045e) (w 0xdfc05b820b004a 0x5ac3ba85d70122 0x1741c2866d00de 0xe8428a86a28417))) (q (q (w 0x129c13986ab00de 0x17401280b702d6 0x8bc0d18618845f 0x1bc3ba85d7070a) (w 0xe9c35a41a382d6 0x85c105812a845f 0x186405b863311b2 0x250c198420b8aaa)) (q (w 0x155430c820b12ce 0x5ac3ba85d70346 0xe14336807500de 0x129c0e6899c8347) (w 0x68c03a816b007e 0x1b54109420b80ba 0x5ac10581fb063e 0x7ee1c2866d00de))))) (q (q (q (q (w 0xcc425387550bad 0x250c30c874f0bea 0x129a109c66d0aaa 0x5ac10942898eaa) (w 0x68c1c2807500de 0x82c48e81fa8427 0x7ee037816b0426 0x18640fd81a301e9)) (q (w 0x5a44ce40f58aaa 0x5ac07a8845016e 0x21411d41a380ba 0x3d44228775007a) (w 0x18cc10b81a302d6 0x2da0fdc05d016e 0x1664043863310e6 0x3d40ac807700fa))) (q (q (w 0x82e0fd85d702d6 0x82c109c2690d69 0x5ac03b807d0b32 0x166203bc15901ea) (w 0x8344ef420b8426 0x2adc08582d103aa 0xfb41f486b507de 0x2dc131820b02b6)) (q (w 0x5ac07a86b70346 0x214439807700c6 0x18e31980b700ee 0xd8a03bc58d0255) (w 0x12041b541a38e4a 0x2114139816900ee 0x175c03183310e4a 0x2dc0b580f503f6)))) (q (q (q (w 0x186407a822680c7 0x1d7c35a406380c6 0x3d441583ef016e 0x65414a86b70536) (w 0x1092031c06302d6 0x2abc05b40f5812e 0x19640b5819f15be 0x5a6091805d00c6)) (q (w 0xd1a0cac0b70722 0x4aa0cfc66513fe 0x186419f84330686 0x166441881410aaa) (w 0x75634585d70cb2 0xfa414e837f05d1 0xd041d441fb875e 0x2d62105c091067e))) (q (q (w 0x322109c27904ee 0x7ec0ad800b01f2 0x6dc109833100fa 0x50c2bb820d03e6) (w 0x5ac0be8b4f0416 0x1a2c33685d70cb2 0x2dc0b488d903aa 0x27fc07884570cca)) (q (w 0x93c02e8063032a 0x175c31982170122 0x17405b81690cda 0x67e02e819e81f3) (w 0x3e430c809515be 0x5a446c806303aa 0x25602e8123016e 0xbcc1d8822f06f1)))))) (q (q (q (q (q (w 0x166430c81a3075e 0x21ac1e680f50146 0xe140ca866507d2 0x18c05b816b012a) (w 0x1384336409582d2 0x199404a80850266 0x67a051c063032a 0x6540b4809f02b2)) (q (w 0x21ca04fc09500c6 0x2dc2cc80a304d2 0x1ad430c81690c66 0x25407d809f813e) (w 0x210435b40a382d6 0x19f41fc86b6816f 0x3ec06d85b90146 0x28c0e481fc81eb))) (q (q (w 0x244c25940f98c66 0x19f407c86cb0f4a 0x15da07cc6330146 0x1a2c2dc81490bea) (w 0xd642ac88568247 0x19f435b80f908ba 0x16e405180e70c66 0x24c06d81230c32)) (q (w 0x3ec2aa80f50d16 0x1994259845681eb 0x17405181c915be 0x1adc2b086b481f3) (w 0x16e4073863301f2 0x3d434580fb01b6 0x3e60c484d881eb 0x1a2c33688931071)))) (q (q (q (w 0xbac17a866d0266 0x3d405184570e02 0x52c556412381f2 0xc3c3458985026e) (w 0x48e07a85990246 0xc3c099c8cb0cd9 0x166432c84570682 0x48c07c861901ea)) (q (w 0xbac17a813282b3 0x3d42cc81591402 0x48c1ac80f90c32 0x1b4c1f240f98d16) (w 0x1c1434581370247 0x12140b641338d16 0x1bc03680a10a32 0x287409980db0eea))) (q (q (w 0x16341f3803d0aaa 0x3d405180f90cca 0x4dc0a882be81b7 0x1a2c07a830f1126) (w 0x28c06d86cb0f4a 0x1c145bb83e481f3 0x18644d2845e8267 0x1a2c33680f912a2)) (q (w 0x1e9420684b3061e 0x3d42cc80db0d96 0x3e60a7826481b7 0x19b441885550275) (w 0x4ee06d80f50146 0xd4c1d9831b0b19 0xbec14f86b6829f 0x18cc33e85b901a6))))) (q (q (q (q (w 0x27fc07884b7048e 0x186409d80db0146 0x16e2069c05d0aaa 0x19f410b8247016e) (w 0x186409d80db0146 0x1b6c3a440b78aaa 0xdec03a8299090a 0x1e944e588c906ee)) (q (w 0x3d407384b70d96 0x34c2aa813b0142 0x1d405b863280eb 0x2de02e8aec80eb) (w 0x1d40518b1f15bd 0x1e640c0407580ba 0x4ee02e849281a7 0xf3a0acc05d0ff1))) (q (q (w 0x44c064806f00da 0x5c40ad807d0012 0x15dc0a1853882d3 0x30c2ad855082d7) (w 0x954579806b0226 0x2645ac82250486 0x56c03e816b02d2 0x19f434588b50b72)) (q (w 0x19b42aa86190146 0xa120b5c0750bae 0xac40e182d100d6 0x1f40b5816f11a2) (w 0x1a2c45a85b902b6 0x155430c80a30cfa 0x5ae03a85d70cda 0x62612c839909bd)))) (q (q (q (w 0x454085807100e6 0x14e40a185770036 0x9e413b82130132 0x16e403e815b02d6) (w 0x28c33e868b116a 0x175c33685550c32 0x50429c416b80ea 0x175c336816b0b32)) (q (w 0x155430c868b00ea 0x46e02e811a82d7 0x151c017802706d1 0xfc402b8529011e) (w 0x2b7a013c0b500ba 0x15dc0a7844f163a 0x9c1e283650cb2 0x1a5c2f3833f06b2))) (q (q (w 0x9419380850cfa 0xed41cb811d00ba 0x21c2cc827d010a 0x28c34586b50236) (w 0x155430c80750bae 0x722013c05d02d6 0xf94345402f84e2 0x1b643fc4027804e)) (q (w 0x44400b83d51192 0x740518861005e 0xed41cb81430aee 0x16640b5827d012e) (w 0x175c09e85b90282 0x9c09b868b00ea 0x84c0b4402f80ba 0x16e401782b10132)))))))) (q (q (q (q (q (q (w 0x50c09e85990aee 0x1d42eb80270282 0x25c1da40278d16 0x9c1dd86d3005f) (w 0x47a013c16b04fa 0x17408e405780ba 0x47602e8120811f 0x92208fc05d0499)) (q (w 0x174127412180ba 0x5a602e8404829f 0x25620b5c05d1111 0x2d428e419580ba) (w 0x68e05a82da833f 0x145a0e4c0b50a85 0x2d400041d5816a 0x84e02e84268003))) (q (q (w 0x147a078c05d01e1 0x17420e4227816a 0x92602e834c8477 0x592094c0b50251) (w 0x1742e0416580ba 0x93e02e83e0849b 0x99a12ac05d0651 0x1743d1426580ba)) (q (w 0x9c602e846684cf 0xd72142c05d0cd1 0x17436740b5816a 0xa8602e8794853b) (w 0x40a0afc05d02bd 0x174054410380ba 0xafe02e838e8153 0xc1a16dc05d05cd)))) (q (q (q (w 0x17446b42e780ba 0x61e02e818685e7 0x4aa02ec05d12e5 0xe7c53742ff88ae) (w 0x1ac0518027060f 0xc2603a85d7045a 0xc1a18cc0ed07a1 0xc6411680270196)) (q (w 0x1d42eb43078612 0x32c08d4307860e 0x199402984568613 0x246c08b813880a7) (w 0x7c625b81f08273 0x4aa18dc5110255 0x2443cb43278f06 0x1e0c0488a108653))) (q (q (w 0xd0e597812a8683 0x243c1c981431119 0xd2e5638270868f 0xd362e28b2903f9) (w 0x1ada1a7c41b0255 0x268432f43559342 0xd8e12583e886bb 0xd961e880e31669)) (q (w 0x4540bb88db00b1 0x1df417c436980fa 0x1b6435480f102fe 0x187c00b832b1192) (w 0x15f400e855506d2 0xbac3488b350286 0x9f443083b905d2 0x167c26485dd026e))))) (q (q (q (q (w 0x1ada175c36505b2 0x197c17581e90206 0x454026844685d7 0x9dc04080c3017e) (w 0x8441078763055e 0x2f443442f9826e 0x264168810b017b 0xbe4030800900fa)) (q (w 0x7417181370896 0x15f40a0859f166a 0xbac2ee86910286 0x1f2c36282e8803b) (w 0xe5c59a83b500d2 0x7616c859f003a 0x742be81430d21 0x32c047401d8bba))) (q (q (w 0xbae065816a85c7 0x23a17cc49d0d6d 0x2bec095432b804a 0xfcc25d88bc86cb) (w 0x68c25c816701ae 0x1494293853303aa 0xc1c6807b0a46 0x50405780ad05fa)) (q (w 0x1f14273811f0466 0xe1e38087104a 0x1ee32e82690b15 0x203c056c26d0711) (w 0xabc1688263046a 0x4e40be818f0b0e 0x12438581f7101a 0x2be09b81710aaa)))) (q (q (q (w 0x2bc01e803b027d 0x4407c40af8b16 0x462df85dd0afa 0x15ec32e804f0bb5) (w 0x2b4008822b0ffe 0x12742aa8171031e 0x127c078823504ee 0xdc01e85688023)) (q (w 0x35e1f38568809f 0x4dc06b849d0aed 0xdc38340f98296 0x51c11580f9026e) (w 0x7dc01d876481f3 0x442eb4167841a 0x5ec39682d10f06 0xec0538185013a))) (q (q (w 0x175a008c20d0eca 0x59c00888070936 0x4fc09c85550092 0x51c053813701f2) (w 0x3c2008c1410296 0x127c03a409d9246 0x2740b3c0f101f3 0x1664008c1410022)) (q (w 0xf9c07889ef093e 0x12742cc409d826e 0x4b6096858b031f 0x4b44f7877b0b31) (w 0x15a204ec011013a 0x1d940a18577093a 0x50c2eb412d813a 0x2c4413741a38aee)))))) (q (q (q (q (q (w 0x1b4003824300d6 0x20413b81c300de 0x1e09f8137055e 0x12cc10081db0215) (w 0x98c0be807d101e 0x6dc168856703e6 0x12415882050ee6 0x15cc24c85750aaa)) (q (w 0x127c07881430936 0x27409b813f0346 0x9dc13c857083ab 0x1e003857083b7) (w 0x9b41c583111635 0xa6c03e846f087a 0x2a4c16881ad0ace 0x5c41048185145e))) (q (q (w 0x15cc0ea81db000e 0x142409b81430aea 0x126c09f85550092 0x68c24f80f10932) (w 0x85c0104007813a 0x82451782790e22 0x3c420187830a12 0xb440e582808043)) (q (w 0x172a0d6c72d050e 0x12b41dd83bd1396 0x20f40db804b14c6 0x177401081ad04ee) (w 0x1e0c20185d30bb6 0x127c24d80f1000e 0x27409f812d0346 0x1e2aa8049026e)))) (q (q (q (w 0x127c24e80d701e1 0x1c41a81370aee 0x840a4822a8043 0xf9c0b34007800e) (w 0x1c44e1817a8043 0xd7c0af404b844a 0x248206bc035013b 0xe9c272412d8122)) (q (w 0x186435a859904d2 0x68e24e81d682bf 0x6ec5498a070e35 0x11dc20b80451306) (w 0x173c25685dc808b 0x38c2d6822b13ae 0x29c18f809f01d2 0x38c115409f8196))) (q (q (w 0x114095876513ae 0x4ac04f80e90196 0x12741be409f808a 0x6b6022812b04d2) (w 0x9a40d180a702bd 0x4fc02b87d682bf 0x9401d803d1256 0x155404f815f094e)) (q (w 0x114095808d014e 0x9cc2ff824e813f 0xbfa04fc08d013e 0x54022824f05ea) (w 0x115a053c273013e 0x29c042812b0d86 0x11604f8015008a 0x29e4e5855f0969))))) (q (q (q (q (w 0x8ba0afc0a109c1 0x19f20d1c2ed093a 0x23920e5c64f093a 0x7560e583f505f2) (w 0x17120ebc2170f61 0xd142c341db964a 0x4aa0f9c29b0552 0x5a416c42018022)) (q (w 0x8b44a1422f8022 0x2d5c1008393113e 0x104a117c141045e 0x9042d74233826e) (w 0x80406e874509da 0x37611781470466 0x167a117c3851205 0x33e14d8587019e))) (q (q (w 0x8ce2aa87b511a1 0x12a42cb83710b29 0xb42140c0f10a22 0x163c1088661019e) (w 0xa1e14e80f0819f 0xabc2cc82d1041a 0xa42c080cf1572 0x2d5c09f8233026e)) (q (w 0x374014898b01ba 0x374014898a819f 0x63c140858a85b3 0x37416c812b0aaa) (w 0x95c58b83568503 0x9ec11e8235015e 0x83401d81f70332 0xa42aa833d0502)))) (q (q (q (w 0x33e067813f01ba 0x33c2c5818f0255 0x84a067c0dd05b2 0x126c079423d831e) (w 0x37440b85990b2a 0x9ec11e858a84f7 0x69c014858f019e 0x2d5c1198ab90332)) (q (w 0xa1a11ec0dd027e 0x13443e385970376 0x14ac2cc859f07ea 0x7cc239823d02f2) (w 0x163c2c0859d019e 0x2d5c2aa80490052 0x2ae410882d101ba 0x7cc09f8233026e))) (q (w 0x163c5ab8581019e 0x155402480dd0052 0x126405785968053 0x3c410680f3031e) (w 0xa4067813f05ce 0x2be06e859901ba 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,216056316641286),(1,164713282907300581937537245383196120678425),(3,79172287078433),(8,61029405171737),(9,124259512541298),(10,1753174),(11,995415378846400626),(12,119856968876056),(14,968360791370596385),(16,113810192195695),(19,7651328026),(20,7932910686499653820449),(21,4612231007314452414493),(22,62264992930953464291868719),(23,118761685926041),(34,4746655841747786254216188591005721),(36,12214255649),(37,465519560400557409046023512178),(39,788217355561451536),(41,927844339320504431),(43,17594266599438),(44,134154512719986),(45,986406528108871734),(46,15436038191),(49,14698537072),(58,1302640),(59,15705358458),(60,102815008759953),(61,927825091356991543),(63,7932802596809591758872),(65,963800558974787598),(68,102816082419832),(69,14362312793),(71,17594266632206),(74,14698135664),(76,12684951709),(78,4442367672172428807261992662589454),(79,4685778889075712102660426466517017),(81,1794160),(82,65892213201728762660192288),(83,8671010166568365187224),(84,8486322012607902048303),(85,806210857444040729),(86,1058472918441672818),(87,7932811604005625487393),(88,65894353213217240288542775),(89,981870487116668955),(90,123315045737123898165157920),(91,4464575984431777832985),(92,117655865139289),(93,66800678579997442506408084),(94,7932933202848590774409),(98,932347938948333688),(104,8486488680432690905202),(105,88864681317826590501298182),(107,4442367672172428807261993669230623),(109,87418825736303),(110,968357489278197785),(111,788217356233130129),(120,1425454),(122,10671562864),(123,86871083253793),(124,10671218735),(125,10671571097),(126,4482848325663525781442146834940040),(128,120406993240097),(129,8188207183),(131,85772108693537),(136,990895282853224588),(137,6789108968389319205000),(141,17594266632214),(142,17044175241230),(143,30790016876566),(144,30790016974886),(145,684608722521784352),(146,56219293795595763088351261),(147,8080583716078418067488),(148,14351832620417824284678),(149,999534),(150,36574249231378683204657183),(153,8043483061249635000408),(154,11745353873),(156,86871888822305),(157,14630674542),(159,86871620321313),(166,7748308117429081047072),(167,30239925518358),(169,945838393240854617),(172,15436464250),(174,15704899706),(175,127008291610783),(176,4169428084752130891790),(178,8188207207),(179,11678244975),(180,8389550190),(181,436866758121570326),(182,124258908258418),(185,126458467835994),(187,8117274542246364086412),(188,6862900447730471485473),(189,12081004712),(192,10847144907794660253702),(193,15168135282),(195,15704473720),(196,995410978450849906),(198,8043492068447883051041),(200,65893320177534707198853142),(202,67077793390671),(203,963800558974787610),(206,128658297176186),(207,222653386407942),(209,113257550340207),(213,8389509211),(214,4685746702634690682787023051743257),(215,56825306493165181198278796),(216,85769960300575),(217,4280162589091381600311),(223,1040453024387555530),(224,8633913992795529773222),(225,55616786528941771532173456),(226,1053900593431257113),(227,128653062004760),(228,1837523629186318408),(229,119860592762970),(230,15704932475),(231,128656685883470),(232,14630740088),(233,15704907872),(234,981897975914307677),(235,4464630012234143359001),(236,129207784399023),(237,6862900449929494741025),(241,8080642291466379673711),(242,1035927976296177703),(243,8671005662968670707854),(244,14429413491),(245,15436021871),(246,102815746965618),(247,15704481912),(248,8523238031402942586995),(252,1035946125620854898),(253,1058466322378367130),(254,8188182587),(255,8670956121173276180594),(256,67076719124505),(257,113257952796750),(259,15704481888),(261,274852008419498889359955066911),(265,7718420571),(268,120960977428594),(269,8486430117692468551751),(270,981870486713802783),(271,124257230561394),(273,102816485163122),(274,12148170866),(275,15089702383366206349318),(276,113262180917326),(277,1277980),(278,12550824050),(279,1058466323385409693),(280,1058472368820052110),(281,95118293139601),(283,102262031114298),(284,711652310518538270),(285,391830761847857166),(288,12550660253),(290,15436726394),(291,14429708445),(292,544983387358937113),(293,120410953375858),(294,62265435778918619957395544),(295,69823804902845401920643094),(296,7600896314768699547663),(297,67077793439803),(298,8043618171432110120982),(299,134155586650226),(300,134154512908402),(301,981886980864598043),(302,118208171557017),(303,8486470663288825045145),(304,8670956116774760267930),(306,8389533803),(307,8389484591),(309,562982392370028573),(310,129208120270962),(311,16443408499),(312,15704416366),(313,15705333875),(314,14698569842),(318,14430134386),(321,995410979054829682),(322,128658297176250),(324,581898014790398278840720031775),(328,986406529451376754),(331,15436898419),(334,8188207151),(336,8188157999),(337,544983388365709337),(341,12550840477),(342,129205167038621),(346,12685107368),(347,119311039037584),(348,963870386419859479),(349,129208120205426),(350,2914833287466285522966),(351,113262180909114),(353,1017933926604423282),(356,13825605713),(358,8671005642625155195053),(359,8187928623),(361,8523328116583991533599),(362,71032915284523648158122098),(363,1917051),(365,12483190894),(366,14630715485),(368,8006855315719552426126),(369,85214298890254),(370,837748699420696607),(372,14228750536),(373,698111270704111638),(375,16375799922),(377,14631256174),(381,517946946456313882),(383,15705161850),(384,119860593377376),(385,927828392308236318),(387,118210050277488),(388,85214298890262),(389,8080574727575089422484),(390,1058472920589369458),(391,129208120172658),(392,1908873),(394,1058473471284658290),(395,124808395112559),(396,986406528444711026),(397,11677941867),(400,15704932462),(401,539804123523435406459977523247),(402,302090920856209824533436432410),(403,128653464649758),(404,4243142982560062423071),(405,78617229123610),(406,1058466323385393339),(407,71032730740474979629285402),(408,86871888494625),(415,53332220182560),(416,8633895968497119977495),(417,15704997998),(419,837756401774190625),(420,8634058069495463477280),(421,128658296430639),(422,1053944577990180894),(423,837756399827927070),(426,558499686014115872),(430,7600617066851046457376),(432,120410080764018),(433,990912328974418034),(434,128656685875247),(435,120960977182834),(442,7489927596308643373082),(443,8523413693780991590574),(448,1040455772025569327),(449,71032915275520298536501362),(451,103366643630194),(452,124257230536818),(453,124256894992498),(457,102265185591326),(458,117661570089014),(459,119311441690777),(462,968389382297403545),(463,102816283861146),(467,66528306159728),(468,48384350666774),(469,986407080079573106),(470,995409330659524750),(471,121510733349021),(473,1040449725315334286),(480,544988887400505376),(482,544988886527975456),(484,986403230916870298),(488,986406526230118514),(490,121510599155912),(492,549489738181656602),(494,129208119648370),(497,52780652257309),(498,53332488683552),(499,113811198836895),(507,702645112874147868),(509,128653464551454),(513,86869069914142),(515,508960090112655377),(520,14832845001),(521,120410952958111),(522,981870488392040508),(523,12483256435),(524,102262836715616),(525,837756400364838942),(527,103366643654770),(532,563003285104230429),(533,7718420539),(536,68727060914235),(538,986399382491603098),(539,1053945128820097138),(540,15705358563),(543,71032915230462858631528562),(544,16443449459),(545,3210089279036695240729),(546,4239479217460481894408915371786376),(547,995414828620832910),(548,66800678634040638034854036),(553,896276805966422114),(555,15705161839),(557,9003060573691461648498),(558,53332488618016),(561,8560329705973257412745),(568,8523382166934332252302),(569,14630740083),(570,15436406921),(571,15704481907),(573,981897974974726225),(574,83571139043352),(576,127008761372879),(577,8634058124477018112096),(584,990912329042026610),(586,981870487184015392),(587,15906472108),(593,102816485294194),(595,1058466322848104590),(598,309521584070648515997811310680),(600,7933018773990558343304),(601,129208119681138),(603,118210050777247),(606,927828391167139870),(611,1058448728514576498),(612,968391028141899890),(614,15168397426),(621,8671010163818981802098),(623,16443408564),(625,15704997984),(635,355810211233259542),(638,109412682432649),(640,8043708241233151008800),(641,1302582),(645,118208171581473),(648,11677851755),(656,128657491091546),(664,8633787881006215995425),(667,981886981669904411),(668,391843406298734618),(669,121510598287392),(670,563003285641076761),(672,1035906536960811024),(674,1058442131310518414),(678,65289705903524282327285908),(679,842269898684211353),(681,4243165518152532975642),(682,183),(683,4612194978517702271008),(685,14564376781),(687,14564303000),(688,4612231017210728374301),(694,563003285641101341),(710,15705358447),(752,15705260155),(762,113810125013137),(786,117660227149882),(806,8043600124601765904416),(816,842274297200484497),(817,463901001544753174),(818,15436726383),(864,65890700424590733704093718),(865,1040451924875927702),(866,14430150809),(868,15436054639),(869,15436464239),(872,126454038577241),(873,10201464921),(875,3357699267022003896351),(881,8486484160886587252763),(882,1058466323519627465),(883,1035907085978312785),(885,409860003831472150),(897,8671005645374336917646),(900,1103448436743397464),(901,10738720910),(908,98416962257038),(909,810742502201974899),(910,517963990832963606),(911,120960977617055),(912,4243142982560129671199),(915,810742502202245148),(916,126458467934310),(917,544988887064903712),(920,121502545149984),(921,62264254894527089771544607),(925,968361891486441614),(927,6899870500373311791134),(929,103916399476766),(930,14631256187),(931,86322065391674),(932,1040449725382910154),(940,117659958714422),(943,563016481593065532),(946,113260301770782),(947,1058472916629209118),(948,120407261962393),(949,102815075917977),(950,8670987648569691291822),(953,12550791341),(954,932341340804694166),(957,5866749241205663326232),(961,128653464559646),(963,13825335403),(964,963836847220981792),(966,118210050654367),(968,120410684514446),(972,15704383591),(974,8486340030308973068315),(975,15637545097),(978,15704899695),(980,128654538301536),(981,14631010397),(982,986391134678106271),(993,8486484158688973414439),(994,544999333096251417),(998,4464621033075656900646),(999,126457662529583),(1005,4612231017210325721117),(1007,6936818032816577257612),(1008,563012083009683516),(1012,1053944579131490446),(1019,544999332492271641),(1021,1040455773166624934),(1022,128655075270710),(1025,1058466322848465038),(1026,117655999504470),(1032,8117553784115428565140),(1033,16443449524),(1035,1044962121573064870),(1036,120410617757855),(1037,120410953302203),(1040,56826413414915290053197854),(1043,252231819058208790),(1049,96218677321870),(1050,711654512695975969),(1051,950326599302791218),(1053,128655344099469),(1054,810742502202261534),(1056,562999985160208413),(1057,119857371389982),(1058,1058466323049865370),(1059,129207382008015),(1060,14765744330),(1064,1040449725315760270),(1067,936862535503962271),(1070,126456320450662),(1077,120410617782426),(1078,842274297200484505),(1081,517946396499173398),(1086,134698295296056),(1087,103365435662481),(1088,563003285842886688),(1091,102815008759950),(1094,12483256416),(1096,70730646931632093517963423),(1102,1058466322915647686),(1103,119857371635742),(1112,71032767710572707816292511),(1117,2914833287466285522969),(1121,4464621029226963206169),(1123,70427603630808318149271692),(1124,1040449725517127830),(1125,436896997308817433),(1126,113257751445536),(1130,986376289995956366),(1135,7932928700348474990728),(1136,927828391099752463),(1137,563016481593163864),(1138,981897974974750798),(1141,391843957598208031),(1142,14630740064),(1143,128655343706218),(1146,3579060206901097914393),(1149,102266796204086),(1150,102264782938136),(1154,7748434238013682426006),(1156,1040418382992457758),(1159,102264246067216),(1160,102265051373596),(1163,119309226336310),(1164,124806650757288),(1167,113260301860894),(1171,7600878300365559554063),(1172,846776247560437913),(1174,3800466176732373311510),(1176,128655343607866),(1177,37783396492999086157029405),(1179,1058448728716075162),(1181,127008023109787),(1183,8043618185727237677083),(1185,120409074057373),(1188,7449870383),(1189,8486430102296889712670),(1193,129207784677578),(1195,1058470171944542412),(1199,309521584070639497802768932919),(1203,391843406298734606),(1204,698105774689484831),(1207,972895731106177177),(1211,12214255646),(1212,8634098642579275219111),(1214,14362542169),(1217,129205167038618),(1219,508960090381475872),(1220,8117414171977224265882),(1221,119856968982552),(1225,127008761258150),(1226,1007712),(1227,129207314800791),(1228,118208171557006),(1229,4464621029226963197977),(1232,508960090113040416),(1234,896269657999597593),(1236,113256207884305),(1242,129207784661199),(1243,1044962122311327951),(1244,932333094467485841),(1248,119857237205085),(1253,127008090284239),(1260,115459191160925),(1261,1022377595532795942),(1263,111611974123661),(1271,10671595673),(1279,13825335343),(1281,1058459725644292241),(1283,102816485294234),(1288,128655075172406),(1290,113261912383542),(1291,4612185971318447603792),(1299,8670987648019868377263),(1301,1040418383730794526),(1305,981886981401468955),(1307,86871888756769),(1310,118208238706845),(1312,15638143144),(1314,15638143161),(1318,846779545021571226),(1320,53199082463666751791022216),(1321,3579064714900315496473),(1326,120410080772283),(1329,981871586695684126),(1334,927841585306673206),(1337,65889999335705049120899103),(1338,85770228736031),(1346,129205234262191),(1354,1035941172315086919),(1357,5829734140473732726814),(1359,127005338452137),(1361,126452159619177),(1373,1053941280395296874),(1377,8486430115490425069607),(1387,702645114417979425),(1389,98967590600800),(1394,309521584070648515997811302488),(1395,8043343427669947252768),(1403,126456320352314),(1405,128656685785135),(1408,15435948128),(1410,7869792829053270832868158572011542),(1412,12483256432),(1417,66196547657538609962229900),(1423,14630740080),(1424,4501523521824455581746),(1425,1053962166686457949),(1427,4464575989931483717654),(1431,15704998011),(1433,12483256427),(1434,86871888592929),(1436,128653464657950),(1439,981886983952359454),(1442,981888633891168346),(1447,14362214489),(1451,711654513232846881),(1452,98967590600816),(1453,128655343706208),(1454,927825092632322126),(1456,837753100084912186),(1463,963853891463290969),(1475,8485961694400807108640)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2573322 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2bc0bc82ab0051 0x1fc56b402996ae 0x4dc06e8029147a 0x7e418784828053) (w 0x1fc1f182fa80ff 0x18a405980a10bea 0x5142b784130f1a 0x12409b850b0b62)) (q (w 0x1fe01485910aaa 0x8aa057c9ff0255 0x26540b240b38fb6 0xc3c067c68b0d0e) (w 0x3ce1548a8481bb 0x1a3c134887301b9 0x74c07986290b22 0x12409c85cf010e))) (q (q (w 0x1fc01485910aaa 0x516446812a81e7 0x5144a181ab0ce9 0x3cc078868b093e) (w 0x8cc56d82350d22 0x2b6c15782d10052 0x63e01481370466 0x198444689490255)) (q (w 0x7ce07980f10052 0x12a432888170d0d 0x79408f42338956 0x8d64ca812a83cb) (w 0x7cc0d381990466 0x3cc0788029031e 0x8441558ada831f 0x15540f24199841e)))) (q (q (q (w 0x2d6c15041a781e2 0x9a434741e58d12 0xa42c885550092 0x69c18781e483e7) (w 0x66431481f30856 0x173c3458087093e 0x16442aa8049031e 0x3cc078807f0052)) (q (w 0x3ce2f0812a8053 0x4fc03f80290271 0x2bc078402980fe 0x2413c88de80ff) (w 0x2f407e418f8052 0x5ec00d8111035e 0xb4413b809700fa 0x2640c781370052))) (q (q (w 0x111c00b40bd831e 0x42c03882430882 0x14402a830b0222 0x237c061800b009a) (w 0x5ec13b8081012e 0x83c0c781370052 0x1460c78099017a 0x1c9c41e813d15b5)) (q (w 0x2f60f4812a80ab 0x1a2407ec03b0a89 0x127424c80f10ca2 0xc6c344418f893e) (w 0x5a406e81d305ae 0x4f43458b35031e 0xa4028887f00aa 0x374028822a81bb))))) (q (q (q (q (w 0x127c07e80f081bb 0x3f62eb87650f06 0x1f842ea89090599 0x20840ed829f0ac2) (w 0x5920c7c5a107fe 0x854090419989de 0x6642e281b90526 0x4863b385d302fe)) (q (w 0x2f409082670a61 0x175c59a818f01e2 0x155402485cf04c6 0x3f410782d10bb6) (w 0x21fc02a813701ba 0x4aa06ec0510052 0xffc54d80fd8806 0xa6c1538b350726))) (q (q (w 0x1442d085cf01ba 0x4843a182b28243 0x31a090c0dd00a2 0xcb420a418f812e) (w 0x994344818f072e 0xacc115813d0d16 0x4dc004829b166a 0x48402a802904f2)) (q (w 0x1a220c7c05101ba 0x4942d841998a62 0x69e09e822a824b 0xa9c092812100a2) (w 0x1442aa8049031e 0x49609080dd0536 0x74c159830f0599 0x5120c7c555041a)))) (q (q (q (w 0x4940c780f1093e 0x69c345805101ba 0xc620c7c12100a2 0x15040d541a7812e) (w 0x8740238a51061e 0x241088307034e 0x662023c1370052 0x2cd402a804704ca)) (q (w 0x1440c782a7060e 0x11e092812101ba 0x171407e85610bb5 0x14459a822b0b9e) (w 0x37614e833080ab 0x74c18781650d0d 0x4f419880dd01e2 0xbec028822b00aa))) (q (q (w 0x4f431480cd053e 0x1241158b3500aa 0xe4a02ac0510aaa 0x154488888d027a) (w 0x3b4111405580a2 0x127c09581e9113e 0xa94168820d01e2 0x9dc02a8331026e)) (q (w 0x3360288029008e 0x127c066813d0469 0xcc4106822b01e2 0x9dc02a82a505a2) (w 0xa409b8051008e 0xecc17089ca808f 0x5c404b81c280a3 0x4dc040827700ab)))))) (q (q (q (q (q (w 0x2060238a370052 0x33651b81371021 0x7dc0e088470081 0x70c05f82090336) (w 0x25c01440dd826e 0xb0415480dc81fb 0xa406682b101fa 0x159a066c047146e)) (q (w 0x376003814303fa 0x1a2c31482530d0d 0x5942e940dd81ba 0x10440b80dd0bae) (w 0x6a42a781f70e8a 0x70c05f82090336 0x11c51b8029026e 0xe5c1da404181fa))) (q (q (w 0x4540bd8073003e 0x10413c82c1021e 0x28dc014813701fa 0x3360668081008e) (w 0x9e405f81a105a1 0x12c427e839c81bb 0x1cc06e817b003e 0x4dc087811501fa)) (q (w 0x2040238a370052 0x122c1a98364803f 0x4564ef83350676 0x1d7c17d82e51085) (w 0x49600382328243 0x1cc038812104b1 0x3dc08a810d0196 0x9e406183971026)))) (q (q (q (w 0x26400e81bd007e 0x33407885550092 0x3f415487450536 0x11c51b801f0562) (w 0x7e09b80290102 0x28da066c1250255 0x277c21a410d81c6 0x2fc006810d02ee)) (q (w 0xac407e82c10386 0x11c51b8029026e 0x4dc00f8811003e 0xeda006c047146e) (w 0xf2c07e80c1060a 0x28dc0148137075e 0x33200fc00d008e 0x10443680f10e8a))) (q (q (w 0x3c13c819b0342 0x28dc014879f0822 0x10600f800d008e 0x1da01fc03f0759) (w 0x3840bd82cd0e8a 0x7c2aa81bf007e 0x42c1e583d504f2 0x3406083970672)) (q (w 0x10405f82c1146e 0xa4023808101fa 0x115c0b4403f826e 0x5ec0ee801d036e) (w 0x62c066401d8102 0x11cc00e808181e2 0x9e400f803f002e 0xe5c19c8555066e))))) (q (q (q (q (w 0x2fc160800d0182 0x11c09b80fd0082 0x2fc13c8a410052 0x3f409b80410182) (w 0x10405f82cb0052 0x36014813701fa 0x1a442be81430bb9 0xa403e800c802f)) (q (w 0x162006c047146e 0x97426f801d84fa 0xa4006809b0992 0x8fc02682d0803f) (w 0x19400e80bf00aa 0x4dc39d801f04ee 0xa4006809b04ba 0x15540f48080803b))) (q (q (w 0x29140148279003a 0x6540a4804e803f 0x27bc07a83010456 0x7c25b803d0826) (w 0x3400e81e90e76 0x1fa00fc029026e 0xed400f80df0072 0x7a412e873b00e6)) (q (w 0xa4006801d0136 0xbec311401f826e 0xfe180829b032a 0x70c107803905a2) (w 0x104c032817b01ea 0x974065809b0e76 0x372020c78d03d2 0x1e344f780650566)))) (q (q (q (w 0x10412e809b02de 0x742aa8049003e 0x7e09b8029001a 0x9bc01c803f0485) (w 0x1c436280f500aa 0x9dc3c6841300ca 0x32c09b873b003e 0x124014800d04ba)) (q (w 0x3600e81e90aaa 0x1a2a00ec36501e1 0xec078401f82ca 0xe604b81f88053) (w 0x1f4089806b0889 0x9e4108800900c2 0x4dc15882af1576 0x96438e867a807f))) (q (q (w 0x204c036806f07d2 0x32405f83bb010a 0xfc084810501fe 0xac455d82790012) (w 0x3400a8137055e 0xb44106815c8013 0x4dc00d8abb04ee 0x6e004887f05ae)) (q (w 0xfbc13b85530311 0xfe0d780cb00e6 0xfc224855b0185 0x38c038806b0cf6) (w 0x1f7c08881af0c62 0x4dc004801b00fa 0x165a004c00d002a 0x2616b80090402))))))) (q (q (q (q (q (q (w 0xb5c00480070255 0x17d406f801c8013 0x51c2cb82d70126 0x16dc29881490aea) (w 0x1da459140098012 0x6e0aa800907ca 0x97200ec3e701e1 0x1aba01fc96f00e6)) (q (w 0x11e3358041877a 0x6e00d83bb007e 0x115a01fc58d04e1 0x136138803f1396) (w 0x1204027c9a10cad 0xeec13980090d56 0x594355404d809a 0x11dc02680558d42))) (q (q (w 0x1e6400980f2809b 0x16602684390d42 0xeac46483bb009d 0x1aac004824b012e) (w 0xd22026c059009a 0x178417f89cb0776 0x1360048059009a 0x13e00488810d61)) (q (w 0x13433580410cf6 0x19ac004853880b3 0x185c00d85d5009a 0x1c8431840658aaa) (w 0x6c2ea85550c2e 0x34a035c04d0cd6 0x78400280010a5a 0x354095814f0326)))) (q (q (q (w 0x19ac04880090a72 0x6c2ea8477009a 0x185c31882170bca 0x244b3806b0aaa) (w 0x155430b804d0cd6 0x53a000c01b0baa 0x1340234005800a 0xf9200dc00907ca)) (q (w 0xaa44c440478012 0xfbc1ff85b702b6 0x1ac403280cb0036 0xfbc1b340018002) (w 0x400dc3ff0b6e 0x10402386b100b2 0x165a000c04d0cd6 0xbba020c001038a))) (q (q (w 0x1a8402286c310fa 0x1aac4d081650cae 0x1abc13480410012 0x155430b80010b2e) (w 0x1ac400d83e4808b 0x1abc0208009013e 0x42cb80450cd6 0xb5c02a85550c2e)) (q (w 0x10400483e51646 0x1abc1e3804e8037 0x5aa020c0010b2e 0x1f143574045810e) (w 0x42cb85550c2e 0xc40948b04808f 0x6c07880090bca 0x21c35783c704d2))))) (q (q (q (q (w 0x42cb85550c2e 0x1ac402384d509a6 0x21c357804500ae 0x165c2aa86170baa) (w 0x250a018c0090002 0x175401886310156 0x165c35785550c2e 0x10433d85b70002)) (q (w 0x904597815c8063 0x6e2db801b0062 0xf9400d83ff0d61 0x42cb86af078e) (w 0x13dc2c540018012 0xc63b980f08037 0x1a42020c1b501e1 0x1bac34040458356))) (q (q (w 0x13644f812a808f 0x93a027c26911d5 0x1661368055934a 0x2c42e280ef0005) (w 0xe30385df0c56 0x922032c2690321 0x1d9c2e982a308a2 0x64403280030dd6)) (q (w 0x252c4654003802a 0x1ae022867480cb 0xb32032c0650b9d 0x14ba038c555040a) (w 0xb8a039c181033e 0x1264357407f804a 0x1482040cb4f077a 0x24e04083410e3a)))) (q (q (q (w 0x148204dc17d029d 0x2bdc095409f8dae 0x19544d086a2817f 0x24402386368193) (w 0x186424d8614808f 0x2c60588606819b 0x197200fc01f0d0d 0x193a069c9870782)) (q (w 0xfd419240dd8406 0x37e28486110c3e 0x3ce048830f0029 0x3d632881030d15) (w 0x3f61dd89cb0c49 0x14207fc9cb0029 0x96c01341058656 0xd6c1fe845c8213))) (q (q (w 0x4361e080148217 0x211a088c2eb024d 0x5408ac3bd0e62 0x98406581048243) (w 0x4964e582f50796 0xb0a094c49d0145 0xd420a4c26d0966 0x1ad20b7c2f106da)) (q (w 0x2d20b8c3c101a6 0x42c1e281c90786 0x42e4718638816b 0xd8a0bbc49900c5) (w 0x2324042853b05d6 0x11c20c0c9cb0496 0x7ac09541898076 0x63e536872a8317)))))) (q (q (q (q (q (w 0x261c1dd83ef0921 0x45430841919342 0x66e04b89048333 0x52068c32b01a1) (w 0x1af20cfc72b0322 0xfaa0d0c63709de 0x58c03941a792a6 0x220423d40738326)) (q (w 0x74c0784163867e 0x6a615d81d28327 0x4ac0d7c2bb165d 0x53a0dac2f305b6) (w 0x1ce10b887300e6 0x4542aa8a110369 0x6de2aa861d002a 0x5f419441b98106))) (q (q (w 0x6d400085110fd2 0x6f417584a6837b 0x6dc04881b9004a 0x155430841b7802a) (w 0x6f60e987a88373 0x129a0e0c1b7036a 0x7044b3802512d2 0x6de00a81b70372)) (q (w 0x5dc0e0c0010d11 0x6de0da81b70576 0x5dc31881150c51 0x6d400a81b70c6e) (w 0x85c0858636836f 0x11ac3618085029e 0x9cc3fd89b702fa 0x6dc4e589170776)))) (q (q (q (w 0xf22085c1b50aaa 0x1b94401889d00fe 0x272c17a810b063e 0x6040de407f836e) (w 0x6dc03f801304da 0x7840a7407f836a 0x182c048821712ce 0xe52085c5550956)) (q (w 0x35403941818aaa 0x259c002853900e7 0x42c0488217089a 0x1fc0c081b500fe) (w 0x189410540d5802a 0x155406a86230c0e 0x35600a807f036a 0x1a2a085c5551429))) (q (q (w 0x1ca0c0c651093a 0x14e40488217000a 0x42c4ff800592ce 0x113406a8629002a) (w 0x1332039c07f036a 0x78c0cd40d5862e 0x8ac085c38501c6 0x197c2c585610337)) (q (w 0x21c46680d500e6 0x15540da807f142a 0x1ea0dbc1b50252 0x158411588270216) (w 0x285410b80730cbe 0x1fc46680d50aaa 0x5aa03dc1b7036a 0x2d402b8033044e))))) (q (q (q (q (w 0x12742f386970d6e 0x1fc46681b700f6 0x9ac0cd4033836a 0x285410b865f16ba) (w 0x1cc01981290aaa 0xce0da807f01aa 0xcc02bc2370c45 0x1fc0c0807f036a)) (q (w 0x1d643264033836a 0x4b435a40738aaa 0x127c002407b8cfa 0x1600a807300f6) (w 0x1ad40eb81050b31 0x20dc464407b84b6 0xec15b407f8a12 0x2d64e588510e92))) (q (q (w 0x2a7c520809b102d 0x25c2af80b5090a 0x127c078807f010a 0x10b4139821700f6) (w 0x144e58481122e 0xcc0da844d0aaa 0x1ee5728638800b 0x18dc31380fd0c66)) (q (w 0x1601981b5000a 0x3a039c03300e5 0xb0418a804b05e2 0x30c18881a5015a) (w 0x3e03e815b0182 0x5b203fc55b0619 0x163a04dc06f00da 0x24451980d900aa)))) (q (q (q (w 0x24412a800f0a72 0x27c136809b00fe 0x6d4019801500e6 0x12640134055800a) (w 0x1484000807381b2 0x6d402a848104da 0x3a000c0050066 0xc03f85870136)) (q (w 0x9b407984810162 0x18dc31386071262 0x45c2aa80050002 0x37a000c033036a) (w 0x1554305860f127e 0x12b432f4003836a 0x23340ea83250cb2 0x40e580d90a12))) (q (q (w 0x11a002c033036a 0xdcc0174047877a 0x7541928b5d07b2 0x141dd8047002a) (w 0x72c001850901b2 0x15c01981b50002 0x52001c001036a 0x115c0ea830f02e2)) (q (w 0xcc0da80010006 0x3c424f868b0003 0x25c4644003836a 0x130c0eb83730b22) (w 0x54240842d0d1e 0x6e4284821714e6 0x18a40da80330002 0x29cc00a40058002)))))))) (q (q (q (q (q (q (q (w 0x155401980010c22 0x120413681d2805f 0x140008003005e 0x602001c0010c52) (w 0x60da80030002 0x572001c49f00c5 0x1d1c130400588ee 0x50c2b382d302de)) (q (w 0x45c07e862903b6 0xbe18f83d30092 0x42aa80030856 0x1c72001c00501e2) (w 0x4ec24f867d169e 0x155402480910006 0x3c4000800d002a 0x2c4c41d81f48007))) (q (q (w 0x1d1c0c4820d0076 0x5e40ed81430ace 0x15542158629005e 0xc0008137022e) (w 0x5dc004400587a6 0x1532017c9b503a6 0x211444e813f00d2 0x38c17886e502de)) (q (w 0x265c18f8137075e 0x6241cd80ba8067 0x28dc01d8a030a8a 0x21244cb80330272) (w 0x11e09b8273063e 0x45c023802f0009 0x1c72002c0030002 0x24429081d30102)))) (q (q (q (w 0x1554024800d002a 0x5ec5a28928805f 0xec2a281f7030a 0x19d4003818d041a) (w 0xdd42434055826e 0xec5018545092e 0x5a031c00d002a 0x45c03180f712be)) (q (w 0x54239802f01b2 0x1542aa8049001a 0x2cd200bc02f022e 0x5c10e81b10166) (w 0x1ec3144017822e 0x18dc31380fd0c66 0x45c02a821c80c7 0xbc00b842d1642))) (q (q (w 0x5409d8063042e 0x15540008049001a 0xe00284730006 0x43c03782c10225) (w 0x197c25683ef07d2 0xef40fd807d0016 0x19742d580e30b16 0x4f40a08095093a)) (q (w 0xb6c0c08457000e 0x3400a8137022e 0x4ec002c0030002 0x1240d181b2802f) (w 0x72c00680150aaa 0x4002801700ae 0x243d440038006 0x2434440058a22))))) (q (q (q (q (w 0xbe27c88ee802f 0x15600181af03f9 0x622031c2d50f49 0x6a400380090292) (w 0x402a817700c6 0x18e17980098006 0x894168823f04ad 0x15140c2817b043e)) (q (w 0x9b401d820d03ee 0x4fc0078a3680d3 0x3e04d807f00d2 0xc078849f0211) (w 0x1484039801680f7 0x5c136800e802f 0x45c004806300f6 0xc000800d026e))) (q (q (w 0x5b403780c68013 0x53c08f821504c6 0xba44c9800b02fa 0x2e136831d0706) (w 0x12a007c05505e5 0x264168838900ce 0x83411584db030a 0x27fc09e800701e2)) (q (w 0x3c18b818108ae 0x400681370012 0x141a140098006 0x2c0d3400f8002) (w 0x524259826d0122 0x3400a813705aa 0x50c2b385550092 0x408b862902f2)))) (q (q (q (w 0x2e0048003001e 0x3c4319849f05e5 0x18c2005c0090016 0x2431c863304ca) (w 0x189c02b81aa801f 0x3c13684cd00d2 0x50c2b3800b0c72 0x409b80090c52)) (q (w 0xbc03b80018006 0x8bc14480148007 0x1e74371812b0cca 0x408b85550c2a) (w 0x5ca004c0cb0006 0x24095849b0146 0xcba004c00101b2 0x2e18f8297042e))) (q (q (w 0x199418f80d10521 0x199400581eb0242 0x2e2aa8001019a 0x12b41ec837302a5) (w 0x21424d86a907ea 0x3e08d81eb1602 0xfd426083730299 0x21410b86b7074e)) (q (w 0x155406681eb02e6 0x5cc580800f0236 0xc0048b010016 0x2e1a007c0010256) (w 0x9f401381530936 0x65c0f5811b010a 0x3340058173001e 0x1554004812b1602)))))) (q (q (q (q (q (w 0x23f2004c0030002 0x2c240d0899b0072 0x2e00081ff10ba 0x22c0d0811506b9) (w 0x32c00586b7002a 0x13bc27a80030e8a 0x15544ca88fb0012 0x114c1dc400b8012)) (q (w 0x3e1258509010a 0x21745848aa30236 0x65c0008013085a 0x4540c740178e8a) (w 0x183c02d861d002a 0x13bc00580170c22 0x155400484f509f6 0xec0f340098006))) (q (q (w 0x4ac00386650017 0x2400680030002 0x400f800102b2 0xd6450b86c8802f) (w 0x7ac1de847500be 0x5cc106803b03ee 0x4ac00386650d96 0x3400a8001026e)) (q (w 0x400f80170012 0x7e00086a8802f 0x3400a81610451 0x129c29b40278232) (w 0xd1c58480270076 0x13bc0018117003e 0x7e00480cb002e 0x7c078866310b9)))) (q (q (q (w 0x3400a80910002 0x9fc00485550092 0x7e00b8995002e 0x2c1de821b0751) (w 0x45c1a381a10d06 0x12400680150122 0x2e4ca80010aaa 0x944013c1e70e89)) (q (w 0x408b811d004a 0x12400680150122 0x2c078801f0aaa 0x2400b84fb09de) (w 0x405f40038006 0x10b400740098006 0x5420b87450026 0x4317800b8122))) (q (q (w 0x2400185550c0e 0x5418481fe801f 0x3c20b8745022a 0xc00486370c52) (w 0x5e20b8008801f 0x11b42aa800b0c0d 0x18dc000862f0c66 0x1d12005c0030012)) (q (w 0x3c31186290322 0x18dc000862f08da 0x24b200fc0030012 0x5c00f80150c4a) (w 0x18a400786230016 0x4317863308da 0x2459780030c6e 0x3e4ed876c8017))))) (q (q (q (q (w 0x34000803b004d 0xc31481430ace 0x3c3a240178012 0x142400b80f102fe) (w 0x4317863308da 0x2c2aa86070c6e 0x188a007c0090006 0x4317800f164e)) (q (w 0x3400a80910c6e 0x18a400585550c0e 0x60048b2f0006 0xe0748997025d) (w 0x41c98745165e 0x2e1f387a48013 0xfbc0df80b90959 0x126c2e9800f9092))) (q (q (w 0x176c3c185d7063e 0x42e785dd0806 0x2a00bc0090256 0x2409580170006) (w 0xef407f85d2802f 0x210c256849b0776 0x100c2ed85d70bba 0x2409580010b9e)) (q (w 0x840954017802e 0x25da004c0170012 0x187a00bc5550002 0x41a7401f8356) (w 0x2433282da8043 0x420d891e804f 0x28c3bd8130805f 0x233201cc76901d2)))) (q (q (q (w 0x28c01c897d035a 0x57c4ff80f10ed2 0x9c004802f05b6 0xe620c80f4804f) (w 0x197201dc0270275 0x1274115865f0fb6 0x72c02b8075048e 0x9c239891f0076)) (q (w 0xd5201dc0010012 0x239416e83bd02c6 0x9c01d801502e2 0x11cc00480f50012) (w 0x67c59f4027804e 0x175c2e483030256 0x173c2ed8001097a 0xee00080270012))) (q (q (w 0x23f43c4824b04bd 0x2c2442e835f1336 0x2411487450342 0x2654095803b004e) (w 0xf7409740498256 0xec01380490966 0x36c06980148093 0x60406a81d5061e)) (q (w 0x12401d80090cca 0x2417f4027804e 0x183a004c027165e 0x244bb40278aae) (w 0x4aa004c0010aaa 0x3c2ed400b8016 0x1774010849b0ba6 0x42eb85cf063e))))))) (q (q (q (q (q (q (w 0x12b40ad8238801f 0x177453185db0166 0x175c00785cd0042 0x2400085c50b9e) (w 0x255c1998856801f 0x8618f876d090e 0x18e431b83ff0959 0xeb4424403b8c66)) (q (w 0x59c024c31f007a 0x24007815705b6 0x15605281328097 0xea02bc97d0149) (w 0x272c368403b96c2 0x15c24d80a50776 0x1f6c33e40578276 0xec02b86b50d6e))) (q (q (w 0x554025813b0456 0x24007815102ae 0x12e24f81688077 0x55c348804901e2) (w 0x210434840498d16 0x16c410b80490cea 0x3c0a8803b0c52 0x4193400f8012)) (q (w 0x101a01dc00f08ee 0x126319856716c2 0x704095849900e9 0x3e01d800f08ee) (w 0x40c369402f805e 0x9a42cf403b96ba 0xec46684e50ac2 0xafc16d81a30456)))) (q (q (q (w 0xbc0a88155082e 0x3c01c800f0012 0x16f41fb88c2801f 0x592017c57f0b6a) (w 0x42eb85d30726 0x6844cd88fc8073 0x14f201dc12b10ba 0x16642dc86b70da6)) (q (w 0xe40aa81510076 0x26a419f403b8012 0x23f44878021078e 0x55c09587450342) (w 0xec3b3826d02aa 0xee000800f0012 0x126c01784290d51 0x1adc369856c805f))) (q (q (w 0x1b9c01740578b72 0x1402017c0570936 0x3c425984cd087e 0x1ada02bc26d093e) (w 0x15e11580570852 0x1204010897d00a9 0xbc13680570592 0x100c0aa815702a2)) (q (w 0x3c00480010076 0x3c4259843e8043 0x5145808181093e 0x401085cf0d16) (w 0x41a68021801e 0x4ac27c8048805f 0x24017815502ae 0x48a017c0210382))))) (q (q (q (q (w 0x5dc0aa81511382 0xbc24c84570806 0x70400780090002 0x2601084e30042) (w 0x10a007c1bb01e1 0x7dc078402183be 0xee0ef86ca805f 0x3c2021c20901e1)) (q (w 0xf40784037806e 0x1260c280f0807b 0x3c202ac1df0f49 0x77c1bb40579066) (w 0x18e51380f080bf 0x3c2033c77501e1 0x25e407840699122 0x1d60ef843680e7))) (q (q (w 0x3c203dca8501e1 0x1cfc078407d926e 0x21609a80f080ff 0x3c2045c4c701e1) (w 0x8c4078409183b2 0x22604480f08133 0x3c204fc0c501e1 0x7c407840a5896e)) (q (w 0x2c638180f0815b 0x3c2029c05301e1 0x1c407840b3953e 0x11e02380f080e3) (w 0x52002c1df0009 0x4dc00e40b5801a 0xbca05cc0390012 0x4dc05c803b0006)))) (q (q (q (w 0x195205cc0390012 0x4dc3b440bb832a 0x68412488fc817f 0x2140bf80bf048a) (w 0x2e401c8009016a 0x23f40a5890e810b 0x4dc3b48245111a 0x217405d86a2817f)) (q (w 0x21405f40bb8d0e 0x2ec05c80390012 0x2e433282f30172 0x21400e8284810b) (w 0xe600481370072 0xe42528b330255 0x11a01cc0850382 0x70448489b5053a))) (q (q (w 0x17742eb84310bae 0x175c0ca85c8808f 0x2424256812a810b 0x21402388430862) (w 0x176c2ee8393077a 0x42e285cf0bae 0x601c8009016a 0x4dc0018b2f0015)) (q (w 0x1dea005c0010012 0x1da4051812b0022 0x932023c13711aa 0x4041ff876912fa) (w 0x3409b80470456 0x105c15d404781ea 0xe400481c1008e 0x4aa01cc00b0002)))))) (q (q (q (q (q (w 0xe4599800b0f0e 0x3e401cc2f30017 0x40048137003a 0x1c01b870a803b) (w 0x2409b803913fe 0x2c180801d0002 0xf42000c017003a 0xcc42340098142)) (q (w 0x5e24f82128017 0x4aa00ec29d0d6d 0x92c04e403380aa 0x7e00f860e806f) (w 0xe600082970121 0x11e000831f06c1 0x3b4042c08b0001 0x1fa01cc0010072))) (q (q (w 0x1fe0008835027a 0x2045c2210001 0x3c000409d854a 0x2861168000801f) (w 0x205cc0ed0001 0x3ac00040bb81ca 0x3061478000817f 0x2061c28b0001)) (q (w 0xaa400040c581ce 0x3360708000818f 0x2068c2930001 0xa6400040d3852a) (w 0x106020800081ab 0x206cc28d0001 0x22c400040db8ed6 0x3864c1800081bf)))) (q (q (q (w 0x2071c1ed0001 0x221c00040e5949a 0x3a61c3800081cf 0x2031c0630001) (w 0xad400040eb8f1a 0x3c652e800081db 0x2079c7430001 0x86400040f58556)) (q (w 0x1e603c800081ef 0x207ec41f0001 0x90400040ff8a9e 0x1d603a80008207) (w 0x203dc07b0001 0xe7c000407d80fa 0xc60188000820b 0x2084c2230001))) (q (q (w 0x244000410b8946 0x26604c80008123 0x2087c9430001 0x281c00041138306) (w 0x2260448000822b 0x204fc09f0001 0x262400041178f5a 0x29605280008233)) (q (w 0x2056c0ad0001 0x2c4000411b9036 0x47615680008163 0x208fc3070001) (w 0x15c0bd400180a6 0xfe01c803e80a7 0x4ac02bc0a10399 0xe601f80390b1a))))) (q (q (q (q (w 0x1da01fc0ef00fd 0x11cc048c2970122 0x1da090c03901df 0x48e01c800f0bc2) (w 0x8aa071c12101c6 0x3ca07fc04301fe 0x14c012807b011e 0x38c065810b00e2)) (q (w 0x342029c0910246 0x14c03b408f8142 0x264195889e80a7 0x38c02980cb0bc2) (w 0x33451b40538072 0xe2a014c0990052 0x10e404780c30216 0x48c02980ef0052))) (q (q (w 0x2462014c0e30072 0x504085898b01fe 0x227c007806300e2 0xfc12284730bc2) (w 0x33c01c802900a6 0x14e10985cc8053 0x11633a8b010089 0x2c2031c29700c5)) (q (w 0x1a4031c063007a 0x67401480a50072 0xa401c806308e6 0x18e05280688073) (w 0x21421c809b00cd 0x6740148039017e 0xe401480bf010a 0xe405f808500ae)))) (q (q (q (w 0x31404240578052 0x18c01cc0390052 0xe40ce802900ae 0x155401c80570bc2) (w 0xe603e83208053 0x1f401c84990381 0x24c0954039812a 0x120400a81cd0326)) (q (w 0x8aa02bc07d04e6 0xfe0c9803f020a 0xe6014803900ad 0x15e07b82750505) (w 0x205c13e881308b5 0x15c3d5810d1396 0xb14039802f0112 0x1f40c98109020a))) (q (q (w 0x1f401f811301a6 0xe602080390052 0x1f401c84570641 0x3c138403981aa) (w 0x126405186c0807f 0xd040c981c10102 0xa42408015007e 0x11dc17f800f04e6)) (q (w 0xe4050803f801e 0xc6018817a8073 0x18e01480b3022a 0x2cc07640398072) (w 0x64c3d583c080cf 0x14e3c1805280d3 0x61a038c0b90071 0x2e449d801500d2))))))))) (q (q (q (q (q (q (w 0x3040e680d901fa 0xa401f800f0072 0xe4060832080d3 0xfc0348001001e) (w 0x8ac03f81928003 0xfc00080fd00d3 0x601c800f01b2 0xfe014806700f5)) (q (w 0x24cc30740678002 0x14e430c86170c3e 0x54066822b00a6 0x32c014809f0902) (w 0x19c13980010072 0x19c23b82ff00e2 0xfc066806880a7 0xe601c80530002))) (q (q (w 0xa4059810b0061 0x62aa80390002 0xf43c382d70255 0x124021802f0382) (w 0xa4007804102f6 0x422007c0630002 0xa40078175015a 0x600080c50002)) (q (w 0x259c402400f80ba 0x1ccc30f402983d2 0x7a440289b50bba 0x4007847309d2) (w 0xbe000834b052e 0x2018c05f0001 0x49405340338066 0xf627b80008073)))) (q (q (q (w 0x27fc4b380bd0029 0x28ac095403f8002 0xfc021c5dd0083 0xfe017800113fe) (w 0xd432f84e9015d 0xb3a01fc03f0002 0xfc2ee85c91456 0xbfa01fc02f0002)) (q (w 0x2e4253404988ee 0x11cc23b8029004a 0xa400e80008053 0x9cc0188082803b) (w 0xa6014812a8063 0xe45734053807e 0x20c4e5868b0776 0x740008029093e))) (q (q (w 0x1fdc2cc40298062 0xc64e580510776 0x1a2c0188b4f1101 0x1ad4051867d074e) (w 0x740008053093e 0xbc01f8029004a 0x175c24f8040803b 0x7401785dd0002)) (q (w 0x414e8618803b 0x155400e861f09d2 0x474045871a803b 0x167c08780c710fe) (w 0x4f40a1822b0afa 0x13a400e86910282 0x4ec00089ff0256 0x27fc138800113fe))))) (q (q (q (q (w 0x12c53a40258002 0xa600e80010662 0xe02005c00b0039 0xebc178800b04e6) (w 0xa405d80c70232 0x155400e81370002 0x26d4138400b804a 0x400582970076)) (q (w 0x5c198400b804a 0x2c09d4017843a 0x21fc07a8b58804b 0x47400880070b32) (w 0x9424f80050d16 0x740008017018e 0x12c2ee40078016 0x1e00080070bae))) (q (q (w 0x2e00080210e31 0x1c00080211331 0x187c5b78a528023 0x13a423e8691152a) (w 0x39a00bc12b002a 0xc8a00ec0790042 0x3aa012c01512fa 0x46003801102ae)) (q (w 0xdbc463846300c1 0x102c10882df05ee 0x1c7c06f817b0046 0x1bc036809d10d6) (w 0x3840ab812f01ca 0x8e000801d0206 0x2332014c02d0d21 0x206418980290ebe)))) (q (q (q (w 0x34c3c8829b13b2 0x27fc011800b0042 0x444be80250206 0x40038555003a) (w 0x1f3c2aa80168017 0x74008800b0002 0x31402480070002 0xc7c08d400b800e)) (q (w 0x5e0ab89b88023 0xc7c00182c701e1 0x407c813a8007 0xe003800b0006) (w 0xe00184770065 0x1a3c2de853d0b39 0x944be81010ebe 0x74037829b13b2))) (q (q (w 0x1554000810301ca 0x4dc003812f001a 0x3ec083400b8006 0x2c00b80030206) (w 0xe00380c5000e 0x4aa003c26d0225 0x1ff4095400b839e 0x2605f8008801b)) (q (w 0x1a1a003c003000d 0x5e2c8868f016e 0xc023401d8002 0x8e14e811e8043) (w 0xc00080bf00e9 0x262c05b81d0804b 0x1f0c12440298e52 0x1a1a016c1d11316)))))) (q (q (q (q (q (w 0x42e9865501ae 0xc627b865c805f 0x402c88e10475 0x182a01cc0030ece) (w 0xc400d803909ee 0x1d9c18780150572 0xc62aa80030002 0xe62c880d70b15)) (q (w 0x11b432e80870079 0x40bf87cf08aa 0xbc009842d0072 0x401887cf0496) (w 0x372017c003023e 0x40438245057a 0x43e7802f0032 0x266c2e7402f8062))) (q (q (w 0xbc2c085d30bb6 0xbe001811f0062 0xc017805b003d 0x401887cf0aaa) (w 0x249c11d8584803f 0x2b0c124865c805f 0x400d80010886 0x1942c0401b8aaa)) (q (w 0xbc2e1401b8036 0x7c00a82b90036 0x6e01885550002 0xc2ab80370b1d) (w 0x9a00fc001006a 0x447a801500b6 0x7c2c840278006 0x2bec08f88bb0b3e)))) (q (q (q (w 0xd404180010006 0x2bec005801b0002 0x1842005c0010036 0x161430f8619004e) (w 0xfec2aa800b0c16 0x2e000801b15f6 0x7bc0e680ab038d 0x15402180070066)) (q (w 0x1540068001000e 0x362aa8001000e 0x1ca40e8899b1315 0x47c00689950022) (w 0x1782008c0030016 0xc00884390026 0xc7c0884011801a 0x3400580010152))) (q (q (w 0x25f42aa82b9002a 0x540068001005a 0x13a009c0110aaa 0x7bc0e681c7042a) (w 0x4600880150026 0x4459c8047113d 0x3a008c00b0006 0x52007c011001a)) (q (w 0x13b4307805b0332 0x187400580030ffa 0x4ac2aa800f0c3e 0x3400786150952) (w 0x23b2005c5550002 0x1ca40e8898b1336 0x1c0018009163e 0x8540a740098016))))) (q (q (q (q (w 0x45a006c08d0716 0x42400684850142 0x3240bf8003017e 0x2c05f81270002) (w 0x244be8015000e 0x1674015857e801b 0x54081800d0b3e 0x1c00e800b0012)) (q (w 0xa40108009002a 0x40038009002a 0x8c000400985ae 0x912006c0090006) (w 0x1c00b84950042 0x4006801512fa 0x36004800b0206 0x140c00680090065))) (q (q (w 0x28408740098016 0x81c0a081c68017 0x262a006c12b1672 0x2a4095889f0282) (w 0x4003800b0076 0x4e42aa80b50006 0x14006400b8012 0x1600480010016)) (q (w 0x28403780df02d9 0x2e09b80bf025e 0xec05481470031 0x40c05a80010456) (w 0x155400480050016 0x12004c0070006 0xca002c009004a 0x24002800b8bc2)))) (q (q (q (w 0x28402b80e8800b 0x36a004c0b90006 0x1c005400d82aa 0x54c38440078012) (w 0x28413e809704b2 0x1ca40e88003000a 0x24001811f000e 0x1c000803b0256)) (q (w 0x1c000803b00d6 0x1f3458f400b8012 0xec39487c303a2 0x62a007c5550002) (w 0x1c00783e5077a 0x2e00580150012 0x2c21680030225 0x2400380450f56))) (q (w 0x2840668104800f 0x1e00380038006 0x127c035813d0099 0x1c198822b0002) (w 0x1400680030012 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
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
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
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
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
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
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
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
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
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
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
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
  intro h59 h67 h69 h73 h95 h96 h126 h128 h136
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u1 := Z1
  have u65 := Z2
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u9 := (R u73 Z406 73)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u124 := (R u128 (R u127 (R u96 Z3297 96) 127) 128)
  have u120 := (R u128 (R u127 (R u96 Z3299 96) 127) 128)
  have u112 := (R u128 (R u127 (R u96 Z3300 96) 127) 128)
  have u206 := (R u136 Z3392 136)
  have u208 := (R u136 Z3393 136)
  have u211 := (R u136 Z3395 136)
  have u213 := (R u136 Z3397 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u212 := (R u211 Z3830 211)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u140 := (R Z3436 u212 212)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have good : Claims4 f s2573322 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u9 9),Z1192,Z2362,Z4031⟩,⟨Z497,(R Z1469 u157 157),Z2732,(R Z4131 u124 124)⟩,⟨Z706,(R u98 Z1827 98),(R (R Z3198 u64 64) u190 190),Z706⟩,⟨Z940,(R u73 Z2100 73),Z3919,Z940⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R u73 Z1267 73),Z2440,Z4051⟩,⟨(R u73 Z551 73),Z1519,(R u63 Z2817 63),Z4153⟩,⟨(R Z750 u143 143),(R (R Z1900 u69 69) u97 97),Z3328,(R Z750 u143 143)⟩,⟨(R u82 Z1008 82),Z2170,Z3940,(R u82 Z1008 82)⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),(R u82 Z1334 82),(R u34 (R u18 Z2557 18) 34),(R Z4085 u112 112)⟩,⟨Z613,(R u128 (R u96 Z1645 96) 128),(R (R Z2935 u59 59) u185 185),Z613⟩,⟨Z784,Z1964,Z3639,Z784⟩,⟨(R (R Z1074 u69 69) u81 81),Z2233,Z3963,(R (R Z1074 u69 69) u81 81)⟩⟩,⟨⟨Z405,(R (R Z1393 u95 95) u123 123),(R (R Z2642 u119 119) u123 123),Z4114⟩,⟨(R u73 Z650 73),(R u98 Z1737 98),(R (R (R Z3092 u59 59) u64 64) u188 188),(R u73 Z650 73)⟩,⟨(R Z825 u112 112),Z2020,Z3897,(R Z825 u112 112)⟩,⟨Z1148,Z2311,Z3995,Z1148⟩⟩⟩,⟨⟨⟨Z184,(R u96 Z1213 96),(R (R Z2379 u112 112) u126 126),Z4036⟩,⟨Z519,Z1478,(R (R Z2748 u119 119) u125 125),(R Z4136 u112 112)⟩,⟨Z717,(R u98 Z1837 98),(R u63 Z3238 63),Z717⟩,⟨Z961,(R u73 Z2109 73),Z3926,Z961⟩⟩,⟨⟨Z308,Z1274,(R (R Z2460 u64 64) u176 176),(R Z4056 u112 112)⟩,⟨(R Z586 u140 140),(R u96 Z1529 96),(R u63 Z2824 63),(R Z4157 u126 126)⟩,⟨Z761,(R u98 Z1932 98),Z3488,Z761⟩,⟨(R u82 Z1012 82),(R (R Z2195 u59 59) u171 171),Z3947,(R u82 Z1012 82)⟩⟩,⟨⟨Z380,(R (R Z1363 u59 59) u155 155),(R u98 (R u82 Z2586 82) 98),(R Z4099 u124 124)⟩,⟨Z617,(R u96 Z1649 96),(R (R Z2961 u123 123) u125 125),Z617⟩,⟨Z792,(R Z1983 u167 167),Z3756,Z792⟩,⟨(R u18 Z1094 18),Z2253,Z3969,(R u18 Z1094 18)⟩⟩,⟨⟨(R u73 (R u65 Z441 65) 73),Z1404,(R (R Z2646 u119 119) u123 123),Z4118⟩,⟨(R u73 Z657 73),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u63 Z3125 63),(R u73 Z657 73)⟩,⟨(R u18 (R u1 Z840 1) 18),Z2034,Z3906,(R u18 (R u1 Z840 1) 18)⟩,⟨(R Z1155 u151 151),(R (R Z2325 u111 111) u125 125),Z4017,(R Z1155 u151 151)⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R u96 Z1225 96),(R u63 Z2390 63),(R Z4041 u112 112)⟩,⟨Z531,(R Z1494 u95 95),Z2755,(R (R Z4140 u112 112) u126 126)⟩,⟨Z721,(R u98 Z1841 98),(R u63 Z3245 63),Z721⟩,⟨(R (R Z969 u67 67) u81 81),(R u98 Z2148 98),(R Z3931 u112 112),(R (R Z969 u67 67) u81 81)⟩⟩,⟨⟨Z317,Z1288,Z2511,Z4060⟩,⟨Z593,(R u96 Z1540 96),(R (R Z2881 u64 64) u184 184),(R Z4161 u126 126)⟩,⟨(R (R Z774 u95 95) u111 111),(R u98 Z1942 98),Z3525,(R (R Z774 u95 95) u111 111)⟩,⟨Z1046,(R (R Z2217 u111 111) u123 123),(R Z3952 u112 112),Z1046⟩⟩,⟨⟨Z391,Z1369,Z2613,(R Z4105 u112 112)⟩,⟨Z627,(R u96 (R Z1653 u95 95) 96),Z2966,Z627⟩,⟨(R u96 Z806 96),(R (R Z2005 u111 111) u119 119),Z3816,(R u96 Z806 96)⟩,⟨(R u82 Z1109 82),(R (R Z2275 u112 112) u124 124),Z3974,(R u82 Z1109 82)⟩⟩,⟨⟨(R u73 (R u65 Z449 65) 73),(R u96 Z1425 96),Z2665,(R Z4122 u124 124)⟩,⟨Z674,Z1778,(R u63 Z3135 63),Z674⟩,⟨(R u82 Z907 82),(R (R Z2063 u112 112) u120 120),Z3911,(R u82 Z907 82)⟩,⟨Z1167,Z2330,Z4023,Z1167⟩⟩⟩,⟨⟨⟨Z262,(R Z1260 u9 9),(R u63 Z2398 63),(R Z4046 u120 120)⟩,⟨Z544,(R (R Z1499 u95 95) u125 125),(R u63 Z2808 63),(R Z4146 u120 120)⟩,⟨Z726,Z1880,Z3318,Z726⟩,⟨(R u82 Z998 82),(R u98 Z2160 98),(R Z3936 u120 120),(R u82 Z998 82)⟩⟩,⟨⟨Z335,(R u82 Z1323 82),(R (R Z2537 u81 81) u97 97),(R Z4064 u126 126)⟩,⟨Z605,(R u63 Z1569 63),Z2919,(R Z4165 u124 124)⟩,⟨Z778,(R u98 Z1949 98),Z3613,Z778⟩,⟨Z1058,(R (R Z2222 u111 111) u123 123),(R Z3957 u120 120),Z1058⟩⟩,⟨⟨Z400,(R Z1388 u95 95),(R (R Z2620 u59 59) u179 179),(R Z4110 u120 120)⟩,⟨Z634,(R u34 (R u1 Z1669 1) 34),Z3001,Z634⟩,⟨Z814,Z2011,Z3866,Z814⟩,⟨(R u82 Z1120 82),(R Z2299 u173 173),Z3978,(R u82 Z1120 82)⟩⟩,⟨⟨Z459,(R u96 Z1437 96),(R Z2721 u181 181),Z4127⟩,⟨Z701,(R (R Z1795 u67 67) u97 97),(R u63 Z3139 63),Z701⟩,⟨(R u82 Z914 82),Z2093,Z3915,(R u82 Z914 82)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2339,Z4027,(R (R Z1181 u95 95) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z1201,Z2364,(R Z4032 u124 124)⟩,⟨Z498,(R Z1470 u157 157),Z2736,(R Z4132 u126 126)⟩,⟨Z707,(R u98 Z1828 98),(R (R Z3199 u64 64) u190 190),Z707⟩,⟨Z948,Z2102,Z3922,Z948⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z1268,(R (R Z2456 u64 64) u176 176),Z4053⟩,⟨(R u73 Z554 73),Z1520,(R u63 Z2820 63),(R Z4154 u120 120)⟩,⟨Z751,(R (R Z1901 u69 69) u97 97),Z3412,Z751⟩,⟨(R u82 Z1009 82),Z2183,Z3943,(R u82 Z1009 82)⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z1337,(R u34 (R u18 Z2561 18) 34),Z4091⟩,⟨Z614,(R u96 Z1646 96),(R (R Z2938 u59 59) u185 185),Z614⟩,⟨Z786,Z1968,Z3641,Z786⟩,⟨Z1076,Z2235,Z3964,Z1076⟩⟩,⟨⟨(R u73 (R u65 Z434 65) 73),Z1394,(R Z2643 u119 119),(R Z4115 u112 112)⟩,⟨(R u73 Z651 73),(R u98 Z1739 98),(R (R (R Z3093 u59 59) u64 64) u188 188),(R u73 Z651 73)⟩,⟨(R u18 (R u1 Z833 1) 18),Z2021,Z3900,(R u18 (R u1 Z833 1) 18)⟩,⟨(R Z1151 u151 151),Z2320,(R Z3999 u112 112),(R Z1151 u151 151)⟩⟩⟩,⟨⟨⟨Z185,Z1214,(R (R Z2381 u112 112) u126 126),Z4038⟩,⟨Z520,Z1479,(R (R Z2750 u119 119) u125 125),(R (R Z4137 u112 112) u120 120)⟩,⟨Z718,(R u98 Z1838 98),(R u63 Z3239 63),Z718⟩,⟨(R (R Z964 u67 67) u81 81),Z2117,Z3928,(R (R Z964 u67 67) u81 81)⟩⟩,⟨⟨Z309,(R u73 Z1277 73),(R (R Z2461 u64 64) u176 176),Z4057⟩,⟨(R Z587 u140 140),Z1532,(R u63 Z2826 63),(R Z4158 u120 120)⟩,⟨(R Z771 u95 95),(R u98 Z1936 98),Z3496,(R Z771 u95 95)⟩,⟨Z1021,(R (R Z2196 u59 59) u171 171),Z3949,Z1021⟩⟩,⟨⟨Z382,(R (R Z1364 u59 59) u155 155),(R u98 (R u82 Z2587 82) 98),(R Z4101 u126 126)⟩,⟨Z618,(R u128 (R u96 Z1650 96) 128),(R Z2962 u123 123),Z618⟩,⟨Z795,(R Z1984 u167 167),Z3765,Z795⟩,⟨(R u82 Z1103 82),Z2258,Z3970,(R u82 Z1103 82)⟩⟩,⟨⟨(R u73 (R u65 Z443 65) 73),Z1410,Z2647,Z4119⟩,⟨Z660,Z1746,(R u63 Z3126 63),Z660⟩,⟨(R u18 Z894 18),Z2041,Z3907,(R u18 Z894 18)⟩,⟨Z1156,(R (R Z2326 u111 111) u125 125),Z4018,Z1156⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z1231 u120 120),(R u63 Z2392 63),Z4043⟩,⟨(R u73 Z539 73),(R (R Z1495 u95 95) u125 125),Z2776,Z4142⟩,⟨Z722,Z1852,(R u63 Z3246 63),Z722⟩,⟨(R u18 Z972 18),(R u98 Z2151 98),Z3933,(R u18 Z972 18)⟩⟩,⟨⟨Z318,(R u18 Z1297 18),Z2512,(R Z4061 u120 120)⟩,⟨Z594,(R Z1551 u126 126),(R (R Z2883 u64 64) u184 184),(R Z4162 u120 120)⟩,⟨(R (R Z775 u95 95) u111 111),(R u98 Z1943 98),Z3553,(R (R Z775 u95 95) u111 111)⟩,⟨Z1048,(R Z2218 u111 111),Z3954,Z1048⟩⟩,⟨⟨Z395,Z1370,(R (R Z2615 u59 59) u179 179),Z4107⟩,⟨Z628,(R u34 (R u1 Z1663 1) 34),Z2977,Z628⟩,⟨Z808,(R (R Z2008 u111 111) u119 119),Z3823,Z808⟩,⟨(R u82 Z1113 82),Z2276,Z3975,(R u82 Z1113 82)⟩⟩,⟨⟨(R u73 (R u65 Z450 65) 73),(R u96 Z1426 96),(R (R Z2694 u120 120) u124 124),(R Z4123 u126 126)⟩,⟨Z677,Z1780,(R u63 Z3136 63),Z677⟩,⟨(R u82 Z909 82),Z2064,Z3912,(R u82 Z909 82)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2331,Z4024,(R (R Z1177 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨Z287,Z1262,(R u63 Z2399 63),Z4047⟩,⟨Z545,Z1500,(R u63 Z2811 63),Z4148⟩,⟨(R Z747 u143 143),Z1881,Z3319,(R Z747 u143 143)⟩,⟨(R u82 Z999 82),(R u98 Z2161 98),Z3937,(R u82 Z999 82)⟩⟩,⟨⟨Z336,(R u82 Z1325 82),(R (R Z2538 u81 81) u97 97),Z4079⟩,⟨Z607,(R u63 Z1571 63),Z2922,(R Z4166 u126 126)⟩,⟨Z779,(R u98 Z1950 98),Z3632,Z779⟩,⟨Z1064,Z2223,Z3958,Z1064⟩⟩,⟨⟨Z401,(R (R Z1389 u95 95) u123 123),Z2623,Z4111⟩,⟨(R u73 Z645 73),(R u34 (R Z1729 u2 2) 34),(R (R Z3012 u124 124) u126 126),(R u73 Z645 73)⟩,⟨(R u96 Z815 96),Z2013,Z3868,(R u96 Z815 96)⟩,⟨(R u82 Z1121 82),(R Z2300 u173 173),(R Z3979 u124 124),(R u82 Z1121 82)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),(R Z1444 u124 124),(R Z2722 u181 181),Z4128⟩,⟨Z702,(R (R Z1796 u67 67) u97 97),(R u63 Z3140 63),Z702⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u73 Z2094 73),(R Z3916 u124 124),(R u82 (R (R Z916 u66 66) u81 81) 82)⟩,⟨Z1182,Z2341,Z4028,Z1182⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R u96 Z1210 96),(R (R Z2376 u112 112) u126 126),(R Z4033 u126 126)⟩,⟨Z512,(R Z1471 u157 157),Z2745,(R Z4134 u112 112)⟩,⟨Z714,(R u98 Z1829 98),(R (R Z3200 u64 64) u190 190),Z714⟩,⟨Z950,(R u73 Z2103 73),Z3923,Z950⟩⟩,⟨⟨Z300,(R u73 Z1271 73),(R (R Z2458 u64 64) u176 176),Z4054⟩,⟨Z557,(R u96 Z1527 96),(R u63 Z2821 63),Z4155⟩,⟨Z752,(R (R Z1903 u69 69) u97 97),Z3417,Z752⟩,⟨(R u82 Z1010 82),(R (R Z2191 u59 59) u171 171),Z3944,(R u82 Z1010 82)⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z1341,(R u98 (R u82 Z2577 82) 98),Z4093⟩,⟨Z615,(R u128 (R u96 Z1647 96) 128),(R (R Z2959 u123 123) u125 125),Z615⟩,⟨Z788,(R Z1979 u167 167),Z3670,Z788⟩,⟨(R u18 Z1081 18),Z2240,Z3965,(R u18 Z1081 18)⟩⟩,⟨⟨(R u73 (R u65 Z437 65) 73),Z1398,(R Z2644 u123 123),Z4116⟩,⟨Z654,(R u98 Z1740 98),(R (R (R Z3094 u59 59) u64 64) u188 188),Z654⟩,⟨(R u18 (R u1 Z836 1) 18),Z2029,Z3901,(R u18 (R u1 Z836 1) 18)⟩,⟨(R Z1153 u151 151),(R (R Z2323 u111 111) u125 125),Z4007,(R Z1153 u151 151)⟩⟩⟩,⟨⟨⟨Z187,(R u96 Z1216 96),(R u63 Z2385 63),Z4039⟩,⟨Z522,Z1481,(R (R Z2752 u119 119) u125 125),(R Z4138 u112 112)⟩,⟨Z719,(R u98 Z1839 98),(R u63 Z3240 63),Z719⟩,⟨(R (R Z966 u67 67) u81 81),(R u34 Z2137 34),Z3929,(R (R Z966 u67 67) u81 81)⟩⟩,⟨⟨Z310,(R u73 Z1280 73),Z2488,Z4058⟩,⟨(R Z588 u140 140),Z1534,Z2862,Z4159⟩,⟨(R Z772 u111 111),(R u98 Z1937 98),Z3500,(R Z772 u111 111)⟩,⟨Z1023,Z2198,Z3950,Z1023⟩⟩,⟨⟨Z385,(R (R Z1366 u59 59) u155 155),Z2594,Z4103⟩,⟨Z621,(R u128 (R u96 Z1651 96) 128),(R (R Z2964 u123 123) u125 125),Z621⟩,⟨Z804,Z1985,Z3773,Z804⟩,⟨(R u82 Z1107 82),(R (R Z2270 u112 112) u124 124),Z3971,(R u82 Z1107 82)⟩⟩,⟨⟨(R u73 (R u65 Z446 65) 73),(R u96 Z1421 96),Z2652,(R Z4120 u120 120)⟩,⟨(R u73 Z663 73),Z1763,(R u63 Z3127 63),(R u73 Z663 73)⟩,⟨(R u18 (R Z900 u2 2) 18),Z2044,Z3908,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1158,(R (R Z2328 u111 111) u125 125),Z4020,Z1158⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z1235,(R u63 Z2394 63),Z4044⟩,⟨(R u73 Z541 73),(R (R Z1496 u95 95) u125 125),Z2789,Z4144⟩,⟨Z723,Z1866,(R (R (R u63 (R Z3247 u59 59) 63) u64 64) u191 191),Z723⟩,⟨(R u18 Z983 18),(R u98 Z2154 98),Z3934,(R u18 Z983 18)⟩⟩,⟨⟨Z320,(R u82 Z1316 82),Z2513,Z4062⟩,⟨Z599,(R u63 Z1566 63),(R (R Z2884 u64 64) u184 184),(R (R Z4163 u120 120) u124 124)⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 Z1944 98),Z3560,(R (R Z776 u95 95) u111 111)⟩,⟨Z1051,(R (R Z2219 u111 111) u123 123),Z3955,Z1051⟩⟩,⟨⟨Z398,Z1375,(R (R Z2616 u59 59) u179 179),Z4108⟩,⟨Z632,(R u34 (R u1 Z1666 1) 34),Z2978,Z632⟩,⟨(R u96 Z809 96),(R (R Z2009 u111 111) u119 119),Z3848,(R u96 Z809 96)⟩,⟨(R u82 Z1114 82),Z2286,Z3976,(R u82 Z1114 82)⟩⟩,⟨⟨(R u73 (R u65 Z452 65) 73),Z1428,(R (R Z2699 u120 120) u124 124),(R Z4124 u112 112)⟩,⟨(R Z694 u142 142),Z1789,(R u63 Z3137 63),(R Z694 u142 142)⟩,⟨(R u82 Z910 82),Z2076,Z3913,(R u82 Z910 82)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2332,(R Z4025 u112 112),(R (R Z1179 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨Z288,(R u73 Z1264 73),(R u63 Z2401 63),(R Z4048 u124 124)⟩,⟨Z548,Z1509,(R u63 Z2814 63),(R Z4150 u124 124)⟩,⟨(R Z748 u143 143),Z1886,Z3325,(R Z748 u143 143)⟩,⟨(R u82 Z1000 82),(R u98 Z2163 98),(R Z3938 u124 124),(R u82 Z1000 82)⟩⟩,⟨⟨Z346,(R u82 Z1329 82),(R (R Z2539 u81 81) u97 97),Z4081⟩,⟨Z611,(R u63 Z1572 63),(R (R Z2933 u59 59) u185 185),(R (R Z4167 u124 124) u126 126)⟩,⟨Z781,Z1958,Z3635,Z781⟩,⟨(R (R Z1070 u69 69) u81 81),Z2229,(R Z3959 u124 124),(R (R Z1070 u69 69) u81 81)⟩⟩,⟨⟨Z403,(R (R Z1390 u95 95) u123 123),Z2636,(R Z4112 u124 124)⟩,⟨Z647,(R u98 Z1735 98),(R (R Z3013 u124 124) u126 126),Z647⟩,⟨(R u96 Z817 96),Z2016,Z3895,(R u96 Z817 96)⟩,⟨Z1126,(R Z2302 u173 173),(R Z3980 u126 126),Z1126⟩⟩,⟨⟨(R u73 Z486 73),Z1447,(R Z2724 u181 181),(R Z4129 u120 120)⟩,⟨Z703,(R u34 Z1815 34),Z3185,Z703⟩,⟨Z917,Z2096,(R Z3917 u126 126),Z917⟩,⟨Z1186,Z2343,Z4029,Z1186⟩⟩⟩⟩,⟨⟨⟨⟨Z146,Z1211,(R (R Z2378 u112 112) u126 126),Z4034⟩,⟨Z518,(R Z1473 u157 157),(R (R Z2747 u119 119) u125 125),(R Z4135 u112 112)⟩,⟨Z715,(R u98 Z1836 98),(R (R Z3201 u64 64) u190 190),Z715⟩,⟨Z952,(R u73 Z2106 73),Z3924,Z952⟩⟩,⟨⟨Z302,(R u73 Z1273 73),(R (R Z2459 u64 64) u176 176),Z4055⟩,⟨Z565,(R u96 Z1528 96),(R u63 Z2823 63),(R Z4156 u124 124)⟩,⟨Z755,Z1905,Z3418,Z755⟩,⟨(R u82 Z1011 82),(R (R Z2193 u59 59) u171 171),Z3945,(R u82 Z1011 82)⟩⟩,⟨⟨Z353,Z1347,(R u98 (R u82 Z2583 82) 98),(R Z4095 u120 120)⟩,⟨Z616,(R u128 (R u96 Z1648 96) 128),(R (R Z2960 u123 123) u125 125),Z616⟩,⟨Z790,(R Z1982 u167 167),Z3691,Z790⟩,⟨(R u18 Z1082 18),Z2242,Z3967,(R u18 Z1082 18)⟩⟩,⟨⟨(R u73 (R u65 Z440 65) 73),Z1403,(R (R Z2645 u119 119) u123 123),Z4117⟩,⟨(R u73 Z656 73),(R u98 Z1742 98),(R (R (R Z3096 u59 59) u64 64) u188 188),(R u73 Z656 73)⟩,⟨(R u18 (R u1 Z838 1) 18),Z2031,Z3902,(R u18 (R u1 Z838 1) 18)⟩,⟨(R Z1154 u151 151),(R Z2324 u111 111),(R Z4009 u120 120),(R Z1154 u151 151)⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R u96 Z1222 96),(R u63 Z2388 63),Z4040⟩,⟨Z529,Z1490,Z2753,(R (R Z4139 u112 112) u124 124)⟩,⟨Z720,(R u98 Z1840 98),(R u63 Z3244 63),Z720⟩,⟨(R (R Z967 u67 67) u81 81),(R u98 Z2145 98),Z3930,(R (R Z967 u67 67) u81 81)⟩⟩,⟨⟨Z315,(R Z1283 u81 81),Z2499,Z4059⟩,⟨(R Z590 u140 140),(R u96 Z1538 96),(R (R Z2880 u64 64) u184 184),(R Z4160 u124 124)⟩,⟨(R (R Z773 u95 95) u111 111),(R u98 Z1938 98),Z3505,(R (R Z773 u95 95) u111 111)⟩,⟨Z1038,Z2205,Z3951,Z1038⟩⟩,⟨⟨Z386,(R (R Z1367 u59 59) u155 155),Z2606,Z4104⟩,⟨Z622,(R u128 (R u96 Z1652 96) 128),Z2965,Z622⟩,⟨Z805,Z1997,Z3774,Z805⟩,⟨(R u82 Z1108 82),(R (R Z2274 u112 112) u124 124),(R Z3972 u112 112),(R u82 Z1108 82)⟩⟩,⟨⟨(R u73 (R u65 Z447 65) 73),Z1423,Z2664,Z4121⟩,⟨Z671,Z1777,(R u63 Z3128 63),Z671⟩,⟨(R u82 Z906 82),(R (R Z2058 u112 112) u120 120),(R Z3909 u112 112),(R u82 Z906 82)⟩,⟨Z1161,Z2329,Z4022,Z1161⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z1248,(R u63 Z2396 63),Z4045⟩,⟨(R u73 Z542 73),(R (R Z1497 u95 95) u125 125),(R (R Z2805 u120 120) u126 126),(R Z4145 u120 120)⟩,⟨Z724,Z1875,Z3317,Z724⟩,⟨(R u82 Z997 82),(R u98 Z2157 98),Z3935,(R u82 Z997 82)⟩⟩,⟨⟨Z334,(R u82 Z1319 82),Z2525,(R Z4063 u124 124)⟩,⟨Z601,(R u63 Z1568 63),Z2912,(R (R Z4164 u120 120) u126 126)⟩,⟨Z777,(R u98 Z1948 98),Z3561,Z777⟩,⟨Z1053,(R (R Z2221 u111 111) u123 123),Z3956,Z1053⟩⟩,⟨⟨Z399,Z1381,(R (R Z2619 u59 59) u179 179),Z4109⟩,⟨Z633,(R u34 (R u1 Z1668 1) 34),Z2990,Z633⟩,⟨(R u96 Z811 96),(R (R Z2010 u111 111) u119 119),Z3854,(R u96 Z811 96)⟩,⟨(R u82 Z1115 82),(R Z2297 u173 173),(R Z3977 u120 120),(R u82 Z1115 82)⟩⟩,⟨⟨(R u73 Z455 73),(R u96 Z1432 96),Z2700,Z4126⟩,⟨(R Z695 u142 142),(R (R Z1794 u67 67) u97 97),(R u63 Z3138 63),(R Z695 u142 142)⟩,⟨(R u82 Z912 82),Z2091,(R Z3914 u120 120),(R u82 Z912 82)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2333,Z4026,(R (R Z1180 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨Z293,Z1265,(R u63 Z2402 63),(R Z4049 u126 126)⟩,⟨(R u73 Z550 73),Z1510,(R u63 Z2815 63),(R Z4152 u126 126)⟩,⟨(R Z749 u143 143),Z1892,Z3327,(R Z749 u143 143)⟩,⟨(R u82 Z1007 82),Z2166,(R Z3939 u126 126),(R u82 Z1007 82)⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),(R u82 Z1332 82),(R u34 (R u18 Z2551 18) 34),Z4083⟩,⟨Z612,(R u63 Z1573 63),(R (R Z2934 u59 59) u185 185),Z612⟩,⟨Z782,Z1961,Z3637,Z782⟩,⟨(R (R Z1072 u69 69) u81 81),Z2230,(R Z3960 u126 126),(R (R Z1072 u69 69) u81 81)⟩⟩,⟨⟨Z404,(R (R Z1392 u95 95) u123 123),(R (R Z2641 u119 119) u123 123),(R Z4113 u126 126)⟩,⟨Z648,(R u98 Z1736 98),(R (R Z3017 u124 124) u126 126),Z648⟩,⟨(R u96 Z820 96),Z2019,Z3896,(R u96 Z820 96)⟩,⟨Z1129,Z2307,Z3985,Z1129⟩⟩,⟨⟨(R u73 Z491 73),Z1466,(R Z2726 u181 181),Z4130⟩,⟨Z705,(R u98 Z1826 98),Z3194,Z705⟩,⟨Z935,(R u73 Z2097 73),Z3918,Z935⟩,⟨Z1189,Z2345,(R Z4030 u120 120),Z1189⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
