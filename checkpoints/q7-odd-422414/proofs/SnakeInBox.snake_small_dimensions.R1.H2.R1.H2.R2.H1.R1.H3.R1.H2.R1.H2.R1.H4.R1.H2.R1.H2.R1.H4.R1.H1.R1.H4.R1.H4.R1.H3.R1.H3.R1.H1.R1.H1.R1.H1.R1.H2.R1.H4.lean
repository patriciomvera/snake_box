import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2400953 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 136905641238745) (lf 141838208024582) (lf 141838208024582)) (node (lf 11879653543) (lf 117660629778496) (lf 11879653543) (lf 11879653543)) (lf 106115288719513) (lf 123709622509721)) (node (node (lf 5838675991) (lf 8590901358) (lf 5838675991) (lf 5838675991)) (node (lf 61026049777679) (lf 126458870415456) (lf 61026049777679) (lf 61026049777679)) (lf 106115557138589) (lf 576514084523606048)) (node (node (lf 1318945) (lf 100065222246416) (lf 1318945) (lf 1318945)) (lf 106114751783057) (lf 5973352521) (lf 136355080093864)) (node (node (lf 123708011454609) (lf 136349643374616) (lf 123708011454609) (lf 123708011454609)) (lf 9002857885867424759956) (lf 712787) (lf 132506789224625))) (node (node (node (lf 5301739535) (lf 136905574121656) (lf 5301739535) (lf 5301739535)) (node (lf 15637815465) (lf 136352327729216) (lf 15637815465) (lf 15637815465)) (lf 136902151184565) (lf 753746)) (node (node (lf 5838921751) (lf 8657969249) (lf 5838921751) (lf 5838921751)) (node (lf 495421800352890894) (lf 136354877866086) (lf 495421800352890894) (lf 495421800352890894)) (lf 12953559197) (lf 123709823844512)) (node (node (lf 6509830173) (lf 123154966773776) (lf 6509830173) (lf 6509830173)) (lf 132504104607917) (lf 1695823) (lf 16175177901)) (node (node (lf 1482921) (lf 1425454) (lf 1482921) (lf 1482921)) (lf 531455546046595094) (lf 531473140380483654) (lf 132506722107568))) (node (node (node (lf 113811198713999) (lf 2007229) (lf 113811198713999) (lf 113811198713999)) (node (lf 1409195) (lf 1884262) (lf 1409195) (lf 1409195)) (lf 9150418326558640242840) (lf 6510321749)) (node (node (lf 101715631349911) (lf 3178789) (lf 101715631349911) (lf 101715631349911)) (lf 96768768655502) (lf 106115557171377) (lf 4353927054535982596166)) (node (node (lf 4362346513) (lf 85772107743256) (lf 4362346513) (lf 4362346513)) (lf 8855234388183685070992) (lf 13960339598) (lf 7584210991)) (node (node (lf 56628540203047) (lf 1490998) (lf 56628540203047) (lf 56628540203047)) (lf 101167352037526) (lf 14497276054) (lf 8121147495))) (node (node (node (lf 114910844690577) (lf 134156258083004) (lf 114910844690577) (lf 114910844690577)) (node (lf 15906218155) (lf 126457662455886) (lf 15906218155) (lf 15906218155)) (lf 409642) (lf 576514084792107088)) (node (node (lf 262166) (lf 3187075) (lf 262166) (lf 262166)) (lf 62125695688721) (lf 106115489988768) (lf 1908841)) (node (node (lf 106113677893777) (lf 113259898847256) (lf 106113677893777) (lf 106113677893777)) (lf 12685058227) (lf 132506252353743) (lf 7449927759)) (node (node (lf 127005875364007) (lf 131953610063926) (lf 127005875364007) (lf 127005875364007)) (lf 66524279136281) (lf 66526963769431) (lf 974903)))) (node (node (node (node (lf 2617368583) (lf 136905641107641) (lf 2617368583) (lf 2617368583)) (node (lf 12416524455) (lf 123158187999296) (lf 12416524455) (lf 12416524455)) (lf 136902151184567) (lf 136903762043033)) (node (node (lf 47832447000599) (lf 8658034801) (lf 47832447000599) (lf 47832447000599)) (node (lf 495422350444281894) (lf 131956428636256) (lf 495422350444281894) (lf 495422350444281894)) (lf 12953559221) (lf 123709890961617)) (node (node (lf 2214830105) (lf 105562780467216) (lf 2214830105) (lf 2214830105)) (lf 132504104607919) (lf 647243) (lf 136355549880488)) (node (node (lf 1008894837687255184) (lf 1277980) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 1499191) (lf 679955) (lf 132506990739664))) (node (node (node (lf 3154239499) (lf 136905573990584) (lf 3154239499) (lf 3154239499)) (node (lf 15637881001) (lf 1687630) (lf 15637881001) (lf 15637881001)) (lf 106115288604825) (lf 753738)) (node (node (lf 118209782161559) (lf 8657969217) (lf 118209782161559) (lf 118209782161559)) (node (lf 96218744414351) (lf 136355548954736) (lf 96218744414351) (lf 96218744414351)) (lf 1581121) (lf 123709823778976)) (node (node (lf 2214797329) (lf 126453501706256) (lf 2214797329) (lf 2214797329)) (lf 106114751733905) (lf 495439944778072134) (lf 925807)) (node (node (lf 1482925) (lf 123156980039726) (lf 1482925) (lf 1482925)) (lf 531454995955236886) (lf 531473140380483606) (lf 16712114357))) (node (node (node (lf 11678122127) (lf 1941725) (lf 11678122127) (lf 11678122127)) (node (lf 1425579) (lf 1966192) (lf 1425579) (lf 1425579)) (lf 4026941482) (lf 6510321741)) (node (node (lf 119307817394327) (lf 3162407) (lf 119307817394327) (lf 119307817394327)) (lf 96218677297294) (lf 106115288670369) (lf 1900775)) (node (node (lf 6509830161) (lf 100065759117336) (lf 6509830161) (lf 6509830161)) (lf 1466419) (lf 1695886) (lf 909415)) (node (node (lf 10847144912192706764806) (lf 113261912113206) (lf 10847144912192706764806) (lf 10847144912192706764806)) (lf 1515577) (lf 1761430) (lf 8121147447))) (node (node (node (lf 10470228117) (lf 1056887) (lf 10470228117) (lf 10470228117)) (node (lf 12685025453) (lf 131955220676686) (lf 12685025453) (lf 12685025453)) (lf 1548349) (lf 436899747296051232)) (node (node (lf 262158) (lf 83572547584016) (lf 262158) (lf 262158)) (lf 106114751783085) (lf 106115221553312) (lf 136905372803303)) (node (node (lf 123708011454621) (lf 123155503644696) (lf 123708011454621) (lf 123708011454621)) (lf 12685090997) (lf 123709085573265) (lf 7449731119)) (node (node (lf 126455515512999) (lf 136351656640566) (lf 126455515512999) (lf 126455515512999)) (lf 106115288719541) (lf 53332287348761) (lf 7986798679)))) (node (node (node (node (lf 1171471) (lf 136904835801273) (lf 1171471) (lf 1171471)) (node (lf 15637749927) (lf 126456722931776) (lf 15637749927) (lf 15637749927)) (lf 136901614297257) (lf 136904298930329)) (node (node (lf 5838659603) (lf 8658034785) (lf 5838659603) (lf 5838659603)) (node (lf 495422350444281870) (lf 136354475212896) (lf 495422350444281870) (lf 495422350444281870)) (lf 106115557073053) (lf 123709890961569)) (node (node (lf 2214830097) (lf 1179664) (lf 2214830097) (lf 2214830097)) (lf 132503030849681) (lf 614411) (lf 60480388087850)) (node (node (lf 160532187676712) (lf 100067235512366) (lf 160532187676712) (lf 160532187676712)) (lf 531455546046693414) (lf 5973385299) (lf 132506990739632))) (node (node (node (lf 3154239495) (lf 136904768684216) (lf 3154239495) (lf 3154239495)) (node (lf 1400875) (lf 1753174) (lf 1400875) (lf 1400875)) (lf 136902151184553) (lf 671818)) (node (node (lf 12215058583) (lf 8657838145) (lf 12215058583) (lf 12215058583)) (lf 96768768688294) (lf 576496490458251296) (lf 123709555343520)) (node (node (lf 4362346521) (lf 131951059927056) (lf 4362346521) (lf 4362346521)) (lf 132504104607913) (lf 1704143) (lf 7584211047)) (node (node (lf 12081004712) (lf 131953073193006) (lf 12081004712) (lf 12081004712)) (lf 101167352135846) (lf 1769687) (lf 16645005492))) (node (node (node (lf 97317584773263) (lf 1941693) (lf 97317584773263) (lf 97317584773263)) (node (lf 11879686315) (lf 2031736) (lf 11879686315) (lf 11879686315)) (lf 491570) (lf 6510321693)) (node (node (lf 119309428072601) (lf 3350935) (lf 119309428072601) (lf 119309428072601)) (lf 1450033) (lf 106115490054320) (lf 15571148966)) (node (node (lf 6510092321) (lf 105563317338136) (lf 6510092321) (lf 6510092321)) (lf 450611) (lf 1712209) (lf 909391)) (node (node (lf 100617059377319) (lf 123157516910646) (lf 100617059377319) (lf 100617059377319)) (lf 35737953558553) (lf 1777753) (lf 974951))) (node (node (node (lf 1237015) (lf 1056879) (lf 1237015) (lf 1237015)) (node (lf 15906349229) (lf 136353267253326) (lf 15906349229) (lf 15906349229)) (lf 4362575925) (lf 576514084792107040)) (node (node (lf 2147663886) (lf 85771570872336) (lf 2147663886) (lf 2147663886)) (lf 132503030849709) (lf 178126521466952) (lf 136905372803241)) (node (node (lf 106113677861009) (lf 126454038577176) (lf 106113677861009) (lf 106113677861009)) (lf 16443187381) (lf 132505178595473) (lf 1974385)) (node (node (lf 126456052383911) (lf 1572928) (lf 126456052383911) (lf 126456052383911)) (lf 136901614297269) (lf 66526963769369) (lf 7986798647)))) (node (node (node (node (lf 3154255887) (lf 136905574121688) (lf 3154255887) (lf 3154255887)) (node (lf 12416589993) (lf 131954281152576) (lf 12416589993) (lf 12416589993)) (lf 106115288703129) (lf 6174687306)) (node (node (lf 5838659591) (lf 8658034753) (lf 5838659591) (lf 5838659591)) (node (lf 495422350444249102) (lf 131956831289446) (lf 495422350444249102) (lf 495422350444249102)) (lf 12953559213) (lf 123709823844560)) (node (node (lf 4362346525) (lf 113259361976336) (lf 4362346525) (lf 4362346525)) (lf 106114751766673) (lf 5436448843) (lf 1941613)) (node (node (lf 1417385) (lf 105564793733166) (lf 1417385) (lf 1417385)) (lf 531455546046693398) (lf 48934106587159) (lf 132506990543024))) (node (node (node (lf 5301985295) (lf 2007261) (lf 5301985295) (lf 5301985295)) (node (lf 385067) (lf 1835104) (lf 385067) (lf 385067)) (lf 136902151184537) (lf 1810525)) (node (node (lf 14362542231) (lf 3326211) (lf 14362542231) (lf 14362542231)) (lf 96768768688270) (lf 576496490189815840) (lf 843875)) (node (node (lf 6509830169) (lf 136349106503696) (lf 6509830169) (lf 6509830169)) (lf 132504104607889) (lf 13960339598) (lf 7584211023)) (node (node (lf 1368103) (lf 136351119769646) (lf 1368103) (lf 1368103)) (lf 101167352135830) (lf 14497276054) (lf 991351))) (node (node (node (lf 114910844559503) (lf 16443613373) (lf 114910844559503) (lf 114910844559503)) (node (lf 12684992683) (lf 123159127523406) (lf 12684992683) (lf 12684992683)) (lf 491562) (lf 15101304989)) (node (node (lf 1286173) (lf 3342661) (lf 1286173) (lf 1286173)) (lf 62126769446959) (lf 106115490054304) (lf 1892518)) (node (node (lf 106113677893785) (lf 1245208) (lf 106113677893785) (lf 106113677893785)) (lf 1474739) (lf 53331750412305) (lf 909359)) (node (node (lf 127005875314855) (lf 126456051843126) (lf 127005875314855) (lf 127005875314855)) (lf 66524816023607) (lf 53332287348809) (lf 974935))) (node (node (node (lf 3691192343) (lf 974959) (lf 3691192343) (lf 3691192343)) (node (lf 1433647) (lf 131955757547606) (lf 1433647) (lf 1433647)) (lf 4362575917) (lf 576514084792041504)) (node (node (lf 180238) (lf 95667175669776) (lf 180238) (lf 180238)) (lf 106114751783081) (lf 56630687948871) (lf 131957033582760)) (node (node (lf 123708011454617) (lf 131951596797976) (lf 123708011454617) (lf 123708011454617)) (lf 16443220149) (lf 132506252353681) (lf 132507057856689)) (node (node (lf 3825541159) (lf 113262583201856) (lf 3825541159) (lf 3825541159)) (lf 106115288719529) (lf 136904298930391) (lf 7986667575)))))
set_option maxRecDepth 65536 in
private def p2400953 : Prog := (q (q (q (q (q (q (q (q (w 0xab60e681cf0531 0x392157c0070149 0x2140e142b181ee 0xad603880a28567) (w 0xe2097c0b7025d 0xae602a82b78052 0xaee0e581d3054d 0x7c60f881f304ed)) (q (w 0x7c413d81fd0551 0x154028824883e3 0xaf6066813a84ef 0xafe05f80bb00d9) (w 0x622160c0c30269 0x56414542c382c2 0x88c1158288858b 0x88c11482a4858f))) (q (q (w 0x9d4112827a8593 0x37c044806c8597 0x22604d820b041a 0x37e09380c90271) (w 0x4dc09d81850111 0x792044c10100be 0x2fc05842cd8382 0x89415542cf80ea)) (q (w 0x9b2164c2c90546 0x9aa136c1cb03ae 0x35408a42d183ae 0xb5604a809085a7) (w 0x2ca137c08f04dd 0x39216bc06f011a 0x3dc14a40e581aa 0x7c07342d984fa)))) (q (q (q (w 0x39a07cc0f905b7 0x26c05742dd81aa 0x23c05142df812e 0xb8e06980ee85c3) (w 0x4e2172c1590299 0x4da173c13b01b6 0x902174c13b0136 0x882132c265000e)) (q (w 0x3340f242eb83de 0xbbe02b813685db 0x11611d804504a1 0x52a09ec2370279) (w 0x17c09b414b827e 0x8ee0668134846f 0x5a203dc07b01d9 0x1dc0da4169827e))) (q (q (w 0x6cc15981b685e3 0xbce00f80388567 0x66217ac085037d 0x4fc0d84199844a) (w 0x6c60458134827f 0x192000c22f0001 0x8e411940658462 0x611a8000845f)) (q (w 0x52a0f9c1f30561 0x5aa0a5c1d30286 0xa407340238046 0x8ce0ea82208463) (w 0xf401380250001 0x9e0928138804b 0x4fa092c0050075 0x7401c413f83a6))))) (q (q (q (q (w 0x5a60b08168846b 0x4ec09b809b01a1 0xac60fa82208473 0x66a177c10105dd) (w 0x40c09a415782ae 0x7ac07e82088337 0x416082820c81fb 0x4da011c17b0045)) (q (w 0x40c09b420d80b2 0xbe60b0816a85ef 0x9ca17dc1bb0365 0x72c13c42fd83aa) (w 0x2c416a80b285ff 0xb5604880ac8167 0x2c204cc0990121 0x42c09d4301818a))) (q (q (w 0x41c09b43038196 0x31c01341218242 0xc16042807c804f 0x71217cc1f705f1) (w 0x2f416641c5811e 0x23c15a430780ce 0x44e0478112856b 0x1e0078007048d)) (q (w 0x91e01481ff02d5 0xa0e14180530485 0xc2604380830159 0xc2217ac2f50411) (w 0x792048c0670122 0x58401143098376 0x440a7402383ee 0x40c076430b82b6)))) (q (q (q (w 0x3ec0918136861b 0xc4607f813a861f 0x4d2189c1730519 0x3b205dc0bb024e) (w 0x57c003431581ae 0x43c11b431782b2 0x4f400580008633 0x2e13b82828003)) (q (w 0xc0a02bc0570241 0x8940d0412180ba 0x7160eb81c48507 0x882097c22b025d) (w 0x48c09a430383ee 0x264056431b81f6 0xc7e07d8134863b 0x3fc07dc0fb00d9))) (q (q (w 0xbd603c82f48643 0xc520e1c1c30369 0x1e40e143238102 0x5fc0c2802e8387) (w 0x42c02f813a864b 0x77e0ef82088217 0x53414781570515 0x82c0f08175034a)) (q (w 0x77c10c818f0412 0x33c09b8041048a 0x6bc0e24157826a 0x7ac064806c834b) (w 0x55e09a823b02ae 0x48c0e2c12700d9 0x85c17641df82ae 0x77c0ab81bd0412)))))) (q (q (q (q (q (w 0x43408481c482af 0x4fc14541bd82ae 0xa440d781f9051a 0x814138816d05ca) (w 0x78a09fc1b90376 0x6be10382190346 0x83c0f281330351 0x6f409f81af0406)) (q (w 0x1b2099c1570206 0x424099813f8392 0x4fa099c157021a 0x4fe0ab8109021a) (w 0x6960d981a50521 0x1b2038c07101c9 0x4260ab810d0212 0x9c40b680230519))) (q (q (w 0x7941028257051e 0x4cc0ab810f0206 0x8e09f81090192 0x39e06a81f901cd) (w 0x8c10c80dd03d9 0x4260d2826881bb 0x392086c1c70186 0x4fe13d813383f2)) (q (w 0x55e02080f30506 0x94c072c1ef01c9 0x3cc0ab813f02fa 0x39413a413f80de) (w 0x1bc083813f054a 0xc84048831d00da 0x2460e380f30212 0xea03ec08300f9)))) (q (q (q (w 0x1f418e8269062e 0x10404883210366 0x4340f4813902aa 0x1f601180dd0392) (w 0x4c4041c21503c9 0x3760be81988123 0x79406482ed01f5 0x396048807d0426)) (q (w 0x374129807104b9 0x7c40798269052a 0x9d415a82a080e3 0xb0c14640dd83ae) (w 0x3ee0c781a302da 0x1c407d80dd04d5 0x3940d9806d020e 0x2d406180c902aa))) (q (q (w 0x84c17681e503c6 0x8c048807d031e 0x1c4041813480e3 0x75c15a829080fb) (w 0x23c13280a48107 0x24606180cf016a 0x2d4061808304d1 0x9a40eb809100fa)) (q (w 0x20e03e80c30366 0x30c134808f0231 0x30c03d80d300fa 0x1c6038807d019a) (w 0x6d4048c06f05c1 0x1f405a80c304d2 0x30c13481d700e2 0x882038c08300fa))))) (q (q (q (q (w 0xa4074407d83ae 0x33e0e582a28107 0x37611582270555 0x4e2072c0c10271) (w 0xc03940e9818e 0x19411780a3014a 0x1960ad81ac8007 0xb4a039c107046d)) (q (w 0x6fc07e40fb8236 0x22e04582f08213 0x36e06c80db01d9 0x2ca076c00f0075) (w 0x2ce03c803b000a 0x91a086c0750629 0x8c2098c16102ea 0x26c184413f83fe))) (q (q (w 0x72c14d409d813a 0x34000415783aa 0xec0b18165028e 0x6740a081890316) (w 0x902000c195033e 0xc52006c24f01ee 0x1fc051407780ee 0x28e042831480ff)) (q (w 0x3de13980f70539 0x1b20a0c1450319 0x1c0534095812a 0x1a403580d0814f) (w 0x3260648134828b 0x51e027804904a1 0xc520adc0ff0579 0x4a410640db81b6)))) (q (q (q (w 0x840bd82f882c7 0x5ee0ae814c82cb 0x1da013c059004d 0x7d4154405980d2) (w 0x5f6110807783de 0xa720c4c0ff00b1 0x7d4153418b83de 0x32609380c8831b)) (q (w 0x13c0b282350625 0x65600e817282cb 0x14c12241998072 0x1ee06b807a80a7) (w 0x4a4177816504ad 0x9440a3800081af 0x98a000c16501ae 0xb8c08c40498092))) (q (q (w 0x40401c808f003a 0x606b80490002 0x292041c1ff0105 0x51418f40a583b6) (w 0x32c18840d78246 0x1a407f80a28203 0xea051c0710382 0x12c11e41458082)) (q (w 0xb0a021c0450086 0x76414d4045831e 0x6da0a3c2ad054e 0xb9c036416580f2) (w 0x56c13480c3033b 0x436034810c82b7 0x1a05cc0b9055d 0x68e002831702a2))))))) (q (q (q (q (q (q (w 0x4320d2c1d50531 0x4c0a9410d81fe 0x6ce0698112835f 0x28e05182bb02f9) (w 0xa2a0bec0410071 0x43403641b585ca 0x28a0ddc31b0373 0x1c01d41bd8566)) (q (w 0x49c074400784d2 0xb4417582a481d3 0xea0e0c2690002 0x1040e080610346) (w 0x1b20d1c1bd04d2 0x6240d1830f01be 0x28c0b280a3037a 0xae015828c8147))) (q (q (w 0x54a0d1c05504f9 0x74c1484125824a 0x6960e981a4837b 0x39a02cc08b00b1) (w 0x5fc0b6408b81e6 0x4ce03781328383 0x8f2052c08f0149 0x9f20e2c051008e)) (q (w 0x374143404d809a 0x3b413440dd858e 0x71e112829481db 0x23c13441df851e) (w 0x78e02a82a483c3 0x1040d6815f0389 0x7e40f7827a835b 0x7a60ea829c838b)))) (q (q (q (w 0x61a056c3050159 0xa0a1c1610286 0x744110400380fe 0x61e007803e80ff) (w 0xa0a0f6c1cf0441 0x8b413e420382aa 0x8ac1494205851e 0x564102420784fa)) (q (w 0x9f2104c207029a 0x952105c295044e 0xa7a106c25f0456 0xa2a107c2810456) (w 0x5a414842138412 0x5fc146828b05f6 0x5d4104821b0416 0x841064169840a))) (q (q (w 0x3740bf820f030a 0x5840b58169040a 0x5fc10781750436 0x86102816901ba) (w 0x50a06ec16d0519 0xbec1254143831e 0x5540af80090296 0x82c0108143034e)) (q (w 0x241224143840e 0x3740a182048297 0x6b20a1c03b0042 0x8413e8205032e) (w 0x8410281a9040e 0x8610981430082 0x50401241438442 0x64c0b38177027a))))) (q (q (q (q (w 0x67c0d0803d0322 0x55406e8153000a 0x2c0108159051e 0x960a6815d02b2) (w 0x8414c81a50561 0x9fa012c2fb004a 0x65c0d4403d81ee 0x3de08382c081bb)) (q (w 0x252054c08f0151 0x21e09c8137010e 0x8204ac12b0285 0x724166410785d2) (w 0x7e4110412b80ce 0x4f607a82da826f 0xba0a0c0230525 0x502017c0890382))) (q (q (w 0xbc14780010452 0x2260a6828a805f 0xbd20a0c1b7037d 0x40c09a80db0422) (w 0x50407e40db8146 0x28c08183150287 0xbd40f582be82c3 0x2fc051810302c2)) (q (w 0x5417b40bf81b6 0x740be40158336 0xb9c00b814c81b7 0x5e0a9801301b6) (w 0x4ec04dc09b00d9 0x5c06d81618202 0x40c0a98013002a 0x40c18a40138146)))) (q (q (q (w 0x66c05a82e0802f 0x9a4089811b01b7 0x9b407780d300de 0x28c081801301e2) (w 0x3a4187806c8027 0x8e2074c0610202 0x26a078c13b0102 0xbdc09d810101b2)) (q (w 0x31c036409b8206 0x2fc009828a8203 0xc3c0b082f68027 0x6c07040bf8206) (w 0x40200dc1eb0246 0xbc13440e18196 0x4d4093806d00ea 0x2fc02e801b01c2))) (q (q (w 0x40c18680ef02c6 0xa4c11182948037 0x1840a88296805f 0x4c017801b0136) (w 0x8a40a8829a80bb 0xc6c00a801900ba 0xbc00d809b01b2 0x31c0cd40158026)) (q (w 0x540364019824e 0x56009802f0032 0x46c00d80d30229 0x40c00a80cb026a) (w 0xc5200ac013005e 0x18a00dc0ff00d2 0x3ba019c033064a 0x46c09480330366)))))) (q (q (q (q (q (w 0x9a40788135020a 0x6c03a8081010a 0x2e200dc0ff002a 0x93c086826904de) (w 0x6c149821d0446 0x4a00dc0150026 0xbd40a04033805e 0x40c06b81eb01fa)) (q (w 0x1b409380da80bb 0x35c134831500de 0x6c00a821d0206 0xc52009c0130066) (w 0x176081807900ba 0x2ec02e810900d9 0x40c00d80150026 0x71c05140138066))) (q (q (w 0x56009828f0046 0x4c00a81590111 0x8c01240138516 0x6e15b828c802b) (w 0x28a012c05b0351 0x3c0a2403383be 0x93202dc013061e 0x4aa02ec24f0446)) (q (w 0xc6c03680b100f2 0x28c02e80c3059e 0x140078009047e 0xcc0098061028a) (w 0x17406f815a8067 0xb7c0ad405d8066 0x9a402e80e5005e 0xcc009800f0012)))) (q (q (q (w 0x37a02ec0a3000a 0x2d405240638066 0x23c08b811b0272 0xcc031815b00ba) (w 0xce051802f0026 0xc8a02ec0bb00f5 0x18e03480330206 0x5a03dc30f00da)) (q (w 0x1ea040c0330636 0x51403dc13b020e 0x9a204dc0330206 0x40c00980bb001e) (w 0x1840a540a38066 0x3040dd40a58026 0x2413582490173 0x28c0528013001e))) (q (q (w 0x8a4019810300f6 0x24009409b8136 0x3c05c82688147 0x4c051824d0032) (w 0x2ec0dc400f8066 0xca00cc0330206 0x3c0a24017802e 0xcc081807b0136)) (q (w 0x40c0358314801f 0x1a40a1407b8066 0x1d400340698066 0x104030808100da) (w 0x66c09d831b024e 0x4c0a480330206 0x42402e806c800f 0x176019810300c6))))) (q (q (q (q (w 0x1840534007800e 0x9a40ed80b50292 0x2fc11c40618026 0xcc081806f00c2) (w 0x3a4068406180c6 0x186031806100f6 0x2ec03c806900d9 0x40c031806100d3)) (q (w 0x1b2030c0070066 0x66c18d81270312 0x1e019800700c2 0x9a400082b10541) (w 0x6240a38007001e 0xc6c0cd812700da 0x6400981490066 0x40c03440018636))) (q (q (w 0x402e80630066 0x1c02d8268800f 0x3c0488016801f 0x4c003826903b6) (w 0xcc0118001016a 0x1e179825e8003 0xa12007c1e30511 0x192009c287039a)) (q (w 0x4840364017830a 0xce15b82748033 0x16e13e80510489 0x98a02ec1790405) (w 0x2740564047808e 0x5941334061812e 0x7740e880130002 0x984011825e80c7)))) (q (q (q (w 0x9ca032c2250452 0xa72034c2410012 0x96a03ac24f0012 0x3cc09f406580ca) (w 0x20604f81e080f7 0x95a032c0650041 0xbcc0324091803e 0x3340d8807080cb)) (q (w 0x8a414740978042 0x35408c409b8526 0x413840818102 0x204051c021013b) (w 0x29e045813a814b 0x192056c0cd0215 0x10400082cb01ee 0x9a416480c30272))) (q (q (w 0xa32032c021014a 0xc401a82b702e2 0x25c03280318222 0x10416080010596) (w 0x9a416480c30272 0xe201ac021014a 0x413880658122 0x4e402f80410042)) (q (w 0xba01ac0350042 0x29413480350186 0xbe4146402f8042 0xe201ac17502fe) (w 0x24406080370086 0x294134802f0632 0x65c01240378042 0xdc01a802104c6)))))))) (q (q (q (q (q (q (w 0x8401783190122 0xbc011809b0146 0x43c03240258042 0x4e401781350082) (w 0x3ec0518021004a 0x86010800104e2 0x8411940258442 0xd6023827c805f)) (q (w 0x4da01bc02103d9 0x840d040438042 0x196010819e808f 0xc0a04bc0210259) (w 0x8403e409b8042 0x86010807e80fb 0x9a2006c00d0485 0xaec012407f83ae))) (q (q (w 0x95c027828e8147 0x29603e8268809f 0x6d4044815d04ed 0x7e413e802f0516) (w 0xa3a044c04101be 0x19414740b58346 0x322032c18f02aa 0x38c01180df0062)) (q (w 0xc6044806700d6 0x19e0fc819505b9 0x9a2035c18102d9 0x1bc04140818102) (w 0x724183828d036e 0xc416c808100ce 0x19e05e80a48063 0x80410c82c500c9)))) (q (q (q (w 0x7e4030802f002a 0x79c07180310112 0x7e405281c903ca 0xa3a00ac1f900ce) (w 0x394052402f8092 0x14c147403183f2 0x4a402080310093 0xc60008271005e)) (q (w 0x11a029c1d10085 0x72c012404782aa 0x1960e5825e80c3 0xbe2026c04d04ad) (w 0x60c15940678052 0x4031408182da 0x20e0ff80ea80c7 0x92044c02905fd))) (q (q (w 0x39a052c1f903a6 0x6a00fc0f5003e 0x294153401b8102 0xa3400f825f0102) (w 0x54c145401f856e 0x6dc055804303aa 0x13401c40a58126 0x4189801d0056)) (q (w 0x9c40b280928057 0x60401640a5814a 0x21a016c17302da 0x46c12b827d00e6) (w 0x104024804b00a2 0x914046803b022e 0x24c0a98011000a 0xac138404b8516))))) (q (q (q (q (w 0x9414881fb03fa 0xa44025802b83b2 0x35413c404b814a 0x7cc16b811880e7) (w 0x1403a806901aa 0x3e2034c27f0076 0x48c07b408781aa 0x1409980b0811b)) (q (w 0xf6139803d0076 0x9a2049c18b0049 0xb402740a58042 0x13e035802d8002) (w 0xb402b80270031 0x64027802e8033 0xa8a00cc04f0092 0x1ac02640218042))) (q (q (w 0x6600c80b50032 0x32008c01104d1 0x1640e1400d80a2 0xb604d828c804f) (w 0x1d2009c0130049 0x1e401d80050602 0x71400780ed0292 0x712007c02503de)) (q (w 0xbe01280ed02ca 0x16c0af80450355 0xbc0208019051a 0x54a007c1d5001e) (w 0x3c049402f800a 0x2cc134404f824a 0x1a202bc04f03ae 0x75c134803d018a)))) (q (q (q (w 0xae413d403d801e 0xca02cc2a50512 0x1740a7403382f2 0x19c13a803b000a) (w 0xa3417280590066 0x13c02b803d0332 0x5340ae81ae8067 0x3c0bd828a807b)) (q (w 0x3b2007c03300b6 0x2cc05240338166 0x3c019829b0316 0x3c00f82788067) (w 0xcc14581c5006e 0x7440138268803f 0x7e092801e804f 0xb2019c00f0525))) (q (q (w 0x13e00f80378032 0xcc02781cf0515 0xa8c0e580368067 0xde00f800f00aa) (w 0x3c1498027009d 0x9c400680e6804f 0xa4c02982690616 0x3c01382710052)) (q (w 0xcc00f8019051a 0x18c04d400d806e 0x36006827c801f 0x3403b81bd0129) (w 0x7e17d800d84fa 0x272013c1990059 0x417f402d8086 0xadc04e4033805a)))))) (q (q (q (q (q (w 0x11c0a64037851a 0xde01b816d02ea 0xb413481db0515 0x417e4047806e) (w 0xdc0ab404f805a 0x23412c4053805a 0xb54043808500da 0x7a40ea801500e2)) (q (w 0x13c01680c3043e 0x560238053006e 0x5415982e5051d 0x11e0168157006f) (w 0x13a00ac015051d 0x37c0ce404f806e 0x95c061805f015a 0x7a40eb808704d2))) (q (q (w 0x11c00a804f043e 0x1a00ac02d006e 0xb417f81cb0036 0x1e00a80230002) (w 0x20a00ac1ff0049 0x1cc014803f0142 0x64146802d03a2 0x9a4000800704e2)) (q (w 0x4ec06080488037 0x54138402d8082 0x5600c828d0002 0x64146807b0059) (w 0x1c000827101aa 0x4c4146401b8036 0x6a201bc2710032 0xa340208037008a)))) (q (q (q (w 0x1c00d80010032 0x1c03f80148037 0xdc045802c806f 0xa3400082710052) (w 0x29a016c0070032 0x6d40ed82690186 0x9c40148041002a 0x1c00c828d0002)) (q (w 0xca003c02d0036 0x5600382bb0086 0x2c404c830503c9 0x401d8005015e) (w 0x6e00a80070186 0x9a403e802303e1 0x5400380010036 0x5ba00ac031000f))) (q (q (w 0x6e048828d0302 0xa34014802f007d 0x413880070032 0xadc00e801a800f) (w 0x304057401b8072 0x61c0048269048a 0xa2a004c0050096 0xa401f8009000e)) (q (w 0x9c400d8019051a 0x9b2000c001002a 0xc2c1344007813e 0x5604f803c8013) (w 0xd200cc0190519 0x4a00dc04101ba 0x61402640138002 0x413e401b8036))))) (q (q (q (q (w 0x26004805a803b 0xa1a011c1f90145 0xa60fc800100c2 0x7e4040813d00c9) (w 0xa340448038805b 0x8c01480d5005a 0x33a011c04301c6 0x400680550036)) (q (w 0x8e01480230086 0x32012c0070049 0x6f402140298002 0x8c17d8028805b) (w 0xb61388023805a 0x24005801102a5 0x4a004c1250002 0x2e000828503ea))) (q (q (w 0x3e000800f050d 0x7dc00480550041 0x3e0168019001e 0x4ba008c0250011) (w 0x25c08e811f0006 0x6340fa80b7011e 0x2400380230022 0x1405440038016)) (q (w 0x1c0db815300de 0x3c001c0030012 0x13400b8244800b 0x4002801d00a2) (w 0x5400180410052 0x55c01340038012 0x6c00640058006 0x160028001016a)))) (w 0xa44001802b0515 0x8005003e 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2400953 : (runProg 5 (evenMask 217) (s2400953,get4 s2400953 0) p2400953).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H4 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h79 h95 h97 h109 h119 h123 h125 h126 h128 h184
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := posOk (f:=f) (i:=97) ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mpr h97)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u97 (R u65 Z27 65) 97)
  have u69 := (R u97 (R u65 Z30 65) 97)
  have u73 := (R u97 (R u65 Z32 65) 97)
  have u18 := Z883
  have u82 := Z884
  have u33 := (R u97 Z1659 97)
  have u34 := Z1712
  have u98 := Z1713
  have u100 := (R u98 (R u97 Z1730 97) 98)
  have u106 := (R u98 (R u97 Z1732 97) 98)
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u206 := (R u184 Z3826 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R u97 (R Z3968 u79 79) 97)
  have u17 := (R u97 Z3990 97)
  have u81 := (R u97 Z3992 97)
  have u45 := (R (R u97 Z4084 97) u109 109)
  have u50 := (R u97 Z4089 97)
  have u114 := (R u97 Z4090 97)
  have u99 := (R u98 (R u97 (R u65 Z1689 65) 97) 98)
  have u101 := (R u98 (R u97 (R u65 Z1692 65) 97) 98)
  have u105 := (R u98 (R u97 (R u65 Z1694 65) 97) 98)
  have u113 := (R u98 (R u97 (R u65 Z1695 65) 97) 98)
  have u47 := (R u63 (R u45 (R u15 Z2398 15) 45) 63)
  have u121 := (R u127 (R u126 (R u125 Z3151 125) 126) 127)
  have u117 := (R u127 (R u126 (R u125 Z3152 125) 126) 127)
  have u93 := (R u127 (R u126 (R u125 Z3154 125) 126) 127)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u29 := (R u97 (R Z4052 u93 93) 97)
  have u53 := (R (R u97 Z4094 97) u117 117)
  have u57 := (R (R u97 Z4098 97) u121 121)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have u31 := (R u63 (R u29 (R u15 Z1569 15) 29) 63)
  have good : Claims4 f s2400953 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3111,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u82 Z997 82),Z4068,(R u82 Z997 82),(R u82 Z997 82)⟩,Z1426,Z2256⟩,⟨⟨(R u15 Z519 15),(R (R u63 (R (R (R Z3247 u31 31) u47 47) u61 61) 63) u191 191),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1148,Z4135,Z1148,Z1148⟩,Z1538,(R (R Z2460 u47 47) u176 176)⟩,⟨⟨Z777,Z3901,Z777,Z777⟩,Z1216,(R u34 Z1810 34),(R (R Z2697 u100 100) u114 114)⟩,⟨⟨Z823,Z3938,Z823,Z823⟩,Z1337,(R u57 (R u45 Z2076 45) 57),Z2904⟩⟩,⟨⟨⟨(R u15 Z309 15),(R (R Z3119 u123 123) u128 128),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u82 Z1009 82),Z4077,(R u82 Z1009 82),(R u82 Z1009 82)⟩,Z1433,(R (R (R (R u45 (R Z2299 u13 13) 45) u47 47) u61 61) u173 173)⟩,⟨⟨(R u15 Z531 15),(R u63 Z3272 63),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R Z1155 u31 31) u151 151),Z4156,(R (R Z1155 u31 31) u151 151),(R (R Z1155 u31 31) u151 151)⟩,(R u126 Z1542 126),(R (R Z2484 u111 111) u128 128)⟩,⟨⟨(R u15 Z781 15),Z3909,(R u15 Z781 15),(R u15 Z781 15)⟩,Z1223,Z1958,(R u126 Z2794 126)⟩,⟨⟨(R u82 Z907 82),(R u97 Z4021 97),(R u82 Z907 82),(R u82 Z907 82)⟩,(R (R Z1366 u31 31) u155 155),(R (R Z2191 u47 47) u171 171),(R (R Z2910 u119 119) u128 128)⟩⟩,⟨⟨⟨Z336,(R u126 (R u125 Z3210 125) 126),Z336,Z336⟩,⟨(R (R (R (R Z1074 u69 69) u81 81) u93 93) u117 117),(R u97 Z4092 97),(R (R (R (R Z1074 u69 69) u81 81) u93 93) u117 117),(R (R (R (R Z1074 u69 69) u81 81) u93 93) u117 117)⟩,Z1444,(R u45 Z2330 45)⟩,⟨⟨Z597,Z3488,Z597,Z597⟩,(R (R Z1180 u95 95) u119 119),Z1643,(R Z2615 u179 179)⟩,⟨⟨(R u15 Z785 15),Z3918,(R u15 Z785 15),(R u15 Z785 15)⟩,Z1231,(R (R (R Z2009 u99 99) u111 111) u119 119),(R u63 Z2815 63)⟩,⟨⟨Z935,(R u97 Z4037 97),Z935,Z935⟩,(R (R Z1392 u95 95) u123 123),(R (R (R Z2221 u99 99) u111 111) u123 123),(R u63 Z3023 63)⟩⟩,⟨⟨⟨Z399,(R (R u126 Z3229 126) u128 128),Z399,Z399⟩,⟨(R u82 Z1109 82),Z4108,(R u82 Z1109 82),(R u82 Z1109 82)⟩,(R (R (R (R u29 (R Z1473 u13 13) 29) u31 31) u61 61) u157 157),(R (R Z2456 u47 47) u176 176)⟩,⟨⟨(R (R (R (R u15 (R Z747 u13 13) 15) u31 31) u47 47) u143 143),Z3866,(R (R (R (R u15 (R Z747 u13 13) 15) u31 31) u47 47) u143 143),(R (R (R (R u15 (R Z747 u13 13) 15) u31 31) u47 47) u143 143)⟩,Z1192,(R (R Z1656 u95 95) u128 128),Z2647⟩,⟨⟨Z817,Z3928,Z817,Z817⟩,(R u82 Z1319 82),Z2045,(R u63 Z2823 63)⟩,⟨⟨Z961,Z4046,Z961,Z961⟩,Z1404,Z2229,(R u63 (R u57 Z3031 57) 63)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3113,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u82 Z998 82),Z4070,(R u82 Z998 82),(R u82 Z998 82)⟩,Z1427,Z2259⟩,⟨⟨Z522,(R u63 Z3269 63),Z522,Z522⟩,⟨(R (R Z1151 u31 31) u151 151),Z4137,(R (R Z1151 u31 31) u151 151),(R (R Z1151 u31 31) u151 151)⟩,(R u126 Z1539 126),Z2472⟩,⟨⟨(R u15 Z778 15),Z3903,(R u15 Z778 15),(R u15 Z778 15)⟩,Z1217,(R u53 (R u45 Z1866 45) 53),(R (R Z2699 u100 100) u114 114)⟩,⟨⟨(R Z825 u79 79),(R u97 Z3948 97),(R Z825 u79 79),(R Z825 u79 79)⟩,Z1341,(R u57 (R u45 Z2083 45) 57),(R (R Z2906 u119 119) u128 128)⟩⟩,⟨⟨⟨(R u15 Z314 15),(R (R Z3120 u123 123) u128 128),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u82 Z1011 82),(R u97 Z4080 97),(R u82 Z1011 82),(R u82 Z1011 82)⟩,Z1437,(R (R (R (R u45 (R Z2300 u13 13) 45) u47 47) u61 61) u173 173)⟩,⟨⟨Z548,(R u63 Z3273 63),Z548,Z548⟩,⟨Z1167,Z4163,Z1167,Z1167⟩,Z1606,(R (R Z2485 u111 111) u128 128)⟩,⟨⟨(R u15 Z782 15),Z3912,(R u15 Z782 15),(R u15 Z782 15)⟩,Z1225,(R (R Z1979 u47 47) u167 167),(R u63 (R u53 Z2808 53) 63)⟩,⟨⟨(R u82 Z910 82),Z4025,(R u82 Z910 82),(R u82 Z910 82)⟩,(R (R Z1367 u31 31) u155 155),(R (R Z2193 u47 47) u171 171),(R u126 Z3004 126)⟩⟩,⟨⟨⟨(R (R (R Z347 u67 67) u69 69) u79 79),(R u126 (R u125 Z3211 125) 126),(R (R (R Z347 u67 67) u69 69) u79 79),(R (R (R Z347 u67 67) u69 69) u79 79)⟩,⟨(R (R (R (R Z1075 u69 69) u81 81) u93 93) u117 117),(R u97 Z4096 97),(R (R (R (R Z1075 u69 69) u81 81) u93 93) u117 117),(R (R (R (R Z1075 u69 69) u81 81) u93 93) u117 117)⟩,(R (R (R (R u29 Z1469 29) u31 31) u61 61) u157 157),(R u45 Z2331 45)⟩,⟨⟨Z598,Z3498,Z598,Z598⟩,(R (R Z1181 u95 95) u119 119),Z1649,(R (R (R (R Z2641 u99 99) u113 113) u119 119) u123 123)⟩,⟨⟨(R u15 Z786 15),Z3923,(R u15 Z786 15),(R u15 Z786 15)⟩,Z1235,(R (R (R (R Z2010 u99 99) u101 101) u111 111) u119 119),(R u63 (R u53 Z2817 53) 63)⟩,⟨⟨(R Z941 u17 17),Z4038,(R Z941 u17 17),(R Z941 u17 17)⟩,Z1394,(R (R (R (R Z2222 u99 99) u105 105) u111 111) u123 123),(R u63 Z3025 63)⟩⟩,⟨⟨⟨(R (R (R Z507 u66 66) u73 73) u106 106),(R u63 Z3233 63),(R (R (R Z507 u66 66) u73 73) u106 106),(R (R (R Z507 u66 66) u73 73) u106 106)⟩,⟨(R u82 Z1113 82),Z4110,(R u82 Z1113 82),(R u82 Z1113 82)⟩,Z1500,(R (R Z2457 u47 47) u176 176)⟩,⟨⟨(R (R (R (R u15 (R Z748 u13 13) 15) u31 31) u47 47) u143 143),Z3895,(R (R (R (R u15 (R Z748 u13 13) 15) u31 31) u47 47) u143 143),(R (R (R (R u15 (R Z748 u13 13) 15) u31 31) u47 47) u143 143)⟩,Z1210,(R (R Z1657 u95 95) u128 128),Z2678⟩,⟨⟨Z819,Z3931,Z819,Z819⟩,(R u82 Z1325 82),Z2046,(R u63 Z2826 63)⟩,⟨⟨(R (R Z966 u67 67) u81 81),Z4048,(R (R Z966 u67 67) u81 81),(R (R Z966 u67 67) u81 81)⟩,Z1421,Z2230,(R u63 Z3035 63)⟩⟩⟩,⟨⟨⟨⟨Z300,Z3117,Z300,Z300⟩,⟨(R u82 Z1000 82),Z4073,(R u82 Z1000 82),(R u82 Z1000 82)⟩,Z1429,Z2268⟩,⟨⟨(R u15 Z525 15),(R u63 Z3270 63),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R (R Z1153 u31 31) u151 151),Z4139,(R (R Z1153 u31 31) u151 151),(R (R Z1153 u31 31) u151 151)⟩,Z1540,Z2474⟩,⟨⟨(R u15 Z779 15),(R u97 Z3905 97),(R u15 Z779 15),(R u15 Z779 15)⟩,Z1218,(R u53 (R u45 Z1872 45) 53),(R (R (R u53 Z2722 53) u61 61) u181 181)⟩,⟨⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z4017,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,(R (R Z1363 u31 31) u155 155),(R u34 Z2119 34),(R (R Z2907 u119 119) u128 128)⟩⟩,⟨⟨⟨(R u15 Z317 15),(R (R Z3122 u123 123) u128 128),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1023,(R u97 Z4082 97),Z1023,Z1023⟩,Z1438,(R (R (R (R u45 (R Z2302 u13 13) 45) u47 47) u61 61) u173 173)⟩,⟨⟨(R (R (R Z559 u67 67) u73 73) u79 79),(R u63 Z3274 63),(R (R (R Z559 u67 67) u73 73) u79 79),(R (R (R Z559 u67 67) u73 73) u79 79)⟩,(R (R Z1177 u95 95) u119 119),(R (R Z1630 u31 31) u160 160),(R (R Z2486 u111 111) u128 128)⟩,⟨⟨(R u15 Z783 15),Z3914,(R u15 Z783 15),(R u15 Z783 15)⟩,Z1226,(R (R (R (R Z2005 u99 99) u101 101) u111 111) u119 119),(R u63 Z2811 63)⟩,⟨⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z4030,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,(R (R Z1389 u95 95) u123 123),(R (R (R (R Z2217 u99 99) u105 105) u111 111) u123 123),(R (R (R Z3015 u106 106) u114 114) u121 121)⟩⟩,⟨⟨⟨Z387,(R u126 (R u125 Z3212 125) 126),Z387,Z387⟩,⟨(R u82 Z1103 82),(R u97 Z4100 97),(R u82 Z1103 82),(R u82 Z1103 82)⟩,(R (R (R (R u29 (R Z1470 u13 13) 29) u31 31) u61 61) u157 157),(R u45 Z2333 45)⟩,⟨⟨Z610,Z3613,Z610,Z610⟩,Z1182,(R (R Z1654 u95 95) u128 128),(R (R (R Z2642 u113 113) u119 119) u123 123)⟩,⟨⟨(R u15 Z787 15),Z3925,(R u15 Z787 15),(R u15 Z787 15)⟩,(R u57 (R u29 Z1248 29) 57),Z2011,(R u63 (R u53 Z2820 53) 63)⟩,⟨⟨Z948,Z4041,Z948,Z948⟩,Z1400,Z2223,(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨⟨Z512,(R u63 Z3234 63),Z512,Z512⟩,⟨(R u82 Z1120 82),Z4112,(R u82 Z1120 82),(R u82 Z1120 82)⟩,(R u29 Z1501 29),(R (R Z2458 u47 47) u176 176)⟩,⟨⟨(R (R (R (R u15 Z749 15) u31 31) u47 47) u143 143),Z3896,(R (R (R (R u15 Z749 15) u31 31) u47 47) u143 143),(R (R (R (R u15 Z749 15) u31 31) u47 47) u143 143)⟩,Z1212,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2691⟩,⟨⟨Z820,Z3934,Z820,Z820⟩,(R u82 Z1329 82),Z2047,Z2859⟩,⟨⟨(R (R Z967 u67 67) u81 81),(R u97 Z4066 97),(R (R Z967 u67 67) u81 81),(R (R Z967 u67 67) u81 81)⟩,Z1424,Z2242,(R u63 Z3036 63)⟩⟩⟩,⟨⟨⟨⟨(R u15 Z308 15),(R (R Z3118 u123 123) u128 128),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u82 Z1007 82),Z4075,(R u82 Z1007 82),(R u82 Z1007 82)⟩,Z1432,(R (R (R (R u45 Z2297 45) u47 47) u61 61) u173 173)⟩,⟨⟨(R u15 Z530 15),(R u63 Z3271 63),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R (R Z1154 u31 31) u151 151),Z4154,(R (R Z1154 u31 31) u151 151),(R (R Z1154 u31 31) u151 151)⟩,(R u126 Z1541 126),(R (R Z2482 u111 111) u128 128)⟩,⟨⟨(R u15 Z780 15),Z3906,(R u15 Z780 15),(R u15 Z780 15)⟩,Z1222,(R u34 Z1906 34),Z2753⟩,⟨⟨(R u82 Z906 82),Z4019,(R u82 Z906 82),(R u82 Z906 82)⟩,(R (R Z1364 u31 31) u155 155),Z2174,(R (R Z2909 u119 119) u128 128)⟩⟩,⟨⟨⟨(R u15 Z320 15),(R u126 (R u125 Z3209 125) 126),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u53 (R u29 Z1038 29) 53),(R u97 Z4086 97),(R u53 (R u29 Z1038 29) 53),(R u53 (R u29 Z1038 29) 53)⟩,Z1439,Z2329⟩,⟨⟨(R (R (R Z560 u67 67) u73 73) u79 79),Z3327,(R (R (R Z560 u67 67) u73 73) u79 79),(R (R (R Z560 u67 67) u73 73) u79 79)⟩,(R (R Z1179 u95 95) u119 119),(R (R Z1631 u31 31) u160 160),(R u57 (R u53 Z2499 53) 57)⟩,⟨⟨(R u15 Z784 15),Z3916,(R u15 Z784 15),(R u15 Z784 15)⟩,Z1228,(R (R (R Z2008 u101 101) u111 111) u119 119),(R u63 Z2814 63)⟩,⟨⟨Z917,Z4032,Z917,Z917⟩,(R (R Z1390 u95 95) u123 123),(R (R (R Z2218 u99 99) u105 105) u111 111),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨⟨Z389,(R u126 Z3221 126),Z389,Z389⟩,⟨(R u82 Z1107 82),Z4105,(R u82 Z1107 82),(R u82 Z1107 82)⟩,(R (R (R (R u29 (R Z1471 u13 13) 29) u31 31) u61 61) u157 157),(R u126 Z2371 126)⟩,⟨⟨Z671,Z3641,Z671,Z671⟩,Z1191,(R (R Z1655 u95 95) u128 128),(R (R (R (R Z2646 u99 99) u113 113) u119 119) u123 123)⟩,⟨⟨Z815,(R u97 Z3927 97),Z815,Z815⟩,(R (R (R (R Z1286 u73 73) u81 81) u93 93) u121 121),Z2020,(R u63 (R u53 Z2821 53) 63)⟩,⟨⟨Z952,Z4044,Z952,Z952⟩,Z1401,Z2228,(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨⟨(R u15 Z518 15),(R u63 Z3241 63),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1129,Z4120,Z1129,Z1129⟩,(R u29 Z1502 29),(R (R Z2459 u47 47) u176 176)⟩,⟨⟨(R (R (R (R u15 (R Z750 u13 13) 15) u31 31) u47 47) u143 143),Z3900,(R (R (R (R u15 (R Z750 u13 13) 15) u31 31) u47 47) u143 143),(R (R (R (R u15 (R Z750 u13 13) 15) u31 31) u47 47) u143 143)⟩,Z1213,Z1763,(R (R Z2696 u100 100) u114 114)⟩,⟨⟨Z822,Z3936,Z822,Z822⟩,(R u82 Z1332 82),Z2057,Z2898⟩,⟨⟨(R u18 Z972 18),Z4067,(R u18 Z972 18),(R u18 Z972 18)⟩,Z1425,Z2255,(R u63 Z3037 63)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2400953 ok2400953)
