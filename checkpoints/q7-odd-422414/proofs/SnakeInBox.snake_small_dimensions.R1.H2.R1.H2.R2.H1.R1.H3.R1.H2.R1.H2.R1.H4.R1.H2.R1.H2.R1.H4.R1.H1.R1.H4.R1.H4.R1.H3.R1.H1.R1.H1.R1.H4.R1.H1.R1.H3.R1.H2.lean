import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s2573325 : Store4 := (node (node (node (node (node (lf 1161964990027153418) (lf 12416622771) (lf 4501428942933745877018) (lf 131951059927056)) (node (lf 12282175639) (lf 102816351084699) (lf 1044962122311188646) (lf 126456051843126)) (node (lf 35736342700049) (lf 1035945575865450695) (lf 16175177961) (lf 15705350250)) (node (lf 11879686315) (lf 132505178595473) (lf 563017031416119356) (lf 11879686315))) (node (node (lf 110511187435657) (lf 279253416822489110) (lf 8389369933) (lf 131951596797976)) (node (lf 6789122479188201341064) (lf 103916399599773) (lf 8855486620552901755048) (lf 133053390143546)) (node (lf 811043) (lf 129207314784459) (lf 134706483585203) (lf 133057014022256)) (node (lf 97318524477583) (lf 133055538430163) (lf 3293443) (lf 97318524477583))) (node (node (lf 11745239183) (lf 66524816023605) (lf 51683221241888) (lf 128653330300956)) (node (lf 33537319477275) (lf 12953559217) (lf 1062978719843958954) (lf 14630469699)) (node (lf 127005875314855) (lf 14027432077) (lf 1117027413064843444) (lf 127005875314855)) (node (lf 35737416572945) (lf 423386749323591750) (lf 3195211) (lf 35737416572945))) (node (node (lf 7674638247921714299016) (lf 106115288604825) (lf 1876195) (lf 119858445107246)) (node (lf 8117414157133615890572) (lf 1876173) (lf 7449960551) (lf 14362124374)) (node (lf 8560118009301034123400) (lf 113813011087502) (lf 8389615707) (lf 8560118009301034123400)) (node (lf 132504104607889) (lf 8120901717) (lf 3252619) (lf 132504104607889)))) (node (node (node (lf 1630345) (lf 12685090997) (lf 121510733439131) (lf 85772107743256)) (node (lf 1761431) (lf 102816283967642) (lf 1908841) (lf 136351656640566)) (node (lf 10805813401) (lf 15638012103) (lf 16175145169) (lf 16643981413)) (node (lf 12685025453) (lf 1080978823225868432) (lf 1007711) (lf 12685025453))) (node (node (lf 5033287691) (lf 101167352135846) (lf 121510666338508) (lf 10469269532)) (node (lf 7969822190145161576584) (lf 4362592315) (lf 61030211084387) (lf 113262583201856)) (node (lf 1482921) (lf 128657491853515) (lf 134156727763122) (lf 16241361010)) (node (lf 96768768655502) (lf 14564368595) (lf 3309861) (lf 96768768655502))) (node (node (lf 113811198713999) (lf 66524816023577) (lf 1859683) (lf 10469998620)) (node (lf 86322065875085) (lf 12953526433) (lf 68726792478765) (lf 16643981379)) (node (lf 15503581351) (lf 1695823) (lf 66528238960696) (lf 15503581351)) (node (lf 97318524526737) (lf 119311441748167) (lf 3277139) (lf 97318524526737))) (node (node (lf 5570224147) (lf 9150449853405433594024) (lf 1892455) (lf 128654538260526)) (node (lf 10403111055) (lf 47834058006599) (lf 7449927727) (lf 131955757547606)) (node (lf 90068884478223274941366282) (lf 5436465225) (lf 8255332411) (lf 90068884478223274941366282)) (node (lf 63225878454323) (lf 119311441764505) (lf 85771570872336) (lf 63225878454323)))) (node (node (node (lf 1368215) (lf 16443220149) (lf 120960977551514) (lf 105563317338136)) (node (lf 101715094462613) (lf 68723570860061) (lf 108807456308923179341512744) (lf 113262180548666)) (node (lf 12953329817) (lf 14564270217) (lf 1085497268139327664) (lf 131956831289446)) (node (lf 1433647) (lf 102157552558725185994768402) (lf 778303) (lf 1433647))) (node (node (lf 95118293082253) (lf 1515577) (lf 778331) (lf 105563585773596)) (node (lf 50031738707987) (lf 4228341807) (lf 4501501008774590709802) (lf 126456722931776)) (node (lf 1876149) (lf 6241787981) (lf 68727597867123) (lf 1876149)) (node (lf 62125695688749) (lf 14832836821) (lf 3350935) (lf 62125695688749))) (node (node (lf 13892968591) (lf 106115288719529) (lf 106994141370980030466244642) (lf 16107044899)) (node (lf 103914654638221) (lf 614467) (lf 132507057873069) (lf 15369617486)) (node (lf 11879653543) (lf 3468348217263261270030) (lf 16712114361) (lf 11879653543)) (node (lf 132503030849705) (lf 118761685827734) (lf 3228003) (lf 132503030849705))) (node (node (lf 98966516727957) (lf 33539064422427) (lf 495453140528414758) (lf 11677958190)) (node (lf 10738647182) (lf 13893181639) (lf 62129856946257) (lf 15369715802)) (node (lf 129205167038635) (lf 5436448785) (lf 68727732084829) (lf 129205167038635)) (node (lf 133602945179827) (lf 136903762026649) (lf 105562780467216) (lf 133602945179827)))) (node (node (node (lf 10268844169) (lf 34638441930775) (lf 6241869853) (lf 119856968712216)) (node (lf 101715631349897) (lf 106115557187765) (lf 136904835915977) (lf 15369453626)) (node (lf 106113677861009) (lf 99740291179273090748661770) (lf 549502933931933746) (lf 131957099724906)) (node (lf 4058562945784431820814) (lf 133605361361107) (lf 1974465) (lf 4058562945784431820814))) (node (node (lf 1171471) (lf 35737953558553) (lf 6376087631) (lf 119857237147676)) (node (lf 120409073885339) (lf 292768064666533920) (lf 129207851638955) (lf 136352327729216)) (node (lf 100617059377319) (lf 15906480331) (lf 136905641320661) (lf 100617059377319)) (node (lf 62126769446959) (lf 16443416725) (lf 3260741) (lf 62126769446959))) (node (node (lf 114910844559497) (lf 136901614297257) (lf 133056612303075) (lf 105564793733166)) (node (lf 6936696433977169445004) (lf 1679561) (lf 7584211051) (lf 133054732320846)) (node (lf 15637815465) (lf 114363102478534) (lf 16711884985) (lf 15637815465)) (node (lf 106114751766673) (lf 5973401673) (lf 3244397) (lf 106114751766673))) (node (node (lf 47832447000599) (lf 4501284809600976371738) (lf 128108608413863) (lf 113261912113206)) (node (lf 2214830105) (lf 127008023109831) (lf 508967238281003088) (lf 133055537627226)) (node (lf 128655344107691) (lf 132505178595533) (lf 68727731888189) (lf 128655344107691)) (node (lf 133053122248883) (lf 1117012018962432152) (lf 119856431841296) (lf 133053122248883))))) (node (node (node (node (lf 1171593) (lf 12685058227) (lf 4501428942933745811482) (lf 133050571571216)) (node (lf 14429659287) (lf 103366643826858) (lf 1044962122311188646) (lf 128655075131446)) (node (lf 2214797329) (lf 1646665) (lf 16175177937) (lf 16107044965)) (node (lf 12684992683) (lf 132505178579089) (lf 563017031415988284) (lf 12684992683))) (node (node (lf 900812294652559497) (lf 101717107957927) (lf 8389369885) (lf 133051108442136)) (node (lf 7969714099905612644488) (lf 106115557138589) (lf 9150634525732254580904) (lf 136351925076026)) (node (lf 434221) (lf 129207314800843) (lf 133605898215603) (lf 136355548954736)) (node (lf 792729753094504590) (lf 133055538446547) (lf 3326211) (lf 792729753094504590))) (node (node (lf 13892722831) (lf 66524279119897) (lf 51683221176352) (lf 131951865233436)) (node (lf 3394471143134332141580) (lf 12953559201) (lf 129207784521898) (lf 15435874371)) (node (lf 15503532199) (lf 15906611405) (lf 2039929) (lf 15503532199)) (node (lf 62126769446953) (lf 423386749323591702) (lf 3244363) (lf 62126769446953))) (node (node (lf 7674638256168252850312) (lf 136902151184537) (lf 1908965) (lf 11677769774)) (node (lf 10805797015) (lf 1876181) (lf 7449960527) (lf 15369683030)) (node (lf 1400875) (lf 1712209) (lf 8389615675) (lf 1400875)) (node (lf 8855234388183685070992) (lf 8120901705) (lf 3187075) (lf 8855234388183685070992)))) (node (node (node (lf 1237135) (lf 12416622741) (lf 120410684874907) (lf 95667712540696)) (node (lf 14429905047) (lf 1548349) (lf 66528037642343) (lf 12214829110)) (node (lf 10805813393) (lf 14564335817) (lf 16175145137) (lf 16644874360)) (node (lf 15906250925) (lf 1728595) (lf 1007679) (lf 15906250925))) (node (node (lf 2885902347) (lf 101167352135830) (lf 121510666338460) (lf 95667980976156)) (node (lf 7969822190145161560200) (lf 4362592311) (lf 4501501009324950700106) (lf 117660629778496)) (node (lf 1876137) (lf 1679437) (lf 1099011914909499570) (lf 16644014200)) (node (lf 96218677297294) (lf 14832804051) (lf 3326245) (lf 96218677297294))) (node (node (lf 1433743) (lf 106115288719541) (lf 63229100089443) (lf 12482723875)) (node (lf 103914386186389) (lf 12953460897) (lf 68727060930637) (lf 1015875)) (node (lf 15503646887) (lf 61028331806795) (lf 66528238829624) (lf 15503646887)) (node (lf 132503030849709) (lf 119311441748119) (lf 3342675) (lf 132503030849709))) (node (node (lf 5570453523) (lf 9150449853405299277976) (lf 61029942616163) (lf 131953073193006)) (node (lf 87971266216078) (lf 56630687948871) (lf 7449731119) (lf 133055269191766)) (node (lf 90068884532266470469812234) (lf 7583965263) (lf 8255266907) (lf 90068884532266470469812234)) (node (lf 63225878470707) (lf 136903762043081) (lf 95667175669776) (lf 63225878470707)))) (node (node (node (lf 1630359) (lf 16443154581) (lf 120410617757850) (lf 10201096216)) (node (lf 119307817394327) (lf 68723839311925) (lf 136905372803303) (lf 117660227125306)) (node (lf 12953329809) (lf 15638012041) (lf 1990771) (lf 133056342933606)) (node (lf 61026184060967) (lf 102158438020455122562727954) (lf 67077592039486) (lf 61026184060967))) (node (node (lf 112710479126669) (lf 35737953558581) (lf 778327) (lf 10469531676)) (node (lf 50031738707979) (lf 4228309039) (lf 130307900334283) (lf 128655746220096)) (node (lf 125356406571176) (lf 7315529805) (lf 68727329415253) (lf 125356406571176)) (node (lf 35737416622121) (lf 16443449557) (lf 3178821) (lf 35737416622121))) (node (node (lf 1187857) (lf 106115288719513) (lf 133606435250403) (lf 16643981347)) (node (lf 121508719763613) (lf 680003) (lf 130307900154029) (lf 126457662455886)) (node (lf 12416524455) (lf 4058707078566841499662) (lf 136905641107641) (lf 12416524455)) (node (lf 106114751783057) (lf 118211594469526) (lf 3309923) (lf 106114751783057))) (node (node (lf 116560313385109) (lf 4501284810151336230954) (lf 495453140528185382) (lf 102266795671606)) (node (lf 10335993998) (lf 127008023060679) (lf 62129856946225) (lf 126458467762266)) (node (lf 129205167055019) (lf 7583965257) (lf 68727732084797) (lf 129205167055019)) (node (lf 133603213615283) (lf 136903761928345) (lf 9664225296) (lf 133603213615283)))) (node (node (node (lf 11342651529) (lf 279253966913945638) (lf 68725718605853) (lf 15369175064)) (node (lf 119307817394313) (lf 106115557187757) (lf 136904835915945) (lf 126456320278586)) (node (lf 864779649611399312) (lf 99740291233316286277107722) (lf 549502933931802674) (lf 133056611369066)) (node (lf 4058562945234340462606) (lf 133605361377491) (lf 16644964544) (lf 4058562945234340462606))) (node (node (lf 43433863553039) (lf 66524816023607) (lf 6376054863) (lf 10469810204)) (node (lf 14698373275) (lf 292768064666468384) (lf 129758144512202) (lf 12885917760)) (node (lf 11745435815) (lf 13758980237) (lf 136905641320629) (lf 11745435815)) (node (lf 62125695688721) (lf 9003002018649834406036) (lf 3293509) (lf 62125695688721))) (node (node (lf 114910844690577) (lf 136901614297241) (lf 827491) (lf 11677491246)) (node (lf 8117414157133615939732) (lf 1745097) (lf 7584211047) (lf 136353267253326)) (node (lf 12416524425) (lf 936862535504150670) (lf 1121530463204868280) (lf 12416524425)) (node (lf 132503030833297) (lf 8120901719) (lf 3309933) (lf 132503030833297))) (node (node (lf 1253527) (lf 103916399648939) (lf 127008828350631) (lf 117659958689846)) (node (lf 35736342732817) (lf 14430101703) (lf 508967238281003056) (lf 136354072559706)) (node (lf 1417261) (lf 114912858316945) (lf 68727329366109) (lf 1417261)) (node (lf 133053390684339) (lf 1117012018828214424) (lf 15369109520) (lf 133053390684339))))) (node (node (node (node (lf 1237129) (lf 12148170901) (lf 4501428942383386017818) (lf 136349106503696)) (node (lf 118209782161559) (lf 103366643826842) (lf 127558852591782) (lf 131953610063926)) (node (lf 4362346521) (lf 14027399367) (lf 16175177905) (lf 16108003440)) (node (lf 11611234445) (lf 132505178546321) (lf 563017030879117372) (lf 11611234445))) (node (node (lf 2885787659) (lf 101717107957911) (lf 121510733455517) (lf 136349643374616)) (node (lf 7969822190145161576596) (lf 106115557073053) (lf 9150666052578913616040) (lf 12483264570)) (node (lf 10773348927599370633250) (lf 119860593524939) (lf 134156727894226) (lf 16107143280)) (node (lf 96768768688294) (lf 1744981) (lf 3350935) (lf 96768768688294))) (node (node (lf 11745239183) (lf 35737953443865) (lf 51682952740896) (lf 133051376877596)) (node (lf 88521223397525) (lf 106115288670369) (lf 1941613) (lf 15704342595)) (node (lf 12282355879) (lf 14832738445) (lf 66527500640313) (lf 12282355879)) (node (lf 62126769446929) (lf 423386749323493398) (lf 3342667) (lf 62126769446929))) (node (node (lf 7674638256168252833928) (lf 136901614182553) (lf 1941733) (lf 15369355310)) (node (lf 10805797007) (lf 125358554317000) (lf 7449960495) (lf 126458199326806)) (node (lf 32438747504683) (lf 5436465229) (lf 8255332459) (lf 32438747504683)) (node (lf 8855301943827363070096) (lf 8120901657) (lf 3219847) (lf 8855301943827363070096)))) (node (node (node (lf 1368207) (lf 16443187381) (lf 120960977617098) (lf 100065759117336)) (node (lf 14429905047) (lf 35738222026781) (lf 66527500754985) (lf 105565599039546)) (node (lf 12953329821) (lf 15638077641) (lf 132506789224625) (lf 1876092)) (node (lf 15906349229) (lf 63227757764691) (lf 909407) (lf 15906349229))) (node (node (lf 5033385995) (lf 101167352037526) (lf 121510666272924) (lf 100066027552796)) (node (lf 1269787) (lf 4362592303) (lf 4501501009324950700074) (lf 119859653066816)) (node (lf 1482925) (lf 5436448843) (lf 133605831098546) (lf 1482925)) (node (lf 1450033) (lf 16443416787) (lf 3326251) (lf 1450033))) (node (node (lf 1695887) (lf 101717107974297) (lf 106993846205060452603936802) (lf 14362001443)) (node (lf 121506572230805) (lf 869298094524989600) (lf 110016382146554406048989228) (lf 117661569302606)) (node (lf 1384489) (lf 61028331806791) (lf 66527433523256) (lf 1384489)) (node (lf 106114751783081) (lf 118761685926086) (lf 3318163) (lf 106114751783081))) (node (node (lf 99516339658901) (lf 1531963) (lf 61029808136231) (lf 133052584837166)) (node (lf 10738679958) (lf 118211393167559) (lf 110620845065368920025317422) (lf 136353804124246)) (node (lf 102816082665643) (lf 5436465169) (lf 8255266875) (lf 102816082665643)) (node (lf 92487031319405306755432466) (lf 119311441666201) (lf 100065222246416) (lf 92487031319405306755432466)))) (node (node (node (lf 1630375) (lf 9002857885867424759956) (lf 1810525) (lf 113259898847256)) (node (lf 119307280507017) (lf 68723839311917) (lf 132506789404873) (lf 119859250413626)) (node (lf 88521223381137) (lf 1663051) (lf 67627817787443) (lf 136354877866086)) (node (lf 4058562945784431853606) (lf 120410953392339) (lf 2040049) (lf 4058562945784431853606))) (node (node (lf 112161729937549) (lf 66524279136309) (lf 778319) (lf 113260167282716)) (node (lf 12550643867) (lf 1581121) (lf 130307900334251) (lf 131954281152576)) (node (lf 1368103) (lf 14027432139) (lf 68727597867093) (lf 1368103)) (node (lf 62125695688745) (lf 16443482325) (lf 3195205) (lf 62125695688745))) (node (node (lf 114910844559501) (lf 136902151184567) (lf 128658297356515) (lf 100067235512366)) (node (lf 103914386137229) (lf 811075) (lf 132507057627309) (lf 128656685744206)) (node (lf 15637749927) (lf 4058707078566841466894) (lf 16712016089) (lf 15637749927)) (node (lf 132504104607919) (lf 1777753) (lf 3342691) (lf 132504104607919))) (node (node (lf 116560313417877) (lf 4501284810151336230938) (lf 495452590436827174) (lf 105565330604086)) (node (lf 1318945) (lf 14430052551) (lf 62129856716849) (lf 128657491050586)) (node (lf 102266259734699) (lf 5436416017) (lf 68727732019293) (lf 102266259734699)) (node (lf 133603213631667) (lf 1117012018962530504) (lf 113259361976336) (lf 133603213631667)))) (node (node (node (lf 13490135177) (lf 279253966913945622) (lf 8389369941) (lf 126454038577176)) (node (lf 119309428072601) (lf 106115557187741) (lf 9150666052579048063176) (lf 128655343566906)) (node (lf 352291) (lf 120410416455883) (lf 549502383035138098) (lf 136355146301546)) (node (lf 97318524510375) (lf 119861130461395) (lf 3162371) (lf 97318524510375))) (node (node (lf 43433863536651) (lf 66524279136297) (lf 6241853521) (lf 15369207836)) (node (lf 119859250954395) (lf 292768064398032928) (lf 129758144512170) (lf 13825065027)) (node (lf 127005338443943) (lf 14832771277) (lf 134706483601589) (lf 127005338443943)) (node (lf 35737416605713) (lf 1761367) (lf 3342661) (lf 35737416605713))) (node (node (lf 6493974569610265067656) (lf 106115288703129) (lf 860261) (lf 113261375242286)) (node (lf 8117414157133615939724) (lf 1876169) (lf 7584211023) (lf 13825441870)) (node (lf 15637881001) (lf 114363102478478) (lf 8389615731) (lf 15637881001)) (node (lf 106114751733905) (lf 5973401625) (lf 3211631) (lf 106114751733905))) (node (node (lf 12282175639) (lf 103916399648923) (lf 127558852821190) (lf 119858981978166)) (node (lf 2214830097) (lf 15503843527) (lf 508967238280806448) (lf 14630748250)) (node (lf 3020251149) (lf 132505178595529) (lf 68727329235005) (lf 3020251149)) (node (lf 1482805) (lf 1794139) (lf 126453501706256) (lf 1482805))))) (node (node (node (node (lf 1368201) (lf 16443154611) (lf 121510733439179) (lf 9664692240)) (node (lf 1499287) (lf 103366643761306) (lf 127008761233574) (lf 133053121708086)) (node (lf 4362346513) (lf 14564270279) (lf 132507057660081) (lf 16242221170)) (node (lf 15906218155) (lf 941365585509941392) (lf 1007727) (lf 15906218155))) (node (node (lf 2885804043) (lf 828762948696850582) (lf 121510733389981) (lf 10201563160)) (node (lf 7969822186296669536392) (lf 864795044384964764) (lf 1925227) (lf 12885450816)) (node (lf 1417385) (lf 128656686547147) (lf 134156727894194) (lf 136355683172466)) (node (lf 96768768688270) (lf 6241820755) (lf 3178789) (lf 96768768688270))) (node (node (lf 13892722831) (lf 66524816023593) (lf 50583441113120) (lf 136349911810076)) (node (lf 121506840682651) (lf 12953526449) (lf 68727060930667) (lf 16107044931)) (node (lf 127005875364007) (lf 15906480269) (lf 66528238960728) (lf 127005875364007)) (node (lf 106114751783085) (lf 423386199232135190) (lf 3162451) (lf 106114751783085))) (node (node (lf 3422740499) (lf 7084382990303170461848) (lf 2007269) (lf 126455514972206)) (node (lf 10805764239) (lf 1630279) (lf 7449927759) (lf 128657222615126)) (node (lf 58827831894059) (lf 62127843434573) (lf 8255332443) (lf 58827831894059)) (node (lf 1466419) (lf 136903762043093) (lf 83572547584016) (lf 1466419)))) (node (node (node (lf 1630351) (lf 12685058197) (lf 120960977617050) (lf 102264782405656)) (node (lf 1253401) (lf 68723839311931) (lf 66528037642313) (lf 12482797626)) (node (lf 10805780625) (lf 15638143177) (lf 16174948529) (lf 128658296356966)) (node (lf 15906218125) (lf 63228026216531) (lf 909375) (lf 15906218125))) (node (node (lf 42333143965709) (lf 100617260679318) (lf 121510263619740) (lf 102265050841116)) (node (lf 50031738724379) (lf 4228341815) (lf 4501501009324950503466) (lf 15369502784)) (node (lf 1876141) (lf 6241755211) (lf 2007157) (lf 1876141)) (node (lf 35737416622125) (lf 14295916693) (lf 3326259) (lf 35737416622125))) (node (node (lf 13892968591) (lf 136901614297269) (lf 106994141352965631956762658) (lf 14630469667)) (node (lf 103914386186381) (lf 581699) (lf 132507057873101) (lf 119860592590926)) (node (lf 7046897705) (lf 4058707078566841499718) (lf 16712114409) (lf 7046897705)) (node (lf 97318524493969) (lf 118761685926038) (lf 3162467) (lf 97318524493969))) (node (node (lf 117108525703317) (lf 67624059232307) (lf 495453140528414790) (lf 136351119769646)) (node (lf 10738679950) (lf 127007486189767) (lf 1974385) (lf 14362312790)) (node (lf 129204361732267) (lf 62127843434513) (lf 8255135803) (lf 129204361732267)) (node (lf 102816619602099) (lf 136903762043033) (lf 102264245534736) (lf 102816619602099)))) (node (node (node (lf 891803995751956616) (lf 1499191) (lf 8389369947) (lf 117657945423896)) (node (lf 101715094446217) (lf 68723839311901) (lf 132506789404841) (lf 12483076154)) (node (lf 106113677893777) (lf 58829979639883) (lf 549502933931933778) (lf 15436054630)) (node (lf 4058562945784431853582) (lf 133605092925651) (lf 2040001) (lf 4058562945784431853582))) (node (node (lf 112161730035853) (lf 35737953558569) (lf 6376087639) (lf 117658213859356)) (node (lf 14698127515) (lf 292768064666533936) (lf 130307900137643) (lf 133053792796736)) (node (lf 56628540203047) (lf 14832738507) (lf 68727597867061) (lf 56628540203047)) (node (lf 35737416622097) (lf 14832803989) (lf 3227973) (lf 35737416622097))) (node (node (lf 97317584773257) (lf 101717107875993) (lf 133056343867619) (lf 102266258800686)) (node (lf 121508719730829) (lf 11953940565911115726914) (lf 1080994217999302828) (lf 131955220676686)) (node (lf 12416589993) (lf 4058707078016750108686) (lf 16712016057) (lf 12416589993)) (node (lf 132503030849681) (lf 5973401685) (lf 3211625) (lf 132503030849681))) (node (node (lf 1237015) (lf 4501284810151336165402) (lf 128108608643271) (lf 12214362166)) (node (lf 35736342732825) (lf 15503794375) (lf 62129722499121) (lf 131956025983066)) (node (lf 128654538801323) (lf 7583965201) (lf 68727732019261) (lf 128654538801323)) (node (lf 102266796671155) (lf 977398781112287384) (lf 117657408552976) (lf 102266796671155)))) (node (node (node (lf 92919001391241) (lf 279253966913847318) (lf 6241820701) (lf 128653061865496)) (node (lf 119309428007049) (lf 103916399665309) (lf 9150666052579048063144) (lf 131953878499386)) (node (lf 417827) (lf 129206509478091) (lf 134706483716307) (lf 15704490090)) (node (lf 97318524510351) (lf 133055269994707) (lf 3187075) (lf 97318524510351))) (node (node (lf 1187983) (lf 66524279136281) (lf 51683221241936) (lf 126454307012636)) (node (lf 1286173) (lf 12953559225) (lf 129758144315562) (lf 14362001475)) (node (lf 12282306727) (lf 15906513101) (lf 1103514964915290292) (lf 12282306727)) (node (lf 62126769446957) (lf 48934106488855) (lf 3162443) (lf 62126769446957))) (node (node (lf 7674566190327676371080) (lf 136901614280857) (lf 893029) (lf 117659421818926)) (node (lf 8117414155484147122316) (lf 1745101) (lf 7584210991) (lf 119861129461846)) (node (lf 15637749897) (lf 114363102445710) (lf 8389615723) (lf 15637749897)) (node (lf 132503030800529) (lf 66526426882073) (lf 3285391) (lf 132503030800529))) (node (node (lf 14429659287) (lf 103916399583387) (lf 127558852821158) (lf 15369420854)) (node (lf 4362346525) (lf 15503909063) (lf 508967238012370992) (lf 15436914790)) (node (lf 7315365933) (lf 114912858284177) (lf 563017031416119388) (lf 7315365933)) (node (lf 3825639475) (lf 4501428942933745877066) (lf 128652524994576) (lf 3825639475))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1962396c39b0799 0x17c2397c1bb038a 0x1cc639785eb0372 0x1374399c435069d) (w 0x1374369473586d6 0xc2c172473789b6 0xd84182835c8e73 0x1cf604183d08e77)) (q (w 0x1cfe38884df0ccd 0x1cfc26d84e90cd5 0x1d060db82bc8e7f 0x18723a1c13708e9) (w 0xf94310474587ca 0xdec1ae47478e46 0x1d1438a47498092 0x1d2e0e282bc8e8b))) (q (q (w 0xf423a6c45308f9 0x1d461af874f8016 0x151a3a9c3ed05c9 0xaac32a47558916) (w 0x92415e4757855a 0x1d6e2b785928eb3 0x1d7638883770bf9 0x164a3afc00d06bd)) (q (w 0x8ec10d476189b6 0x4d423847638556 0x1d9e00583608ecb 0x12923b4c3230819) (w 0xe6c206476b82aa 0x1dbe19a87388edb 0xdfc172477186be 0x5cc0d5477386f6)))) (q (q (q (w 0x6523bbc1450eeb 0x7d41154779826e 0x1df60a2822c8ef7 0xd8c222477f8102) (w 0x1e0e0dc82bc8f03 0x1e1637b84190c85 0x152a3c3c1b90ef1 0xf6c3aa478987b6)) (q (w 0x1e3624485468f17 0x1e3e1bb81030889 0x19ca3c8c2b10cb1 0x1c423c9c2a90556) (w 0x1b7a3cac4d909c2 0xd823cbc4310866 0x57411447718ee2 0x65a3ccc141090a))) (q (q (w 0xaa432b479b82ce 0xf6c222479d855a 0x106408486368f3f 0xf6c1f286df0c2e) (w 0x1e8607a84450886 0x3ca3d1c1490909 0x11e425147a58116 0xa3c15b44798612)) (q (w 0x1ea610685408f4f 0x11ca3d5c1b90329 0x1532239c4e10916 0x8040fb47ad8916) (w 0x1ec616480f08f5f 0x18e431a83230c81 0x1dbe1d4876e8f67 0x4ca3dac14708fd))))) (q (q (q (q (w 0x1fc07847b784ba 0x1eee02880ee8f73 0x1ef632a80510cf1 0x1a923dfc2a90575) (w 0xd623e0c6950ac2 0x9843db47c385f2 0x1d4e1f487528f6f 0x197a3e2c4330d55)) (q (w 0x10c437847c78866 0x19ec11d86ec8f93 0x51c11747cb8d56 0x19ec1ed86888f9b) (w 0x1f460e381328f9f 0x69a3e9c70d0ce2 0x15742c147d580a2 0x1f4c0e686708faf))) (q (q (w 0x1f6637181328fa7 0x4ca3edc5b305ad 0x137435447dd8e1a 0x16942d547df8d6a) (w 0x119c29345a5824a 0x3ca3f0c4610b57 0x10cc34947e38176 0x1f9e15986588fcb)) (q (w 0x1fa6354867500a2 0x1fa415682ab0f79 0x1fa60b984be8f7b 0x12f23f5c05101e5) (w 0x10cc22147ed88a6 0x4f424b84848fdf 0x199c249866a8fe3 0x32e06580748fe7)))) (q (q (q (w 0x6aa3fac1470909 0xa3432447f7828e 0x15742c947f9851e 0x18ac14b86708ff7) (w 0x190414b871e8ffb 0x200627586a88fff 0x33403a48038cb2 0x139c3724805876e)) (q (w 0x81403a48078d9a 0x118423385249013 0xde426a85109017 0x138426d871889ab) (w 0xa640f78282901b 0x204619a8388901f 0x204e1af83610616 0x205638c84e50cd5))) (q (q (w 0x205426f84d90cd1 0x197c1ed866e902b 0x60c0c684be902f 0x119419f84d69033) (w 0xb6c16f83889037 0x207e298854a903b 0xae2410c2fd06bd 0x59c13b4823852e)) (q (w 0x7ac13a48258522 0x20a624584f8904f 0x1fc415c10901d9 0x49c0968268905b) (w 0x20c617d8016905f 0x20ce33e81370de5 0x152a41ac38b0a2d 0x131c2bf483787ca)))))) (q (q (q (q (q (w 0x20ee0f585189073 0xd8241ec33d085d 0x824142483f85f6 0x58c0cd48418402) (w 0x211624485489087 0x1852423c13508e9 0x1aca424c6a90222 0x1f5a425c71d0476)) (q (w 0x1674000484d8522 0xf94223459d8b3e 0x20de11f88368b3f 0xd7a427c4c70b09) (w 0x14c428d48518026 0x215611f821e90a7 0x5e242bc239043d 0xeac21748598302))) (q (q (w 0x21760f3821c90b7 0x87a42fc28b0571 0x8ec3124861826a 0x112c25848638472) (w 0x195411d865890cb 0x21a621a86d890cf 0x1b6a435c4350cf1 0x10d436e486d886a)) (q (w 0x21c605d840e90df 0x21ce21884350d9d 0x160a43ac23f0a95 0xdf417248778846) (w 0x16240f5827890f3 0x4dc0cd487b8b22 0x1f1411c861690fb 0x115e230845690ff)))) (q (q (q (w 0xd82440c04d01e1 0x10cc36648838646 0x10d43cb8323110b 0x222611d82bc910f) (w 0x222e09a81630355 0xae2446c0150351 0x69a447c591051a 0x7ac10d489182e6)) (q (w 0x22560b1887a9127 0x147244bc039032d 0x131427e489983d6 0x22760dd81969137) (w 0x21f2442c4351109 0x69a44fc5910b1a 0x69a450c1830312 0x44430b48a382a2))) (q (q (w 0x229610b87cb047e 0x111a453c37d06bd 0x79c10d444786ee 0x16442c681969153) (w 0x22b614582ba9157 0x1a42457c04d10d5 0x13443948b1886a 0x22d621a86d29167)) (q (w 0x8ec11f84351091 0x178c2e3484990da 0x16fa2d9c5b30b8f 0x1e410e45bf8bc6) (w 0x22e629886dc916f 0x153245dc3230825 0x217c14248bd8912 0x1d2e2c8874a90bf))))) (q (q (q (q (w 0x180245fc0510cb1 0x1532460c66b036e 0x6e446048c387be 0x1341b048c18322) (w 0x1ae2463c6a9118b 0x4407948c9847e 0x3ca466c04d1197 0x10d435448cf8816)) (q (w 0x234e1cd841291a3 0xd8246ac4c709f9 0xa4431848d785f2 0x236e245854891b3) (w 0x4446ec01507a5 0x23861d882e491bf 0xd6a471c05106b9 0xd62472c00d002a))) (q (q (w 0x13435448e785da 0x23ae00a83d091d3 0x792476c01506c1 0x1dbc1e848ef825a) (w 0x23c61e986aa8edf 0x1ab2479c2fb07a5 0x23cc3e248f58862 0x3cc46888f50816)) (q (w 0x23de298851691eb 0x9aa47ac04d11e9 0x23d446848f9824e 0x23d619b840e91a3) (w 0x231e4688435118d 0xd72468c3ab05c9 0x7940d448fb801e 0x10d417d86a891fb)))) (q (q (q (w 0x231e04487c5118e 0xa2247fc13708e1 0x122c27d490183ce 0x1f1646387c49207) (w 0xd82463c4c709f1 0x8442a0490580a2 0x24260fa822e920f 0x662485c48b09fd)) (q (w 0x7d4144490d8376 0x197421d865e921f 0x1b7c05786369223 0x197c21b86609227) (w 0x11562308454922b 0x197248bc4350da9 0xb7c2164919886a 0xddc222442b8856))) (q (q (w 0x24761cd83ce9237 0x149248fc7530e79 0xe642078921876a 0x249614687be9247) (w 0x1102493c32306b1 0x872494c58907ba 0x24ae32a866f10ce 0x14b247ac8f50825)) (q (w 0x11ec22b492d83ea 0x24c62188592925f 0x24ce2b7838f0801 0x24d618683050909) (w 0x164a49bc0bb0509 0x12e414449398eae 0xd4a49dc0bb0826 0x12aa49ec4dd06d6))))))) (q (q (q (q (q (q (w 0x12ae2af84d9098e 0xa0a258c3170961 0x153249fc2070422 0xf4a4a0c48b07ca) (w 0x105c201494385f2 0x228c0d549458ac2 0x23ee47d83589147 0x164a4a3c4eb0b25)) (q (w 0x43c07849498e7e 0x253603d80471297 0x3ba4a7c1f50a4d 0x13442524951816e) (w 0x254e29e85390266 0xf124aac36b09f1 0x2566305895780f2 0x11024adc0770789))) (q (q (w 0x1584338495d8832 0x11fa4b0c59312bf 0xda42224963892e 0x259e1f2844092cb) (w 0x19c44b4c4170881 0x25b61b6844492d7 0x17aa4b7c4150881 0xbac1e2497186da)) (q (w 0x25d620b857e92e7 0x164a4bbc4230881 0x25ee333897989ce 0x19c24bec4170ce1) (w 0x8b24bfc52f12ea 0x25fa4c0c13f04ae 0x16f416b497f92be 0x260e2b185928b7b)))) (q (q (q (w 0x6405049858ce2 0x135c0a18962930f 0x5423f49898266 0x254c4c6c47d1317) (w 0x149429e8989024e 0x12824a9c2df08a6 0x19aa4c4c4d7024e 0x122c237498f8eaa)) (q (w 0x264e335873f1323 0x4a42ad85950941 0x25d24cac1f70f5e 0x19c42b0852f098a) (w 0x264e4c98666932f 0xa3c4ccc1050571 0x26762cc86589337 0x10fa4cfc3630885))) (q (q (w 0x1cfc41449a1882e 0x2552414c6670cd6 0x24e24d1c4e70916 0x164a4d2c99d0872) (w 0x1e742c949a78ac2 0x26ae2cb89a98cb2 0x15bc21c866709ce 0x1d5c4b049ad8cae)) (q (w 0x10e427385990cb2 0x258626289a30cd6 0x25840fa85991351 0x268c33586710ac2) (w 0x10e4273897f0a52 0x112423749a9898a 0x263e4c78666935f 0x26c607680f50881))))) (q (q (q (q (w 0x9d24d9c9a30cb9 0x3c24dac291015e 0x105c22089b781ea 0x26e604683d3001e) (w 0x26ee1e68013079d 0xb9c32e89a51325 0x26e404483d311e6 0x11241f3866f0ac2)) (q (w 0x10c44dd83b30a4a 0x11024d2c9bb07aa 0x165c32c49b9820a 0xfc430589b9137b) (w 0x239408c8388937f 0x166c129822d059a 0x4cc268818b031a 0xfe4472c0811302))) (q (q (w 0x26fe16f8665137e 0x182c4e0c25b0ab5 0x196409389b90942 0x19942ca859709ae) (w 0x89402687b09387 0x2f24e2c0f5059a 0x271e07880f3021a 0x62c0c689c512d5)) (q (w 0x26e432c859909ae 0x26fc4e188e50c16 0x245420b82df0cca 0x26b433748e58cc2) (w 0x199c472865d1352 0x265c29481f503e2 0x10fa472c661134a 0x265e47d896b86c6)))) (q (q (q (w 0x26a62cb89390cb1 0x265c32e89610cde 0x24544728561082e 0x23963338661134a) (w 0x26224b0c5611351 0x258412d855b0a02 0x205c1ee85390c16 0x269432f82df0cca)) (q (w 0x269448a88e507aa 0xbec3b345018cc2 0x165440b476791e6 0xd8c3b389a111cb) (w 0x1cfc273865d11f6 0x198433385010b1a 0x25864d1866e8a03 0x11ba4c4c9910cdd))) (q (q (w 0xe24021836105ce 0x19c24d2c48b11f6 0x14bc4ba45018a02 0x25fc29249758ac2) (w 0x131433085010966 0x26b607f84408a03 0x18ac2cb89bf8cb2 0x19ac4d289b29387)) (q (w 0x26942cc89be934b 0x2696219862b098a 0x269427389970cb9 0x10cc33389c30cde) (w 0x96c05d8994934b 0x135c09384a10ab6 0xf7430586650b2a 0x197c22489a5102e)))))) (q (q (q (q (q (w 0xed44dd85250a52 0x103420a84250762 0x265628082df0826 0x7da4d2c9830cad) (w 0x1e744c249b38176 0x19644d981f50cae 0x19bc40b898f0b32 0x14f433384e70a72)) (q (w 0xecc4dd89110a5e 0x149429689230cba 0x14044ca84b30646 0x14f61ef88748a03) (w 0x3ca4c2c07b1361 0x44c078498f8026 0x26c61b184f8932b 0x5d24dfc41b0805))) (q (q (w 0xa0c32b49c38502 0x10544c28958938b 0x256632a80bb081e 0x140633289530a01) (w 0x14944a9c52f0afd 0x1d5c4de49858ce2 0x26a639f89a89393 0x26224e5c0470bd5)) (q (w 0x19ac1ac82e71352 0x25824c4c6670e7e 0x19ac4c4865d1352 0x4c11649618cce) (w 0x19ba4e6c0151313 0x23ec32e89a31356 0x199c335896103ea 0x112421885610e7e)))) (q (q (q (w 0x25844a9852892c3 0xcfc19c84c5130a 0x19c420b8561099e 0x254e332850105ca) (w 0x10fa27ec36b09f9 0x44115496187aa 0x19824d5c229130b 0xd0c19c8953081a)) (q (w 0x254e332850105ca 0x15044e7c49b1319 0x149429682070266 0xb94269895308a6) (w 0x9ca280c6650a02 0x19644a9c2a9051e 0x130c32b859702c6 0x14040f3852303ea))) (q (q (w 0xa2c14789c493a3 0x25d429384b50b0a 0x26a44e885970cb2 0x13143388561082e) (w 0x255432e44b58862 0x26c447d497591f6 0x19bc24589550cba 0x1314335873f096a)) (q (w 0x10c44b544b58cce 0x36c31549b1882e 0x3d414580ad0182 0x36e17583c08183) (w 0x205c4d888fb0cba 0xb941cb865f0b2a 0x199425a84cf0ce2 0x10c433385010716))))) (q (q (q (q (w 0x27160fa879c896b 0xffa4e8c43107fd 0xc543388561082e 0x14041c58431096a) (w 0x274e21983c0896b 0x1d405380811351 0x9940ba801b0172 0x147c29d84c30266)) (q (w 0xf541a184110866 0xbac4e983dd0c16 0xce426988fb0cba 0xe64172833f099e) (w 0x197c1c586670cca 0x140425a86610736 0x196421989389353 0x24e632f873f0b2e))) (q (q (w 0xe6417284cf0736 0x199428084b50cc2 0x182c1ea89a91382 0x274c27c848907ba) (w 0x19741b582eb0716 0x1cfc19c833f11f6 0xe6417284cf0cd6 0x19841cd865f0cca)) (q (w 0x13143338501096a 0x270605d86569353 0x10444d489d58ac6 0xb9433883430672) (w 0x140425a86610732 0x122c4ba49a98cca 0x19ac39f89a90cde 0xb9419c84cf067e)))) (q (q (q (w 0x199425a86610732 0x12d63338501098a 0x7d404588eb045d 0x26a618a83fe92eb) (w 0x8a24ebc1570459 0x205c22049d984a2 0x27761b5843e93b7 0xffc0c383150985)) (q (w 0x8ba4efc2df09ae 0x134c09949e18026 0x278e1d6853b05ca 0x11fa4f2c1750985) (w 0x273c4f149e78282 0x12d422985010cca 0x122417f847c93c7 0x197426e836b09f2))) (q (q (w 0xe7419c833f0f86 0x114c262866505ca 0x105c4ef8501096a 0x19941fe84310ac2) (w 0x12d422985010716 0x270c20849df8cd6 0xce41a184d30986 0x270e229839905ca)) (q (w 0x278c4ef85270cc2 0x140433884b508a6 0x16dc16b49df8cca 0x49c252898c8b6f) (w 0x27a617e847c93c7 0x121a4f5c4891319 0x1dac24349ed85fa 0xe74280476b88fa)))))))) (q (q (q (q (q (q (q (w 0x114c3b582ff07fa 0x27be4ef84b50cca 0x27bc16f89e309ad 0x277c25a866508a6) (w 0x4a4252898a93c7 0xe644e185270a82 0x277c3b589e30cc2 0x12d422985010cca)) (q (w 0x270e3af84869317 0x27924efc45305fa 0x125c09981f3064a 0x26c24f1c453131a) (w 0x278c33889df102e 0xeb433085270b2a 0x133c1728399072e 0x1404332898b09a2))) (q (q (w 0x274225ac4b508a6 0x1002280c561082e 0x25844dd498b815a 0x10c44d0496186d6) (w 0xc7c3b349a186d6 0x277e08389bc9363 0x19724f1c431134d 0x26ec1ea866b1342)) (q (w 0x199417289b10ce2 0x270615789c09343 0x1d9c32e891912c1 0x1984190840d082a) (w 0x19ac33282e51342 0x26862a9822a92c3 0x10fa4f2c11101e1 0x24e24f7c36b0866)))) (q (q (q (w 0x6402f49398ac2 0x27564ea859293e3 0x24e433088f51382 0x1cfc33282e50866) (w 0x23ea49cc6550cbe 0x258449c49c1863e 0x41c3f749398ce2 0xdec2cb85eb0cb2)) (q (w 0x197c18f88fb06c6 0x27d60aa84a093e7 0x7d44fbc79d1379 0x182c12d807d0456) (w 0x19742c989ef07ba 0x10cc335873f13e6 0x27ce2b084170cbe 0xb9447a80bb13ed))) (q (q (w 0x10cc39f89d50cca 0x199417288f50cbe 0x199417289f30cc2 0x24e6338893912c2) (w 0x258633289b105c9 0x10324d8c5bb05ad 0x105420b86610642 0x24644dd83d513ba)) (q (w 0x199417289610cba 0x81c2a049618cd6 0x265a4eac5250a5a 0x105c4ee865d063e) (w 0xb9432f8437102e 0x258433289390cd6 0x244440b89dc932f 0x105419e88fb0cba))))) (q (q (q (q (w 0x265c3308321081a 0x19ac33282e512c2 0x26aa49cc6711272 0x25860fa85290f52) (w 0x272a4cbc5951271 0xde447d49cb820e 0x24e433282e5063e 0x27de01f80f093e7)) (q (w 0x41c2f589f98112 0x139c49849fb81ea 0x1d5c4b0879c9263 0x19742cc86591262) (w 0x199c2b0893913e6 0x25863388665132e 0x11024cbc4170885 0x10544dd89f387aa))) (q (q (w 0x1034213862b01fe 0x198419085990cb2 0x24e433282e512c2 0xb9419087671232) (w 0x27f64b086610cca 0x276a2d9c5b305ad 0x3fc4fe88fb1222 0xcf42cc862b0cb2)) (q (w 0xc842068415084e 0x24e44b086610b2a 0x26ea488c66505ca 0x277c221493987ce) (w 0x27164e289c892c3 0x1cfc32c85610b26 0x24542ca85970ce2 0x14e4294893907fa)))) (q (q (q (w 0xa044d249159222 0x1cd24d2c4bf0826 0xc8c32e89c985d6 0x19c44d289df862a) (w 0x10cc29c8529138a 0x1cfc32c89390cbe 0x19842ca85970cd6 0x244433384b5122a)) (q (w 0x15bc0578402922b 0x271620b89ee9273 0x2522265c4cb09f1 0x205c4e249ef8ac2) (w 0xabc32b49fd8cbe 0x1e740fa875693ff 0x166432c89311403 0x158433389fd0cd6))) (q (q (w 0x3b400580ee9263 0xe22501c0b513fb 0x281647d8361008e 0x134503c08701e1) (w 0x195c15786551413 0xb7c216810d1406 0x2d40fb4a0b8cba 0x3c40778071010e)) (q (w 0xd7c1c48113129a 0x8144c982e7009a 0x27bc2cd8a0b0776 0x19741fe891105be) (w 0x14a429284491262 0x23ea038c9150cde 0x58c1394a0b86c6 0x1ec4404a0d897e)))))) (q (q (q (q (q (w 0x182c508c109141f 0x3c406380f29427 0x284a50ac087009a 0x285432a8867116e) (w 0x19740f3865f085a 0x25a2216c6591402 0x22de32c862b01fe 0x182c509c10512d1)) (q (w 0x10b41dd88b700de 0x205c03885990cb2 0x19bc48882df1262 0x19c429483fd122a) (w 0xeee19284ba80e3 0x176c266817f0b05 0xd9416b85bb0b9a 0x19744e2843f06d2))) (q (q (w 0x158425386630cb6 0x3042c1442d882e 0x105c2b08441128a 0x10fc18a8a0a8183) (w 0x25fc21684170182 0xee41da8671102e 0x24441d280710a5e 0x204a038c65f122a)) (q (w 0x264c4a682e7009a 0x19bc498865d07f2 0x17ac08389688183 0x3042cc8659129a) (w 0xf54498865d07f2 0x149429484490ce2 0x245448880710766 0x306045875680e3)))) (q (q (q (w 0xb9c1dcc08907a5 0x19621fcc66f1326 0x182c1fc85991426 0x11244dd83d50ea6) (w 0x244416f86650a4a 0x26ea216c071122a 0x244421685bb8766 0x1d52038c67100e2)) (q (w 0x10b64ee89a30af6 0xc8c4c982e71409 0x199c16f842d0cba 0x198440b85250892) (w 0x2454488866f00e2 0x2562216c6710cd6 0x164c2b1865703ea 0x15ee33084e705d6))) (q (q (w 0x161c1408a0d0cad 0x12fc4d284130ffa 0x19743b48323084a 0x19c432c8a010af6) (w 0x79c40b842d0b32 0x245448884b50a52 0x197c03886610cce 0x22de05d879c885b)) (q (w 0x14b42b1893b0cad 0x139c338857b0b26 0x166432c88b70cce 0x1cd433580710cc2) (w 0xc5432e82eb102e 0xed4206840f0ed2 0x199c48a8911085a 0x10b632f80710cc2))))) (q (q (q (q (w 0x1124216891507f1 0xc8c3b343f98a4a 0x7cc0fa89b28af7 0x103c2c985630cae) (w 0x19744dd84e70762 0x196450086710cce 0x24c61d889ba922b 0xfe42cc89150ed2)) (q (w 0x1c4330842d0a52 0x244421685bb1222 0x10c42bd866080e3 0x1c603889190f8e) (w 0x5d21fcc9df0825 0x1e32216c27b0306 0x26ec337898d102e 0x149429c83b30a5e))) (q (q (w 0x244617c83cc8b77 0x16ee03884530b75 0x19943b582e70e69 0x263248ac65d0cd6) (w 0x245629289150a9e 0xc7c48a859513a9 0xc5433285bb05ca 0x12d403884530976)) (q (w 0x16ee12482b880e3 0xd5248ac015045d 0x8e415e493b85ce 0x14fe233853e92b3) (w 0x1ea223cc46308f1 0x119c2a047a988ce 0x127e231849e8a83 0x128224ec4630939)))) (q (q (q (w 0x118c25244a188c6 0x135e23284d6894b 0x241a251c4630945 0x4740b44907876a) (w 0x117622e849082d3 0xc6218dc2d10635 0x4740b5431985a2 0x47e08f81ec823b)) (q (w 0xe4a0b5c45f0999 0xb4c1c841ed85a6 0xe4e090844e8723 0x1142226c1210899) (w 0x2044c041218242 0x11462188944889f 0x1bb222fc2a90f4d 0x158c4124491914a))) (q (q (w 0x1e863cb87a0899b 0xffa3d3c4330789 0x10d422248258ac2 0x25162188968914b) (w 0x10024bfc4db09f1 0xf744ab49818862 0x266e154899a92af 0x22d0c5a10001)) (q (w 0x169c09240018b46 0x4962d481248b47 0xb5a2d3c5b505ad 0x177427642d78b72) (w 0x16a62f185ce89db 0x169a2dac5e50b81 0x17842e845a78bca 0x16de2f085b68b73))))))) (q (q (q (q (q (q (w 0x168216bc5df05ad 0x17344d845a18b9a 0x16b62d885ac8b83 0x22d7c5b10b5d) (w 0xb541c940018b62 0x113616a844c8727 0xe4a090c2d50241 0x116c226439388b6)) (q (w 0x48622d8120889b 0x11e222cc46108b1 0x119c483445b82aa 0x133615884cc88f3) (w 0x24ca2d8c4351279 0xb9c1ac45cd886e 0x174627085928b9f 0x164a2eec00d045d))) (q (q (w 0x60c0bb45df8ad6 0x12ba2f0c289050a 0xa3c3df427184e2 0x178e03c83c2895f) (w 0x14aa2f2c31d11f5 0xeac490452b8716 0x149c1d6852c920f 0x24ce18b84aa9243)) (q (w 0x164a49ec4e30bbd 0x138c2c949a3902a 0x26c61948358934b 0x26ce33484ab0cd5) (w 0x177e40a85df0cd1 0xd824e2c2950b49 0x4c07849df85fa 0x282e4d28668940b)))) (q (q (q (w 0x1292506c14b0459 0xe2c2944a1382ba 0x285e2af8592942b 0xf4a50cc55f1345) (w 0x28760448a1b85fe 0x209250fc4490a2d 0x2bc2004a21862e 0x289626e84f89447)) (q (w 0x3b2513c4c509f1 0x61c26b4a29810e 0x12ec516c4c31457 0x28c626e8592945f) (w 0x199a519c5670b25 0x17042ed40db81b6 0xc8c20845db82d6 0x28de2988754946b))) (q (q (w 0x164a51cc38b0781 0x28c43354a3b89b2 0x28fe20588fa947b 0x3c2520c5690b25) (w 0x106c4264a438112 0x28be1918a2e909b 0x28c2522c28d0575 0x3c1e94a478ace)) (q (w 0x292e33281329493 0x1492526c9a90975 0x27743354a4f88aa 0xffc1a5843e94a3) (w 0x53c22e434b8b26 0x11761c7834a829f 0x1472529c07f079d 0xe2c1ff4a558892))))) (q (q (q (q (w 0x114c1c58a4c94af 0xe841e64a4d80e2 0x1f5c0bf816a94b3 0x125423e416b8afe) (w 0x3d4221417f85e6 0x16dc2ec816a94b7 0x196c331836502d7 0x27ec298844309c6)) (q (w 0xf842cc86590ce2 0x19ac337881707c6 0x11022ecca33148e 0x29762cc865913f6) (w 0x19ac2ec845d0cbe 0x5fa22ec97d148e 0xbfc39e45d988a6 0x164c27386670e7b))) (q (q (w 0x291e1ea83e50c16 0x196252fc66f102e 0x2752530c59913f6 0xb6c4bd8a6388a6) (w 0x11743368665096a 0x282c52f834b0716 0x25e4229866694cb 0xd2403882d90776)) (q (w 0xd2c1c5866d07fa 0x297c22e8a651416 0x117622984ba8697 0xf423dfc1ad0f7d) (w 0xbcc2424a5f810a 0x299e07a844494cb 0xd3a1a5c97d0695 0x2197c331065e)))) (q (q (q (w 0x61aa834f0052 0xf041e2806903d9 0x7b400085ca8663 0x61e083c500d2) (w 0x7b625a84950e99 0xb6c1738a3913a9 0x197c33284b503da 0x138c3348453102e)) (q (w 0xda42d983308b97 0xc0c16b45b3869a 0xcc41c585c900e2 0x19b432d86630782) (w 0xb941cc807085af 0xbdc3a643318cca 0x11741908331092a 0x172627186690b96))) (q (q (w 0x175c2a3814f0a95 0x205c222414f8b4e 0xf1403b8a0c8b97 0xf14174814e878b) (w 0x198c2a5823110ce 0x3ba174c6670cb6 0x166417443c5807e 0x108427788170cbe)) (q (w 0x19c4337866d0a62 0x199c2c986610b92 0x19c2174c34b12f2 0xba651e82e9083a) (w 0x146428b806b0721 0xe46298814e80d7 0x17261cd85d900e1 0x175e26783210975)))))) (q (q (q (q (q (w 0x176617f88df0909 0xc84433c0b70821 0x12242ec839505ca 0x18ac1c883030a8e) (w 0x199421184210a62 0x19b420a865b0cc6 0x19ac27186690b92 0x1984273866709ba)) (q (w 0xd2c3378671083a 0xa418d430385d2 0x164a014c355069e 0x23450d43038606) (w 0xc0c52382e88637 0xe6c4dd42e98cde 0xe441c683c08607 0x139c1a6836906ca))) (q (q (w 0x196c3318671087e 0x28c432f85930cde 0x139c0a7434f85d2 0x298a0a7c36506d2) (w 0xd340a783a51472 0x53c29a85b2829f 0x196c331866506ca 0x19a4338865f0cde)) (q (w 0xd3c3368a3109c6 0x53e1a584e70cce 0x11741a6c3210661 0x7b63a681ed092a) (w 0x164c174814f087d 0x298c16d8070829f 0x2974528434f8cca 0xf320a7c14f05d2)))) (q (q (q (w 0x1c4179874d061e 0xda61ea89ba86cb 0xcac1728a1f02fd 0xda41c5839502d6) (w 0x196c3318665094e 0x13bc33083e107c6 0x25ec3368a0b0a62 0x205c1ea82e90606)) (q (w 0x19bc0a7834b0cc2 0x19c20a7ca3d0ce2 0x53c336816b8aba 0x117417b84b482ff) (w 0xc8417b833085d3 0x135a0f6c1ed05d2 0x130c25a818705b2 0x232a174c45308ba))) (q (q (w 0xcc417b8487001a 0xd3c17483210816 0x7b60bf81ed08a6 0x52c195c2f7090d) (w 0x8b417b8a128697 0x21c1b4c48708fe 0xdac222438d8296 0x14d645e84848723)) (q (w 0x19c22d9c2310571 0x53c0f686690abe 0x17262b1867083db 0x17660a788710cae) (w 0xa1245ec7a91355 0x14a421784790172 0x1c40fa82d905b6 0x157c2b186690cae))))) (q (q (q (q (w 0x256c07644798ce2 0x42c4b888a49197 0x199c17588cb01ea 0x2e432f881703da) (w 0x1c416c82db085e 0x17640bf855f0cd2 0x53c33885630cae 0x7b433382eb1472)) (q (w 0x19820f6c8170cbe 0x53c0f685d992be 0x117419b83ba83db 0xbfc1e848cb88a6) (w 0xa1c10181f892b7 0xc1c1dc495f8512 0xee62b6866900e2 0xee432b839b10e1))) (q (q (w 0x53c0bf839b0606 0x240449543b983da 0xbd41e980770b32 0x10bc05c88d30972) (w 0x1c416c82db13aa 0x19c423c855f0cd2 0x2502480c39b0cca 0xfb4305892b847e)) (q (w 0x11244c982e7079a 0xd9416d866713aa 0x157c32a866900e2 0x19bc332867108f2) (w 0x5fc480866b0736 0x53c1dc85c90cae 0x7cc293417f83da 0x53c0bf85d883db)))) (q (q (q (w 0xd3c18a8a56829f 0x1d34333417f85d2 0x12ec0b884d6869f 0xd9c26543658986) (w 0xee64d3866086cf 0x8a21f6c3270821 0xc5c1a9447983ea 0x172621184428997)) (q (w 0x176651e8595029d 0x109e213842505c9 0x28aa480c0b713f9 0x25c625d84c30686) (w 0xf544c9c08912b5 0x286e04483d09427 0x1f6a50fc36b0885 0xf422dfc0290b7e))) (q (q (w 0x42c1e24a2b85ea 0x8040fd4a3d816e 0x52c523c22f045a 0x16543354a51810e) (w 0xf4401c893a94bb 0x5ac2ec493b81e6 0x133c25d416b8cda 0xfac1f382e494c7)) (q (w 0x130c269817494d3 0x126423e4a6b8976 0xfcc1f882e494db 0xec419e873894df) (w 0x29c61cf840c8e73 0x1fce27384dd0fe5 0x114c4c64a738b26 0x26864d0852694eb))))))))) (q (q (q (q (q (q (q (q (w 0x293624c84b51499 0x29de03883090799 0x29da53cc1710505 0xd341744a778736) (w 0x131c512434d8932 0xce42064a2586d6 0x2045064a7b8686 0x104418a84aa94fb)) (q (w 0x2a060a5822894ff 0xa12541c33d05c9 0x29cc0a74a8583ea 0x29d44bd4a738ac2) (w 0x15845398a0b02d6 0x19a42af89a492f7 0xe6c1f580711417 0x5ac4bd8661029e))) (q (q (w 0xc8422e80da94e7 0x1c425a83310716 0x285c33440db8cc2 0xc3c3f980db096b) (w 0x5ac4bd83d5029e 0xfe206dca730cbe 0x158c32b8a390176 0x25ec33083d512f2)) (q (w 0x36c53a866705d6 0x36e539865f02d6 0xfe629d81f30a51 0x282c0a780db14b9) (w 0x137452e40db8ce2 0x25ee4bd86708fe7 0xd3e17382eb069d 0xb5c2e183d90b6d)))) (q (q (q (w 0x198c253834f0052 0xb5a014c5130cb6 0x144c1a78029087a 0xf5c1b385be8053) (w 0x199c17589dd07b2 0x198c277836b069a 0x12243f986710cb6 0x19a43308a770cbe)) (q (w 0xb5c2ba84f885af 0x12242ca866b06d6 0xb5e338855f0fe6 0x3fc31580b901dd) (w 0xe4221834d81ea 0x165c32c836b06aa 0xc0c32f87f3069e 0x157c33485630cae))) (q (q (w 0x176416b86610ce2 0x53c0b580db12f6 0xa21a7c14f14ba 0x197c210841d0fe6) (w 0x19a4330834f0606 0x176416b86710abe 0x5ac0a780db12f6 0x36e1ce85248053)) (q (w 0xaf20a7c1f51355 0x16a42d1416b81ea 0xc542e742d78242 0xd9e08580ee869f) (w 0xd3c1ff443d808e 0x13e61ea834f8782 0x28bc4b882df14e1 0x173e17c847c8b7f))))) (q (q (q (q (w 0x40c2f580471485 0x11c07745d981ea 0x25ee1c783c08fe7 0x1da2505c1030c15) (w 0x17642204a398752 0x25ac27c45d98c16 0xf544fd894489f3 0xe3c27c4a5d8cb2)) (q (w 0xa432e8a5d0cbe 0x13e6336855d07aa 0x41c3158a3d0bd5 0x13e4330844101fe) (w 0xf542cb86710cb2 0x29760c3817489f3 0x121a3a8c2fb0ea1 0x145a539c3d10022))) (q (q (w 0x11341b985b70a66 0x170c2da85b909da 0x1004196802d0632 0x159c32d866307fe) (w 0xcb61ee85e2805b 0x110a1b9c04306b9 0x16d61bb853381fa 0x27ec2dbc99f0ea1)) (q (w 0x13e42dcc0290cba 0x20822e1c5970cb2 0xb422145e39396 0xa432e835d1396) (w 0x19c425387fb071e 0x15742cb86591352 0x268c234838f0ce2 0xb6338855d0b2a)))) (q (q (q (w 0x110c4fdc9cb13bd 0x19c42ae89a90cba 0xa40168363071e 0x1fea016c5970cb2) (w 0x170c32f802d0e7e 0x19b433885950cc2 0x165c2dc8658805b 0x16fe19185be8b73)) (q (w 0xdce1bb83730bd5 0x197419189fb0886 0x19642ca866b0052 0x272c1a645c38b2e) (w 0x27ec4cf85c2869b 0x268c19185bf08ae 0x19642ae802d0b72 0x19742ca85970ce2))) (q (q (w 0xb627c866d0052 0x13e60098009014d 0x17622dcc4270821 0x1f0c18f85c38ea6) (w 0xf54014865d0cca 0xd3e1c7834e8bb3 0x29624d4c73f1465 0x28e24fdc2db05da)) (q (w 0x17643a84a398762 0x182a2ecc0290cba 0xf541f283d10106 0x17641b1843f14b3) (w 0x19bc014865d05f2 0x19844d485d9805a 0xc7c53149a98cda 0x11041ea85b694c7)))))) (q (q (q (q (q (w 0xa432e89a914c2 0x26a619188fa8b6f 0x140c1b184c51051 0x176422b84bb1352) (w 0xb433785b70646 0xd3a281c0290cba 0xd3e014865d0ace 0xa432e8373087d)) (q (w 0x1da451f84108b6f 0x272c22045d98646 0x16dc33585990cb2 0xd3c330832306ba) (w 0x197c014865d0cda 0xb4281881712d6 0x19a42b289a2869f 0x16de29887d68a07))) (q (q (w 0x1daa3ebc2f91385 0x1f5c414c509061a 0x1f5e33282f90b9e 0x166432c85e30881) (w 0x25ac014865d0a06 0xa432e87d7102e 0x19b41a78459005a 0x2241c583d2805b)) (q (w 0x140e1ac831507fe 0xb43ebc5d10ccd 0x19b41a786690aca 0x6fc0e185a4805b) (w 0x10fc278857e8387 0xbb4038434f8a62 0x178e2f1865889e3 0xbf44e1c04306bd)))) (q (q (q (w 0xddc2f58949147f 0x197421f83630cd6 0xd344de4a618052 0x158c2b086570cc2) (w 0xa432e844114c2 0x134079434d8ce2 0x298617d83d0937b 0x19ba50cca190cd1)) (q (w 0xcdc470434d869a 0x19c42b0817e94ef 0xc8c174417f8bbe 0x5fc3308a1905d3) (w 0x19c42a180290cba 0x15ea0bfc02d069a 0xd8c1b9434d8736 0xa432e8323087e))) (q (q (w 0x27bc25a86610cd6 0x5fe338817f0e7e 0x1dac186830f0ea1 0xbe433284530e9a) (w 0x19a4174866086e7 0x15ee338855f0ac2 0x19c417489e30cc1 0xa432e857b1346)) (q (w 0xbf4526874c93df 0x27bc40a82e90cc2 0x19bc014865d0af6 0x27be29c85248af7) (w 0xee21e6c4f10799 0xa432e865f069a 0xd7a1a6c671005a 0xdfe021837f05e2))))) (q (q (q (q (w 0xdfc1ae837b0661 0x25821bdc3230086 0x19841bd85eb06ee 0x19bc33589490ac2) (w 0x197401686710af6 0x15ec39f84b50052 0x177a1bdc02d0ce2 0xbe4396866106e6)) (q (w 0x19741ea8543102e 0xf6c1a643738052 0x5fc1bd83730e7e 0x1cfc33884b5005a) (w 0xdec016817f06e6 0x1c41e4835882ff 0xea4038434d863e 0xdce1bc887880e3))) (q (q (w 0x199417283790ea1 0x239a1bdc3cd072e 0x157c2e8437f86fa 0xc5441243b98cd2) (w 0x5fc2ca866e879b 0x198452b8942896b 0x1f0c18a831d0106 0xe6c281866089e3)) (q (w 0x13c422a89d50792 0xd341fd86690abe 0xb433282d905be 0x12d42a180290cba) (w 0x197433285c30ce2 0xf544b583d50052 0xb6416f83f4869b 0x140e2cc85e289e3)))) (q (q (q (w 0x2672038c07107e9 0x15ee183835f1396 0x1c41d983a9149d 0x27cc281857b07ea) (w 0x5fc01680290cba 0x25ac1a684b50a86 0xe5c1b9407187aa 0xd3633289110ea2)) (q (w 0xee41bd837d0ea1 0xa432e834d0cce 0x80c0fb434d8ce2 0x182c4a685ea86f7) (w 0x166432c8105020e 0x205c014865d0882 0xb4038834d0a86 0x2342016c4b502fe))) (q (q (w 0x79c28e4071866e 0xd360f3852682ff 0x173a1fac8150ff5 0xbe452c44b58926) (w 0x10543c085d88a07 0xb420b86610af7 0x19b41fa80290cba 0x115c5358a2e8b87)) (q (w 0xbec1b0800b12b6 0xfd419184110172 0x18ac20a85c307aa 0x19c420b86610846) (w 0x19b4014865d005a 0x207402189de87eb 0xc8c2df8a7108ae 0x19741fa89a30bb2))))))) (q (q (q (q (q (q (w 0x105c33084150052 0x19c4336855d005a 0x19742bd802c87eb 0xe54472857b8052) (w 0x1da41bc837d05ca 0x198420a86650bb2 0xa432e802d082e 0x19bc29885468b7f)) (q (w 0x1f5c2e784b50912 0x197c33486710aba 0x19ba2e1c0290cba 0x170c3eb84b50a06) (w 0x1574014865d0cbe 0x27a225ac6690ce2 0xa432e85470912 0x11642ca866f0a62))) (q (q (w 0x19b41fa86710b7e 0x16fc334855d0fae 0x239433683f50ce2 0x16fc22c84b5077a) (w 0xfd6338866d07ea 0x10541cd80b7081d 0x19841fa84230c56 0x12d60168671082e)) (q (w 0x1212281c14b13d9 0x170e0a585bf85fa 0xdf424a875f0909 0xc741cc82e505fa) (w 0x17463328411081e 0x177e17e804d06bd 0x1e0401485e38cba 0x199c2bd83b88f03)))) (q (q (q (w 0x19c420b86610f02 0xc8c4d9457b805a 0x19c420885d1062a 0x268a2e8c0290cba) (w 0x1654014865d05d2 0x174405c86570ac6 0x18ac28984690726 0x19c420b86610846)) (q (w 0xee2174c02d082a 0x197433884110646 0xdf419843b98052 0x138433485d906f2) (w 0x2e432b89830e7e 0x16a417486670772 0x15ec40b83d90fb6 0x18ac1fa84b50cbe))) (q (q (w 0x108c20e84210cc2 0x196c3318671082e 0xb420a80290cba 0xcc61d483a085d3) (w 0xee623e830f0ed5 0xb921fac2ef14d9 0x246c2f544b5867e 0x174619188668af7)) (q (w 0x1342ecc0f512a1 0x1984211862b05d2 0x19740168671082e 0xe3c1e140298052) (w 0xba62988874805b 0x100a176c2ed0e59 0x10642014663862a 0x1f5e1bb85c88f03))))) (q (q (q (q (w 0x15ea433c9770c55 0x15ee43380f5022e 0x246a433c07d01e1 0x161243cc07d1416) (w 0x3f448d48d18846 0x239e224847091cb 0x12b24a6c04701e1 0x564252496182c6)) (q (w 0xcec01a496b861e 0x268e1bb8442933b 0x1daa4d9c3dd0cbd 0x52422a49cb88a6) (w 0x19ea4f4c1730352 0x27ce21980f30112 0x1102505c08901e5 0x1f3c2224a198866))) (q (q (w 0x1a2a526c67b0866 0x42c3168a4f8846 0x1a2a52bc36d0bda 0x15ac3414a59882e) (w 0x25be4b7841094db 0x3c24b4c9690d15 0x183401f8a8780f6 0x3d408381050bda)) (q (w 0x19cc05d867c9513 0x19d2545c5630ac2 0x6ec0db86850b32 0x29362cb8a4c951b) (w 0x105420b84110cf9 0x3d41a98443062a 0x164a547c4eb01da 0x2d43164a918876)))) (q (q (q (w 0x2a3c5458a909527 0x3b2547c4eb0876 0x293407a80fd1526 0xab415886750ce6) (w 0x2a44547868a9523 0x19e432a85ed06da 0x2c026804b007e 0x19ca547c3bd0072)) (q (w 0x2a4e3168a91924a 0x2a5608589770c59 0x2a261b68a890889 0x19e254bc04b0ca9) (w 0x2a6654b84eb009a 0x183254dc2490d11 0x299c0764a9d80fe 0x2c1e883d5115e))) (q (q (w 0xdb40078a8f0cf6 0xfc2f6804d0cf2 0x2a341b6890a94cf 0x166434285970d12) (w 0xf441ea8a890cea 0x17b4007867b0016 0x22bc0268679007e 0x28254cca8f1532)) (q (w 0x4a413082cd0196 0x25ac18783fb094a 0x166454c8681090a 0x39454486750b2e) (w 0x17b41ea83a914ce 0x3c1e983d10cf2 0x13401f800d0006 0x2a3c33d88af0016)))))) (q (q (q (q (q (w 0x22be0b982888197 0x1722065c0cb152d 0x18b406580f101ea 0xf944a24a678d16) (w 0x165434586891513 0x1a2a547c1c50d0a 0x19cc3068a8f095e 0x2d408486750cfa)) (q (w 0x3d4533810d016e 0x19f2533c0cb01e2 0x6a2547c62d016e 0x2a3432a8a978022) (w 0xf9454e4a99835a 0x130a54ec6890f9e 0x25443164a9f88a6 0x2a8633e84410846))) (q (q (w 0x4141ee89690d16 0x19ec07180cb0866 0x25a603d860d0112 0x164a551c3dd12b9) (w 0x25145504aa589be 0x74c0d44aa18196 0x2aa61b08678954f 0x19f422883151462)) (q (w 0x2a8407c862d016e 0x2a743428a8b0866 0x19d42cb85990d16 0x38c05680cb12d2) (w 0x1834044867b0026 0xd7c33c496980f6 0x3e4526836306d6 0xac433980b50c5a)))) (q (q (q (w 0x166455386850caa 0xc5c5544a4d8196 0x106c3454a9d862a 0x1a0c54e84031543) (w 0x2ec0b9862d0cfa 0x1d5c3c981ab016a 0x162c2c88a4d0cea 0x44009860d12d2)) (q (w 0x2b4065808900f6 0x293c22149698bda 0x13dc54588d0949b 0xa342ca86850d16) (w 0x19d4085862d0ce6 0x32c4b480f10226 0x16ec34444f78bda 0x43c3068a4d09ee))) (q (q (w 0x19cc146879301ea 0x44c33a810b0c5a 0x17b4065896901e2 0x102c1b044f78176) (w 0x19ec468c8f305f6 0x25a427b886b0866 0xea43b844f78196 0x293e47982fb07a2)) (q (w 0x19ec1ee8a950d15 0x183407a867f149e 0x19f421880f1021e 0xf9454a4a9d8196) (w 0x3d42ca868b0d12 0x19f4218810f0c1a 0x17b4065896901e2 0xdac5264a9589ee))))) (q (q (q (q (w 0x2a7433c8a950d0a 0x10c4085862d01ea 0x25a407884f70cfa 0x100227bc5ed0196) (w 0xf3c345838b1516 0x2b41ea83dd0cf6 0x18b4550810f0c1a 0x32c4b480f10216)) (q (w 0x18b455084410bda 0x3c407a85ed0216 0x2a42526c0cb12d2 0x18b4526867d0176) (w 0x44c33a84f70216 0x25a407880f50bda 0x293c33d44f78196 0x13dc526c86b0866))) (q (q (w 0x13de065867f12d2 0x25a6065867f1499 0x19e42ca8a4f0f9d 0x19fc1bb836d0d0a) (w 0x293453384f6949b 0x38c4b484f70196 0x296407189690882 0x1a2c545827692d3)) (q (w 0x2a3432a81a702c6 0x18b414682bb035a 0x2ec05b86730f26 0x2b406589690cfa) (w 0xf7450c496989ee 0x1834044867b1433 0x32c4b480f100f6 0x2ec5494a4d94b2)))) (q (q (q (w 0x2a64526867d12a2 0x13dc065896901e2 0x108c20b8a8e92d3 0x235626c88d4949b) (w 0x13dc2cc89a30d09 0x25a433a868b149a 0x19ec0448a4e92d3 0x19fc4b4886b0866)) (q (w 0x71415d49698196 0x40c03d860c9347 0x13dc4b480f501e2 0x10cc22249698196) (w 0x295c2204a4d87ba 0x3d41b1835f0cf2 0x1ec30683dd0026 0x3cc044867b0866))) (q (q (w 0x1114065896901de 0x3d403d860d07ba 0x22433d843301de 0x32e065896901e6) (w 0x213a52bc5630ce5 0x6e415d484f8abe 0x90414982b894b3 0x6bc0d985a294cf)) (q (w 0x121c25c81aa8b47 0xc7c3a44a8b8292 0x2a3e05d8412951b 0x2a4614382030511) (w 0x2602549c50706bd 0x139c33c4a958832 0xecc1d485249533 0x2a8602081a8953b)))))))) (q (q (q (q (q (q (q (w 0x12ba554c173050d 0x114c54e4aab836e 0x2abe0e581a6955b 0x6aa558c3a90739) (w 0x21640d54ab3802a 0x75c0d448598352 0x2ade00781a8956b 0xca255cc05106bd)) (q (w 0x7cc1414abb866a 0x12f419c8324957b 0x4ca55fc4c3064b 0x162421f4ac18cfe) (w 0x11742298a2c9587 0x263418782e4945b 0x149a562c453155a 0xf42563c1f30a76))) (q (q (w 0x2b2e0788ac9801e 0x692566c13d0349 0x100a567c1a7001a 0xec42074ad1862e) (w 0xdf41ac4ad385ca 0x2b5600883d086fb 0x1472430c861090d 0x8ba56bc38b0b12)) (q (w 0xcd41c34ad982fe 0xb2c49287c495b7 0x3d40d48925835a 0x249607a892495bb) (w 0x2b7e4928895034d 0x1644570c2390571 0x80e10182a695c7 0x872571c28d15c5)))) (q (q (q (w 0xcc41e84ae58472 0x10441d58a8295cf 0x2162541c3050826 0x4c0088905110e) (w 0x81c0fb48878112 0x69a574c52d0a4a 0x2aec1af4925924a 0xd7a575c9051577)) (q (w 0x23cc482876f8ede 0x290c4424aed85f6 0x81c2964aef8096 0x14b2578c39b0a4a) (w 0x2bc61cd8af103ee 0x21a2579c88f0f89 0x2b7446f839b15be 0x2ec34880ad15de))) (q (q (w 0x22407980b70c6a 0x21cc02584330d9a 0x16445724adf886a 0x2b4e47a8ad295cb) (w 0x111a57ac1c5095d 0x51456e444787ca 0x2dc07286910c6a 0x2bbc43984350176)) (q (w 0x1e92577cadf10d6 0x2b7c4358aef0096 0x2b7e21984350d9a 0x3ca577c1470459) (w 0x2b7c0288af7810e 0xa3c142869295f3 0x21fc3a54afb8516 0x143c16586e90f8a))))) (q (q (q (q (w 0xd7c0d4805b0bee 0x4c008807b13e6 0x3cc07a8af90112 0x2b7c028843301de) (w 0x14b443d86ea8e97 0x58c0bc812d03ee 0x102c22a89250cf6 0x540a489050646)) (q (w 0x1f9431b8add028a 0x3c405b80ad0866 0x1443a580bb110e 0x102c482487b95be) (w 0x221c43d82fb11e6 0x2b7c028874b0176 0x1440448aec8e97 0x21fe0ea811a90f7))) (q (q (w 0x1d2c378887b0dbd 0x1d2e219843115be 0x1e5c04488b301e1 0x22ce0828958910f) (w 0x2b8a492c1050c31 0xea41e849f381ee 0x29256ec2fb11e6 0x8bc43540a5875e)) (q (w 0x3b256fc1e703d6 0xa640fc4ae38112 0x12ea576c2870512 0x130a52ec4c314ba) (w 0x58c0b3891714aa 0x10d43a5865d0b12 0x166436b4a5590d2 0x22ac0db81bb0f8a)))) (q (q (q (w 0xe6c4348adf14aa 0x17d41e9838b0816 0x1a4401f800d001e 0xe444380bb01d2) (w 0x1d2c32e84330d9a 0x3a600580ed086a 0x3a2455c2f9090d 0x295607880e9809a)) (q (w 0x2b405d84cd0fc9 0xc8c37380ef0dde 0x2214074888706c2 0x2be6219874b0cbe) (w 0x4c57c89510c6d 0x3a621980e9110e 0x221e1b08a8306b9 0x295404480e914a9))) (q (q (w 0x2956224847481d3 0x3a407187c9149d 0x1f2607480e311a2 0x2562468c5970f89) (w 0x2be62c88a838372 0x1bfa3e4c7c91415 0x2bf623084630b9e 0x1f1414281e715c9)) (q (w 0x250a572c10d01a6 0x1dbe17c88d70ede 0xf4246bc4350da1 0x12ba4a1c30f0612) (w 0x16445224aff835a 0x22d2522c0e901ea 0x4d409b801705fe 0x2c063a587c91232)))))) (q (q (q (q (q (w 0x1654424859915e5 0x223c16487c495e7 0x3a407a822d0462 0x245c26686dc9607) (w 0x133621a874b1232 0xe6c22b874b14ba 0x1a44581814b11be 0x237c2058873086a)) (q (w 0x2ec34880ad1606 0x3cc05b84350c6a 0x2bca581c7c910e6 0x1a4443580e901ea) (w 0x1eb2579c4350c6a 0x2c16074886d1092 0x29ec19088950981 0x21a422b8b0514d2))) (q (q (w 0xf5434888d710e6 0x2bc244ac7c9116a 0x1334580889514aa 0xb9c17f8009116a) (w 0x18d42c683d3079e 0x1a444358af30dae 0x21cc05d80b71606 0x1f2421a80f3015a)) (q (w 0xe6c22b8a5c912b 0x2b405b8635099a 0x10d434888950816 0x1f2443980f30176) (w 0x86a266c4690e96 0x4441fd83111602 0x1644424888f0f8a 0x2dc31a80e901ea)))) (q (q (q (w 0xe6c43481eb072a 0x2ec21a8691112a 0x256c581886b10e6 0x1f2407984cd116a) (w 0x23444f9886a8623 0x256c18883ef0c2a 0x18d458184cd116a 0x2ec05b84350d22)) (q (w 0x2243e4887301e6 0x1336250855a8623 0x1f1408684350c69 0x1f26074828f0522) (w 0x59c2c4859104e5 0x1f263e4874b1232 0x39c3e4800d15bd 0x21aa3e4c0e90622))) (q (q (w 0x2b5c524488f913e 0x112c18880e901ce 0x178244ac869116a 0x1f24458889503ce) (w 0xc44072874b10d2 0x1f26253886f01d2 0x3444ac22f111d 0xe40f3828902c6)) (q (w 0x22d43a5891901ca 0x227e18880e901ce 0x1d2c48c80391129 0x39c0068163116a) (w 0x223a44ac0e90622 0x22d43a589190072 0x207c436488f8622 0x7bc118813304b2))))) (q (q (q (q (w 0xf5444a888f045a 0x5c4006800f07a2 0x21bc43488d702c6 0x29241cd87c9122e) (w 0x21cc18880e901ce 0xe2c2c48852911f 0xe6c44f886f10d2 0xc4443980e71492)) (q (w 0xd0c260458981d2 0x135a260c3210822 0x130425e8853831a 0xa1c2c4886d0b2a) (w 0x245c22b80e5111e 0x39c524839b0f92 0x1626439831101d2 0x245c2608a691591))) (q (q (w 0x3941cd84570f92 0x39c4398a4911ae 0x86a260c0e90622 0x164409b81eb1092) (w 0x1f263a5891901d2 0x1302424c00d148d 0x21ac09b87c91086 0x16442c488b11092)) (q (w 0x1d2c48c80390b1a 0x29241cd8869116a 0x21cc18880e901ce 0x162600784868983) (w 0xbcc56947c9801a 0x1e32421c3d3079e 0x3c4ad848507aa 0xe6c4348531001a)))) (q (q (q (w 0x235c07380e51086 0x165443684c110de 0x1e36074831110e6 0x15541fd81110b35) (w 0xe543c684851286 0x210c4ad800f001a 0x130443980e511ae 0x134074831101ce)) (q (w 0x1d2c3e340e78622 0x3d4555431181ce 0x1bb2260c31101d2 0x185c21185970b3e) (w 0x1f1408681110c6e 0x39c07480f50982 0x1f9437783770866 0x121a260c43301ce))) (q (q (w 0x2354373459f8026 0x20f23c6c3230e97 0x4c30b835b15ca 0x104c20883ab00f6) (w 0x1dc44280e90f1a 0x1bbc3cb80bb01e6 0x21c073867b01ce 0x1e5c26080bb01e6)) (q (w 0xc440dd843301ce 0x39c442804d06ee 0xc440dc8a448983 0x2be4043867a8f1b) (w 0x1e3434980bb01e6 0x42c3e286170c6e 0x17dc0238113021e 0x221407480f50982))))))) (q (q (q (q (q (q (w 0x10cc18880e70f2e 0x1e360b188968983 0xe7a3cbc0870459 0x10cc37447c78756) (w 0x185a260c4c101ce 0x1bb407a810f0b76 0xa5c31b47e58b2a 0x1f96377810b0fca)) (q (w 0x18dc08487590c2d 0x1bb437780f5052e 0x1f942fb81b70b2a 0x1f14219859101d2) (w 0xc4407384c10b32 0x1f942fb81b70576 0x16442cc87c50866 0x130418880e901ea))) (q (q (w 0xbc445340e781ce 0xc4603c885481d3 0x8ba260c1b70575 0x14623acc1ab0502) (w 0xce426147c58896 0x251436747e5897a 0x1f9c33a483d8dba 0x251437b47e78eae)) (q (w 0x251435648438e4a 0x21a626e895490ab 0x278a268c4d10979 0x214c143486b89be) (w 0x1e02429c7e5097a 0x1ada3c0c5910b16 0x4ca436c60303a6 0x7343e8486f8e0e)))) (q (q (q (w 0x21ce34c81328fa3 0x1ec442c04b01e1 0x225615989fe911f 0x225e2c8858b0805) (w 0x2602426c5311099 0xc5c3c0489f871e 0x17ac20d8532914f 0xfc330862b06d6)) (q (w 0x3c405d80b50cba 0x19c433580ed1102 0x14ce2c8888f00f6 0xacc299888f1129) (w 0x5b456745338196 0xb242cc85329163 0xe3c28d453384a6 0x23461b788d4916b))) (q (q (w 0x1abc46bc16d0265 0x24663578132922f 0x5144aac081045d 0x149c49087a893e7) (w 0x6a24ffc6b70f53 0x105c4274a458096 0x17c446886b494f7 0x6b40e481cb0f7a)) (q (w 0x246448b81a50356 0x19d4157868d0fce 0x55c52287e6922f 0x14ac35b4aab8a66) (w 0x1aac1ed897b1302 0xb9c45386a91062 0x106c5438099002e 0x2ec05a86ad0c62))))) (q (q (q (q (w 0x11542c8858b015a 0x1ae403d820d094e 0x2aac48b820104be 0x14cc33a82af0d1a) (w 0x1f9c025807b01e6 0x14c43e240998a66 0x72c522452b8d6e 0x20c602580f28f8b)) (q (w 0xac434689090a55 0x1f42c588310cb2 0x242428d86b68a57 0x105c200451b8b16) (w 0x146c523839b0d5a 0xf6c3558a530716 0x1f42c8858b07aa 0x14ae295854b015a))) (q (q (w 0x43c31887d70be1 0x1ad407880f50212 0xac432c87c50096 0x14c435b89090d1a) (w 0x14ae03e85910a56 0x294c3ebc09d01e1 0xe2c1c786ab122f 0x2ec28d86b70d5a)) (q (w 0x2aae03e85331212 0x1ae44aa81e70a55 0x93412d82571232 0x14cc35882310132) (w 0x150c11187a88133 0x14ae29985310d6e 0x14ac13482010f51 0x115429985310d6e)))) (q (q (q (w 0x150c04c8153094e 0x2bac45386a88a57 0x2b405d86310d5a 0x129c44780f30212) (w 0x54346807b0096 0x25563f38675055e 0x11d2569c0990a66 0x145a56bc58f05d6)) (q (w 0xe2c46f4adf8b16 0x112c56b86ab15be 0x150c4ff81350d62 0x14ac04c8ad30446) (w 0x27fe29984a708aa 0x27452987890d55 0x3ca529c5330462 0xe2c20d800d1316))) (q (q (w 0x22040848a530c62 0x16442c589ff0d52 0x14ac04c8ad300fa 0x51432c452b8a66) (w 0x3cc05d868d0562 0x14ac356800d00fa 0x14ae04c853315a6 0x14ac35c825b12a9)) (q (w 0x9a204cc5330132 0x14ae0a982010446 0x25560a581490fcd 0x132a4ffc36d0885) (w 0x132e2c8858f06da 0x294e04c853312a9 0x5a3c8c7910d19 0x267c2ef4ad385fa)))))) (q (q (q (w 0x27fc21185910d52 0x43c31885f10846 0x14cc2c880f50212 0x11642c4499f8132) (w 0x26452984a71212 0x162602587e68133 0x266299868d0132 0x264158804b0cb1)) (q (w 0x1f42c440998a66 0x267c54385330132 0x8bc0f38aaa8133 0x242435b853101e6) (w 0x1ae432c82b10d1a 0x267e29987e704b6 0x16442c586631031 0x2d435686310836))) (q (q (w 0xa2414180ad0176 0x24640b8899f0446 0xac43468257049a 0x26435987e70cb2) (w 0xe3c47846638a66 0x146c356800f0716 0x79c48486b70176 0x162c43b451b845e)) (q (w 0xa84318828b1033 0x1adc298851b050e 0x3412d86b91212 0x26435981710cc6) (w 0x1f9c12b824d1232 0x14cc32c82b10d1a 0xa37 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1271292216177945317232294133542997150361206818),(20,95663820357678),(22,4243174525351855054870),(53,836884343074577904961510359124),(56,1026942225236975816),(76,6825984426742179692607),(82,65289853522526062886723734),(96,968369587530244159),(101,1490998),(109,9003105606939157643476),(115,95),(116,132505044328590),(142,10994736881380184383498),(143,11289920815357093109778),(144,194621209395299),(146,14905419600110310195234),(167,133603213639863),(180,10994736874783114616842),(181,725115278295760944),(191,806211411226935378),(225,123616834470152191827386402),(246,1099011914909311157),(257,864795044317855900),(312,302090619030650835145106874395),(363,282282369181081190045405478946),(372,4612231017210124361753),(374,8966104026902922125513),(385,133605361385687),(392,4464503913093844484121),(396,12175328513094859710474),(397,127008023134391),(402,8670987648019868508330),(405,127008761258150),(406,423386199232012313),(407,4058707085713667104838),(408,133055538471123),(421,127008761258167),(422,134156727894067),(423,2535603294400293739227754625990744),(434,8855495625551522644155),(435,86321998733454),(436,74962256293718160435363990),(441,1085492868750647503),(445,103916332564659),(446,1085481323207401670),(447,1085485721589465289),(454,1117024664487215287),(456,508958440845598752),(457,194621209362531),(476,74962256293719262833090758),(477,8707921672962785788108),(482,10738679953),(486,7489941095562720534610),(502,8634067138824441004186),(506,1121523315976560841),(508,1121529911972421813),(531,1026942225773822109),(533,14832844956),(534,103915862737067),(542,113809990828177),(547,4464621023175286923281),(550,194620672491619),(551,12282306713),(552,68725584248858),(554,15705358563),(555,16242229475),(556,16242262243),(557,136355079839911),(558,1094504467595583690),(559,562985691509096496),(569,4464621031426389229606),(572,1094477526137757862),(584,9150548919396652752951),(590,1117024664621465800),(591,1117024664621465768),(592,1080992019110232232),(593,1117020816129196200),(594,1117024664621220008),(597,563012083009732682),(599,562985691509030944),(600,36876296263881448235851818),(602,1067478470241165512),(608,2398355985747641892881),(613,3948013102774872055822),(614,616567892894588971334980010152),(616,1085496717980573866),(618,8892375592454766067885),(619,131957301805228),(630,118478862892864009660907566),(632,136354006221005),(635,100065960443920),(636,972886933268275348),(638,508967238280798256),(640,68725584314442),(641,127008761307319),(653,55919239313247465003024447),(661,1116998273120755879),(665,106115288473663),(666,8523287566047618203704),(670,544999332425162777),(671,134706416484532),(672,136355885252788),(701,3914935905302320138623176908587040),(708,105565331251263),(718,1751936541212688394),(719,127008760971415),(720,1823994135250616330),(721,117269494144196338226946082),(722,15089887040847405711394),(723,14499591248083033849922),(724,3187043),(725,133606032556210),(726,3350827),(727,3350835),(728,62127709175822),(729,833201669352685600),(730,508958441113624593),(731,563016481593065532),(732,8412701696994047139994),(733,4464404833902377828377),(734,15052993570294320398402),(735,127558852665510),(736,14942313105852063088706),(737,127558852665527),(739,3187027),(740,563001635836788765),(741,74961296806248574097932320),(742,4243165518152532975642),(743,1044962122311327951),(744,1058466873409659037),(747,1085496717980950733),(748,120407060496417),(749,2271899778577775247328590166507564),(750,100617260548239),(751,15503851727),(752,1053945129088696474),(753,1040445874809454638),(754,120410483581133),(918,1094495120471548102),(919,864786793550454801),(920,864786795631353905),(921,495439944778072134),(922,62127709175878),(923,126457662546031),(924,125359158403281),(925,113813011112078),(926,127008090284185),(927,131956831797359),(928,2398355983548618637329),(929,4058747620858488348719),(930,1117019161626460249),(931,1117024659184681049),(932,932357836364963985),(933,70730056216931436008702000),(934,1094503917638443206),(935,118761685827727),(936,118761685909711),(937,1026940026482163865),(938,544999334170386520),(939,100067235602495),(940,56524034363536096271450254),(941,495447642164674619),(942,1080990364070625361),(943,114363102445735),(944,549501283859152958),(945,544971292731129894),(946,752161617890566242),(947,118211594543306),(948,1058466873409683663),(949,74962256293719262832951494),(950,1094495670428688586),(951,8523422700980246069390),(952,8412692695292820635790),(953,1026937277300465809),(954,1058448728514674830),(955,1058448729051619470),(956,33249260347934903160397866),(957,1094477526137757846),(958,101167352111254),(959,101167352111257),(960,409868252249038874),(961,4169256928722756689952),(962,1080983767806247005),(963,279807698138857391678005043242),(964,66528238821432),(965,544999334170386519),(966,6309430548432681304111),(967,508958440845156369),(968,864793394713985087),(969,102266795728959),(970,131956831281259),(971,12349530278),(972,1040440377856114857),(973,33249407921889691860066318),(974,102266258858047),(975,544987237797462048),(976,981902377316458576),(977,127558852591791),(978,118209782169742),(979,48384350666774),(980,1117026313418776754),(981,34156212980577554080808998),(982,544997684231733304),(983,102266998014131),(984,106115288449166),(985,7490080713748104462364),(986,1044962122311065775),(987,1026926830329102489),(988,118208238657678),(989,113811198836890),(990,864791193610469439),(991,797172872199495712),(992,119859250683962),(993,1040449725382910154),(994,132502896615590),(995,133055739773139),(996,15503999119),(997,9150548936445525671993),(998,1040432131183337622),(999,1117010367546597430),(1000,1026926829993599151),(1001,869293696008290350),(1002,113811266068650),(1003,977382834233852046),(1004,963869287847886934),(1005,14315123807345938333762),(1006,98967590600828),(1007,1080977173152391232),(1008,16309330098),(1009,120409073827982),(1010,129207784546474),(1011,105565331505215),(1012,1062978718233223343),(1013,113811198787734),(1014,1094504467595583658),(1015,50583374004256),(1016,1085494517078286505),(1017,113810192154769),(1018,1044962120432017583),(1019,1040432130981970062),(1020,85766269542459),(1021,563013182722654270),(1022,783712101432008750),(1023,1053928081825734717),(1024,927847083804196911),(1025,927847088032440384),(1026,121508115734677),(1027,1035945575864721494),(1028,116560246309013),(1029,16309330130),(1030,131957099716711),(1031,869297544702107818),(1032,1080978823158759568),(1033,8855414550312466382990),(1034,131957100232815),(1035,1117010367009726510),(1036,563013729324072989),(1037,131957301846188),(1038,131955691233424),(1039,563016481593032760),(1040,127007553347726),(1041,4611978786491785805853),(1042,4612109407376003186762),(1043,36876480528639309231087642),(1044,74961998039302230899302598),(1045,86321998798998),(1046,118208037339289),(1047,1116998273120780461),(1048,11745312918),(1049,8486484158686758821927),(1050,950326599370039394),(1051,66528238559257),(1052,4612235521361185693788),(1053,4501528034770401321015),(1054,981897974370648096),(1055,118211393175694),(1056,102816753819802),(1057,1080983764853260320),(1058,128101225758776),(1059,752161617823416390),(1060,1089973376687194255),(1061,9150639008432972570679),(1062,4612231017210325721117),(1063,563012083009683516),(1064,114363102060686),(1065,8855495625550381531290),(1066,8043645175991202480160),(1067,2398355982998258786326),(1068,1053944579131490446),(1069,121510196510876),(1070,806178421918326806),(1071,56523849801464235422056480),(1072,69823804902812966394978326),(1073,1116976274834137143),(1074,36876480744837932821069866),(1075,100616052613262),(1076,62129655578703),(1077,563012081935695919),(1078,8929021365024385925136),(1079,1089970077414260850),(1080,120960977617083),(1081,837768498281513018),(1082,544999332492271641),(1083,563017031415726109),(1084,453138648223028085683309101073),(1085,125358755668143),(1086,33249260347934903093248014),(1087,72844311567401956903420048),(1088,13892845718),(1089,1058466322848465038),(1090,11745362070),(1091,8412701699742960402574),(1092,4464404833902042415136),(1093,96216797241383),(1094,109413219557518),(1095,11745362073),(1096,1058448728581857422),(1097,4243030392569445408806),(1098,102266258841655),(1099,414381198463721498),(1100,4501523521823851372599),(1101,1067415241476407344),(1102,34156212967058508525740046),(1103,4501523518525920698394),(1104,103915594293390),(1105,96218677321870),(1106,48383880978464),(1107,3948013102774872154138),(1108,806178421918326822),(1109,1040455773166624934),(1110,851216067862069280),(1111,1058448728716075162),(1112,102816149790893),(1113,292768064330924057),(1114,4501528034769931788338),(1115,986383986308161599),(1116,927808051544481870),(1117,1058466323049865370),(1118,1117027411990864050),(1119,932350685579051054),(1120,1080943079768596527),(1121,544992735355404313),(1122,13893189830),(1123,4612194985665601798224),(1124,9150449786876590481433),(1125,73450951463264434129682638),(1126,13892903066),(1127,986404330495197326),(1128,4612194984014454849553),(1129,1094495120404332698),(1130,563012083009585200),(1131,8412557569709665771688),(1132,7084252354570109820987),(1133,544999334170386488),(1134,118211594215574),(1135,14430126247),(1136,1026942225639637192),(1137,114363102478511),(1138,508958440845189137),(1139,1022377595532795942),(1140,105562713473088),(1141,118761685573782),(1142,113813010833550),(1143,8855301946026721869968),(1145,118211594543254),(1146,120410617782426),(1147,4612235524110098907218),(1148,9150449853405299318936),(1149,13960339658),(1150,594269253753459171456334299278),(1151,4058752127208773836847),(1152,14698152093),(1153,4464621033075992485936),(1154,113813011087535),(1155,133605831188693),(1156,1094477526070509718),(1157,4464621033075656753200),(1158,34156212967058508257304590),(1159,1094477526070542490),(1160,1040450275608510671),(1161,8043744272225300602907),(1162,109413689344150),(1163,7933045809331949453454),(1164,864790096045736000),(1165,508958440845213713),(1166,1094495120471548054),(1167,1026938926232289433),(1168,133605831123122),(1169,1094498968963555482),(1170,981868287690809377),(1171,1058466322915647686),(1172,553993337540182041),(1173,544997684231462937),(1174,1094498968359362743),(1175,133056142303399),(1176,121510465020114),(1177,4612194984015730270287),(1178,127007620407462),(1179,120409141239986),(1180,3468402267055859392541),(1181,534855082416361340200658010191),(1182,481936843282702398),(1183,134702725243050),(1184,544997684231471129),(1185,128107534688406),(1186,68725584363552),(1187,549490836887814191),(1188,8855473078960579657790),(1189,84122707042446),(1190,113810192122001),(1191,1099011914909311159),(1192,120407261945998),(1193,4612235493320014839850),(1194,127006479278143),(1195,423386198426705945),(1196,2398355982998929932313),(1197,127008090284182),(1198,423388398657732637),(1199,1089973926376063130),(1200,6309335972843594014818),(1201,1085494518957285542),(1202,423386748786647072),(1203,544987238132613145),(1204,12215083062),(1205,1117024664621359281),(1206,423386748786311185),(1207,8080583716078216740896),(1208,1080993118353596618),(1209,3800452665933491200022),(1210,1094493471136768183),(1211,563001636373659677),(1212,549495785696911422),(1213,4243174525351855054918),(1214,95663753486382),(1215,508966138500931664),(1216,549489738181656602),(1217,563010432869580859),(1218,101167352135847),(1219,6789122479188201341073),(1220,109413756493990),(1221,5719040153687721467986),(1222,15571149026),(1223,13355925646),(1224,4464621033075656900678),(1225,15503917271),(1226,106112939597966),(1227,563001636575379488),(1228,292768064666533913),(1229,562985691509096473),(1230,111611974123661),(1232,75264598406563314047271062),(1233,4169256928723025002513),(1234,549497984720166974),(1235,563010432869818430),(1236,129207314809039),(1237,12349530290),(1238,423388948413816861),(1239,1022377595532795974),(1240,8634058125577939419334),(1241,963865983741968409),(1242,37783433278372801751171101),(1243,10067492897),(1244,423388948413816857),(1245,14497276114),(1246,13892796566),(1247,37783433291899544558346266),(1248,129206576603341),(1249,114363102445713),(1250,1012672734756945604285477224482),(1251,981890834122326158),(1252,508963388580814922),(1253,614091710584585833374241325254),(1254,13356171447),(1255,136904701657257),(1256,549489738181656650),(1257,48384350765126),(1258,9150679560628882538706),(1259,824256049930616982),(1260,869295345343209638),(1261,74961296806248574903238688),(1262,508958441114107983),(1263,127007486197902),(1264,109413689344166),(1265,68726859456574),(1266,106113140965518),(1267,1044962122311065769),(1268,8375664079363223412878),(1269,15503999081),(1270,127008761307302),(1271,1121529913046376658),(1272,7674566194725924225164),(1273,100617260753049),(1274,8855486620552901755047),(1275,10738647185),(1276,14429716625),(1277,8929206035155875651785),(1278,1310874),(1279,423388947809566737),(1280,1094473127419191359),(1281,12550668445),(1282,13355974798),(1283,12282232974),(1284,13893034144),(1285,14429667470),(1286,127005942538390),(1287,13892845721),(1288,13892821145),(1289,15503908953),(1290,134156727500883),(1291,563010433742258238),(1292,50583373611033),(1293,14497276102),(1294,15503909074),(1295,508958441114034208),(1296,37782879889577884168896591),(1297,36875705900513246224801821),(1298,563012083009781839),(1299,1067415241476603984),(1300,12282232986),(1301,118761685852310),(1302,8966198612941531087050),(1303,8855495625552529318092),(1304,549501283255050302),(1305,517974436596113470),(1306,1058466873409659034),(1307,4612231017211802476632),(1308,1058466323519676623),(1309,549501284127588414),(1310,14698127505),(1311,127007553347729),(1312,517974436595875899),(1313,14429716622),(1314,11812593830),(1315,1089973376687325334),(1316,118211594076303),(1317,810743601982406702),(1318,47834124779545),(1319,1026938926433222798),(1320,133056410632375),(1322,1022377595465416742),(1323,837769594638655542),(1324,4169256928723025125408),(1325,88516995022928),(1326,1058470170803519662),(1327,972895730301067417),(1328,118761685901462),(1329,1085496717980852429),(1330,1044962121573015718),(1331,4612230989720588820512),(1332,1121521666105204940),(1333,8670987640872774353070),(1334,1053942376617959478),(1335,1121521666105114777),(1336,8929215044004330766538),(1337,1040455773233799366),(1338,133606435258599),(1339,1026942225639629000),(1340,1058449279075893421),(1341,563012083009675324),(1342,127005942538393),(1343,66499000446331959068418146),(1344,127005942538418),(1345,34154552760096273048272921),(1346,1094478076094898330),(1347,10738671758),(1348,563016479981961241),(1349,8671010157771131052174),(1350,1058459725644292241),(1351,120410617757883),(1352,102816485294234),(1353,8892398110452433166478),(1354,549489187821428762),(1355,96768768532622),(1356,927841586246377526),(1357,9150404751430072582169),(1358,133605831155925),(1359,1094503917571096746),(1360,96768768655505),(1361,3468397761254389948441),(1362,549501283254911023),(1363,869290946491195534),(1364,1058449279075868826),(1366,1094503917571219669),(1367,1085463729074946190),(1368,119861331804371),(1369,109413152407694),(1370,1085463728604979342),(1371,109413219557542),(1372,114363102445743),(1373,8634058125027915120782),(1374,1094478076094881962),(1375,1058470171877425322),(1376,819754099772031030),(1377,67626139844688),(1378,8966176092744169758924),(1379,1121529913046163637),(1380,118761685434511),(1381,118761685516438),(1382,1040428282691272873),(1383,11812593834),(1384,36876185524866912287842330),(1385,8523328098446211137672),(1386,118761685827751),(1388,55314481242008778347135058),(1389,941365585442832528),(1390,118211795869846),(1392,2398355985748178763801),(1393,14429716634),(1395,8929206034605851328662),(1396,1094498968359354550),(1397,8634058125027579388046),(1398,8929093429220057890970),(1399,1040432681274695830),(1400,8966135553749580988598),(1402,4612194960923368357905),(1403,12282183822),(1405,64684099083895969310842941),(1406,125908511481958),(1407,797205857883873312)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2573325,get4 s2573325 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2573325 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x146a331c453090d 0xbac35548f18096 0x114c23f499f8d62 0x23c647880f294a7) (w 0x2464157824d0ce9 0x5bc0ab8aab8d1a 0x14cc0d581a902e6 0x12f424588e695af)) (q (w 0x24640e5818b0d6a 0x264359858f049a 0x25543588153026a 0x239e28d819d0a66) (w 0xabc10482830d19 0x674473867504d2 0x14ac35c81530a36 0x5bc55542698a66))) (q (q (w 0x18c2473c53302e6 0x2d418a86ad137e 0x62c34684bf0176 0x97c33a8919055e) (w 0x16442c5826904b6 0x239c0d388f1015a 0x2643598ad702a6 0x146c025851b0a66)) (q (w 0x824141409980f6 0x55c0a981a484d3 0x239e08789f68a37 0x2162478c04b0355) (w 0x162c44f49bf8096 0x2b5e1d5839c9557 0x26629980990d75 0x14ce0d5816f10b1)))) (q (q (q (w 0x2b7e0b688a1050d 0x163c49d85910b95 0x19741b680f50b22 0x3b408785eb009a) (w 0xab412d80ed013a 0x172e07988310132 0x2642e588310ead 0x80413445cb80f6)) (q (w 0x1d5e1c5898084d3 0x26415589690b95 0x55c0a981a292d3 0xdb41bb86d695cb) (w 0x105c20c864895e7 0x2c060a281aa95f3 0x2922581c04b12d2 0x1064555865f0eae))) (q (q (w 0x162c00689090cda 0x19844b4807d015a 0x1e7405a862b116e 0x2c0c04c82ad0b96) (w 0x245e03e8916960b 0x96c2c8838b13b6 0x3fc45b86610832 0x1e7405a862b12d2)) (q (w 0x260404c82ad0b96 0x18ac58289db8832 0x22dc3ce8661016a 0x264156858b1606) (w 0x2c0245bc5cb015a 0x10645554b038096 0x18f43788707160b 0x1f40a281331212))))) (q (q (q (q (w 0x2ec05a82ad1496 0x2b415487d910e6 0x2b42c589da960f 0x2d431580bb0cc2) (w 0x22dc583816d055a 0x172c4b4824d04ae 0x229c32e49db8132 0x18ac33489db009a)) (q (w 0x2d40b8816d0cc2 0x2c1c05682ad0176 0x25a41268257116e 0x29124edc0990b96) (w 0x276c3ce8b09828a 0x93412b8b070302 0x22dc04c85cb12d2 0x343eb8ad493b7))) (q (q (w 0x1f4140822f002a 0x245c1cd80bc8faf 0x223c02581fb0212 0x1f5c3ce824d13e6) (w 0x172c4b488b713b6 0x162c54a40998132 0x18222e5c6610c56 0x18623ebc64707ca)) (q (w 0x1e4245bc6fb07ca 0x16444b647918f3a 0x276e4a0866a92d3 0x121a583c78f0d3d) (w 0xc6c17f822f0a46 0x2c2e0458a510296 0x9ac0a28201045d 0xb24586c0990f22)))) (q (q (q (w 0x29143c84b0f8116 0x2c46128815702a6 0x276c3334b0f961e 0x1a7a4edc66f0c16) (w 0x183c351869b1282 0x8c42cc89db0562 0x2c3c078804b0132 0x22c5888b0d1616)) (q (w 0x2c3e00687b09617 0x14cc43982a91231 0x93c3c881450096 0x2c2e5888b0b04aa) (w 0x1e4c34682af0ce9 0x21cc1578ac09623 0x2c2c2cb8b109627 0x2c5e20c8400962b))) (q (q (w 0x32a3c7c3e50f1d 0x2c1a58cc2af1616 0x2c442c883e50b32 0x2c5435180990c1e) (w 0x290a583cb0b1632 0x17bc0898b15808a 0x2c643398895160e 0x290a583cb0b1622)) (q (w 0x545734a438096 0x229c3594b0b91be 0x2c6635686310d52 0x5cc05684f70556) (w 0x2ec098887b04d2 0x12c04480f3016a 0x229c34144f7960e 0xaac33c862d0cfa)))))) (q (q (q (q (q (w 0x2b9443d81731632 0x26427b82670256 0x3cc05a80bb015a 0x99e583804b0112) (w 0x17ec43d88a70be9 0x17a405681730bfe 0x69c05d85f9016a 0x290c13382c50226)) (q (w 0x2c1c025808901e6 0xb160a2875884cf 0x12c04480f304ce 0x16444ae4267960e) (w 0x104c47a832689ef 0x2c66044883095cb 0xaac3414b1b8176 0x5141174b1d8d66))) (q (q (w 0x14c04c811a963f 0x2c62133c2c904ce 0x2c1c1338b21816a 0x2c8e045888484cf) (w 0x2602133c2671485 0xab45254b25882e 0x25f44c04b279232 0x18c24bec58b0cc2)) (q (w 0x25f415686ad152a 0x2d446f838b12fb 0x88c14480ad0176 0x99c3f38b070b16) (w 0x2b261d48ac8952b 0x16442f8896d11d1 0x17ac4b6865c9653 0xf441ea8b29055a)))) (q (q (q (w 0x3d42c8804d001e 0x9f4079803f01da 0x1f9c583808b045e 0x2b9c524427d84ce) (w 0x2b9e05d896d801e 0x2ca6356895d0c61 0x1644330895d0c55 0x25741568b2892bb)) (q (w 0x25762c883cf07aa 0x162c3568b170c61 0x2c5c3154b298b22 0xe2c59482ad0cc2) (w 0x2b405d80b512ba 0x162c07887a501ea 0x1f9c0458b070b22 0x22c564495d84ce))) (q (q (w 0x2c5e05d82869593 0x2c5c5248ac90741 0x2a54484827d12ba 0x99c3f3808b160e) (w 0xa0446f822e92bb 0x22c1e9800f0f4a 0x61421380de952b 0x2c9c08d83eb025e)) (q (w 0x1102564c09904d6 0xd406f84150b22 0xf5407a83fb05b2 0x2b2409382590236) (w 0x9f41d0820100e6 0x341d48909045e 0x3cc01f800f07a2 0x257454a808b01da))))) (q (q (q (q (w 0x26458382670fce 0x2d42c5897c84fb 0xe2c13e80ad0176 0x2c1c3f3895d152a) (w 0x3c079427d84ce 0x165c13e495d8112 0x1984159867c92fb 0x2b262118966952b)) (q (w 0x1bf2594c2c904f9 0x2cae57c86390846 0x207a45cc8b90db1 0xacc4ed4b2d87ca) (w 0x2424291832b0196 0xf441d483a107f6 0x8c4141859907a6 0x25f413e82670132))) (q (q (w 0x2ec078800d001e 0x2c1c594808901da 0x32c15985ca93b7 0xa041e9822f0716) (w 0x34007826713b6 0x2d405d80ad01e2 0x2c1c594808901da 0xba213ec27d057e)) (q (w 0xacc33545cb87be 0xacc32f49db8d0a 0xec1aa4b078cf6 0x2cbe17586809653) (w 0x1740318341006d 0x2cc62cb866e8683 0x17b2599c58f09fd 0x259a59ac5eb0566)))) (q (q (q (w 0x2cd24b3c59101f2 0x182c03d88e70b6a 0x2be4315866f12ce 0x165c06589db0566) (w 0x2d405d8a950b32 0x259e2c887e713fa 0x18942f383db11c9 0x165c55386170c42)) (q (w 0x182404480110b32 0x223c07882ab0c22 0x259c02585910196 0x2be602580ee91cb) (w 0x239459bc967016a 0x265e1bb899691cb 0x259a597cb2f0f4d 0x5cc55f4af995f2))) (q (q (w 0x24641558ac0957f 0x18b415586309673 0xc5c05688969677 0x225c20d86ba912f) (w 0x4c57586a9112f 0x2ec35684a701e2 0x2cf64b380cb0556 0x3c2551c0f91545)) (q (w 0x2d063ba8b3f8022 0x12c59d8b3d163a 0x2c7657c8b3712ce 0x2d0259ec1730985) (w 0x14bc50a4b418096 0x20dc4c0871b142b 0x1c7438f84230b96 0x1b9c47882810b2e))))))) (q (q (q (q (q (q (w 0x12c07880890022 0x2d0432086830dea 0x2cdc47289670b16 0x2c7457c80bb015a) (w 0x2a8e2c88aa29683 0x190c1b781031499 0x2a8e55186350bd2 0x2a8c36688a70c6d)) (q (w 0x1bf446886ce914f 0x2bac45385f90dee 0x239407880890026 0x2be405d80ad166e) (w 0x6b40258b41094e 0x2c744b381d503a6 0x239603c87a6914f 0x1ec600887b10599))) (q (q (w 0x229c56781a904fe 0x259c0258b1d15f2 0x259e28d8132914f 0x2a8e33e82ab0d59) (w 0x2be62f682ab0be1 0x1bda58ec3dd0f4d 0x16445644b37909e 0x10262048ad69593)) (q (w 0x1f245a0c1490351 0x68e02081a29687 0x2a5a5a2c1cf0276 0x5bc2684a978016) (w 0x2d2626f84fe968f 0x2d2e09381790a35 0x288a5a6c4391465 0x39c4dc4a238ade)))) (q (q (q (w 0xe161c282e4969f 0x1d325a8c0b9081d 0x11fa5a9c30f060e 0x248c1724b558936) (w 0x165426b4b578642 0x2d6e2ab822c96b3 0xd725aec59510a5 0xf7c3074b5f8646)) (q (w 0xc342524b618d46 0x2d9615780ca96c7 0x12c0438145002d 0xf6c1ee862496cf) (w 0x2dae1f2861696d3 0x7ee103852103f5 0x81e5b48b6b0dd9 0x1064511452184aa))) (q (q (w 0x2db618b871e9447 0x2dbe30a83dd0d99 0x7ee1e781fb0455 0x14825b8c3dd0c45) (w 0x22c3be426784ce 0x99e2cb8267040e 0x51c2ad830913e9 0x22c1e8822d03f6)) (q (w 0x1ae4355897d0b2a 0x1abc30883e507ba 0xaa413683d504ce 0xf9459841fb96ca) (w 0x9b40fd87910c16 0x3411641fb8562 0x148603e826781e2 0x1e4432a897d8222))))) (q (q (q (q (w 0x1dfc0654b738132 0xabc0fd8b730132 0x6a20fdc26d0562 0x1e9a157c15902aa) (w 0xaac3554b7385d6 0x103c5954b758cf6 0x16b42e24b77882a 0x24fe0b9893e8b8b)) (q (w 0x164a5bcc33f097d 0x13943cd4b7b89ca 0xa3407f82ba8f37 0xb6416f83f696fb) (w 0xf2e1e58ab096ff 0x2daa4fac46313e9 0x10dc0164b6b87b6 0x239e03d88e6805b))) (q (q (w 0x2c7a557c16f155d 0x15844da4b81811a 0x275640589d4936b 0x111a4abc43312ad) (w 0xaac54144478206 0x2e0e07f89769507 0x10125c2c00b1491 0x10dc1ff4405886e)) (q (w 0x2e1e218844287ff 0x25625c4c2ad032d 0xaa44c14b8b8556 0x2d362718b4c971b) (w 0xf02463c4d9118d 0xaac45943c18876 0x2e461568782971f 0x11021a7c58d069d)))) (q (q (q (w 0x10cc1964b938862 0x10de21b897a865b 0x287a4bdc3eb13f5 0x10d41c849fb886a) (w 0x287e27184b08723 0x24f25cac4351461 0x4142dd493d8872 0x2bae0288aea972f)) (q (w 0x10cc175836d1651 0x24842a085269653 0x2e6e0a28a469733 0x221a4c8c4db1321) (w 0x16444bb4b9d8646 0x1b741b68606973f 0x17a41b686349743 0x94412581329747))) (q (q (w 0xa4614885b6974b 0x10fa5d3c4370d59 0x5140d44ba98b22 0x9b458487909757) (w 0x11941dd4bad96ca 0x292a5d7c46105c2 0xf025d8c2510496 0xbac38b4bb385d6)) (q (w 0x16645d64bb58dba 0x2ee607c8630976f 0x2eee23f832b0949 0x25ca5dec00b0459) (w 0x2c245b249738b22 0x2f062918456977f 0x19742f58047140d 0x3d45e1c36b06ee)))))) (q (q (q (q (q (w 0x7ec2c88441087e 0x2edc5df866b16ca 0x28f43304bb78562 0x28f621184170c56) (w 0x28a25e2c07d01d9 0x19840868a29816e 0x2f1e21184170c56 0x2d945d68bbf176e)) (q (w 0xac45df86710562 0xd8c1b585e2975b 0x2ea25dbc43f0bc7 0x28f43384bbf83f6) (w 0x54443c822c947b 0x7ec2c88bb103c6 0x2eb4154865909de 0x7ee15885eb16ca))) (q (q (w 0x7ec0968bc70fa5 0x2d942f18bbf147a 0xac41548659175a 0x19642cc82b10cd6) (w 0x3a20fdc2b10552 0x6b459945e3809a 0x19bc2458879975a 0x19ac0fd86670b2e)) (q (w 0xac415486590b32 0x1664165866b1786 0x2d9415482b10cb2 0x14450341fb975a) (w 0xac60e982cb0bea 0x2d9451ec1450f2d 0x21c5864b3383f6 0x2c361278b6504da)))) (q (q (q (w 0x73c0e489191666 0x2d9415482b10be2 0xddc1b581fb175a 0x10161c784048563) (w 0x135a5d8c04f10a1 0x1ae25dfc4bd0fca 0x21e25e1c6b11216 0x21c11348798562)) (q (w 0x1c2c0994bc9828a 0x71c12582551797 0x5142994bcd82ae 0x7ec0258b6504da) (w 0x55c5b2824f1232 0x2f3435c82a9175a 0x7ec5d68b650552 0x6840784b339666))) (q (q (w 0x2d9416382cb045a 0x1ac20d0c1fb175a 0xaa42c78aef1216 0x7ec5d681ad16ca) (w 0xac659981a10562 0x122c11781470d61 0x55c13588790402 0xaa40d082b10132)) (q (w 0x150c0fd8bad16ca 0x14c437741a19666 0x21c0d042b18dd6 0x92c3e841a196ca) (w 0x21e60ea8705147a 0x24645b28b0d0f2d 0x68435a81d10396 0xaa61548bad03f6))))) (q (q (q (q (w 0xaa2485c27d0455 0xaa60fd8b65028a 0x2eb40fd81a110f1 0x6920d0c2a916ca) (w 0xd1c01b41fb82de 0x6a422d835e8553 0xa6c14c813288b7 0x4b40bb880e90f3)) (q (w 0x2cce0fa87a8961b 0x2d965cc814108a9 0x1c325d6c4611749 0x2f3638587070a62) (w 0x11840994bcf8266 0x2f4e0f7813297a3 0x2f5639285310e41 0x277a5ebc04f0351))) (q (q (w 0x5cc56749df809e 0x2f6e1658ace97b3 0xe6c2924bdd82e6 0x2f8621189fa97bf) (w 0x8b22dac5910b69 0x2f8e04288eb91d6 0xa2414382a117a5 0x2f9e02081aa97cb)) (q (w 0x8aa5f4c1f50505 0x2fae008813f17a6 0x6aa5f6c00f0909 0xc1c4704bef809e) (w 0xb2470c3cf07a6 0x211423f4bf187be 0x115417f8484908b 0x2ef60068bbc97e7)))) (q (q (q (w 0x2e7a1adc2f106b5 0x62c25e4b9f81f2 0xf7c40f4bf5977e 0x2fe60a3822897ef) (w 0x8ac116814117a5 0x100450a858297f7 0x28560e68acc8803 0x2852000c2eb0001)) (q (w 0x22c5774a1582e6 0x93c12c8bd097fb 0x5740098bfa97ff 0x30060a0847f090e) (w 0x300e0d088a70c1d 0x4ca602cb3f0351 0x1c040994c078c36 0x9445e88b989813))) (q (q (w 0x1b440994c0b84aa 0x9de0d08276981b 0x303e27484e50e1d 0x304601481a10cad) (w 0x19ca3cdc1a10f35 0x209a609c1a10566 0xf7401648278ad2 0xec36c4c1580f2)) (q (w 0x30660f5821c982f 0x306e07e80f90bcd 0x224a01ac03501c1 0x39c21f48938342) (w 0xd4a60fc3e5183b 0x1bfc0994c218076 0x309607385929847 0xe6c47a88e1081d)))))))) (q (q (q (q (q (q (q (w 0xc24187872c91eb 0xc14185872c984f 0x309c53b8302860b 0x30a61cd840f11a6) (w 0x9d24c1c1a11305 0x15444a74c2b8342 0x5c45f44c2d9666 0xafc1258c0b185f)) (q (w 0x30ce09b83109863 0x16942ea812108e1 0xa0c1608ace986b 0xe042884c3782e6) (w 0x12f42828bf49873 0x8ac587822e8a0b 0x2fac1164b0f810e 0x9d401581689877))) (q (q (w 0x135a015c1a104e6 0x1cc435a4275868e 0x139436a43479182 0x88c0d2473189d6) (w 0x229c34848c18506 0x7d42944c3d8342 0xbac2738354987f 0x23e609688f89883)) (q (w 0x6a2621c56f0805 0x1ea44d54c458276 0x1b342f28a2e9357 0x1796374836306d6) (w 0x165c37487ab0d55 0x64458384e90b2a 0x652623c67b026e 0x4dc0c88b0709d2)))) (q (q (q (w 0x22a45cc4c498cf6 0x6c42d281fd046a 0x19343708c49036a 0x19ec09b8191160e) (w 0x239c10348a98dda 0x169429b854a9893 0x31243fd81210baa 0x1bb432686e10f96)) (q (w 0xab427486ef01ce 0x26aa624c5990d56 0x1bac34989ab83ea 0x312e377855d0ac6) (w 0x6dc2fb8c490b26 0x13a415681b3035e 0x166435580e70892 0x116c25b8c38835f))) (q (q (w 0xe0402481a706ba 0x1a4c49f81ec8367 0x30942ae85630dd6 0x4cc2fb81b3100e) (w 0x11a4371814d0382 0x6b42cc86ab0dde 0x14dc16b414d968e 0x2f6434941c18a62)) (q (w 0x1aac377828f03db 0x176c2c042d78b32 0x6f40e085830842 0x161c40381b30bee) (w 0x1bbc32686e10d7e 0x6b416b85990d56 0x1ba41f183e10dce 0x158c0f643e18dda))))) (q (q (q (q (w 0x164a25bc6ef08b7 0x39c234814d07c2 0x6b40d7865f096e 0x53637484490dce) (w 0x2dd41f0c0991479 0x197c2cc8207029a 0x15320a6c6e9035e 0x1aac376848d048e)) (q (w 0x10742e045378b32 0x6f40e085468b83 0x201c23581b30bee 0x1bb4234864d0dc2) (w 0x6b42cc86ab0dde 0x1b9c0d7865f0a6e 0x197c25b80e70b26 0x6f637381ad035e))) (q (q (w 0x5cc51e826912cd 0x6f40d08b750d26 0x6bc32f8b47029a 0x166437384490dc6) (w 0x41c15d414d8dd2 0x166435581b30bee 0x164a0d7c6e705ae 0x11a425b81af100e)) (q (w 0x1b9c374814d01ce 0x1a4c08384ae835f 0x14140eb81730bee 0x1bbc3738449035e) (w 0x53437485990d56 0xadc2b98548835f 0x1bb42468247184a 0x1ba42cc86ab0dde)))) (q (q (q (w 0x6bc32f84e9029a 0xadc14989c48367 0x312c09087cb0baa 0x112432686e10aba) (w 0x1ba42cc86ab0dde 0x17da0a6c1b3029a 0x6ce083861711ce 0x1aac37682bb172e)) (q (w 0x5342c941bd8b32 0x39c0d7865f09d2 0x9a404c826a829b 0x14140d28a3d0272) (w 0x2dd4349865f02e6 0x1aac0a681a1055a 0x1b9c22486e90b32 0x5cc2828ace829b))) (q (q (w 0x11ae1478693035f 0x12dc34981730a09 0x3d4447448d8ac6 0x14de0828617096f) (w 0x5320d9c1050365 0x1bba2a3c0e70ec2 0x289c25e448d891a 0x197c62588a902c6)) (q (w 0x1b7c2ea85e5091a 0x15742b086eb0242 0x1b9c22486ef0a8e 0x53424584db09de) (w 0x44c50345478dda 0xddc36685f7008e 0xac22edc4ff06d6 0x81a2f2c52f129e)))))) (q (q (q (q (q (w 0x15243aa823112fa 0x18da3b0c6ed0916 0x105c21186df1452 0x1aac2f287609153) (w 0x6bc32f8b07055a 0x151c0d086930dda 0x53622486e7029a 0x1bbc2a3c55f1849)) (q (w 0x24fe0a684e10ec3 0x3d407f8a030c6d 0x1f2a4e2c2bd12cf 0x1a4a513c231029e) (w 0x6f24e2c45f138a 0x166435586ef051e 0xa1405d839c837b 0x28a41088b989453))) (q (q (w 0x253c0fa892d1242 0x68434982b516ea 0x30e608888a6968f 0x229a624c5e5040e) (w 0x8c40a7867b0922 0x1532248c1a10d26 0x1a4c37685491892 0x122c2488c498342)) (q (w 0x2d1c35585990dd2 0x53422586eb127e 0x1baa0a6c4490dda 0x9c08e44918ff6) (w 0x4760d984ae804f 0x39c248493f8dde 0x165437484db0dde 0x5ec5df4c4d829a)))) (q (q (q (w 0x8cc11b81630b4a 0x17540a7867b188e 0x1b8462685130242 0x1bbc4e282310c9a) (w 0x24fc34981af0cbe 0x5342ca85970d56 0x3092090c4490dce 0x1a4c2b1893f89b6)) (q (w 0x4840dc865f035e 0x1aac37785950dd2 0x1124373814d0b2e 0xae0ff802a8243) (w 0x1ba4377855f127d 0x486090814d0b2a 0x112c3758c2d1479 0x1a4c32f81af0dce))) (q (q (w 0x4840d08b75055a 0x11240a685970d56 0x536297834c8243 0x7fe0bd8163177d) (w 0x9e0ca80270331 0x17020ccc3e312c9 0x474349434d8842 0xf8e040822c823b)) (q (w 0x19ec210ca7d0c2d 0xa542d28237048a 0x271411882bb0526 0x4744b3864d0dc2) (w 0x48422685d50dca 0x6bc0dc865e823b 0xac15c42458dd2 0x6fc0e1865f0a6e))))) (q (q (q (q (w 0x1b842ca86e90372 0xa3c2b185ad0c9a 0x51c2cf8aee8057 0x14dc15c82310f96) (w 0xad437284490cbe 0x175408e802b051e 0x185a0dfc121089a 0x6dc2fb8b9711ce)) (q (w 0xa3c01586ed037e 0x474090844d0baa 0xae40a387ca8057 0x197c0b982d7034a) (w 0x1bb44b38a670b46 0xac34982450b2a 0x1b94224864d0dc2 0x11342d486e7056a))) (q (q (w 0xae08e81ad0242 0x1ba208ecab7090d 0x6fe2ca80e71476 0x136426389eb09f5) (w 0x5244f642458892 0x13ee2af81be852b 0x51c5dd81271801 0x259654b8aee8b83)) (q (w 0x1ba24f6cb7b0cbd 0x48401586e5048a 0x1ed42858964848b 0x27b409086e50892) (w 0x39c4e282310f96 0x13ec2af82b5048a 0x11245a142458056 0x39c4f681210dca)))) (q (q (q (w 0xac2af8245035a 0x5640ae89648057 0x9163da81471776 0x2eea015c02b0ddd) (w 0x1b32533c47f055e 0x311e32f8ab7852a 0x11242c984df09ba 0x1ba407381210dca)) (q (w 0x1aac37785630b32 0x8d42d24c4d8056 0x26242434235847a 0xd361a6857e847b) (w 0x2efc14087c9131d 0x2eec09481271732 0x165c09086e5090e 0xac35585990892))) (q (q (w 0x48c033811e9313 0x4d4013821b043e 0x1bac4d5867b1312 0x39c2cb85930aba) (w 0x17542d785ad0dde 0x197c26f8121089a 0x313434986e7035e 0x1aac2cc86e90892)) (q (w 0x157c51d40278056 0x1bbc08fc0e700cf 0x1aac2cc86e90247 0x7fc0ca45ad8056) (w 0x262433d8135046a 0x164c2ae86eb1356 0x1bbc073864d0dc2 0x175401385970dda))))))) (q (q (q (q (q (q (w 0x197c26f8121089a 0x1a4c2d686e7035e 0x16643748449189a 0x1a4a013c02b0d56) (w 0x1b9c32f81af189a 0x1ba422484d909be 0x7fe01586ab0b32 0x79c10d81351089)) (q (w 0x16940e081fd1732 0x197c33d81b50362 0x1bac0d785d51356 0x157434986e7089a) (w 0x1b842c98c4d0abe 0x48437284490c9a 0x166437486ef01ce 0xac35585970dda))) (q (q (w 0x8d20e0c1ff004e 0x175432f867b0362 0x113437581af1356 0x157c2ae86930dce) (w 0x1b842c98c4d0382 0x39c09084490c9a 0x1bb42cc86e90dde 0x9c01586ab0b2e)) (q (w 0x92c5fd402783fe 0x5c460080870fb2 0x1b9422486e3097a 0x2c1c0d086930242) (w 0x9c32f82ad0d56 0x165c2248c488057 0x9c32f82ad0d56 0x7f6247834c8383)))) (q (q (q (w 0x179401584c50382 0xab435585970dda 0x1afc0d7865f160e 0x1a4c2c584490dc2) (w 0x174c37380270342 0x15fa0e0c121089a 0x7fe2fb81131152 0x176a0e0c1c10ddd)) (q (w 0x197c15686ab0b1e 0x1a4c37381af160e 0x7f422480270342 0x1bbc2c586e10d7e) (w 0x1314090844d0ba6 0x165c37685e50056 0x2c1c32f82ad0d56 0x68434986e7035e))) (q (q (w 0x2fea015c449004e 0x185c166807d0536 0x16942fb82430226 0x6b40da81b10376) (w 0x1bb40e082310056 0x2c1c15686ab0b2e 0x11340d785d50cbe 0x193437186e10dce)) (q (w 0x1a4c09086e50892 0x1e5a015c0270342 0x1ed40a381b18aae 0x1aac5ba82ad0cbe) (w 0x48437284490b2e 0x170432f41b5804e 0x1b8c3558b75055a 0x1a4c09086e50892))))) (q (q (q (q (w 0x7060da80270342 0x7f630b878f0bed 0x164445381110226 0x25f210dc1a10d26) (w 0x2d421e42358132 0x185c3c781fe8487 0x112410d85e5046a 0x68434985910b16)) (q (w 0x131c0da86ed004e 0x13bc0e086ef0056 0x51c285811c8057 0x2dd4156865f0f6a) (w 0xac37485990d56 0x112409086e5004e 0xae23582ba804f 0x1b9a08ec5370dde))) (q (q (w 0x1bbc08e806780ce 0xa1a08ec6ab01ce 0x18dc2568163016a 0x1a4c15b828b052e) (w 0x11e4248412188be 0x1b7a0dac195026a 0xc5405680b908a2 0x6d20e0c4c316ba)) (q (w 0x8c407381c102c6 0x12bc14b86930c6e 0x137c0d989c50576 0x1aac277859b0cbe) (w 0x259c15d41b3823a 0x197a0dac5630d26 0x6d407381ff954a 0x1f644e786e4836b)))) (q (q (q (w 0x1bac0ca8ac7026e 0x7042ae816302e2 0x39c33d865f0b26 0xa3c349865f09be) (w 0x1b9c0da82970c6e 0x70605c8a34836b 0x1b9c0d981b50b35 0x6ce08e86ab09de)) (q (w 0x47432f84df0a8d 0x1dd208ec6ef0366 0x14dc25741b3809e 0x6cc36641b58dde) (w 0x70431b41b389ba 0x105420b84230dbe 0xd7c02485f68383 0x704221836306ee))) (q (q (w 0x1aac29b81b3125e 0x114c26e86cd0b1a 0x6ce08e84db0dca 0x1a4a10dc28b056d) (w 0x1aac37781b50366 0x20ea0d9c65f0dce 0x1bbc2b186eb0562 0x11462b18c24869b)) (q (w 0x1245af445f8dde 0xdac1bb86cd0bee 0x2e431b446b86c6 0xa2c14b8287091f) (w 0x14dc2b086df0576 0x1a4c0b980e70b26 0x6cc35586ef08be 0x30920d9c6e70cbe)))))) (q (q (q (q (q (w 0x10c5af445f89be 0xddc36685f70aff 0x2bea2c6c36306d6 0x53a247c297091e) (w 0x123c15b85ad8462 0x1bac36f869303ea 0x117c2ae85610ac6 0x22b458b45af8dde)) (q (w 0x4dc0ca816312ce 0x1b7c34984530dca 0x15742b085630dd6 0x1bbc2d7867b08be) (w 0x16be26f811d0d56 0x6ca2e0c2311721 0xaf20d9c6e70b5e 0x9c09045ad8b5a))) (q (q (w 0x4862af84c709b2 0x8c43e582490841 0x157c0df86ed0242 0x6cc25384550d56) (w 0x1f2a08ec6ef023a 0x48635582bd0b5a 0x1b9436680491681 0x17dc0d684db09ba)) (q (w 0x4740dc865f038a 0x39c4c141b38d56 0x7b40d986ef037f 0x4740dc865f035a) (w 0x19ea0d9c6e70d56 0x11407741ed869a 0x11c409a8aa0869b 0x6e45a1865e8843)))) (q (q (q (w 0x16b608e81ad0d56 0x13ee0d984fb0ddd 0x16b4372848b0841 0x6e432f81ad004e) (w 0x1aac08e81c50bee 0x13ec37681b309b2 0x1f2c0a384788843 0x52455044fb8462)) (q (w 0x6b421084550b5b 0x7142fb81b90cbe 0x6cc25386ab023a 0x2b421e8912823b) (w 0x1b9a0d9c6df1886 0x1086377855f091a 0x24fc37284dd156d 0x108407385930842))) (q (q (w 0x123651886cc8843 0x9c5eb814703d9 0x1a4c22985970dda 0x1bac2ae848d17b2) (w 0x47437780e708a6 0x1bbc07380670842 0x1236545836083db 0x1374366804f05fa)) (q (w 0x114c375855d0b26 0x16be21086ef01ce 0x74c2fb83770e96 0x7b608e86ef03da) (w 0x158436f846b09fd 0x115426d848b127e 0x1bbc21081ed0dca 0x7b608e85970dda))))) (q (q (q (q (w 0x1bbc07385af00cd 0x19c49f86e480cf 0x7b40d686ef08b6 0x7b43b086e683db) (w 0x19e03386e509b6 0x18a0f6c0e703fe 0x1dac08988290626 0x1cd401c82e708fa)) (q (w 0x165c27786e30b62 0x12ec19f88fa83ff 0x2d22210c323145e 0x19c32f847f0912) (w 0x116e366836b08a6 0x4401d89950bed 0x12f40b181970f92 0x474033865f09be))) (q (q (w 0x197c26f845b1136 0x1b341b5845300ce 0x12ec18a81fe88b7 0x114c21086cd098a) (w 0x158436f855d0dd6 0x6ec2fb84ef0dde 0x29d4244886883ff 0x1084366845b03fe)) (q (w 0x158437586df08a6 0x1bbc27781ed0aba 0x7fe033865f023a 0x7b462588ff0cf5) (w 0x19c32f84df004e 0x165c37686e50916 0x16345a4446b823a 0x158436f86e50916)))) (q (q (q (w 0x7d4618847889ff 0x11c409a81370cf6 0x115c0f685630d26 0x7fc372848b08d6) (w 0x165c37686ef004e 0x19c32f84df023a 0x213c211863683ff 0x114c210845a88d7)) (q (w 0x1b9c0ff81ad09de 0x1b7c2ae86eb0246 0x13fc37781ed0ac2 0x1b9c0ff81ad03da) (w 0x165c37686ef0246 0x19e033865f023a 0x1ba42cc81b50d55 0x1654090411d80ce))) (q (q (w 0x1ba42cc86ab0a6e 0x48e08e869300ce 0x1dd20dac7cb1389 0x51c0da41ed97da) (w 0x1bbc2cc86ab0b2a 0x7b20dac0670dd2 0x115c0da81a50a16 0x1a4c0b980670dd2)) (q (w 0x14dc0158123023a 0x1ba42cc86ab0dde 0x16540de402b80ce 0x48208ec0670dd2) (w 0x165408e869312ce 0x19c37485990d56 0x1b942748490823b 0x474015865f01ce))))))))) (q (q (q (q (q (q (q (q (w 0x2714377402b8dde 0x19c37485990d56 0x8c454087ca8243 0x1ba42ca85990242) (w 0x9c28c81e700ce 0x15742ca86ed0562 0x1ba4377811d0dd6 0x2162015c02b00ce)) (q (w 0x13842484121809e 0x1bbc01586e701ce 0xa543724123823a 0xac08e84590246) (w 0x4744d286cc823b 0xac373855f01ce 0x1b9c2af89ed0dde 0xae37780e70056))) (q (q (w 0x1da41cc837311f5 0x105420b86df0646 0x2eaa08ec6ef0dc6 0x2ef45d54123809e) (w 0x201a0dec1ad036b 0x6f43e541ed92ca 0xac2ca82b90462 0x1aac29b86ef051e)) (q (w 0x1a4c03386e90b32 0xc5419181b2837b 0x1b342298a5d023a 0x13a427586e70dca) (w 0x17dc34980e709ca 0x1664355865f036e 0x39c2c980670dd2 0x6f437786930ac6)))) (q (q (q (w 0x171c2d1411d8056 0x107428c806b03d2 0x1bac15885b7082e 0xa3c0de865f023a) (w 0x193437086930ac6 0x166435586ef004e 0x19c37485950dda 0x2f64373406b8056)) (q (w 0x476035802b035a 0x138437284fb0571 0x1ac4b38595023a 0x19c37485990d56) (w 0x6ce1c08a3e823b 0x13ac2fb86e50d9a 0x6f632f81b709d2 0x27a20f4c5990d56))) (q (q (w 0x1b943668295009e 0x2b3c37384e109c6 0x1ba40f4811d05ae 0x1ac01581ad00ce) (w 0x165451382b8823b 0x1664355806b12ce 0x30920f4c0670dd2 0x114c4b141ff823a)) (q (w 0x1d8c09a81370dca 0xa1c33d81710fb2 0x2e40f381f503e6 0x7fc2b086df091e) (w 0x1bb437382d70cbe 0xa2c03581ad0b2a 0x7a414b86370056 0x1ba437785990d56))))) (q (q (q (q (w 0x39c08e8a1700ce 0x7042c1411d8dde 0x165437682b100d6 0x1bbc08e86eb0aba) (w 0x7b437380670dd2 0x8c43e5802b035a 0x1aac03589670572 0x19c37485950b32)) (q (w 0x13a453e86e48383 0x8c43e581c10cbe 0x259c5cb86170572 0x1bb42cc86ab00d6) (w 0x164c03386e90b2a 0x474375855d01ce 0xb5c0de406b8dde 0xac37381ad00d6))) (q (q (w 0x19c37485990d56 0x1bac2ae80e70b26 0x1b92015c6ef023a 0x138427184e5188e) (w 0xac25384590b26 0x39c08e86eb0aba 0x514484402b8dde 0x684349808700cf)) (q (w 0xab432f82b516ea 0x12c3fb406b8056 0x1a4c0b982b516ea 0xac156865f0342) (w 0x47422b81ae823b 0x197c0d0869300d6 0x2422035c02b055a 0x11540a3811d810e)))) (q (q (q (w 0x2dd40d08693168e 0xac156865f056a 0x18dc41a8b50837b 0x105420b84230dbe) (w 0x6f437582b10b6e 0x162c01385950dda 0xac0d0869300d6 0x1ac42786e6837b)) (q (w 0x24220e0c1bd0dd2 0x2e453f41e9801a 0x105c21186df0c6e 0x6f437481c1082a) (w 0xac0d08693004e 0x30da035c06b0dce 0x71c5e841bd83ea 0x6f422b8bd9142a))) (q (q (w 0x6bc5ed88a7101e 0x30c40a741af82e6 0x4344fe41bd83ea 0x7b631b81c1816a) (w 0x2c1c0de82b11032 0xac0d08693035e 0x1ac35585970dda 0x229c086846a837b)) (q (w 0x7b20ffc1a10d26 0x8d430b8b6b173e 0x1bb40de86e703fe 0x1aac2cc85970dd2) (w 0xac0d0869300d6 0x6f60258af680d7 0x1bb20f6c09911f1 0x44c08886e903fa)))))) (q (q (q (q (q (w 0x2dd445385990b2e 0xac0d086930b22 0x18dc05a81bc83fb 0xac0d08693052e) (w 0x7fe0fe86ef00d6 0xa0c0b68ba51791 0xac0d086930dc6 0x7f4377806b0516)) (q (w 0x1462035c1ff0d56 0x79c0fa86eb0562 0x165c376806b046b 0x162c01381ff0d56) (w 0x7f401581a10d26 0x1aac58781fc80d7 0xac035865f055a 0x1aac2cb86ed046a))) (q (q (w 0x7f4035865f055a 0xac0d0858b0d26 0x136c4c14027804e 0x1ae09e8b548057) (w 0x68415c41fd88a6 0x164a11ac28f03ff 0xc7c25f42b18342 0x24841ce42d7899e)) (q (w 0x8ec11a441d8a5a 0x11ae27086e488b7 0xac2238c1a1104d 0x15a4375448f8ada) (w 0x13ee0dc84ae8923 0x13fe14781a10b65 0x9ca0c9c1931125 0x158c13b42738342)))) (q (q (q (w 0x16360d08b7a8a6f 0x12fa137c26f0ec5 0xe122d7c1810316 0x68452043858706) (w 0x174e0ae89e68b8f 0x27ea2edc48b1691 0xa3c29b45e5882a 0x17de01d8b888a6f)) (q (w 0x192202fc09500bd 0x1c3a04ac6450a62 0xae230bc795101a 0x138c36c464d8476) (w 0x158437a467b8e36 0x215435d46e18abe 0x1bb611d862c8dc7 0xf6c36d836d0fdd))) (q (q (w 0x157437c474b8882 0x1f2e4a286fa8ec3 0x19123f7c1b71111 0x158420048078aba) (w 0x203604a854a8803 0x203e16782d3078d 0x1c9240cc04f1681 0x134c25f482786ee)) (q (w 0x1d862b0876089a7 0x20a62af855d0e35 0x18d241ac3d5014d 0x114c320483b852e) (w 0x21561758742908b 0x138c38b84530e3d 0x5cc5f3486989ce 0x134e0b884d29113))))) (q (q (q (q (w 0x110444dc3db0c09 0x136436b474b8e96 0x2e8c3cf48a989c6 0x2e843cf48ad8c8e) (w 0x1d2c45684230e56 0x17d41b586008e97 0x159c394479f95e6 0x1b4a3b0c7610dfa)) (q (w 0x23fe27588ad89d2 0x12122dac4230b69 0x157c34549138936 0x259e48d86f692c7) (w 0x22b62c989471159 0x111420b836d0d9d 0x7240d349478882 0x2a6c306498382da))) (q (q (w 0x2324308498990c6 0xab430548c990c6 0x4e40d449958c22 0xcaa4e2c1cf134b) (w 0x77c09949cf8286 0x10645c941db83b6 0x279e11d878283bf 0x66a405c80b0e0d)) (q (w 0x6e427e49ed8072 0x1b3c2b586d489fb 0x17de0db85f6942f 0x289e27584df0dad) (w 0x28c6354803b0be1 0x28d630384170bf1 0x28ee32182970e49 0x30aa520c5871169)))) (q (q (q (w 0x158c37e4a7f83ce 0x2a2e118822c9503 0x1a2a54dc1631711 0x15e415c4aa58ac2) (w 0x10c0a58ad2956f 0x2512569c0190102 0x1e0c51d4afb87b6 0x114c40a47838572)) (q (w 0x158c34f4a3b8e7e 0x15bc5404b078e4a 0x2d1e15685929503 0x2d5607f81070bd1) (w 0x1c625aec14b08a9 0x1c7a5b5c7250abe 0x1b8637086fd0ad6 0x2dd611d83db0a99))) (q (q (w 0x1bda5bdc1f30509 0x3aa5c4c7250ac2 0x2f6e03d8ba5807e 0x2f9e36a84c70dad) (w 0x1b6a376c6ed0c8d 0x2f2a600c6790476 0xaea560cac10476 0xe3c28e4c37855a)) (q (w 0x105c37a4c4783d6 0x2cc2d04c498e3e 0x15a434640b18162 0x16860c081328167) (w 0x1b52625c5650e3d 0x1e9a626c6910ada 0x1c723d3c2eb07b6 0x1c72627c6a302ce))))))) (q (q (q (q (q (q (w 0x1bea628c6a30ada 0x1bca629c71d0ad6 0x1a7262ac70f0ad6 0x157c3524c578ac6) (w 0x1b842c94c598ada 0x4a409681e298b7 0x31761b588d483c7 0x4444538c131821)) (q (w 0x1f0654087c098bf 0x2a0643985630fb9 0x31862b485630e51 0x3184352855d0d41) (w 0x318e2b085f898c3 0x181a632c5610de5 0x41435a4c6398c6 0x15bc3504c678c42))) (q (q (w 0x15a437c4c698ace 0x183a634cc690d2a 0x4ca635c6190ade 0xbac3884c6d8e0a) (w 0x18541f286da98df 0x2b462b58ad098e3 0x1a8a639c6f10265 0xf942f34c7587ca)) (q (w 0x110c638836d0c0a 0x40c2f44c778882 0x1ada60dcc1b0c12 0x61c22e4c79960a) (w 0xf943954c7b953e 0x31d43074c7d8c4e 0x31fe211864698eb 0x111422084171741)))) (q (q (q (w 0xd6e194835a9903 0x320e63b841718f9 0x321631383dd0ddd 0x320263fcc7f0e55) (w 0xdac3a34c819906 0x320e220844318e2 0x17e2643c3dd0c39 0x18d2644c6cf0076)) (q (w 0x189a645c61501f2 0x28d40818619082e 0x81c3cf843f191b 0x188407c8642887f) (w 0x301c07c863c991f 0x2f9c2c24c918266 0x306c2204be78dba 0xedc0394c939656))) (q (q (w 0xb3206ec0d901ba 0x315a08bc11703b2 0xc8c52e43b798b2 0x105c4b38a3498af) (w 0x1c642b6869e92cf 0x325e22989aa992b 0x1ca264cc00b1211 0x1c5a414c8291896)) (q (w 0x25c2625c6f3128a 0x326e20884130a46 0xede62c83b70e3d 0x275246ec8dd0459) (w 0xddc46a4c9d953a 0x328620b89fa993f 0x28d437e88b7128d 0x45a4a3cc771902))))) (q (q (q (q (w 0x259c4134117854a 0x209e2228441146a 0x293a4b3c3b907a1 0xb7c1fd4a358086) (w 0x4a45b289d898ef 0x2d961258c0a93b3 0x302e046814b1211 0x259e17c8afd12cd)) (q (w 0xd7a3aac7550c7d 0x445dd4ca396c6 0x259e2348966994b 0x11f2639c94518e5) (w 0xbe41e84ca788c6 0x1a442b786ce9953 0x32b617c87709957 0x2cce61784551665))) (q (q (w 0x32be0a0815908fd 0x4ca658c55d0fb9 0xf744b44cb38c7a 0x2e842118ba2996b) (w 0x1a8c3c7869e9747 0x1e3e0d0860f0bde 0x32de31083dd0dd1 0x32e62f483770c85)) (q (w 0x10fe3cf843f0889 0x32ee30783dd0d25 0x32f622289771971 0x32f4303891b0e49) (w 0x18241ee8636997b 0x33061038cbc997f 0x288c45b4cc39836 0x4340438266998b)))) (q (q (q (w 0x28360458a0c998f 0x32f2664c08b11b9 0x32f62cc8cc71836 0x332448e838b1989) (w 0x1f5c63a82070116 0x331c2cb8cbd07aa 0x6444a48a51197b 0x1e3c65e8c610b32)) (q (w 0x1e5a3c7c5990b2e 0x21c4fb49498296 0x1e3c65ec11313ef 0xfc04580f08f1f) (w 0x1e3e4be878e998b 0x164a4bec207087d 0x1664513897d04fa 0x220407680b70f82))) (q (q (w 0x954129810d010e 0xb243c7497d8f1e 0x33261cd8b84998f 0x22c07680f1017a) (w 0x25f466385991986 0x32f43c7825504a6 0x1a8459686a292fb 0x2cb60d0860f0d4a)) (q (w 0x2126045884901e1 0x220407680b7087d 0x81c2cc8cc3010e 0x9541298cc71092) (w 0x10fe65e897d0f1e 0x1e3e302803b0db5 0xaa2424cc170c05 0x63c13a42a9831e)))))) (q (q (q (q (q (w 0x9d6045890a831f 0x30a21a3c191068d 0x317c3f3490b88c6 0x9e60d0827892fb) (w 0x1f424dac1a11369 0x10ec6204c178dfe 0x288e2188a229853 0x2ca250fc56b143d)) (q (w 0x10d40cc4b2989d6 0x10c621889968333 0x215221ac2ad0e81 0x7d4618474189ce) (w 0x16362b6858c90ab 0x1fba27ec4eb09f9 0xacc4f347ef855a 0x159e2b38c46932f))) (q (q (w 0xada0cbc4eb032d 0xacc0cd49e7855a 0x10ce219874a9863 0x23a5c4e110c9) (w 0x114c29240018876 0x219608887b88877 0x25f2620c10d12a1 0x68460c45918b22)) (q (w 0x240e26d890292fb 0xd3a21cc43915a1 0x6845be434f8b0e 0x15962b2874a95a3) (w 0x1d2e0768ae701e1 0xe7c1d582df07d9 0x165c66043ed95ca 0x1664088811301ea)))) (q (q (q (w 0x16646604ae7821a 0x209e2cc882696fb 0x209c1ea80030151 0x2b9c5be807d01e2) (w 0x2df605d89fc904f 0x209a60cc5211835 0x2df45018c190b2e 0x2b9c4fb843f15ce)) (q (w 0x3b41128284904f 0x81c64980b5053a 0x2df4413825504a6 0x2b9c4fb843f15ce) (w 0x2b9e5de87a4904f 0x2c2e04580bb1615 0x22c573c22d15ce 0x209c21f8c198592))) (q (q (w 0x209c045843f0e96 0xa6c0a58b328e97 0x24241158b6504aa 0x209c045874b03ea) (w 0x10642f44255887e 0x61c099443f8bf2 0x17bc081860e8e97 0x99e0458266904f)) (q (w 0x311e34d82eb0d21 0x317e303855f0bfd 0x17ba0ddc1bb11a1 0x15bc2fc4c938ad2) (w 0xec6144cbd8bde 0x330e26389029983 0x18ba5b0cb610d25 0x30a2663c6950836))))) (q (q (q (q (w 0x246c2f74ccb86de 0x1a4a666c1a10d3e 0x139c36b469387b6 0x164c39bc7370e22) (w 0x1a7c661869a999f 0x2efa661c69d0d4a 0x292a668c29b02e6 0x292e60882990536)) (q (w 0x334e38d84e10e25 0x335638f84e10e2d 0x1b72235c46b0dcd 0xf6c3774cd789ce) (w 0x1a74270869a99b3 0x18fc270864099b7 0x1bcc27086f499bb 0x33862ae872499bf))) (q (q (w 0x2e62671c55d0e55 0x33960fa8455161a 0x308a673c27d1479 0x31b45e785490916) (w 0x330e0d08cc28a93 0x3292218c4310bdd 0x173c455896702aa 0x2e14198895a92cf)) (q (w 0x22c07680f10176 0x33a612a8670994b 0x1c5a675c4e30da5 0x15bc3794cd799ae) (w 0x136c34d4ced8d36 0xf6c5e54cef8d3e 0x15a434f4cf18fb2 0x1c8c1ed86e899e7)))) (q (q (q (w 0x33de2b486a299eb 0x12443494cf98e4e 0x1a8a248ccf907b6 0x74c6664cf98d26) (w 0x1316262897e999b 0x199c3358a370cd9 0x95440b8a378cde 0x306467dcce90b32)) (q (w 0x2b26564860a9833 0x95440b857b0cd5 0x15ee07a8ce90b32 0x30642bd82c91419) (w 0x2eda2bdc2c9029e 0x16643358ce9178e 0x205e12a881719f6 0x23aa133c27d04cd))) (q (q (w 0xf94305808504a6 0x9543378a3707aa 0x94e40b8ce90b32 0x94c40b857b1949) (w 0x11e4224876484a7 0x199c42a89ab0916 0x1664335866f19ca 0x11244b044798b1e)) (q (w 0x292c5cc84c717d2 0x325c4ec8b0d0cd2 0x19ac2c5858f08f2 0x33a42cc82550052) (w 0x3042129c25303ea 0x6d2129c25304aa 0xb32164c2cb0592 0x11e6668817317ea)))))))) (q (q (q (q (q (q (q (w 0x15ee114819d0505 0x23040b685491795 0x92c1638251057e 0x2ccc5b2424b8462) (w 0x9460fa814f057e 0x1c343828c9f0e01 0x15ec23c8bd30bf6 0xb2c0e381d3039a)) (q (w 0x94422b8599035a 0xb040da4479859a 0xb0612982c908f2 0xb0412885990495) (w 0x7bc3e8424b84a6 0x9460a3822912ca 0xafc5d6816d1181 0x9142308251058e))) (q (q (w 0x92e12985990496 0x164c0d08cc30d45 0x8b40ce8bbf0c2e 0x94c0e381ad0b32) (w 0x21c22b824b18c2 0x305c0158c6c84a3 0x6440f888730fa6 0x9445e481cd038e)) (q (w 0x6d412985990496 0x92c528402b84a6 0x259423087d103e2 0x94c0a382450452) (w 0x2c22015c02b0b32 0xae0158253058e 0x17c20e3c2491721 0x34403042458206)))) (q (q (q (w 0x41430740d180c6 0xa3c5cb424b8d1a 0x94e022894a84a3 0x184215fcb050c61) (w 0x43c5e24245848a 0xf6c1e780268583 0x79c13c42c787aa 0x11e608a80d88593)) (q (w 0x13d622284f50579 0x1526346856f0d59 0x164a2bdc5690d21 0x15bc37b44f589ea) (w 0x13ec395466b8d3e 0x205e0848bc48ecb 0x215635884e10d65 0x21ce0e881390349))) (q (q (w 0x230634d84e70d21 0x1aa2475c28d04ed 0x33ac387494b933e 0xd661b9835892c3) (w 0x27665da8563188d 0x28de35d84230c61 0x258427084e70da9 0xe2c20a840c92c3)) (q (w 0x2c162b186dc9497 0x2c2608381050bcd 0x10a2586c5630d75 0x3f42f84b65920e) (w 0xac25aacb550c62 0x92421a4bad8f82 0x297417e8456976f 0x1e625e3c3231106))))) (q (q (q (q (w 0x514090479983ea 0x6ac0ab88d6982f 0xe844794c198352 0x10d42fc43a195ba) (w 0x31b61738990988f 0xce616f833914e1 0xcaa1dccca70771 0x2a5c56e432b95aa)) (q (w 0x325e1cb89ba94e3 0x1a2c2f68af50ce5 0x2bd603f82528bdb 0x327e30081010c41) (w 0xaf2652c0f51721 0x2245654ca79312 0x334638282e49987 0x8fc4bec07912f9))) (q (q (w 0x279e14589e699cb 0x12ea674c0891379 0x3b2675c46108ca 0x3dc3174cfb80f6) (w 0x232433a40f78c1e 0x1b7421c86fc99fb 0x137438c4cff8e3e 0x2cdc37a4d019152)) (q (w 0x65e0b38196966f 0x164a3a7c00f0e9d 0x1d3c3d24d0392c2 0x296e0738a5a9a0b) (w 0x1bec35682510c31 0xa3c5f342518342 0x41c2fa4be78d52 0x41c3564d078d52)))) (q (q (q (w 0x41c2ff4d098bf2 0x24e607389389a17 0x1ab2158c0e70561 0x41430f4925924a) (w 0x39c2204d0d8d66 0x1ab41478b369a1f 0xc5c1388438966f 0x41c47385ee84e3)) (q (w 0x2182688c68d0496 0x6844d34861847e 0x262411a49a781ce 0xb6416d84289a27) (w 0x345e03f8aca9a2b 0x2e5c30a8d198212 0x1aa414785950db6 0x187a68dc42b0342))) (q (q (w 0x39c4ff4d1d91ce 0x347e0638b1893ff 0x347c4478b231a25 0x4244474b238856) (w 0x2c8a690c42b1a3f 0x1cc41584b238b2a 0x9b43e08b231822 0x2c545844b2381ce)) (q (w 0x2c22690c0f51a42 0x27f268bc0f51a2e 0x239c1284d2381ea 0x30443988d17134e) (w 0x16541368b231a42 0x138c4d3425181ce 0x346c12886b30d5a 0x12ec291891484a3)))))) (q (q (q (q (q (w 0xeac2148343066e 0x245604583cf07a2 0x24542158d191a25 0x330a48ac2510b2a) (w 0x1ac248ac91501ea 0x10a41a188cb12f2 0x245435489bb0756 0x9b43e081a104a2)) (q (w 0x1b72128c59901ce 0x21a42c94915927a 0x1c421483430976 0x245438f89bb0756) (w 0x345413687c10342 0x94437e86dd0e1a 0x3084303407181ce 0x94607386dd1742))) (q (q (w 0x21a635484e30d65 0x245637a84e30d9d 0x232c229834316c9 0x25e61368bac9197) (w 0x139c3584b2381ce 0x39c5104b658d52 0x30ac0a685829443 0x22a468086d4829b)) (q (w 0x2eb607389790b07 0x2eb2565c0c71595 0x131c1384bad80e2 0x25c41c583cc84e3) (w 0x1cdc229890713aa 0x1c459180e7082a 0x22c56543cd975a 0x11845cc4acb9a0a)))) (q (q (q (w 0x13744bc4bad8262 0x1c437b86cf12f3 0x269a1e6c0e7079a 0x333c46580710b06) (w 0x1c413687c10342 0x9c43594c2181ce 0x9c614786a90d6a 0x110a1b3c04b06cd)) (q (w 0x1d3c4f8444381ce 0x110c07a8d09124a 0xeac214833d068a 0x1b3c1b584151376) (w 0x165c0388c210dee 0x25e436e43cd879a 0xf3403880e70e4a 0xf3668f8c1080e3))) (q (q (w 0x9b436a89a709ca 0x13ac1e6492581ce 0x10ac1368925134e 0x34541d883fb1196) (w 0xac21e6c0e700e2 0xf3436786f509c6 0xf36465826d0f82 0x2496687884f18cd)) (q (w 0x9c449289dd0e31 0x16542c18be7166e 0x105446583cd07de 0x1c41ea826d0f82) (w 0x262c076427181ce 0x9b43e0810901ce 0x5340568ba4879b 0xa3c22080f51a12))))) (q (q (q (q (w 0xe2c1e583cd0d5a 0x9b43e0845513aa 0x53607383fb07aa 0x5d4050822f105d) (w 0x148c0258003001a 0x3b407880cd1492 0x1fc08484bb097e 0x10541fd814d079b)) (q (w 0xd0c68a842b04da 0x1c41d88429066e 0x26e430a414d84e2 0x319a138c0e70d52) (w 0x10546878595172a 0x24961f783d50342 0x22c3d280c701e1 0xfbc492827092f3))) (q (q (w 0x53420a87c107aa 0x160a0a6c26d00e2 0x1f042c942718b32 0x5341388b22924b) (w 0x269e2cc873684e3 0x232c13687c10562 0x33fa0a6c14d04e2 0x42403f80ed015a)) (q (w 0x9b420a83fb079a 0x1c3468a8a770856 0x1c41d884290686 0x26e43134271829a) (w 0x105435d827107de 0x39c038814d07aa 0x2e542cc872480e3 0x1b7413687c10342)))) (q (q (q (w 0x247a038c071029a 0x118c4c6414d85ea 0x39c641427188c2 0x7fe14681fe879b) (w 0x912146c08d1455 0x2d3c30a42459612 0x253c0fa88bc9373 0x27763f38592917b)) (q (w 0x27724f8c0e71a05 0x23442f849dd917a 0x20ee41d86dc91a3 0x28ae073858318b5) (w 0x1a7435289330d3d 0x7a407849338d22 0x29661568a5894ef 0xfea591ca830c4d))) (q (q (w 0x264c68a83b10b2a 0x235a59bc42b0212 0x2c542f748d783e6 0x17ba5d2c41513fe) (w 0x2e94125810715ea 0x1c459b86910d1a 0x251e0738946974b 0x235e14388d70509)) (q (w 0x16b25f3c1f51701 0x280c5d24c2183ae 0x17c25d2c42b166e 0x320e3548c5b93fe) (w 0x1e44348893d0d39 0x333e0388ba51987 0x10ac6678b371405 0x333e0738b46966f))))))) (q (q (q (q (q (w 0x1ab433086f509c6 0x2e943708b370d9e 0x1e4c1ea8aca966f 0x1a74346893d0882) (w 0x110607384150d22 0x235c02581d11889 0x34e05a8a0301a6 0x10a4170842b0882)) (q (w 0x2cdc22a890700e2 0x11040698d108883 0x10ac038842905c2 0x110659b8455120e) (w 0x22f4565c7e71849 0x330c370845512c2 0x115448380710882 0x2e3c30a4441966e))) (q (q (w 0xf2c4d048bd8cf2 0x11062ca84408797 0x1982069c6f101a5 0x1ab434a80d3168e) (w 0x2d441640d381ce 0x258422080d2905b 0x1b842158071166e 0x160c61240d38b32)) (q (w 0x2686069859a8883 0xe4c2ea81c311a9 0x213c1b582930956 0x1a94346869f062e) (w 0x192c348869d0d2e 0x8545e841c388d2 0x3340b685570936 0xa1414182ff0f46)))) (q (q (q (w 0x2fca066c51f0a46 0xa8409981490936 0x26ec23080cd053e 0x33620a85130386) (w 0x15540e1c2ff0f45 0x4f448940cd819a 0xa4e0a48486842b 0x1c4066839385fe)) (q (w 0x33621589a101a6 0x18542eac1051505 0x1aa4325c6d70cf2 0x39c20a898a8d2f) (w 0x28741c58523050a 0x34c22489330dc2 0x50c242484f80e2 0xa845e8849b05fe))) (q (q (w 0x1124499884f053e 0x10ac4d080d300e2 0x244e0dc8c5c909f 0x1a94346869f1822) (w 0x24ce07386910d3a 0x3ca50ec2ff14e5 0x22414383470f1a 0x2d406e85830216)) (q (w 0xd1460587e70052 0x37607383ef158e 0xd160fa83cb1259 0x4cc24d81430905) (w 0x287406e82a105fe 0x10a41708933158e 0x2684066884f120e 0x336069842b00e2))))) (q (q (q (q (w 0x302c06ecaa31729 0x1b3c37b86950dc2 0x3360698071019a 0x1a746088c131279) (w 0xe4a1e5c0e70d22 0x1a7c18b84ab0892 0x120e348869d0d4a 0x31c14285231709)) (q (w 0x734157815d059a 0x5241c98485094a 0x31e241829d05fe 0x39c60882550795) (w 0xec404183fa8797 0x262a1d8c9bb07a6 0xec41c584150dc2 0x120e0738d1505fe))) (q (q (w 0x120c14285230ed5 0xec403883cb053a 0x10a41708d1505fe 0x345406383b10756) (w 0x1c406980cd0856 0x58c56740c785fe 0x129425681cd0763 0x5241c98bf30892)) (q (w 0x95454a8b948797 0x131c68a83cb0cc2 0x1b3c37e86f50dee 0x34c2c186e1018e) (w 0x3342cb80e7019a 0x1a7451086a4818f 0x282a066c4150d22 0x2c8406643cb816a)))) (q (q (q (w 0x1c421589d50716 0x27740638455120e 0x27541c580cd0b06 0x34c0638455120e) (w 0x70407380710dc2 0xe2c2158071019a 0x31c22a890713aa 0x1bcc2458a24819b)) (q (w 0x1bf437a86f70df6 0x31c06980cd0d9e 0x120e3c9893c819b 0x120c256c04b12f1) (w 0x1a4434e868d1266 0x1c459084838b2e 0x1e3621580d3019a 0x34c3c687e71455))) (w 0x1e341a289748f1b 0x10ac06980cd0906 0x165c063845500e2 0xc7819a)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,155187038290201026915322813789035655872546),(19,1753174),(20,95663820357678),(21,136352395354206),(22,517963990832963606),(26,544755279439118145865691332752),(47,537328847096122237376208683148),(51,1094477526070583446),(53,1121523315976298665),(56,8966113035201688485947),(74,1089956879851757596),(76,12416393279),(82,65289853522526062886723734),(88,14942272563558670942235),(89,864793391291850816),(96,968369587530244159),(99,73450877613230597279957083),(101,1490998),(102,74962366987690655144927438),(104,62871116281940435107168392),(105,73451135926196073838338254),(109,9003105606939157643476),(110,65893541538443804464070735),(115,95),(116,132505044328590),(123,6862891440529069260833),(139,869295894763380881),(142,133603213631654),(143,68727060914238),(144,1053956124741853350),(145,113811735838895),(146,14905419600110310195234),(166,1026938926232314009),(167,133603213639863),(180,10994736874783114616842),(181,725115278295760944),(191,806211411226935378),(199,16108069005),(201,34760712756848120325087279),(203,32341680539510592244146190),(204,66525755678752),(208,516155),(209,792729753094504593),(215,1058452027854938175),(216,136904835522726),(217,132506654990481),(218,101167352119471),(221,4612194984014454841361),(222,12282355866),(223,8389509179),(224,12953542813),(225,127558852731055),(227,4464621008332886638617),(237,1085492866602901649),(239,50033684906013),(241,1080963428250927248),(244,1094477526070378639),(246,1116998273120706623),(253,1058442681200779430),(254,9187573052624927580329),(255,292766415130460189),(257,864795044317855900),(259,136353804386393),(266,1121523314097250473),(269,851216067862134832),(282,562985691509096480),(286,1040455771086053542),(289,113812004118673),(290,105563317993505),(293,864793393237540897),(296,7600707144891780120623),(297,96217536315537),(298,106115153772591),(307,118209782218815),(308,102816753819818),(311,37178933357983199677308966),(312,1892581),(313,549472143847866410),(314,118209782366271),(315,549472143847800858),(316,549471593488007194),(318,14429921343),(326,118761685852343),(328,4612231017210392829981),(329,127008761233583),(330,127008761307311),(340,15906078861),(343,128104850071694),(344,8188182587),(351,475416127435712008451416121370),(352,100615649960081),(354,6899906538516851638414),(355,115458788237401),(356,806211407468380186),(363,1085496716705767594),(372,4612231017210124361753),(374,8966104026902922125513),(385,133605361385687),(386,1094495120404390089),(392,4464503913093844484121),(396,12175328513094859710474),(397,127008023134391),(402,8670987648019868508330),(405,8523413694331284431046),(406,47834259185689),(407,4058707085713667104838),(408,133055538471123),(412,8929291605748087439565),(416,53199082463666751791022216),(419,1080969473349263407),(421,127008761258167),(422,96218006110353),(423,37783396492999086425473112),(428,8892357580805170086086),(429,70730204164734479723208846),(434,8855495625551522644155),(435,96217804783761),(436,74962256293718160435363990),(441,1085492868750647503),(445,103916332564659),(446,1085481323207401670),(447,1085485721589465289),(450,1085492868750647441),(454,1117024664487215287),(456,62128313196576),(457,127008761372847),(464,1089990971021189270),(472,11812593707),(475,15704998011),(476,9150666051479267909830),(477,8707921672962785788108),(480,396364601467985990),(482,10738679953),(485,118210050629774),(486,9150666037730405482528),(496,100617059246143),(497,101167352037529),(502,8929278094399113904282),(506,1121523315976560841),(508,1121529911972421813),(511,4501419935184466886730),(512,601692660903777071975251804186),(514,4501523517975896342554),(516,121510397894811),(526,1094498968896454834),(528,1080993118353580239),(531,1026942225773822109),(533,14832844956),(534,103915862737067),(536,56220363837385566910365728),(537,9150512887854747279392),(538,292764765259038737),(539,517963990832963654),(540,481935743771074586),(541,1099011915513651410),(542,113809990828177),(543,981870490338172944),(544,1080992567254794302),(545,6174670880),(547,544997683493019665),(550,194620672491619),(551,12282306713),(552,68726859219003),(554,15705358563),(555,16242229475),(556,16242262243),(557,4612230989720387510304),(558,1094504467595583690),(559,67077793103919),(565,1053968771004096598),(568,517946946456313882),(569,4464621031426389229606),(572,56825306493165181198278796),(582,8671010159970154307726),(583,60480320946235),(584,9150675049329988690009),(590,1117024664621465800),(591,1117024664621465768),(592,1080992019110232232),(593,1117020816129196200),(594,1117024664621220008),(597,563012083009732682),(598,995413727431221405),(599,562985691509030944),(600,36876296263881448235851818),(602,1067478470241165512),(603,11745304609),(608,2398355985747641892881),(610,1067415241073942608),(613,3948013102774872055822),(614,616567892894588971334980010152),(616,1085496717980573866),(617,1058458625931436205),(618,8892375592454766067885),(619,131957301805228),(630,118478862892864009660907566),(632,136354006221005),(634,302091525208421138712465178656),(635,409875948830457885),(636,972886933268275348),(637,4612194960923368480800),(638,508966136822898735),(639,833234654902837280),(640,68725584314442),(641,127008761307319),(642,129207784317098),(653,101716571013289),(656,101167351988377),(661,1116998273120755879),(665,837765749569536142),(666,8523287566047618203704),(667,562985691508981786),(670,544999332425162777),(671,134706416484532),(672,136355885252788),(675,68726859587646),(676,981890284366291008),(690,517972787932512298),(691,4243192539750297198647),(701,927843786075037774),(703,1058466322915647633),(705,131957100494959),(708,105565331251263),(710,58830180802607),(712,100067236323391),(718,1751936541212688394),(719,127008760971415),(720,1026919682966642856),(721,117269494144196338226946082),(722,15089887040847405711394),(723,14499591248083033849922),(724,3187043),(725,133606032556210),(726,127005405601937),(727,129206173704365),(728,62127709175822),(729,833201669352685600),(730,563012080056377361),(731,563016481593065532),(732,8412701696994047139994),(733,4464404833902377828377),(734,15052993570294320398402),(735,127558852665510),(736,833228057832972320),(737,127558852665527),(738,2711851),(739,63229301342267),(740,563001635836788765),(741,4612231017210057252889),(742,4243165518152532975642),(743,1044962122311327951),(744,1058466873409659037),(745,1040455771153162409),(746,508942495712141337),(747,1085496717980950733),(748,120407060496417),(749,4464621029225822289967),(750,100617260548239),(751,15503851727),(752,1053945129088696474),(753,16174932169),(754,121503618818080),(758,56221765875503560011464736),(763,4058639516323945988113),(779,131957100691567),(805,72543150055174819117801519),(806,4464404833902378016800),(817,1094503917571063974),(821,1080983769819603056),(829,1089999766509469807),(841,963872582959571002),(843,72543150100227313032085551),(880,15705260155),(881,981890277789138976),(886,9150404801458388541468),(918,1094495120471548102),(919,864786793550454801),(920,128656685785135),(921,495439944778072134),(922,62127709175878),(923,131956832059503),(924,125359158403281),(925,113813011112078),(926,127008090284185),(927,131956831797359),(928,3800470679781707800623),(929,4058747620858488348719),(930,1117019161626460249),(931,1117024659184681049),(932,932357836364963985),(933,1067478468093370536),(934,1094503917638443206),(935,14497276047),(936,118761685909711),(937,1026940026482163865),(938,69518990556991509095972892),(939,950326597759229978),(940,56524034363536096271450254),(941,495447642164674619),(942,1080990364070625361),(943,114363102445735),(944,16242131067),(945,544971292731129894),(946,74957828543627195104747552),(947,118211594543306),(948,1058466873409683663),(949,74962256293719262832951494),(950,1094495670428688586),(951,8523422700980246069390),(952,8412692695292820635790),(953,1026937277300465809),(954,1058448728514674830),(955,1058448729051619470),(956,33249260347934903160397866),(957,1094477526137757846),(958,101167352111254),(959,101167352111257),(960,409868252249038874),(961,72541304853796812260499488),(962,1080983767806247005),(963,279807698138857391678005043242),(964,66528238821432),(965,544999334170386519),(967,9150512881256066572303),(968,105565599940671),(969,102266795728959),(970,131956831281259),(971,12349530278),(972,8966158060200966676649),(973,481917598943272974),(974,102266258858047),(975,131955220938833),(976,981902377316458576),(977,127558852591791),(978,118209782169742),(979,544992185599778838),(980,1117026313418776754),(981,34156212980577554080808998),(982,544997684231733304),(983,102266998014131),(984,7121289985950064312462),(985,7490080713748104462364),(986,1044962122311065775),(987,1026926830329102489),(988,118208238657678),(989,113811198836890),(990,864791193610469439),(991,797172872199495712),(992,14631256187),(993,1040449725382910154),(994,132502896615590),(995,133055739773139),(996,15503999119),(997,9150566914006234890272),(998,1040432131183337622),(999,1117010367546597430),(1000,1026926829993599151),(1001,869293696008290350),(1002,113811266068650),(1003,1116978479696125980),(1004,963869287847886934),(1005,14315123807345938333762),(1006,98967590600828),(1007,1080977173152391232),(1008,16309330098),(1009,120409073827982),(1010,129207784546474),(1011,105565331505215),(1012,1062978718233223343),(1013,113811198787734),(1014,1094504467595583658),(1015,4464404830053214715921),(1016,1085494517078286505),(1017,113810192154769),(1018,1044962120432017583),(1019,1040432130981970062),(1020,85766269542459),(1021,563013182722654270),(1022,783712101432008750),(1023,1053928081825734717),(1024,927847083804196911),(1025,927847088032440384),(1026,121508115734677),(1027,1089956880120242204),(1028,116560246309013),(1029,15369650290),(1030,8928926759743652298780),(1031,51682885525526),(1032,1080978823158759568),(1033,8855414550312466382990),(1034,131957100232815),(1035,100615851294873),(1036,127007485984943),(1037,131957301846188),(1038,131955691233424),(1039,563016481593032760),(1040,127007553347726),(1041,4611978786491785805853),(1042,4612109407376003186762),(1043,837753103238774817),(1044,16242262139),(1045,86321998798998),(1046,118210050629785),(1047,1116998273120780461),(1048,11745312918),(1049,8486484158686758821927),(1050,6789090952341407989849),(1051,66528238559257),(1052,4612235521361185693788),(1053,927827290380312637),(1054,981897974370648096),(1055,118211393175694),(1056,102816753819802),(1057,1080983764853260320),(1058,8966158076141804273692),(1059,752161617823416390),(1060,8929151952371149299727),(1061,9150639008432972570679),(1062,4612231017210325721117),(1064,114363102060686),(1065,8855495625550381531290),(1066,1053968769527701568),(1067,2398355982998258786326),(1068,1053944579131490446),(1069,121510196510876),(1070,806178421918326806),(1071,56523849801464235422056480),(1072,571996609764109536384212213782),(1073,1116976274834137143),(1074,118210453250190),(1075,100616052613262),(1076,1053955575388168256),(1077,563012081935695919),(1078,8929021365024385925136),(1079,1089970077414260850),(1080,120960977617083),(1081,1085468127255675049),(1082,544999332492271641),(1083,563017031415726109),(1084,1026926830597660840),(1085,125358755668143),(1086,33249260347934903093248014),(1087,72844311567401956903420048),(1088,13892845718),(1089,1058466322848465038),(1090,11745362070),(1091,8412701699742960402574),(1092,1058448728514674833),(1093,96216797241383),(1094,109413219557518),(1095,11745362073),(1096,1058448728581857422),(1097,517946396499173414),(1098,102266258841655),(1099,475415824909109195216723107869),(1100,4501523521823851372599),(1101,1116971878398484496),(1102,34156212967058508525740046),(1103,4501523518525920698394),(1104,103915594293390),(1105,96218677321870),(1106,48383880978464),(1107,102816552321087),(1108,131955220668523),(1109,1040455773166624934),(1110,8486430082506150101039),(1111,1058448728716075162),(1112,102816149790893),(1113,292768064330924057),(1114,4501528034769931788338),(1115,1117012564556595289),(1116,1089984367642452046),(1117,1058466323049865370),(1118,7600878297068635430960),(1119,932350685579051054),(1120,1035941176476033082),(1121,544992735355404313),(1122,13893189830),(1123,563012083009781840),(1124,1116998270905163831),(1125,8966176092743700005070),(1126,13892903066),(1127,986404330495197326),(1128,475412501027287136226008105008),(1129,1094495120404332698),(1130,563012083009585200),(1131,73450656103665879947215002),(1132,7084252354570109820987),(1133,544999334170386488),(1134,968389380955103382),(1135,14430126247),(1136,8412710711340798935190),(1137,114363102478511),(1138,396364600662482969),(1139,1253521),(1140,105562713473088),(1141,4501298320399321505818),(1142,113813010833550),(1143,8855301946026721869968),(1144,11745444006),(1145,118211594543254),(1146,8966144560948835467414),(1147,4612235524110098907218),(1148,1116998273120706712),(1149,13960339658),(1150,594269253753459171456334299278),(1151,126457662529583),(1152,14698152093),(1153,544997684567400496),(1154,113813011087535),(1156,1094477526070509718),(1157,1094502817254269082),(1158,34156212967058508257304590),(1159,1094477526070542490),(1160,1040450275608510671),(1161,4612194984014454988847),(1162,1053962173397459034),(1163,7933045809333962743950),(1164,864790096045736000),(1165,508958440845213713),(1166,1094495120471548054),(1167,1026938926232289433),(1168,133605831123122),(1169,1094498968963555482),(1170,981886980730896446),(1171,1058466322915647686),(1172,553993337540182041),(1173,544997684231462937),(1175,133056142303399),(1176,121510465020114),(1178,127007620407462),(1179,120409141239986),(1180,414381198463688733),(1181,534855082416361340200658010191),(1182,58829979639870),(1183,67077793439806),(1184,544997684231471129),(1185,128107534688406),(1186,68725584363552),(1187,9150566958538603757600),(1188,15503655095),(1189,8486466157489234174016),(1190,113810192122001),(1191,1099011914909311159),(1192,120407261945998),(1193,4612235493320014839850),(1194,127006479278143),(1195,47833453879321),(1196,2398355982998929932313),(1197,127008090284182),(1198,14430036122),(1199,1089973926376063130),(1200,128658297176175),(1201,100063813394486),(1202,1040432681274704047),(1203,9150666051479267893455),(1204,396360202146021393),(1205,1117024664621359281),(1206,1089990971020722319),(1207,8080583716078216740896),(1208,1080993118353596618),(1209,3800425643785434161174),(1211,563001636373659677),(1213,9187568539678377894089),(1214,4243142982560129671193),(1215,508966138500931664),(1216,549489738181656602),(1217,842269349196734606),(1218,101167352135847),(1219,6789122479188201341073),(1220,1116992773347090489),(1222,15571149026),(1223,13355925646),(1224,544997684231815238),(1225,15503917271),(1226,864786796167815192),(1227,4464621008333423632416),(1228,292768064666533913),(1229,562985691509096473),(1230,111611974123661),(1231,8486466149785069477952),(1233,4169256928723025002513),(1234,824255500577480846),(1235,126457663201391),(1236,129207314809039),(1237,1117026313418793143),(1238,423388948413816861),(1239,1022377595532795974),(1240,8634058125577939419334),(1241,963865983741968409),(1242,562999985160208413),(1243,10067492897),(1244,7600743156095136677953),(1245,14497276114),(1246,13892796566),(1247,128655344132262),(1248,129206576603341),(1249,114363102445713),(1250,824254950418817166),(1251,981890834122326158),(1252,508963388580814922),(1253,614091710584585833374241325254),(1254,13356171447),(1255,127008761258153),(1256,549489738181656650),(1257,48384350765126),(1258,1117026313418997970),(1259,824256049930616982),(1260,8486430117692468551751),(1261,1080963977804906559),(1263,127007486197935),(1264,109413689344166),(1265,68726859456574),(1266,106113140965518),(1267,851216067459416111),(1268,8375664079363223412878),(1269,15503999081),(1270,5276264235127957438502),(1271,1121529913046376658),(1272,1053968770467315774),(1273,100617260753049),(1274,1080992019110232231),(1275,12282232977),(1276,14429716625),(1277,62128581632032),(1278,1310874),(1279,50582836740113),(1280,1094473127419191359),(1281,12550668445),(1282,13355974798),(1283,12282232974),(1284,13893034144),(1285,14429667470),(1286,127008022921399),(1287,13892845721),(1288,13892821145),(1289,15503908953),(1290,8671010152272834715817),(1291,1053962173397557326),(1292,50583373611033),(1293,14497276102),(1295,481939042305957930),(1297,50033282474013),(1299,131955220668463),(1300,7896161342679785365682),(1302,8966198612941531087050),(1303,8855495625552529318092),(1304,7600923328665922953231),(1305,517974436596113470),(1306,1026938926433222801),(1307,105563586011200),(1308,1058466323519676623),(1309,1094506666081501295),(1310,12349530287),(1311,127007553347729),(1312,4280162600086766542898),(1313,14429839520),(1314,11812593830),(1315,1089973376687325334),(1316,118211594076303),(1317,120410079993939),(1318,47834124779545),(1319,1026938926433222798),(1320,133056410632375),(1321,1094503917638443174),(1322,1022377595465416742),(1323,837769594638655542),(1324,508942496047685664),(1325,10805280848),(1326,1058470170803519662),(1327,972895730301067417),(1328,118761685901462),(1329,1085496717980852429),(1330,1044962121573015718),(1331,74962256293718159898493070),(1332,1121521666105204940),(1333,8670987640872774353070),(1334,1053942376617959478),(1335,1121521666105114777),(1336,968391031765991599),(1338,133606435258599),(1339,1094477526070460566),(1340,1058449279075893421),(1341,563012083009675324),(1342,127005942538393),(1343,806211407535628314),(1344,837768498281513083),(1345,4169256924873861890073),(1346,1094478076094898330),(1347,10738671758),(1348,563016479981961241),(1349,100616455241785),(1350,1058459725644292241),(1351,120410617757883),(1352,102816485294234),(1353,8892398110452433166478),(1355,11812593815),(1356,927841586246377526),(1357,6309281904905026920462),(1358,133605831155925),(1359,1094503917571096746),(1360,96768768655505),(1362,100063813263414),(1363,869290946491195534),(1364,1058449279075868826),(1365,4243165518152533008410),(1366,1094503917571219669),(1367,1085496714558021774),(1368,119861331804371),(1369,109413152407694),(1370,1085463728604979342),(1371,37783470180869797893832736),(1372,114363102445743),(1373,8634058125027915120782),(1374,1094478076094881962),(1375,8670987648019868377263),(1376,74960116241692341310070841),(1377,67626139844688),(1378,8966176092744169758924),(1379,1121529913046163637),(1380,430849077464688680193537343517),(1381,864791195691204718),(1382,1040428282691272873),(1383,11812593834),(1384,35738087718941),(1385,1040445325658235025),(1386,118761685827751),(1387,121510666354899),(1388,55314481242008778347135058),(1389,941365585442832528),(1390,118211795869846),(1391,842269349196808334),(1392,2398355985748178763801),(1393,14429716634),(1394,1053962723422486682),(1395,8929192508411994366102),(1396,1094498968359354550),(1397,1053962173465280687),(1398,8929093429220057890970),(1399,1040432681274695830),(1400,8966135553749580988598),(1401,131955220422673),(1402,118209245290641),(1403,12282183822),(1404,864791193677455376),(1405,563016479982411808),(1406,125908511481958),(1407,797205857883873312),(1408,100617059385486),(1409,12282355882),(1410,113257952690235),(1411,131953878589552),(1412,83572547919905),(1413,8929192508411927126171),(1414,105561371181115),(1415,12953510066),(1416,105565600006207),(1417,6863008549519725232191),(1418,118209245347985),(1419,120409141239978),(1420,14429839514),(1421,120410953179311),(1422,47833453633558),(1423,100617260753046),(1424,118210050777245),(1425,45943756446828684319776800),(1426,563017029738184730),(1427,7084360467906450227263),(1428,463918595676954641),(1429,14631010397),(1430,9150675033934543708216),(1431,69519949639048609088847894),(1432,106114550005806),(1433,614091710215439258525422248109),(1434,819750799357239312),(1436,7084369478404239851583),(1437,864791194482761756),(1438,1058470170803527855),(1439,11208491150),(1440,127005405601934),(1441,127008761053359),(1442,96218677321873),(1444,508963937866612783),(1445,1053944579802652841),(1446,517972787127246910),(1447,50583440990233),(1448,990912328639144093),(1449,1094503917571219657),(1450,105563586428961),(1451,601709891897330404602477609114),(1452,136905104130220),(1453,1121524412602171542),(1454,128658095661223),(1455,1058466322915647630),(1456,9150548933144977547322),(1457,1117024664621293736),(1458,1035941176878686272),(1459,108863933505672),(1460,136349643120727),(1461,131957099815024),(1462,1053910488633172043),(1463,963883580156223566),(1464,1089954680358510679),(1465,463919145969901590),(1466,544992735355478071),(1467,115459191160925),(1468,1058460825156141226),(1469,1094478076094881946),(1470,14698373280),(1471,119311374590104),(1472,118209782366383),(1473,563001636373930013),(1474,14430126223),(1475,50583642439712),(1476,131956026073200),(1477,292764215570333721),(1478,563010432869605435),(1480,508942495779250208),(1481,50583642505248),(1482,67077793243198),(1483,544971293200973849),(1484,1117026313418735794),(1485,1089973376687399062),(1486,8670996655768945770638),(1487,562998336161030169),(1488,113259362353233),(1489,927827294809727057),(1491,65893541236683935987580992),(1492,50583441113151),(1493,100617126535310),(1494,136355751174322),(1495,129207985979598),(1496,114363102257303),(1497,463919145969926223),(1498,1035941172315086919),(1499,4464404825654161514513),(1500,864776894657339417),(1501,9150666051479267508390),(1502,12349530255),(1503,1080993118353195178),(1504,126459072635059),(1505,614087779804235149068380667952),(1506,100616052621465),(1507,73148683042801838890270862),(1508,101167352135855),(1509,1116991675178483832),(1510,136355684065397),(1511,9150675030637351862389),(1512,124806650757288),(1513,8412557571359201657000),(1514,1090003059340124272),(1515,113811266068646),(1516,129205167063215),(1517,87971266240657),(1518,1058452027854938273),(1519,1099011914909573335),(1520,563012081130143773),(1521,972895729361543321),(1522,68915671624569631903293594),(1523,1094492919501873327),(1524,1094478076094898346),(1525,8412557571909225906343),(1526,127558852329615),(1527,113811198918822),(1528,4464630029828476837910),(1530,1080993118353236138),(1531,4612231017210057261081),(1532,1040432681274720431),(1533,69823878640316744065187990),(1534,1040449723772100783),(1535,1121521114201645228),(1536,9150512902143969075257),(1537,819743103312715800),(1538,96768768606350),(1539,810742502202212376),(1540,1053941280395296874),(1542,927840490828922958),(1543,128658296397871),(1544,102266259095598),(1545,102266795712559),(1546,517963990765592601),(1547,1053956124741918895),(1548,68915671633582329186009230),(1549,85772108693537),(1550,6174736464),(1551,66526628151321),(1552,132506654728337),(1553,1035926881885814886),(1554,8188182590),(1555,1094502817254269129),(1556,463918595744325646),(1557,549472143847866394),(1558,1094498966815842487),(1559,8966176069101918019757),(1560,4058531420036948869134),(1561,36573806464468972835561497),(1562,155187038351082922581329110474368536068130),(1563,292766964349526048),(1564,869297544634769471),(1565,8412557571909225906326),(1566,927841589534507071),(1567,1099011913835569335),(1568,120409476538510),(1569,3468402267055859392538),(1570,96768768680078),(1571,65891770236650222722080800),(1572,128657491050589),(1573,1035947767908466720),(1574,1053955574985613390),(1575,9150639005135377129515),(1576,1117021362931589240),(1577,1117021365079072888),(1578,1053968771272630374),(1579,8670987648569691291822),(1580,12483256427),(1581,7084198293233646174240),(1583,128652525133840),(1584,16241868923),(1585,119856432111632),(1586,1035947769452257382),(1587,1080969473886650401),(1588,133055538217083),(1589,981886983549706264),(1590,896282853884354658),(1591,8855473044873370263623),(1592,1117005967486820430),(1593,65893098771575328733855776),(1594,1116994972370542650),(1595,1117012018358452376),(1596,599221010811164825022881832986),(1597,1094503917571096749),(1598,136349643407449),(1599,136349911810141),(1600,74961001559291691673542688),(1601,7600923328667802140704),(1602,117657945735257),(1603,1035911484024758359),(1604,8043708236831480209423),(1605,927827295346475041),(1606,981868291314917409),(1607,1080949682677350433),(1608,6641602578040793268257),(1609,837748703783444496),(1610,1080992565912625264),(1611,133605160050901),(1612,1094477526070509711),(1613,73451099037210425460940954),(1614,1117026313419038930),(1615,8855121781696299016225),(1616,563012081935835168),(1617,74962256302714915336290446),(1618,725141666776154159),(1619,74960116115532720757932064),(1620,1040450275608486038),(1621,981897980947685454),(1622,69823878775441777262977166),(1623,1040455771018895529),(1624,810742502201974899),(1625,810742502202245148),(1626,3210089287832788213777),(1627,1080981568514555993),(1628,1080949682140225564),(1629,963872585039945786),(1630,981886983012835344),(1631,963856092365529116),(1632,3800421136337515962385),(1634,118209782218897),(1635,8043618171438351753274),(1636,133605361377423),(1637,4169428079254035374094),(1638,4868256205953146606197418918141984),(1639,67077591801903),(1640,1080980472493310064),(1641,1089999768120082543),(1642,128658296504431),(1643,126457662636143),(1644,117656066662489),(1645,1053968769125048378),(1646,1053968767111782428),(1647,1053968771272532058),(1648,131949650665584),(1649,136347697217651),(1650,4464630027627574779929),(1651,118209782341695),(1652,14430101658),(1653,15772459210),(1654,1035947773545898086),(1655,1080990366889271354),(1656,9150548929847785488473),(1657,1080966173405634672),(1658,1117024663345430617),(1659,1116994970424639603),(1660,1117010367815032890),(1661,10738679961),(1662,9150449851754151936057),(1664,1080992567254704207),(1667,927847086018904097),(1669,1053921484755968033),(1670,1053947876122378273),(1671,6174736416),(1672,105565598990369),(1674,14832845001),(1678,128652592103448),(1679,11745337497),(1681,1261601)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2573325 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b842cb8be701b9 0x1a5406986f70d9e 0x3760668071018e 0x131c36784fd0d59) (w 0x37433085970dfa 0x33406386f50dee 0x1e4c2c940c781a6 0x232c460868d0f82)) (q (w 0x3360738071018e 0x1664069c42b095a 0x111c447860e81bb 0x1a7c0868b150bde) (w 0x10ac20a80dd01a6 0x2492069c0710d46 0x1c43488c1109d6 0x37607380d30f22))) (q (q (w 0x37412a8c130b25 0x1f040698c1109d6 0x34e07380710d22 0x1fa206ec1ad159d) (w 0x24c212ac343066e 0x39c45643458756 0xf2e3a783ca8757 0xd141e5882d07f5)) (q (w 0x34e68a80d30856 0xf2e38881370d09 0xa2223c10513f5 0x120e07387e70756) (w 0x1aec38b87870d15 0x58c24185611712 0xa447f8595097e 0x34c06682550fce)))) (q (q (q (w 0xd1421483370686 0x165c07380c71196 0x27ec34f40cd81a6 0x1c420a86911a22) (w 0x1dea12ac0d30b2a 0x9542698bff011a 0x10a41a183370976 0x33406380d3068a)) (q (w 0x1862063c0d30b2e 0x3363568447105a 0x105406685950ded 0x1c4367842b0d2a) (w 0x34a038c0d3018e 0x3c2038c0710b2e 0xaf2063c07f1492 0x15ac30c40cd81ba))) (q (q (w 0x29b433e40d38c3e 0x95607f89fa81bb 0x1c7219bc8b90db5 0x1c7a1a2c6db09c6) (w 0x1112214c6dd09c6 0x39c201442b81ce 0xf1e07383c68807 0xd4a1e1c0e70785)) (q (w 0x39c1aa435381ce 0xd46073835086ab 0x1fea1abc0e706ad 0x39c412444581ce) (w 0x12b6073891a8907 0xcba263c0e71465 0x39c49d432f81ce 0x172607385c88b27))))) (q (q (q (q (w 0xa22e3c0e70b8d 0x39c5c6402981ce 0x1e360738b828f0f 0x26b2247c0e7091d) (w 0x39c60847e981ce 0x20960738c428ff7 0x10022c6c0e70b19 0x39c3ad440181ce)) (q (w 0x203e073880e8eb7 0x25da427c0e71901 0x39c01548ad81ce 0x13d607384f48057) (w 0x333245cc0e712dd 0x2c58040e781ce 0x241e0d380289197 0x24e248dc38b13a5))) (q (q (w 0xa2492c3170836 0xc743e1492d8352 0x24ce005896c9263 0x191249dc36d06a9) (w 0x1654390496d8b92 0x25d620a844292df 0x25424bbc2350d41 0x105c32286f90216)) (q (w 0x105c4ff49798846 0x6b44b280289317 0xaec52c82b90462 0x26b625787289343) (w 0x10d24eecb910cd9 0xc5424141018202 0x28760468a608907 0x2662510c3630885)))) (q (q (q (w 0x2e45f24a258516 0x28ce08382bc9457 0x1c9a530c3630855 0x105c3944a6d8b2a) (w 0x2d408580ec94e7 0x2a8e1ea842a952b 0x41c31188e70c05 0xd8c60e4b01820a)) (q (w 0x2d1e22f8720966f 0x1c9a5c1c4eb1849 0x25e43944b8d8b2e 0x25e631181030c06) (w 0x1c4c51f8363183d 0x2e345ca86d9127e 0x31a431185990e42 0x2d435081a112a2))) (q (q (w 0x3d401f897901de 0x40c3018b010d6e 0x188a4bcc07b0c46 0x25e432280f900f6) (w 0x25e407a80ec92f3 0x19b45c186d89603 0x31a4025804d0342 0x3c405a80b70d42)) (q (w 0x3f401f8602971b 0x2c040788b8d0c8a 0x3824bcc97901ea 0x229c350405580aa) (w 0x13646124b018342 0x1a840df8728971b 0x2e9614b8a58971f 0x3b25f2c40712e1)))))) (q (q (q (q (q (w 0x2a0c3434be78222 0x1d463a886ea97e7 0x249a605c4df199d 0xafa183c30b060e) (w 0xffa15fc0ad016a 0xe41ab43ff8b16 0x307e05d84109823 0xf7430880991779)) (q (w 0x23a401f85f112d2 0x317650c86109887 0x31a620c822b0132 0x21c63481f518f1) (w 0x1ab405a8631015a 0x27dc2f84c698176 0x2c2a63cc0f501fa 0x2c2e13e8797029e))) (q (q (w 0x18c463c8c690d56 0x295420e4c69816a 0x252c55586b703ea 0x1ac4356858f0d56) (w 0x1ab41ee84f694ab 0x68434680f50176 0x2aac08786109557 0x31e626585f09557)) (q (w 0xd82640c38f078d 0x1dc1e34cc39576 0x100620d8400878f 0x2e7a666c5950d71) (w 0xe3c4e84b9f87ba 0x1acc18b858b13a3 0xc5e18b83fe99ff 0x11240d581630961)))) (q (q (q (w 0x44359858f0b16 0x74441c86b487ff 0x162c56f8a971672 0x229c20b80e30fce) (w 0x7cc29781a10d1a 0xc5c1c5852d0a4a 0x16240d0868d082e 0x105c67f86b707fe)) (q (w 0x1aa435686b30b12 0x1aec3f3801315d6 0x2ec41b18a4c862f 0x1a3445380f50fce) (w 0xffe03d86110342 0x1ec308832d0ce9 0xc5c0718ae50716 0x68434688a707fe))) (q (q (w 0xc5c0088774862f 0x68434687e70b12 0xdbc1a94317810e 0xdbe1ee8390865b) (w 0x5060a0815d17d9 0x3cc07680f51885 0x68434680bb062e 0x1ab405d80f30b12)) (q (w 0xffe18b81a10d1a 0x2baa258c147090d 0x1440a482fd0eea 0xc5c47480f28a5b) (w 0x6843468c690692 0xafc34648398fce 0x184215fc3ff0342 0x2a5440b85f1196a))))) (q (q (q (q (w 0x3d435481a10d1a 0x2a5618b87e701da 0xc5c07680f518b9 0x310e1ff86310832) (w 0x1064621810f1905 0x3b407a8a950c62 0xffc18b8839057e 0x2afc26586b29073)) (q (w 0xffc1fe81a10d1a 0x1aa402285f10072 0x11640bf88ae8997 0x1a342c584cb0892) (w 0xffc1c785130342 0x20e418b82bf0fd6 0xafe18b82bf01e6 0x2954265c4170d75))) (q (q (w 0xef407980ad12aa 0x242409a83ff07fa 0x20e618b81a10d1a 0x68434681e90fcd) (w 0xc5c3f3883903d3 0x10645558c5a9073 0x68434680b50c62 0x229c07980f507fe)) (q (w 0x684346831700ce 0xafc35b83491072 0x1adc1a488390096 0x29dc4534067857e) (w 0x31e241cc1a10d1a 0x107252ac039008a 0x115400a8bef0502 0x20e407283bd1986)))) (q (q (q (w 0x1f9c29682bf0d6e 0xffc1fe80670d52 0x14b60d0868d062e 0x1e0648283150f01) (w 0x1f9c2968775002a 0x20e407280ad07fe 0xafc35b80670d52 0x1a3405a8631062e)) (q (w 0x6843468c690342 0x1fac0f480f287ff 0x1adc03386a907fe 0x229a033c317057e) (w 0x162407941e984ce 0x19c04486aa857f 0xffe3ab88de862f 0x9f40fa831715cd))) (q (q (w 0x19c35581a10d1a 0x14b418b82be8a5b 0x2d444b8630857f 0x1a3415f80bb0d5a) (w 0x2f0446f45898342 0x1acc55f877512aa 0x14b43f383490b12 0x7a415f80e50176)) (q (w 0x68434680670d56 0x1aa417d87808b13 0x2ec31886ad0b12 0x1f9c15f80ad016a) (w 0x1a3403386ab0a5a 0x1e0435642bf8342 0x2d405d82fb0c62 0x1f9c0d0868d015a))))))) (q (q (q (q (q (q (w 0x19c35582bf04ea 0xc5e18b80f28a5b 0x9d435487bd0a5a 0x14b603386ab057e) (w 0x1ab445786b314aa 0xafc13a87e71636 0x68434680670d56 0x10e42964317862e)) (q (w 0x2d43188419015a 0x1a3418b80bb0d5a 0xffc3ba44398342 0x1ab420c84390d66) (w 0x2d405d80e50c62 0x9d43f38317015a 0x19c35581e9057e 0x19e0d0858b0d1a))) (q (q (w 0x3ca0f4c41b113d 0x2abc09942bf952e 0x99412f8132862f 0x19d460a861087ff) (w 0x14b60f5869e8873 0x162630880790ce9 0x17c23abc98919f9 0x1ed4014432d865a)) (q (w 0x1ef63f380288f03 0xeee25d83350775 0x33241ccc650e2d 0x17140b4489782e6) (w 0x114c39b41698632 0x225c01443198b06 0x2c05145c5886a 0x6403280630192)))) (q (q (q (w 0x25561bb84428193 0x24324c4c4190885 0x5245f7490d89be 0x29de2718c2494ab) (w 0x157c54ac4e51849 0x2abe2748c249557 0x19ca3bcc4e90ef1 0x2e72573c1a1114e)) (q (w 0x158434686ad0176 0x1ab25e0c6af0ac6 0x310e18a83230806 0xd8c0438a5b01e1) (w 0x2bdc0568c4306ba 0x296e35d8bc1146e 0x3d4084841718b9 0x21c52780f10d56))) (q (q (w 0x2bdc35780b70d5a 0x16f252dc6bb14b6 0x7e21ebc3d707b2 0xa3c13b43d98736) (w 0x2f0620c89388b7b 0x1c62621c4e71849 0xa2c13b4c5b8f36 0x319630b8c2498bb)) (q (w 0x3062015c5970055 0x1f243fb4c698096 0x320e26d82b098f3 0x32d6351823b0d19) (w 0x2392566c1d11599 0x29343074cfd87be 0x340e557871299ff 0xe42682c3db1a1d))))) (q (q (q (q (w 0x740534d0987b6 0x344e2448b749a23 0x5cc0d381510ee9 0x345e0d68bd89a2b) (w 0x15228ac5150a79 0xf541c8405580b6 0x6b40dc892c9a33 0x346e08c8064925b)) (q (w 0x104a690c5b10db9 0x4ca42dc41110b6 0x21cc0d28d258396 0x1d84612487383de) (w 0x34a639f8c249a4f 0x34ae313855d0c45 0x3202696c8291849 0xcec01b4c8185d6))) (q (q (w 0x2de619a8b789a5f 0x19a5bbcb771a1d 0x34ce6128d31855a 0x26ce4ca8d311365) (w 0x1aea69ac7611a65 0x1e0a69bc7250372 0x26cc6874d3981ea 0x34f60b984bc9a77)) (q (w 0xedc4f84d3f8e02 0x1a6c2b1871693e3 0x350e39b8c249a83 0x1a7c35284310d29) (w 0x35160fa841c8863 0x351e0a988410265 0x1a7a6a4ccbb1a1d 0x1f242994d4b8b2a)))) (q (q (q (w 0x2cac2214d4d828e 0x354616581a89a9f 0xb2c54b4d53802a 0xaac0338217114e) (w 0xaac6a980669aab 0x330a6a9c217114e 0x3cc05d8d5317ba 0x19c10b88a71aaa)) (q (w 0x39a6a9c0510556 0x21ec4478cbb104e 0x7540d086990596 0x39e155806703a6) (w 0xd8c31785c90d49 0x220455c80f5021a 0x19c0d08011002a 0x14407381a90556))) (q (q (w 0x165c03340e79aa6 0x5243ba4d538556 0x31c42154d5581ca 0x44c07a879f1aa6) (w 0x19c10b8c3d0222 0x19c07385990556 0x164456440e78556 0x229c086862b01ea)) (q (w 0x19c10b81a10cae 0x2cc415986710556 0x39c15982ab00ce 0x2b260268af681cf) (w 0x26458789b309ed 0x3d40fa814f04ea 0x227c32f44f781e2 0x19c420d858b0742)))))) (q (q (q (q (q (w 0x2d431584f70cda 0x2ec3308087009a 0x68432b8655015a 0x26f4043865489ef) (w 0x13de073865d09ee 0x44404c85210b21 0xac69846559a62 0x39e07380ca8caf)) (q (w 0x39a27bc4f70cae 0x8040994657810e 0x6a4299822f02ae 0x1a640288a3d028a) (w 0xa045e4465d8342 0x46c0a28bef0132 0x1fac078865d016a 0x13dc02880e70cae))) (q (q (w 0x343a32bc0e70056 0xc8c05e465d9656 0xa0458f417982f2 0x1fac0a281ab02f2) (w 0x72402d88e300a2 0x21c02880f10216 0x13dc02886571756 0xb14348417981ce)) (q (w 0x5e427b80e70342 0x21c27b804b01e6 0x5e661280e781ce 0xb161b0833506bd) (w 0x1d7a27bc1131299 0xa845994657802a 0x1e345e8814b0c6a 0x53c040824d045e)))) (q (q (q (w 0x1aa40fa89ab089e 0xf6c4a6c6dd0056 0x26ce2ca86db0d9a 0x2c9257bc13f0239) (w 0x2e41c586cf0ac2 0x8344208c3f015a 0x18d40a78af704d6 0x1b341ed89b30f1a)) (q (w 0x1b6c36e802b0d52 0x105c4dc49b38b2a 0xe6c1ea86cf129a 0x8bc00a88df15aa) (w 0x1aa42ca81f5011a 0x25364d986dd0056 0x53c35c82311449 0xe042e286049367))) (q (q (w 0x26cc5f484b911f6 0x1ae40a782311356 0x220c4f186fa8b8b 0x8bc2ee84e9002a) (w 0x18944f980810052 0x7d438a84550b8a 0x20822e2c72b1356 0x2424242800b0a12)) (q (w 0x18124d9c14b05fa 0x171407a810713ee 0x3d44fb45c58d72 0x27ce07a8a089373) (w 0x289600a80131211 0x81c57bca6106bd 0x2894040808d0016 0x2c7e1ed842a961f))))) (q (q (q (q (w 0x293c1b18b25804e 0x2c3c117800d0cae 0x7d45d685c513e6 0x39c4a685951366) (w 0x115461645c58056 0x34e452d4657829e 0x9a45e882a11102 0x53c11884b917d2)) (q (w 0x340a28029027e 0x195c61681f5045e 0x8bc006814b06c2 0x28940a781f5010e) (w 0x25360068c988caf 0x1eaa4d9cb910051 0x2cca3d5c26902c6 0x39c3d58c0d0436))) (q (q (w 0xac35481b90462 0x30bc15086348437 0x2b5436e8b6f0f1a 0x93c2ac825b181a) (w 0x1b5c0a78a250436 0xa409f81350d52 0x4740a58737028a 0x1714073802b0cae)) (q (w 0x154446d86da8437 0x86c22a85270a5e 0x1b5c08e814b0da6 0x39c0a782310cae) (w 0x86e2e281f50056 0x60c6a38bd10b55 0x8240a981f5121e 0x7d4115822f150a)))) (q (q (q (w 0x71e0e386da8413 0xa8612d8a6f1a21 0x1546046839511e5 0x1e5a0dec0bb0379) (w 0x1f322d5c13f04b2 0x21c10445c5810e 0x1eae05d86e08caf 0x8223a5c4650e95)) (q (w 0xedc41480870f56 0x1a342b686b28f57 0x77413082cc91b7 0x7342af8c0891e7) (w 0x2df23e9c1910fa6 0x296e1db86e101ea 0x1342542c3491a01 0x46447944d182e2))) (q (q (w 0x1de615987788233 0xce2479c96901cd 0xb640a643398686 0x25a64b980e6829b) (w 0x65a43ec4e910f9 0x45406441978342 0x45615687828193 0x1952000c4e70001)) (q (w 0xb740a646558322 0x1e0e159887c829b 0x3092150c0810541 0x258c341487d80ce) (w 0x25ce642839092c7 0x1aea587c04f1889 0x20c2570c62715c2 0x2cce05d8b3180f6)))))))) (q (q (q (q (q (q (q (w 0x17845b7c3b70dc2 0x2eae1db86e10176 0x157c30f8b8b0d65 0x2a5c0d6858b15c2) (w 0x2ec02580f30b2e 0x5dc14586e1076e 0x296c3d589631756 0x2ec14489370306)) (q (w 0x1aca5d5c3b70dc2 0x2324570855f0572 0x157c39548c98b16 0x2ec2f04ae18e3a) (w 0xafa5d6c3b70dc2 0x232402582990fa6 0x60c5d58bad16de 0x2ec49b82890516))) (q (q (w 0x1eac1db86e112c6 0x2dc41542bf94b6 0x5640278ca28fa7 0x20ae17e87a31032) (w 0x9a062c0c500e9 0x15ac31c48c98606 0x32b456a4b6f8c82 0x2eae45587c905f2)) (q (w 0x12d639d84b506b9 0x1e5a5d6c0ad04ed 0xec3004bc9826a 0x30f601d8cca985b) (w 0x30fe01d81130c0d 0x2e8e2158ba31a1d 0x2292622ca4d0c21 0x105c30c4c9987ba)))) (q (q (q (w 0x10ac22183dd190a 0x2fd40d34ca3877a 0x266e124899a9997 0x17bc2f884af0c0d) (w 0x1ab42b086ba9a03 0x275e0a889d69a23 0x34845b6cb6d0df9 0x19ca690c6dd0e4a)) (q (w 0x15246124cb5996a 0x354e15f8c249a73 0x355e36d83910e45 0x30921d9c3b30a81) (w 0x31d44a245418f82 0x18522a1c5430d2a 0xd520e3c6d7038e 0x2a0c30a4d5986d6))) (q (q (w 0xf544a24d5b8cf2 0x18bc14b86a49abb 0x2a9441947f98ff2 0x2162419c839026e) (w 0x7446924aa58292 0x1b6c27387149a4b 0x358617d8cc29abf 0x104a6b1c10b13ed)) (q (w 0x130a209c4110f8e 0x1faa3a5c4bb0e96 0x1f1e03380290112 0x359621583db1999) (w 0x136435a87c70d56 0x157c07a836310fa 0xd745d888ce8f8f 0x1f1c35d4d6780a2))))) (q (q (q (q (w 0x359c35981910f8f 0x102c47688589ad3 0x23b60288d690176 0x22ec5d887c70d65) (w 0x1f1e0c887eb0f76 0x5246b4c8551849 0x14403388db10b2 0x25d26b5c7c70176)) (q (w 0x35ac5af876906c6 0x21626b5c05101ea 0x35b600880131106 0x1f1c05d8d6b1102) (w 0x220c47647c780a2 0x1f1c02887eb0026 0x1d455184f891db 0x20740f2812902ae))) (q (q (w 0xe6422b44f986c6 0x13e428383730976 0x2164299805b0236 0xd8417e80150352) (w 0x2dc3e3840b1ace 0x3d402886af0176 0x2ec6b644f991da 0x14427c80ef01e2)) (q (w 0x9e40f3841c89f3 0x1a342a484050d6e 0x1dd435581630972 0xc5400880890356) (w 0x2b427c86ad120a 0x4c02880f101de 0xac2283c05101e2 0x79c3e647c789ca)))) (q (q (q (w 0x144c22484570a3a 0x1ad426d86b08a3b 0x359e00a877491db 0x20d26b5c0511119) (w 0x10ac094815700ea 0xb2c0f2811b103a 0x220402d836301ea 0x35ac00a85330012)) (q (w 0x185c00980511ace 0x20741ce48358e6e 0x20d46b7c0b71adb 0x220417d8d6b00b6) (w 0x1c5a41ac7370026 0x12bc6b8c72509b6 0x2d7c05e810d11da 0x4c44080f5106a))) (q (q (w 0x14430b8d6719de 0x20d639b8d6b035a 0x42c40983d11add 0xdec20e4d6f81e2) (w 0x317402a4035806a 0xebc0b184b9006a 0xe8c1ce81ab0a66 0x21c54b80e30812)) (q (w 0x2f46b780890022 0x220c55c8905058a 0x2b430b8587106a 0x1cfc39b805119de) (w 0x1fac04987ba806b 0x24e63786d680ab 0x102633985690d0d 0x20d634685690d6d)))))) (q (q (q (q (q (w 0x274a52bca570d15 0x2f942924c5d93b2 0x189c2b1860e97cb 0x161c4d78be498df) (w 0x27646a084890b2a 0xc241db830d124e 0x1f046308c27004e 0x3502184c54f0932)) (q (w 0x161c224845308de 0x414586446f876e 0x1aa2125cc6f0496 0x1cb2493c6b506d6) (w 0x1d344ec802707d6 0xedc3e08c6105ce 0x2c165828690935f 0x2f962c38d590e49))) (q (q (w 0x2f942b18d590d3d 0x17643e04be58b0e 0x105434f85d993f6 0x17643924c278072) (w 0xe420a8c270ac6 0xb642ca842f17ca 0x2c1418489af05b6 0x147c05b88ba8bb3)) (q (w 0x17641838a2f0ab6 0xb6416d8309085e 0xedc3e0859518c2 0x4a43cb81f68613) (w 0x156c29484a113ea 0x114c1728399076a 0xed6191897108c2 0xed61da833d1381)))) (q (q (q (w 0x11841da873911f5 0x1654630832312e2 0xed618483b70f82 0x19242cb82550d75) (w 0x10542b1870d084e 0x165458383090f82 0x2c1a12ac3b5160a 0x1a322eccb0513f6)) (q (w 0x18bc2ec80ff0b2e 0xed412a8699084e 0xc243e08595082a 0x3fc3fc82b884ab) (w 0x19242c585970d76 0x1f0412a8231084e 0x98c63743b58e1a 0xed62b183b48bb3))) (q (q (w 0x362048c0910fa5 0xa40dc809113ce 0x1f7405b8031069a 0x41c132825f0c0e) (w 0x3d42cb86bb0496 0x8c458387c10b16 0x158c58389fb01b3 0xb642ca8415085e)) (q (w 0x2c141da830905b6 0x2764396802693cf 0x181a396c7c105ce 0xaf401481c50092) (w 0x31ba024c58b1722 0x12435d82631252 0x36401382310ac6 0xc1c39d82ed085e))))) (q (q (q (q (w 0xb6c18489e70646 0x31842b183b505b2 0x2c1c1db87c1082a 0x27ec58240498b2a) (w 0xbb6583804d01b3 0x1f0420a8a2116bd 0x105417680d9076e 0x1a3206cc595160e)) (q (w 0xbb607f80f90bb2 0x84048807b0145 0x92c08383f30bde 0x18bc21385970d1a) (w 0x1f0406c80f505da 0x8612a80490d32 0x2a02024c36b0d3d 0x246098812b025e))) (q (q (w 0x274c17388c513b1 0xf54010840d0716 0x318463d83ef004e 0x1f040488a6f0642) (w 0x2ecc58240d9876e 0xbb617389d284ab 0xe2c62e804f06c2 0x1f040108321081a)) (q (w 0x9c1db8c6103fa 0x270412a41fd9502 0x9c0ba8a9f1a82 0x31843e083b70642) (w 0xedc190840d0716 0xeda12ac7c10042 0xcfc184c175097e 0xf5406c81fd04aa)))) (q (q (q (w 0x244537832107de 0x23f206cc7c1076e 0x1d241b080150b2e 0xe2c62e804f06e6) (w 0x4a40488021081a 0xcfc1848c6108ba 0xedc3e08321025a 0x956244846e83fb)) (q (w 0x10341c58bb31a81 0x1f0401083b70642 0x155453a4309960a 0xfbc0138c610612) (w 0xedc0488a6f07aa 0xc8406c81fd11f6 0xfbc1f88a6f004e 0xf5404883b70f82))) (q (q (w 0xf541c88b0481b3 0x165c1258595160e 0x28e41fb41fd81b2 0xedc3e081fd060e) (w 0x181a06cc3bd01b2 0x29a20fec5ef0ac6 0x364013876d0642 0xedc3e0802118c2)) (q (w 0x31405440d98122 0x2724013401d803a 0x350458283150606 0x318406c832308a6) (w 0x2c1a062c7c1076e 0x3262062c0c50b2a 0x2c1a125cc6f0496 0x2c1418a85950e6a))))))) (q (q (q (q (q (q (w 0xc1e3e083b70646 0xedc191824b1609 0x96c00e424b8f82 0x26ba00ec2a10102) (w 0xc0c01389d90932 0xa8663087c101b2 0x1654583836b0495 0xb9429d802b003a)) (q (w 0x3144f7852515d2 0x36418180270122 0xc8c582832118c2 0x1f04010840f076e) (w 0xb941508306803b 0xc84630801d0732 0x1f041db83230122 0x7448d840c803b))) (q (q (w 0x364181802707ba 0x31bc63080210f82 0x18bc2b18648818b 0x28b41498a6a8497) (w 0xa4e229874d0926 0xa8614988c50e59 0x36406282e7003a 0xa82062cc61076e)) (q (w 0x31841db80d905ce 0x1cbc3bc42a1803a 0x156a183c58b0052 0x14cc1ff81e5055e) (w 0x8bc52b83071ad6 0x147c29181630b2e 0x12d40fe84bb097e 0x3c00a80130ee6)))) (q (q (q (w 0x3140488b0711f6 0xedc06c88c51a82 0x843e0840d0732 0xc1e2ca8c61003a) (w 0x318418382fd0525 0x149a183c01d076e 0x29c540853b040a 0xffc03580090026)) (q (w 0x114c63d829314ba 0x36404883b718c2 0x2d62035c01d018a 0xb6425d8205830e) (w 0xedc06c83030602 0xc1c3e08c61003a 0x14ec2ad429380d6 0x3646308a810942))) (q (q (w 0x1ec02580168603 0x175c180813b0036 0x61c10283ff05b2 0x24414984bb14ba) (w 0x1f0400e80c5076e 0x9542ad413b80d6 0x103428f82a101b2 0x31843e08021003a)) (q (w 0x5bc3a08028830f 0x61c12d83ff14ae 0x2442c5813b0892 0xedc06c8303004e) (w 0x2c143e080c518c2 0x4ee0358d41060e 0x1d0401485af159d 0x97c12d8a8114ae))))) (q (q (q (q (w 0xc0c013858b030e 0x2c1406283b701b2 0x11240358d41060e 0x61e63087c1003a) (w 0x122425f836b0989 0x16541328b070ab6 0xedc630851f030e 0x7420680c501b2)) (q (w 0xc1c58287c10042 0x4ec261806b1a82 0x31aa00ec01d076e 0x1c42010c549020a) (w 0x10aa035c6d71852 0x15bc37d40c58f3e 0x8aa06cc01d0d46 0x232209dc2310116))) (q (q (w 0x34ca0c3c3d507b6 0x136c37f420589d2 0x97e273861484ab 0x28a149cbc30d69) (w 0x3092051c0a90416 0x138c604420b803a 0x190c3aa86468543 0x18b401586308603)) (q (w 0x18ba183c23f0492 0xc260d0827d029e 0x18121dac1070c09 0x18221f8c6470216) (w 0x27ec3004307860e 0xfce07a85990846 0xfcc453855f14ed 0x24942f743f38056)))) (q (q (q (w 0xd240bc43f387e6 0x20a40f982be82f3 0xe5c1f483ce87ef 0xbcc5a9832a872f) (w 0x3fc30842f388a6 0x54661432b8c12 0xfa602881ab079f 0x11121ffc5131265)) (q (w 0x114c3e4442f89d6 0xd541a48cc91296 0x17c41b685870072 0x11be474887d007e) (w 0x2752249c99f06ad 0x137435a85951246 0x11be474840708de 0x58c4a687830ce9))) (q (q (w 0xa401c84c314ba 0x121c35880670096 0x11be237800d001e 0x3400784870925) (w 0x104418a804b1006 0x23a41a4803908de 0x25343a0867488df 0x19c02580290d62)) (q (w 0x2c3443e449391d2 0x114c24984998d1a 0x12c401846f0892 0x21f2237c6ab009a) (w 0x23a402583491006 0x1316586868c8927 0x1312237ccc908dd 0x11be249846f0176)))))) (q (q (q (q (q (w 0x124e356806713c5 0x12c401851f8d76 0xa2237c04d08de 0x19c2748b65009e) (w 0x2d9443e45258d62 0x11d22b7c4690a77 0x2dea23ac13709d2 0xa6455e45d98532)) (q (w 0xf8e12d83e28e5b 0x1cbe23e85550771 0xe1c56d833d0819 0x1ae219ec3050736) (w 0xd8c6b2473b963e 0x40c44786108e93 0x1d243aac5f101ea 0x1d2407a8c048ef3))) (q (q (w 0x1de63bc850f008a 0x1844020888d123d 0x1abc1c18a6107ca 0x1aac2ca86b90a1e) (w 0x70c5b243838ef2 0xcf435b478390fa 0x1e0c2b0855d0d5a 0x1aac35d85090706)) (q (w 0xf94215433d8ef2 0x1abc53883728707 0x143c3bc86ab067a 0x3d458a8754867b) (w 0xcf63bc86ab067a 0x27f405b89e30d59 0x239c308475580ce 0x200c3aa863101f2)))) (q (q (q (w 0x3d419e86bb0702 0x1f4c05a85408eab 0x283c401807b13fa 0x17c45aa81030c22) (w 0xcf403380f50eaa 0x2d405b85408eab 0xe0c308477980ce 0x200c3bc89fd0212)) (q (w 0x1d223bcc6b906c6 0x22456e47498eaa 0x1de41b987490d56 0x1d5419e85950d5e) (w 0x1d2651b8442867b 0xcf63aa8363067a 0x23b42748ab50051 0xc542b247558d62))) (q (q (w 0x1acc1b1816711f6 0xa43468c570856 0xd2407384f90176 0x1ac422b8ba70d6e) (w 0xf7435b82e705fa 0x2bdc35588e70c22 0x26f407a861107ba 0x10c0438a0911ce)) (q (w 0xa20b3c02b0d56 0x31123bcc8590f8e 0xac50488e701ea 0x26a469c478386c6) (w 0x39c41087550436 0x1e0c1af80150692 0x59c01580430d56 0x1acc46d87788eab))))) (q (q (q (q (w 0x86c34680e70eaa 0x1e0c1af80150692 0xac02186ab02ce 0x1d5655786b082cf) (w 0x2a523bcc02b0679 0x236c359834901ce 0x305c01447838056 0x1e0e1a480e70f06)) (q (w 0x1a323e3c0ad1591 0x5145f781630592 0x341466642c98056 0xac0f289f30996) (w 0x7445fc88ec8997 0x309416484cb02ae 0x13c0d4834901ce 0xac0a28bef02de))) (q (q (w 0x132e01586ad0f06 0x220c00982c9045d 0x1e0c02781450996 0xac34687c7161a) (w 0x7422982928593 0xd1c26f8c25106a 0x23ec1b1833d0d6a 0xa40158c570646)) (q (w 0x1ad2149c34901ce 0x15241a480e708be 0x1d54014433d8056 0x132e015834901ce) (w 0x132c3bcc7791041 0xd240738029067a 0x291a19ec02b0a92 0xcf4005800d08de)))) (q (q (q (w 0xac3c182c90526 0x39c2928c248527 0x5fa164c02b0692 0xb243e4822f0892) (w 0x1adc1c7800b001a 0xac1a482930436 0x1ad41a38b488593 0x20843bc848906c6)) (q (w 0xb243aa802b0b86 0x39c014821b0ec2 0x1aac0b382930692 0x1dda164c02b0d5a) (w 0x2ec209433d809e 0xcf416483230436 0x1aac0b382930692 0x140c6b442c98056))) (q (q (w 0x14961a4821a8997 0x86c22c88290995 0x1aac0b382930592 0x59e015834901ce) (w 0x2fc2149c0bb1591 0x1c8437b872300ee 0x113c5a48bfb0c42 0x2d8c1a3812702ba)) (q (w 0x122401583630a12 0x177c0a581b108c6 0x116419e8029004e 0x86c07385c30a06) (w 0x2f4a164c2930692 0x2c2ee89b109a2 0x142416c80e905e2 0x115c2ab849f0946))))))))) (q (q (q (q (q (q (q (q (w 0x57423183490436 0xd6a074c2c90526 0x1282178c2d9061a 0x274a1adc49d0b56) (w 0x2abc372449d87b6 0xc34284835a893f 0x3a45de89cd06be 0x39c69440e98592)) (q (w 0xcf41a4821b0ec2 0xd8414982c50652 0xd6e1648bbd139a 0x14114816117a5) (w 0x278a0b0cc3b17d6 0x1bfc378870d09d2 0xd6c28784d102c2 0xd84194833d0052))) (q (q (w 0x2ef44e682c506be 0xb2422b829301ce 0x3a607483490436 0x5863858bcd0f11) (w 0x306466181ef13c1 0x7be0278145067a 0x8a64a284351135 0x311a19ec4350c0d)) (q (w 0xa44f9833d0452 0x39c2ca816103de 0x58611883490436 0x39c114c1911a51) (w 0x4ac0f2435b8692 0x2fbc0f781a902da 0x7be015804f028a 0x5840f7835b0051)))) (q (q (q (w 0x59c073802701d2 0xa4c1a4821b0ec2 0x2c7c38a40e98592 0x5745e941618dca) (w 0x59e231822d045e 0x7be015822d11f2 0xd8c4f982070855 0x10dc17389c28593)) (q (w 0xd6e1a480e71a06 0x12863b08aaf0de5 0x81c250835b093d 0x1d84074834901ce) (w 0x39c01482c90526 0x3a2164c5250692 0x1ba2164c2c911ce 0x349c26f8621149a))) (q (q (w 0xe045b189f30f32 0x39c014829306c6 0xbf456985c30692 0xb2441080e90592) (w 0x1292164c0e90086 0x170c63242f185e2 0x271455a87ab05e2 0x39c16481451112)) (q (w 0x3a402182930692 0x1cfc10d8d348593 0xa4149802b0b2a 0xa4e164834901ce) (w 0xbc60a581b10b85 0x3192149c2c90526 0x1e5c3d58bff0a06 0x5144448983156a))))) (q (q (q (q (w 0x3a402182c90526 0x1f72074c34901ce 0xf742ca8a2f18e6 0x4cc6038bd105c2) (w 0x3a442c8533004e 0xa4e4f9804f028a 0x63e4ce818f0975 0x6a414981571479)) (q (w 0x28f2149c04f028a 0x5141f18293049e 0x12f42c687008527 0x740bc42c982ea) (w 0x6e45a4435b81d2 0x12860058850893f 0xd2407385250415 0xbc42ca81910e7e))) (q (q (w 0x33441bb85fa897b 0x12f41d0831d05ca 0x23456e836311f6 0x1cfc1ad8a1d07d6) (w 0x10ac17885950322 0x1cfc1ad8a1d07aa 0xfae17885950322 0x16540c8873f06b5)) (q (w 0x156450e44bd85e2 0x23451a44bd897a 0x149619883d28997 0x156c1ea89cd15ed) (w 0x12f4021846708c6 0x132c1ad44bd87d6 0x64439f83eb097a 0xd7a178c59505e2)))) (q (q (q (w 0xbec409801700b2 0x6a41498a1d011a 0xa4e2ca804f028a 0x39c14982f10051) (w 0xeda149c9f30692 0xbc61a488290436 0x31841cc89750ed1 0x33ac1b9855101d2)) (q (w 0xc8c47d836313e6 0x1d8410d87c086b7 0xbc6178834906b6 0x166a1adc0430ee1) (w 0xbc617882930056 0xfae30c85610c4d 0x34ca25ec8151849 0x6b445844cb89d6))) (q (q (w 0x45415e87f90052 0x28f431545518572 0x165c69885599676 0x302c0a280288bbb) (w 0x19240fa86450aba 0x17743cb85970c62 0x1e5c4c285950c86 0x1fe453f822a8dd3)) (q (w 0x92c31785970c62 0x1d5604380ad0dd2 0x3d40828bc50655 0xa457f81b48eef) (w 0x18bc3aa877709f6 0x19242ca86430dd2 0x6d62ee85970c62 0x165c31884af0c91)))))) (q (q (q (q (q (w 0x16b4641863e8dd3 0x6e40e280290bd2 0x165432186e9035a 0x18c432485630bba) (w 0xb9c4ab46e98b2e 0x1dde1af86348eab 0x2d543bcc8e70655 0x18c43748783820a)) (q (w 0x2e3432046e98b2e 0x22bc1018aa88f33 0x190c3d189b28407 0x1e8e2cb86310b2a) (w 0xe6c3d5c4450c89 0x18fc26d89450c72 0x182411c81050f46 0xf541f785550792))) (q (q (w 0x18c432485950c86 0x6d431685dd0b2e 0x4a410984cc8793 0x1822266c3af00ea) (w 0x24b426680a71166 0x5400982f50012 0x165c31886431436 0x1d3c0da862d0bba)) (q (w 0xf244c985950792 0xf260b98a5485eb 0x136401486350c82 0x1eaa266c4df09ba) (w 0x18d23d1c1490cc6 0xd8c1b58cb9147e 0x231c3d947ab8c86 0xeb42ad89e30912)))) (q (q (q (w 0x10c3b98361075b 0x1334324863d147e 0x190c2ee86e90c5e 0x1f1e31a85950f56) (w 0xe7c441800d0cc5 0x20742ef439f873a 0x71446a8641073e 0x192431a87c70bd2)) (q (w 0x190c17a85970c62 0x13f21cfc5950f56 0x1e8c0148c250aee 0x7144d188d50c82) (w 0x18c43218b550bd2 0x1f1e473860889fb 0x18b42ee82bd0472 0x165432181b9036a))) (q (q (w 0x1de2409c5970c62 0x23543204779820a 0x5243d18041125a 0x13f43bc88130052) (w 0x190c26687ab073e 0x165c31886490b2a 0xe7e374862f0bba 0x18b417589570f8d)) (q (w 0x13f617a8637036a 0x141414185230745 0x2aa45ec81730176 0x235414580290c82) (w 0x17a40e289a31982 0x19241b584fd16aa 0x18bc2ee85970c62 0x190c17a86370dd2))))) (q (q (q (q (w 0x220c6b642838b2a 0x13427ec59506be 0x32e40e288d50c82 0x165c31886490bd2) (w 0x18d42ca864305ea 0x1de61cf863f0506 0xd841b183ad0ee5 0x18d43bc804306be)) (q (w 0xe7c31f84db0506 0x19242ca86430c7a 0x83c51442838bba 0x29c1d780751012) (w 0x4c00489570c12 0x6d4316828305ce 0xbd431b86e90c5e 0x18dc1c582ec8507))) (q (q (w 0xbb617a828307aa 0xdac65c835b0c69 0x10ac2ca86430c7a 0xa0c1ea83a905da) (w 0xa0e2cb86310f06 0x165c31887831545 0x272418a8a8e85db 0x158431c85950c86)) (q (w 0x153c21d42f58c92 0x190417a863f0e9a 0x19242ae855f0c8a 0xd6e2ee8c2485eb) (w 0x18fc4fd857512fd 0x14e42ad843b0912 0x19142cb86310f06 0xd6c2af86410aba)))) (q (q (q (w 0xa0c2ca864309ba 0xbd41ad439f8c92 0x18bc2ca864309ba 0xbb44dd86370dd2) (w 0x47c3d942f58506 0x19242ca8643082e 0x133431f43ad8bba 0xd841d68442875f)) (q (w 0x18c43c182f50c6a 0x211432242f58b2e 0x18fc2ae855f0f92 0x18d426e8c2906b6) (w 0x18dc17a8039009a 0x165432182ed1376 0x201a176c2830c92 0xe7c03a835b07f2))) (q (q (w 0x240098283014e 0x137c15e82390c12 0x235432087750052 0xbb40078015125a) (w 0x18bc2ca86430f06 0x18b42ee86490dd2 0x34642cb8631036a 0x18c42ca86430f06)) (q (w 0x1ce405342f58b2e 0x22ec2068b5f100a 0x191431c87b307f2 0x18d41ad855d0ac2) (w 0xaf411c860905ea 0x19043ba802909be 0x3c004892d11aa 0x18f417680150026))))))) (q (q (q (q (q (q (w 0x177432485950c86 0x6d4374862f0c5a 0xa0c2cb86310f06 0x15842af87b2836b) (w 0x136c176cc250507 0x18d431f804306ba 0xd8c1b58cb90f56 0x19242ca8643036a)) (q (w 0x92c61241b58bba 0x6b40dc890685eb 0x32cc0b68b0286b7 0x18bc315824f04b2) (w 0x165c0d08d311676 0x16542a8435d836a 0x6d411885970c62 0x12c4c1439f86ba))) (q (q (w 0xe7e2cb839f16aa 0x18f4659815318d1 0xafc3cc43ad836a 0xeb4134820102e6) (w 0x6d42ca8643073e 0x1e0c15e439f86ba 0x18c40dc81b50462 0xd741cf80290b2e)) (q (w 0x6d21cfc5950c86 0x18c43fc835d0b66 0x18c43c1839f0b2e 0x136c1d741b58b2e) (w 0xe7e4ff85e886bb 0x1fe21d6c12911dd 0x9a1d7c28b050e 0x142c23f440d9376)))) (q (q (q (w 0x10ee0a487c90352 0x18c44d586ed0f11 0x13360da86470b32 0x51401484e90f0d) (w 0x20453e822d0c7e 0x8c418386ed0a73 0x18bc3fc81a10572 0x18c43c18649099a)) (q (w 0x13360da86470b32 0x191c1188539060d 0x16643188649036a 0x1bb429cc62f0342) (w 0x1e0c324862f046a 0x153e0da85990c62 0x1bb415c857d1a1d 0x13342a789ab1676))) (q (q (w 0x19240da864707b6 0x13362cc86310f06 0x158431a8c430c7d 0x20c31c8a4f12b6) (w 0xf543eb83030e9e 0x26ea2a7c1b50c7a 0x153c6874551993a 0x1e0c3fc89ab1676)) (q (w 0xe6c59585990c62 0x133401381b50aa2 0xc2459d454f8c92 0x1e0c2a782b90aeb) (w 0x166431884cd004e 0x1bb44d58538899b 0x6d42cc8631099a 0x16340bd8c34899b))))) (q (q (q (q (w 0x122c0f880291966 0x4d40a281a109b6 0x8b4317863f0456 0x53c53e8081089e) (w 0xc1c12082470dda 0x191c314863b0462 0x13343218513036a 0x906008859e82f7)) (q (w 0x17a402e81850681 0x3d40d681c506b6 0x3400382b9056e 0x616266864302f6) (w 0x6e42f480410c55 0x61415b892d038a 0x5ee0bd84cd0c86 0x18bc31581bd1a89))) (q (q (w 0x6846988b3b0612 0xc1c4a08608830b 0x1e0c37682bc848f 0x299a15bc1b5056a) (w 0x240a184c7c90292 0x157c2bb86411a2e 0x190c0da8647184a 0xd74184863f0c92)) (q (w 0x133432181b50ff2 0xd0615a818502f6 0x192461285771205 0xa40dc84df02f6) (w 0x190c15a81850682 0x5ee0da8647099a 0x2eea1adc14b06d1 0x1ea20aec47f02ba)))) (q (q (q (w 0x149a0aec15d0a56 0x29c03a88090426 0x256c31b83110c12 0x543b583b905b6) (w 0x191c31e8135000e 0xd6c0ae862d030a 0xad40bd863f0482 0x2a2053c1b5099a)) (q (w 0xf541ef8609194a 0xbfc24486370a9a 0x29c243847f0012 0x9041ad86ed02ba) (w 0xd04014817b0c7e 0x6d432382b5030a 0x326a053c4cd0c86 0x18e40fb828116ae))) (q (q (w 0x49c4f18b99177e 0x5417b8bbb0252 0x18b415986490c7a 0x137c05386310056) (w 0x190c0da83090c56 0x233c1ce415d899a 0xb6c4a18a2d13aa 0x19040ae876b05b2)) (q (w 0x190c31e8489118e 0x1eac12087c90c92 0x5764c681b5099a 0x18b44ab89e50c11) (w 0x278c31c417b8056 0x9c2a8839b030b 0x29c318864902f6 0x190c0ae863f09b6)))))) (q (q (q (q (q (w 0x4c17381b5099a 0x3544315417b801e 0x3c0bd82b301e2 0xac31680150026) (w 0x35420bdc0a70c62 0x18bc31588a70096 0xac31681a10566 0x191c041824685ef)) (q (w 0x1dda123c643036a 0x18d21a0c36306d6 0x278c31c888316e6 0x231c32084db07b6) (w 0x191c24586490682 0x91c013435d836a 0x190c00b807706ba 0x19246648184848f))) (q (q (w 0xbdc123864309b6 0x18c40ae863f02f6 0x18fa0c2c4cd014e 0x1e2a1aec643127e) (w 0x18fc1ae8ac30ae2 0x6d432383db0c86 0x32e4021863486bb 0x61431b835d06d6)) (q (w 0x133432182f7048e 0x18fc05386310c92 0x1902021c17b02ba 0xbac3158473035e) (w 0x68407382b30c5e 0x18b4321864706ba 0x18fc32481b50056 0xf545958c1c830b)))) (q (q (q (w 0x9c2a883d10736 0x340088341030a 0x5740bd8043026a 0x18c42668643036a) (w 0x15845ca4043814e 0xe6c31a815d8c72 0xd740138551149e 0x141a0848705ee)) (q (w 0x10c0048003000e 0x190c05386310c92 0x10e0da863d099a 0xbdc1e9839b02b9) (w 0xbb41b040a7800a 0x136c05380e70c6a 0x31b431f40a78c7e 0x29a0aec1b50c8e))) (q (q (w 0x10c224815d0006 0xc4c0af84a4814f 0x574004848482bb 0x29c324415f836a) (w 0xaf454582b6814f 0xc0028783125a 0x57c05386310aea 0x18e2053c0070c86)) (q (w 0xf4c1ea839b128a 0x24002878307a2 0x29c2cc86310c92 0xbdc1ae8648814f) (w 0x8c411686ed0c62 0x121431f848b0a9a 0x24277834102ba 0xf6c00280070006))))) (q (q (q (q (w 0x57e0da86470c6e 0x6d4118822d0dd9 0x3094274862a82f7 0x18bc12583170342) (w 0x2424117820102b6 0x190c001863d045a 0x1c00280a702be 0x56e021846908aa)) (q (w 0x6a4287835f1745 0x191c31b83db156a 0x1d0431a4185836a 0x18ac4a286391106) (w 0x11540ad862d030a 0xf6c001800908d2 0x19240da86470c6e 0x190c2cc86310f06))) (q (q (w 0x10c22480a702be 0x14d431f415b800e 0x1664318817b02b6 0x141ed815f0c86) (w 0x18dc3238009000e 0x1d9a002c1b5014e 0xd8c1ae80270736 0x1584141863911f6)) (q (w 0x1904229863f127e 0x13bc0218635023e 0xc0c1ea8ac2814f 0x158431c876d082a) (w 0x1d4c183854c82b7 0x191c31e830307aa 0x18e40ad8321036a 0x191c31f848b0ac2)))) (q (q (q (w 0x114c1ae8027036a 0x13bc053836b0086 0x56e05384dd184a 0x13740ad85470c81) (w 0x53c37640a7814e 0x6e42ed415b8462 0x29e053864882bf 0x684317815b0c61)) (q (w 0xac61c415b836a 0x191c183815b030b 0x56e0d0862f036a 0x6160d081850c5d) (w 0x61459d80810ef5 0x6be0d0862f0132 0x34c43158a2516cd 0x91e0d0862f1676))) (q (q (w 0x250417b81490c7d 0xac31682b30c56 0x56c0d78609048e 0x29c00281b50c8e) (w 0x18ac0908634814f 0x18bc612858d09c6 0x52c32089090abe 0x91c324804308a6)) (q (w 0x29c3218599000a 0x18ac6928bd682b7 0x309427384e90c6a 0x8bc48481f10496) (w 0x166400282470c7a 0x56c31f80a70c86 0x514102862a835f 0x16640ad863f035e)))))))) (q (q (q (q (q (q (w 0x18e2102c0a70c86 0x82410285610176 0x51431584e905ea 0x19240ad863f035e) (w 0x190c2cc8005048e 0x18c20adc087014e 0x29c32185990f06 0x1bb42a58646835f)) (q (w 0x166431881b502b6 0x14a429780a70c86 0xf541ed840c840b 0xa0e0da8647040a) (w 0x192415bc2350c5d 0x18c40da815b0dda 0xbb605386430b32 0x18e459585611301))) (q (q (w 0xe2c05680bb0c92 0x6bc14182ed05eb 0x14123885e8507 0x18c40da815b0dda) (w 0xadc05386430b32 0x6d40ad86ed0c92 0x29c32185990c62 0x2dda141c283035e)) (q (w 0xa0c29182c7035e 0xbb60da86470086 0x343c59580bb056d 0x56c376864905da) (w 0xb1c0d785990c62 0x190c02182830a46 0x10e0da8647014e 0x18b4002824710b9)))) (q (q (q (w 0x18c40da815b0dda 0x1dc05386430b32 0xbd410242838086 0x18c414587f9050a) (w 0xa0c05386430b32 0x1bb400282470572 0x166431881b502b6 0x9a002c0a70c86)) (q (w 0x141ed87d70106 0x6d43238043035e 0x10e2228648800b 0x29e0028645030a) (w 0x6b415e8ce71675 0x5ec5c8862b0352 0x139c04180a70c62 0x2645f140a78c6a))) (q (q (w 0x19242ae8c251676 0x139c05386430b32 0x5417d863f0c6a 0x20c1e8874f12b6) (w 0x19141ed87d7004e 0xf540da8647000a 0x140218644814f 0x56e1f0862a8087)) (q (w 0x5ee31a882b0c55 0x6be26d895b0c7d 0x81615a8783014d 0x3092123c1b50fad) (w 0xf6c0138083035e 0x166432486430aba 0x191412382050c62 0xf540da8647000a))))) (q (q (q (q (w 0x229c32a815a835f 0x6bc0d0862f048e 0x3ca053c0a701ea 0x56e02581450eb2) (w 0xc1c40641af810e 0x29c0da8647000a 0x61404c8558840b 0x20320c2c2050caa)) (q (w 0x29c0da8647000a 0x91e0408b9a840b 0x8c4183877f0dd9 0x18c40da8647040a) (w 0x18fc2748042840b 0x8c418386ed14fa 0x18c40c281b50c8e 0x1440682050c56))) (q (q (w 0x10e05381b50c8e 0x190c26f84dd02f5 0x6d432380950602 0x10c2cc8005014e) (w 0x19140c28649088a 0x13cc2c24005800a 0x2563ab82348087 0x1d7a053c07f17cd)) (q (w 0xbe42e788ab0a1a 0x61616282e482f7 0x32b20dac3e7192d 0x27e2102c461009a) (w 0x2bf40c242838216 0x3284356418585f2 0x4c0ad8a50850b 0xaac06542b78962)))) (q (q (q (w 0x29ec34f42ed80ce 0x1a743fc81330f8a 0x1f344848b4b03e2 0x68422c808715de) (w 0xbd60a3846100ce 0x1a8417bc04b0ee9 0x6840a382f508a6 0x4743c842f585da)) (q (w 0x34c417a866d0296 0x9d46a242f585da 0x34c43c8866d03ea 0x4cc0f887cc84eb) (w 0x35344e680130ba6 0xc063da84630962 0x1682189c27d17f9 0x6a43e683418402))) (q (q (w 0x31e400780130ba6 0x12c43da8463139a 0xbb417a8275028e 0x155c0f7427587fa) (w 0x1e44243847f0026 0x26413a8513056e 0x52c11e41ef8296 0x9f450641ef83de)) (q (w 0x24bc29283d0847b 0xbd613e808b045a 0x11242b0814b15b1 0x7bc17a865f071e) (w 0x9d469883fd0a26 0xe3c28e42f5810e 0xc4c0438561004e 0x32c13a81ef05ea)))))) (q (q (q (q (q (w 0x2be20f7c0670556 0x229c07a810b1316 0x7bc0738b1104eb 0x47422c82b685eb) (w 0x26fa08ec14705ee 0x114c18042f7828e 0xe3c043851c8603 0xbdc18086a1056e)) (q (w 0x684189811d004e 0x3b407a8d3a823b 0xbde3c880b5102e 0x158408e823d010e) (w 0x281a08ec2f503de 0x105c08e41ef8096 0x8bc4eb8340823b 0x3d44c5423d947a))) (q (q (w 0x39c6b180f10bde 0x1e4c0d080870096 0x2d441842f580ce 0x39a180c08705ea) (w 0x9d618082f504ea 0x32a17ac2eb078d 0xc0603382ab035e 0xff466389fb01cd)) (q (w 0x68418080f504ea 0x1140a28ab48627 0x6760ce823c8683 0x39c1a089ff0bdd) (w 0x9d466380670f26 0xc4c34f80f507fa 0x352211ec1a10602 0x8f413383fd198e)))) (q (q (q (w 0x9d403380f70f26 0x1e4a07bc1a10602 0x19c18080f707c2 0x26429087bc81ef) (w 0x17aa11ec0f71a62 0x8f407a810f13fe 0x34c4315841b01ce 0x320432f423d81ee)) (q (w 0x199c07380770182 0x47407b8d3100ce 0x3b401f811a8183 0x30611e80c101e6) (w 0x34c43de86570cd9 0x3dc060823d8f22 0x19b450084008183 0x2b403387fd0c56))) (q (q (w 0x99e69880f70182 0x99c44f8b0b0cbd 0x18ac20d80c1015a 0x1e4469887bd0ac2) (w 0x24cc3d240c181ee 0x144c69887bd0cbe 0xbd43334267847a 0x99c1c780e71a62)) (q (w 0x1e4406080b5047a 0xbdc1fe811d01ee 0x2d413383bd082e 0x3dc3de87910182) (w 0x2b9a060c3fd1a62 0x1fea07bc8a7112a 0x27fc59a411d9826 0x3d408681131656))))) (q (w 0xac07383fd01ee 0x3e450c423d8182 0x1ec05e80ea84cf 0x68430781110096) (w 0xeb87fa 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,18943588250980033960444703679491620898),(2,1277980),(14,16711630971),(16,8043645209530602577953),(19,1753174),(20,11677450286),(21,1581239),(22,517963990832963606),(26,8855473099305840238703),(33,37783433377478933802876977),(36,1080966170586767418),(42,977394930338185369),(47,537328847096122237376208683148),(51,12885426239),(53,72544035606954758604718094),(56,1094496220117393614),(72,15369453691),(73,8855473096552094556231),(74,614076294640189577247827910688),(76,12416393279),(81,7969808679346279465096),(82,65289853522526062886723734),(83,118210453258393),(88,14942272563558670942235),(89,864793391291850816),(96,105561505620031),(98,1080977169930977312),(99,118211594158233),(100,65289668897444495090720913),(101,1490998),(102,6457126073473285160992),(104,62871116281940435107168392),(105,1053962169773678616),(108,119859250684024),(109,9003105606939157643476),(110,1053962171786944566),(115,639039),(116,117661637238967),(117,58337533773416980437000216),(123,100067236380735),(128,292764765258981393),(138,8855139752660340957216),(139,869295894763380881),(140,869298093518168209),(142,102266796621887),(143,68727060914238),(144,1053956124741853350),(145,113811735838895),(146,14905419600110310195234),(157,118209782366265),(160,1040433231030460559),(166,14430052505),(167,133603213639863),(173,102816619552918),(174,136355549880457),(175,4464621029225822429231),(176,9150621006128822747168),(179,8597025012095827361942),(180,262466865186225998015146319882),(181,725115278295760944),(188,13892534382),(189,8892371099301170503857),(191,806211411226935378),(194,69823399137573463825432678),(195,133605360607321),(199,8855495625549374685325),(201,34760712756848120325087279),(203,3947959048583220944910),(204,66525755678752),(206,8412539553661888848022),(208,516155),(209,792729753094504593),(215,12550856879),(216,136904835522726),(217,132506654990481),(218,136905506873557),(221,4612194984014454841361),(222,120409074098351),(223,8389509179),(224,12953542813),(225,127558852731055),(227,614090802635468642497459511328),(237,1085492866602901649),(239,50033684906013),(241,1080963428250927248),(244,37783433386475137605541914),(246,1116998273120706623),(247,12282355872),(253,1058442681200779430),(254,102264246067216),(255,292766415130460189),(257,71031476294353117611524250),(258,8523418198480667705551),(259,136353804386393),(260,1094477526070411414),(261,136901680807998),(266,1121523314097250473),(269,133603213631566),(276,1080990362593902639),(282,562985691509096480),(286,95665900970047),(288,15503999127),(289,113812004118673),(290,105563317993505),(291,1089973376687399065),(293,102265051373596),(296,7600707144891780120623),(297,96217536315537),(298,126459206049903),(303,927825093571960856),(307,50583373586457),(308,102816753819818),(311,37178933357983199677308966),(312,1892581),(313,549472143847866410),(315,549472143847800858),(316,549471593488007194),(318,14429921343),(321,14429692049),(322,65893541281733675619713056),(326,118761685852343),(328,4612231017210392829981),(329,16711803063),(330,127008761307311),(336,8633886968998272032847),(340,15906078861),(343,128104850071694),(344,8188182587),(347,1089998118584770735),(351,15704932475),(352,100615649960081),(354,113813212414094),(355,115458788237401),(356,584376917884638513789101629487),(363,1085496716705767594),(372,4612231017210124361753),(374,12886392895),(376,13893034107),(377,1094503917571203273),(385,133605361385687),(386,1094495120404390089),(387,702645112874147868),(388,1117024664487215279),(392,4464503913093844484121),(395,72846451628415734097707150),(396,1094506666081763439),(397,127008023134391),(402,8670987648019868508330),(405,864776900562919448),(406,475412500584551752264598421518),(407,495447091603677254),(408,133055538471123),(411,1117025762320228430),(412,1090001416650145997),(414,5313220775320031191072),(418,1117021364273741935),(419,1080969473349263407),(421,127008761258167),(422,96218006110353),(423,37783396492999086425473112),(424,360331405865566222),(425,495439944778072078),(426,495439944778039310),(427,495439394686681102),(428,8892357580805170086086),(429,9150666051479267631254),(434,8855495625551522644155),(435,96217804783761),(439,508954591950536729),(441,1085492868750647503),(445,103916332564659),(446,1085481323207401670),(447,1085485721589465289),(449,66525822451737),(450,1085492868750647441),(454,1117024664487215287),(456,62128313196576),(457,127008761372847),(459,1094492921246458006),(463,5756032719926558195740),(464,1089990971021189270),(469,1035941172180664367),(470,1080969475833340048),(471,765697708895248445),(472,11812593707),(473,136355885293748),(474,1116971880478679073),(475,15704998011),(477,8707921672962785812686),(480,396364601467985990),(481,48384350765078),(482,10738679953),(484,1058472919918141615),(485,8855473083357954695207),(486,9150666037730405482528),(487,1053962173465026702),(491,15052993573043837698114),(492,8080642294215360282803),(496,100617059246143),(497,136901479940249),(500,1053962173465092266),(501,119856968982552),(502,8929278094399113904282),(504,1116981226327212048),(505,477888381105830866381948821520),(506,1121523315976560841),(507,128655411290235),(508,1121529911972421813),(511,119861197004915),(513,549489738181591066),(514,4501523517975896342554),(516,1089973376619864118),(521,1089991520709853338),(526,1094498968896454834),(528,1080993118353580239),(531,1026942225773822109),(532,128656685891695),(533,5906235424),(534,103915862737067),(535,563013180642017327),(536,8855419042363597078560),(537,9150512887854747279392),(538,292764765259038737),(539,517963990832963654),(540,58035154640955402049216576),(541,132506655146159),(542,113809990828177),(543,981870490338172944),(544,1080992567254794302),(545,6174670880),(546,68727195156542),(547,508957340729876505),(550,194620672491619),(552,68726859219003),(554,15705358563),(555,16242229475),(556,16242262243),(557,4612230989720387510304),(558,1094504467595583690),(559,67077793103919),(565,1053968771004096598),(567,1094503914953367616),(568,517946946456313882),(570,463924642386993199),(572,56825306493165181198278796),(577,914299450007707730),(582,8671010159970154307726),(583,7382851643),(584,9150675049329988690009),(585,981890280272543808),(588,105565599416384),(590,66526292623430),(591,508963937866752047),(592,13960339607),(593,1117020816129196200),(594,1117024664621220008),(597,563012083009732682),(598,62128312811537),(599,562985691509030944),(600,1040455772025577647),(602,8744783628215493673102),(603,11745304609),(606,1080992565107310654),(608,2398355985747641892881),(610,105565599522880),(611,63229301317694),(613,105561304195119),(616,1085496717980688557),(617,1058458625931436205),(618,8892375592454766067885),(619,131957301805228),(630,118478862892864009660907566),(632,136354006221005),(634,36876406858759353684918304),(635,113812406714513),(636,986402130733948992),(637,4612194960923368480800),(638,616565171852178573245583327374),(639,833234654902837280),(640,68725584314442),(641,127008761307319),(642,129207784317098),(643,8670902065331216580672),(650,37178933583177474428526617),(653,101716571013289),(655,119859653230656),(662,8855274888140710928435),(665,837765749569536142),(666,8523287566047618203704),(667,562985691508981786),(669,1035941176878776384),(670,544999332425162777),(671,134706416484532),(672,119859250577470),(673,65893320042408580932386848),(675,68726859587646),(676,981890284366291008),(680,1117026313419022546),(690,517972787932512298),(691,4243192539750297198647),(695,927847084542713920),(701,927843786075037774),(703,1058466322915647633),(705,131957100494959),(708,7084369463005371957271),(712,100067236323391),(713,65289927052778483911098447),(718,1751936541212688394),(720,1026919682966642856),(721,117269494144196338226946082),(722,15089887040847405711394),(723,14499591248083033849922),(724,3187043),(725,16711606441),(726,127005405601937),(727,129206173704365),(728,62127709175822),(729,833201669352685600),(730,563012080056377361),(731,563016481593065532),(732,8412701696994047139994),(733,4464404833902377828377),(734,4612235493320014774298),(735,127558852665510),(736,833228057832972320),(737,127558852665527),(738,127005875388591),(739,7718420539),(740,68724845707293),(741,4612231017210057252889),(742,4243165518152532975642),(743,1044962122311327951),(744,1058466873409659037),(745,1040455771153162409),(746,508942495712141337),(747,1085496717980950733),(748,1094480824873951386),(751,15503851727),(752,1053945129088696474),(753,16174932169),(754,121503618818080),(758,56221765875503560011464736),(763,4058639516323945988113),(779,131957100691567),(805,72543150055174819117801519),(806,4464404833902378016800),(814,119857237131296),(817,1094503917571063974),(821,1080983769819603056),(829,1089999766509469807),(841,963872582959571002),(843,72543150100227313032085551),(880,15705260155),(881,981890277789138976),(886,9150404801458388541468),(918,1094480824873951402),(919,1080990919330308294),(920,128656685785135),(921,495439944778072134),(922,62127709175878),(923,131956832059503),(924,125359158403281),(925,9150449799522517778464),(926,127008090284185),(927,131956831797359),(929,4058747620858488348719),(930,1117019161626460249),(931,1117024659184681049),(932,864776895731335200),(933,1058470170803470504),(934,1094503917638443206),(936,8929197023558036766806),(938,109407245885465),(939,1116998272919207993),(941,60479246942267),(942,1080990364070625361),(944,16242131067),(945,544971292731129894),(946,74957828543627195104747552),(948,1058466873409683663),(950,1094495670428688586),(951,8523422700980246069390),(952,8412692695292820635790),(953,1026937277300465809),(954,1058448728514674830),(958,101167352111254),(960,8560329705972249903150),(962,1080983767806247005),(964,66528238821432),(966,68725382848541),(967,9150512881256066572303),(970,131956831281259),(971,12349530278),(973,481917598943272974),(974,102266258858047),(975,131955220938833),(976,981902377316458576),(978,118209782169742),(979,544992185599778838),(980,1117026313418776754),(982,544997684231733304),(983,102266998014131),(984,7121289985950064312462),(986,1044962122311065775),(987,1026926830329102489),(988,118208238657678),(989,113811198836890),(990,105565331505198),(991,797172872199495712),(992,14631256187),(993,1040449725382910154),(994,132502896615590),(996,15503999119),(997,9150566914006234890272),(998,1040432131183337622),(999,1117010367546597430),(1000,1026926829993599151),(1001,120407060586646),(1002,113811266068650),(1004,963869287847886934),(1005,14315123807345938333762),(1006,98967590600828),(1007,1080977173152391232),(1008,16309330098),(1009,120409073827982),(1010,129207784546474),(1011,105565331505215),(1012,50583440990237),(1013,113811198787734),(1014,1094504467595583658),(1015,4464404830053214715921),(1016,1085494517078286505),(1017,113810192154769),(1018,1044962120432017583),(1019,1040432130981970062),(1020,102265050898493),(1023,1053928081825734717),(1024,927847083804196911),(1025,927847088032440384),(1029,15369650290),(1031,5839020054),(1032,1080978823158759568),(1034,131957100232815),(1035,100615851294873),(1036,127007485984943),(1037,131957301846188),(1038,131955691233424),(1039,563016481593032760),(1040,127007553347726),(1041,4611978786491785805853),(1042,414381198463688730),(1043,837753103238774817),(1044,16242262139),(1045,1117024664487059631),(1046,118210050629785),(1047,1116998273120780461),(1049,8486484158688973414439),(1051,66528238559257),(1052,126458467934310),(1053,927827290380312637),(1054,981897974370648096),(1055,118211393175694),(1056,102816753819802),(1057,1080983764853260320),(1059,752161617823416390),(1060,8929151952371149299727),(1061,9150639008432972570679),(1062,4612231017210325721117),(1063,9150512885655724056608),(1065,8855495625550381531290),(1066,1053968769527701568),(1067,2398355982998258786326),(1068,1053944579131490446),(1069,986400482137440410),(1072,571996609764109536384212213782),(1073,1116976274834137143),(1074,118210453250190),(1075,100616052613262),(1076,1053955575388168256),(1077,563012081935695919),(1078,8929021365024385925136),(1079,1089970077414260850),(1080,120960977617083),(1081,596756014607177867081553363110),(1082,544999332492271641),(1083,563017031415726109),(1084,1026926830597660840),(1085,125358755668143),(1087,72844311567401956903420048),(1088,13892845718),(1089,1058466322848465038),(1090,11745362070),(1091,8412701699742960402574),(1092,1058448728514674833),(1093,96216797241383),(1095,11745362073),(1096,1058448728581857422),(1097,517946396499173414),(1099,71031291772808704465240096),(1100,4501523521823851372599),(1102,34156212967058508525740046),(1103,4501523518525920698394),(1104,103915594293390),(1105,96218677321870),(1106,48383880978464),(1107,102816552321087),(1108,131955220668523),(1110,68725382578205),(1111,1058448728716075162),(1114,4501528034769931788338),(1115,1117012564556595289),(1116,986399379404029984),(1117,1058466323049865370),(1118,7600878297068635430960),(1119,932350685579051054),(1120,1035941176476033082),(1121,544992735355404313),(1122,13893189830),(1125,100617059385495),(1126,13892903066),(1128,475412501027287136226008105008),(1129,1094495120404332698),(1130,563012083009585200),(1131,73450656103665879947215002),(1132,7084252354570109820987),(1133,1053947878404218944),(1134,968389380955103382),(1135,14430126247),(1136,8412710711340798935190),(1137,114363102478511),(1138,396364600662482969),(1139,1253521),(1141,4501298320399321505818),(1142,1080990367291924544),(1144,11745444006),(1145,48382739742737),(1146,8966144560948835467414),(1147,4612235524110098907218),(1148,1116998273120706712),(1151,126457662529583),(1152,14698152093),(1154,113813011087535),(1156,1094477526070509718),(1157,1094502817254269082),(1158,4169243409676329164814),(1159,1094477526070542490),(1160,1040450275608510671),(1161,4612194984014454988847),(1162,1053962173397459034),(1163,7933045809333962743950),(1164,864790096045736000),(1165,116004383023174),(1166,1094495120471548054),(1167,1026938926232289433),(1168,133605831123122),(1169,1094498968963555482),(1170,4612167953620597694493),(1171,1080977173152145472),(1173,544997684231462937),(1175,133056142303399),(1176,8523382168583667310797),(1178,127007620407462),(1179,120409141239986),(1180,414381198463688733),(1181,495439394417811470),(1182,58829979639870),(1183,67077793439806),(1184,544997684231471129),(1185,128107534688406),(1186,68725584363552),(1187,9150566958538603757600),(1188,15503655095),(1189,8486466157489234174016),(1190,133603213631631),(1191,1099011914909311159),(1192,120407261945998),(1193,4612235493320014839850),(1194,62128581246993),(1195,47833453879321),(1196,2398355982998929932313),(1197,127008090284182),(1198,14430036122),(1199,1089973926376063130),(1200,128658297176175),(1201,128655075270710),(1202,1040432681274704047),(1203,9150666051479267893455),(1204,463919145969770518),(1205,1117024664621359281),(1206,8928926761944420581408),(1207,136905438937200),(1208,1080993118353596618),(1209,7895891078868353277984),(1211,73146874838493114969554976),(1212,16241279009),(1213,9187568539678377894089),(1214,4243142982560129671193),(1219,6789122479188201341073),(1220,50033148035101),(1222,15571149026),(1223,13355925646),(1224,544997684231815238),(1225,15503917271),(1226,864786796167815192),(1227,4464621008333423632416),(1228,292768064666533913),(1229,563016478237351961),(1230,111611974123661),(1232,69822218100018308717183008),(1233,4169256928723025002513),(1234,824255500577480846),(1235,126457663201391),(1236,129207314809039),(1238,8928737577771030937632),(1242,562999985160208413),(1243,10067492897),(1244,12282109985),(1245,14497276114),(1246,13892796566),(1247,128655344132262),(1249,114363102445713),(1251,981890834122326158),(1253,614091710584585833374241325254),(1254,13356171447),(1255,127008761258153),(1256,4501523518525920698442),(1257,48384350765126),(1258,1117026313418997970),(1259,100617193595030),(1260,8486430117692468551751),(1261,1080963977804906559),(1262,73146432067095200283426848),(1263,127007486197935),(1265,68726859456574),(1268,8375664079363223412878),(1269,15503999081),(1270,5276264235127957438502),(1272,1053968770467840062),(1273,13893034017),(1275,12282232977),(1276,14429716625),(1277,62128581632032),(1278,1310874),(1279,50582836740113),(1281,12550668445),(1282,13355974798),(1283,12282232974),(1284,13893034144),(1285,14429667470),(1287,13892845721),(1288,13892821145),(1289,15503908953),(1290,8671010152272834715817),(1291,1053962173397557326),(1295,481939042305957930),(1296,14026506272),(1297,50033282474013),(1298,133604018970807),(1299,131955220668463),(1301,68916852234211894783967389),(1303,8855495625552529318092),(1304,7600923328665922953231),(1305,292768064398032913),(1307,105563586011200),(1308,1058466323519676623),(1309,1094506666081501295),(1310,12349530287),(1312,4280162600086766542898),(1313,14429839520),(1314,11812593830),(1315,1089973376687325334),(1316,118211594076303),(1317,120410079993939),(1319,1026938926433222798),(1320,133056410632375),(1321,1094503917638443174),(1322,127007485976746),(1323,102266796204086),(1324,508942496047685664),(1325,15704481825),(1327,972895730301067417),(1328,14026473504),(1329,1085496717980852429),(1330,1044962121573015718),(1332,1121521666105204940),(1334,133057081180274),(1335,1121521666105114777),(1337,133048558133339),(1338,133606435258599),(1340,1058449279075893421),(1342,127005942538393),(1344,837768498281513083),(1345,4169256924873861890073),(1346,131957099716687),(1347,10738671758),(1348,563016479981961241),(1350,1058459725644292241),(1352,102816485294234),(1353,8892398110452433166478),(1354,67077390450735),(1355,11812593815),(1356,927841586246377526),(1357,6309281904905026920462),(1358,133605831155925),(1359,1094503917571096746),(1360,96768768655505),(1361,14563278880),(1362,1053969318881386638),(1363,869290946491195534),(1364,1058449279075868826),(1365,68726657892399),(1366,1094503917571219669),(1367,67077122015279),(1368,119861331804371),(1369,109413152407694),(1370,1085463728604979342),(1371,37783470180869797893832736),(1372,114363102445743),(1373,8634058125027915120782),(1375,8670987648019868377263),(1376,74960116241692341310070841),(1378,8966176092744169758924),(1379,1121529913046163637),(1380,13893034138),(1381,864791195691204718),(1382,1085494515534741673),(1383,11812593834),(1384,35738087718941),(1386,118761685827751),(1387,121510666354899),(1391,842269349196808334),(1392,136355146326136),(1393,14429716634),(1394,1053962723422486682),(1396,1094498968359354550),(1397,1053962173465280687),(1398,8929093429220057890970),(1400,8966135553749580988598),(1401,131955220422673),(1402,118209245290641),(1405,563016479982411808),(1406,125908511481958),(1407,797205857883873312),(1408,1089971176120139839),(1410,113262180917326),(1411,131953878589552),(1412,83572547919905),(1415,113811266068649),(1417,6863008549519725232191),(1419,120409141239978),(1420,14429839514),(1421,120410953179311),(1422,47833453633558),(1423,66526292607008),(1424,118210050777245),(1425,45943756446828684319776800),(1426,117655864999968),(1427,7084360467906450227263),(1428,463918595676954641),(1429,14631010397),(1430,9150675033934543708216),(1431,69519949639048609088847894),(1432,11745312921),(1433,120409074032793),(1434,819750799357239312),(1435,14026506328),(1436,7084369478404239851583),(1438,1058470170803527855),(1439,11208491150),(1440,127005405601934),(1441,127008761053359),(1442,96218677321873),(1443,8929305062663852113967),(1444,508963937866612783),(1445,1053944579802652841),(1446,517972787127246910),(1447,50583440990233),(1448,990912328639144093),(1450,105563586428961),(1453,1121524412602171542),(1454,128658095661223),(1456,9150548933144977547322),(1457,1117024664621293736),(1458,1035941176878686272),(1460,136349643120727),(1461,131957099815024),(1462,1053962167894270027),(1463,1053962170042114076),(1464,1089954680358510679),(1465,463919145969901590),(1466,544992735355478071),(1468,129206643695786),(1470,14698373280),(1471,119311374590104),(1472,118209782366383),(1473,67075511402543),(1474,14430126223),(1475,50583642439712),(1476,131956026073200),(1477,292764215570333721),(1478,67077793472574),(1479,133053390143598),(1480,508942495779250208),(1481,50583642505248),(1482,67077793243198),(1483,544971293200973849),(1484,1117026313418735794),(1485,1089973376687399062),(1486,8670996655768945770638),(1487,562997786405216281),(1488,113259362353233),(1490,4612194960922563051549),(1492,50583441113151),(1493,8523422707028097401039),(1494,698125016478736426),(1495,129207985979598),(1496,114363102257303),(1497,463919145969926223),(1498,1035941172315086919),(1499,4464404825654161514513),(1500,864776894657339417),(1502,12349530255),(1503,1080993118353195178),(1504,50032745603101),(1507,73148683042801838890270862),(1508,12349530151),(1509,1116991675178483832),(1510,136355684065397),(1511,9150675030637351862389),(1513,8412557571359201657000),(1514,1090003059340124272),(1515,113811266068646),(1516,129205167063215),(1517,87971266240657),(1518,1058452027854938273),(1519,1099011914909573335),(1520,563012081130143773),(1524,1094478076094898346),(1525,8412557571909225906343),(1526,127558852329615),(1527,113811198918822),(1529,599217989345283109979578171417),(1530,1080993118353236138),(1531,4612231017210057261081),(1532,1040432681274720431),(1533,69823878640316744065187990),(1535,1121521114201645228),(1536,9150512902143969075257),(1537,819743103312715800),(1538,96768768606350),(1540,1053941280395296874),(1541,67077793128495),(1542,927840490828922958),(1543,128658296397871),(1544,644075225155715142),(1546,517963990765592601),(1549,85772108693537),(1550,6174736464),(1551,120960977551547),(1552,132506654728337),(1553,1035926881885814886),(1554,8188182590),(1556,463918595744325646),(1557,549472143847866394),(1558,8855085735304879267855),(1559,8966176069101918019757),(1560,4058531420036948869134),(1561,36573806464468972835561497),(1563,292766964349526048),(1565,8412557571909225906326),(1566,4169428079254035619857),(1567,7121168360166916481039),(1568,120409476538510),(1569,67077122154558),(1570,7084234319281953177632),(1572,128657491050589),(1573,1035947767908466720),(1574,1053955574985613390),(1575,9150639005135377129515),(1576,1117021362931589240),(1577,1117021365079072888),(1578,1053968771272630374),(1579,8670987648569691291822),(1580,12483256427),(1581,72544182757539843632652302),(1583,128652525133840),(1584,16241868923),(1585,119856432111632),(1587,1080969473886650401),(1591,102264782938136),(1592,1117005967486820430),(1594,1116994972370542650),(1595,1117012018358452376),(1596,1040455771018879146),(1598,136349643407449),(1599,136349911810141),(1601,67077793439803),(1602,117657945735257),(1603,1035911484024758359),(1604,8043708236831480209423),(1605,927827295346475041),(1606,981868291314917409),(1607,1080949682677350433),(1608,6641602578040793268257),(1609,837748703783444496),(1610,1080992565912625264),(1615,8855121781696299016225),(1617,981868287489605664),(1619,74960116115532720757932064),(1620,1040450275608486038),(1621,981897980947685454),(1622,69823878775441777262977166),(1623,1040455771018895529),(1624,810742502201974899),(1626,9150449853955188408377),(1627,1080981568514555993),(1629,963872585039945786),(1630,981886983012835344),(1631,963856092365529116),(1632,3800421136337515962385),(1633,1053962173465280654),(1634,118209782218897),(1636,133605361377423),(1637,8855495625549576224910),(1639,67077591801903),(1640,1080980472493310064),(1641,1089999768120082543),(1642,128658296504431),(1643,126457662636143),(1644,117656066662489),(1645,1053968769125048378),(1646,1053968767111782428),(1647,1053968771272532058),(1648,131949650665584),(1649,136347697217651),(1650,4464630027627574779929),(1651,118209782341695),(1652,14430101658),(1654,1035947773545898086),(1655,1080990366889271354),(1656,9150548929847785488473),(1657,1080966173405634672),(1658,1117024663345430617),(1659,1116994970424639603),(1660,1117010367815032890),(1661,10738679961),(1662,544983388365709337),(1663,6862873390397438509088),(1664,7084387473003217420304),(1666,66526628208672),(1667,927847086018904097),(1668,544997683157917728),(1669,1053921484755968033),(1670,1053947876122378273),(1671,6174736416),(1672,119859653337152),(1673,1049405239469809719),(1674,1058448728514699406),(1677,62871263855890825760309384),(1678,128652592103448),(1679,11745337497),(1680,8855491117553982341134),(1681,1261601),(1683,133055537594430),(1684,1080990366084055102),(1685,133051108515864),(1686,133056611336254),(1687,111611974221965),(1688,12885418031),(1689,105561304449071),(1691,1080969472007086127),(1694,1062978719843836079),(1695,8707894651362940936298),(1696,126456320450662),(1697,1080990368231538750),(1698,8966135553199758074039),(1699,8412557572458243481754),(1701,136901680824378),(1703,119857237065760),(1705,128654806728766),(1706,8671010148973494411419),(1707,9150666037728257966112),(1709,510086307918688286936800813088),(1710,119305400967200),(1711,1117019165250486383),(1712,1053962174002225294),(1713,12282208401),(1715,1058455326389821582),(1720,131956831387759)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2573325 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x114c0738349157d 0x9d413380ea84eb 0x105c11e80c107fa 0x3f468740eb817e) (w 0xb403b82530bde 0x105c133860f047a 0x165c67c42538342 0x684350825305eb)) (q (w 0xa1a129c3bd0182 0x28545d788791aaa 0x3ac12988a702e6 0xac073834907fa) (w 0x1872075c23d0182 0x1a6c453811104ce 0x30401581a101d6 0x165c42740eb882e))) (q (q (w 0x229c07a81130222 0x30401580e70692 0x44441b860e84a7 0x2cb217bc02b0ce6) (w 0x1a8c3398c03047e 0x12c43243018342 0x14c417b83010627 0x1a8401585970d46)) (q (w 0xbde11e80c10342 0x1a6c17b84530725 0x684075802704a6 0x305432240eb847a) (w 0x18fc316860904ea 0xff4453810d0222 0x86401642758056 0x1a8c67c85310a96)))) (q (q (q (w 0x3040158673004e 0x68435085970342 0x166418442198182 0x1a6c10c84530b2e) (w 0x3040d0802704ea 0x290a10cc0eb047a 0x864129862f021a 0x8f406081a101d6)) (q (w 0x86604489c681d7 0x8f406083fd0096 0xdb417a8ba884a7 0x39c12981a1082e) (w 0x44c60242538182 0x12c12985ef03a6 0x94e11e80c10342 0x1f44665872d08ad))) (q (q (w 0x9d60b9889103aa 0x11a41298baf0096 0x39c1a483fd01d6 0x1c72075c23d0182) (w 0xbd61f2823d8b2e 0x3ac07383f30bfd 0xac12988a70226 0x3d407389ff0182)) (q (w 0x94c453810d1656 0xe7c1fe80c10056 0x2cac08980f501ce 0xac12988a7021a) (w 0x1c82060c3fd0182 0x2fd45ec40eb972a 0x524478425382e6 0x1ada180c17305ef))))) (q (q (q (q (w 0x6bc34343418576 0x1adc69882ab0cda 0x2c6c13386ea86bb 0x1ca406084230df2) (w 0x43433686230c8a 0x1a1c58082b30222 0xd740d086a10056 0x3094133c1a10d42)) (q (w 0x20a445d876086bb 0x180c424889c86d3 0x166439084df04ce 0x2df43b0439f8cda) (w 0xe7c0b18aec8773 0x44c01587610176 0x1345ce439f8772 0x20a43b080bb073e))) (q (q (w 0x137c1ae439f8e0e 0x166433687210773 0xf6c456439f873e 0xee61dc866c878f) (w 0x2e0a1f9ca950e35 0x13410c440184ce 0x1006200866c8433 0x1c8439484df037d)) (q (w 0x19b41cf86a10b32 0x92408289dc837f 0x20a21cfc1bf0d6e 0x26a41f9440d8afe) (w 0x19b41338381081a 0x1ca21cfc39f0e42 0xd742a58b970ae6 0xf941cf86d909d6)))) (q (q (q (w 0x188c33682670492 0x1b621cfc1bf0d6e 0x165439089fb1352 0x414414844306c6) (w 0x1c9c0df86b70c46 0xee44b743f3873e 0xfce1cf872707e6 0x99c5a3839f14d9)) (q (w 0x15e4394440d8cda 0x1adc0dc8105186e 0x10344b7866d037e 0x188c1cf872707e6) (w 0xf545b88750873f 0x100436c83811a1e 0x99c22f872114e6 0x1adc31181050cda))) (q (q (w 0xe7c37c8761037e 0x1a1c5e4890c873f 0x19b413382310472 0xec21a81bf0d6e) (w 0x6fc35b8623020a 0xfce1cf86030cda 0x1adc08282f117e5 0x1b641dc866d037e)) (q (w 0x29b21dcc62307e6 0x10d40df86b70492 0x6fc35b8623020a 0xee4390839f0c06) (w 0x4145db439f8cda 0xfce1788c248773 0xe7a200c0131105 0x1ec4de440d91ce)))))) (q (q (q (q (q (w 0x19140848a028837 0x1adc14782970d42 0x180a1cfc39f037e 0x19b4133840d0982) (w 0xe7c0df86b712f2 0xe7e68f81bf8e52 0x10360d48ab510fd 0x1284240850d0e41)) (q (w 0x116433d8cd309b2 0x2a5c00880130e36 0x99c612844f837e 0x2c3ba44739052) (w 0x6fc23984c18022 0x1b6426e8b8f08e7 0x24fc4158712899b 0x99c26688830ec2))) (q (q (w 0x2c00984ef037e 0x99c2d98964899b 0xd02279c1bf08ae 0x108c394450d83aa) (w 0xf6c3c6451d8c8a 0x14360d6850c8a43 0x2b40578b9d0df1 0xbc0b445258e0e)) (q (w 0x9dc201817d004a 0x2a4c55f40258186 0x52422b82531a7a 0x2ec0d581a7002a) (w 0xbe0df817301ca 0x1ada061c4cd01e1 0x166407540e58b7a 0x1b6429b86b704ce)))) (q (q (q (w 0x174437c40eb8ac6 0x25b42218415082e 0x1c841bb88d50e36 0x6fc0d681d510da) (w 0x3ac40c82b501d6 0x320c39040eb837e 0x158c07587130b32 0x1432072c56301ca)) (q (w 0x1ca2075c1bf04ce 0x96c11540e581ca 0x5f61df835482d3 0x25da12dc3db14d9) (w 0x25e40df8267112e 0x31845ec81be877f 0x21b2201c35d1052 0x6fc13380530576))) (q (q (w 0xa2c20181ad12f2 0x4a414c81e4899b 0x7341a042998312 0x99c277829910de) (w 0xa2c0d68979037e 0xa6620184cd0312 0x25e414c80eb0e41 0x5cc58b84030516)) (q (w 0xd743b08829037e 0x130a075c35d18c2 0x1be214cc905125e 0xa6418a83231782) (w 0xa660df80510356 0x1c840ea8ad10d6d 0x6fc14c86d909ba 0x1fa214cc1ad01d6))))) (q (q (q (q (w 0x1adc375825b0a3a 0x136439081d502f6 0x116438d867b19a6 0x3ac0df80bf0532) (w 0x5ee5c586b6817f 0x1c843fb81d50d0e 0x19ec66984d900a2 0x3ac4bc81bf0e36)) (q (w 0x25e44d6425b835a 0x43406187208533 0xa6435b81d50b2e 0x96c0d681bf00a2) (w 0x2fc322839f0c46 0x2fe4bc80e502c6 0x1c840ea89ad0d6d 0x6fc05f86d909ba))) (q (q (w 0x2fe0d680eb12f2 0x30e14f80b51551 0x30c101802f1109 0x7540e881cb10de) (w 0x1c4a017c473037e 0x137426d86d914aa 0x3ac0b9802f0e42 0xbf4661402f837e)) (q (w 0x334c02887eb0176 0x6fc239802f0cf6 0x113c3f5402f81d6 0x1a8405f80ad0cf6) (w 0x30e07581bf005e 0x75435b81ad0531 0x6fc07584dd0e42 0x2fc0568b3084b7)))) (q (q (q (w 0xa660df802f0d42 0x1a1c322810d02f5 0x96c36c80870a4a 0x3cc07782990c46) (w 0x2fc05680c30096 0x6fc0d6802f0d42 0x215c343402f92f2 0x188c1338077010e)) (q (w 0xbc02881a9026a 0x2b407240bf837e 0x5cc350816312f2 0x1ada061c1bf0faa) (w 0x1fac3dd810d017e 0x2fe01781bf0186 0x2fc322852501c9 0x58c4bc81730d42))) (q (q (w 0xbc0df80510faa 0x2fc40c8cd2817f 0x2fe01780eb037e 0x1adc11c83bf0e51) (w 0x1c8433d86230b32 0x3ac05f86d909ba 0x13cc2e9886e8187 0x1ca43e6828f0402)) (q (w 0x1adc0d2816f010e 0x6fc015814712ca 0x1c4c33d802f12f2 0x5ee07586d909ce) (w 0x2fc0bd80c30d0d 0x30c5ec86a08187 0x3ac0df80bf0cf6 0x2fe0df8b31005e))))))) (q (q (q (q (q (q (w 0x6a400a8cc30cf5 0x2ec567804b02e6 0xbc07581bf017e 0x2b41d880e48187) (w 0x1a840178979037e 0x25aa017c0bf0186 0xbbc1be40bf8aaa 0x5640a884848187)) (q (w 0x2fe4134891881cb 0x1abc4398acd0396 0x3ae0a381a50056 0x16bc0e483150659) (w 0xe4357815717a6 0x1aa426e81a50eea 0x3ac35a814717de 0x1dd45de802b02e6))) (q (q (w 0x232c3e640eb828e 0x1ae2075c17301d6 0x1aac2448bff1186 0x14cc24284870c22) (w 0x4c00580811702 0xac3e68bf90462 0x171a040c0eb028e 0x3ac528415189ba)) (q (w 0x1fb2075c02b0cb2 0x5642d089190316 0x294c22981f11686 0x2040a3802b0d5e) (w 0x206015865901d6 0x216404084590f91 0xac32c8081028e 0x59c6578a9681d7)))) (q (q (q (w 0x1abc075816d17a6 0x20422c87b5028e 0x1f32075c02b0cb2 0x116425880eb0026) (w 0x3ae01586590102 0x3ac040845918f1 0x22fa075c02b0cb2 0x236c15841678056)) (q (w 0x21a400589090d1a 0x51c07581670102 0x1fd20b3c02b0cb2 0x7940ac8157139a) (w 0x59c0d487f70302 0x5660158659028e 0x74448c81f10b89 0x1fdc0d4818102b2))) (q (q (w 0x3ac32c814702ce 0x7c46a941598056 0x73c35a891909b2 0x196403381d70392) (w 0x3ac01580810d66 0x19640ac85ad02b2 0x6440bb40818056 0x137c04088ec81d7)) (q (w 0x1374310408189de 0x278c31341598c2a 0x186431380c10c32 0x5de045815a82cf) (w 0x18520bdc08b0b25 0x13ac310861d0366 0x60630584df09d2 0x136c30a848d0c39))))) (q (q (q (q (w 0x75c42c862109ba 0x2d454b80110026 0x6041a6804501e2 0x62e331802e8303) (w 0x820dfc4171049 0xad419580f51406 0x27dc6018c2484b7 0xff412d818101ea)) (q (w 0x3d458482b50656 0x60448086188303 0x96e15a832b01ea 0x1872133cac50605) (w 0x3d4480425f84be 0x9a44fc8c1a84d3 0x1e4342429981ea 0x10fc68742b58c42))) (q (q (w 0xec0354303895a 0x3ca035c3490c02 0x305437e432b9492 0x1ae03586d6865b) (w 0x228a1a0c16304e5 0x13c450434d809e 0xd3454882871796 0xd8c07a8988869b)) (q (w 0x191c1af86fb1102 0x2ec0d58011002a 0xd361a6804f016a 0x189a13dc27b1aa5) (w 0x1b521aec61f0abe 0x1c3a1bec6dd0abe 0xdf41758bb50abe 0xec612d8610873f)))) (q (q (q (w 0x11c21dfcc291071 0x72c0fd43fd851e 0x7ee61686d68397 0x152a201c5610db9) (w 0xe6c017444f866e 0x7c60f8802e8737 0xba0f9c1f3005d 0x14a401744718a4e)) (q (w 0x114e229802e88e7 0x1162246c5130a7d 0x148c01744598a26 0x7e628981f88963) (w 0xe8a1ccc399005d 0x7d401743a38a26 0x1336469802e83eb 0xba22bc51308ad))) (q (q (w 0x275401744f39246 0x1476484802e8a1b 0xba291c74d005d 0x117401745259242) (w 0x149e2898a5088bb 0xba06dc0db005d 0x2a7401745299396 0x14be289897a8a57)) (q (w 0xba299caad005d 0x144c523453795e2 0x14fe563802e8a73 0xba2a7cac5005d) (w 0x2e6401745558f52 0x156653a802e8aaf 0x2f322b8cbdf005d 0x144c5ea45758a26)))))) (q (q (q (q (q (w 0x53e0a7802e8aef 0xba2bcc513179d 0x2fa4017457d929e 0xfe61fc802e8aff) (w 0xba2c6cae9005d 0x24740174593985e 0x16ce485802e8b3f 0xba182c305005d)) (q (w 0x107401745bd91ea 0x174654f802e883b 0x31822edca3b005d 0x144c19c45dd8a26) (w 0xe8628983a08673 0x1242301c513178d 0x1c401744918a26 0x188e3b6802e80e3))) (q (q (w 0xcda314c8d7005d 0x243c01743378a26 0xfb628983ec8c6f 0xba31dca53005d) (w 0x824017421b8436 0x1916289895e8413 0x34b2198c5130661 0x144c3b046558a26)) (q (w 0x196628988288caf 0xba331c5131a55 0x1f84017466d929a 0x1a1e512802e8cf7) (w 0x1022209c5130825 0x61c01744098a26 0x1a862898d26830f 0xba179c2f3005d)))) (q (q (q (w 0x11bc01745d98bb2 0x1aae2898b9a88df 0x91a15bc513056d 0xe5c01742478a26) (w 0x15462a8802e872f 0xba1b4c51306d1 0x351401741b5836a 0x1ade664802e8d5f)) (q (w 0xba133c267005d 0x144c227402f8632 0x334412a82e48633 0x185c39b874b063e) (w 0x113e028876e84ab 0x343a155c2ab00cd 0x22407883d501ea 0x2cac00a8ad50096))) (q (q (w 0x144e58c80bb1642 0x70a17dc2fb15d5 0x30942c189610a16 0x6a43ba86e105f6) (w 0x2ec06582ab0a26 0x5de0bb804b1632 0x5da285c2ab1849 0x2cac1e645138b32)) (q (w 0x165c590886501ea 0x2ec17d80f10a26 0x12c04481771632 0x224078817717ba) (w 0x30434541778096 0xe6c57242fb8cfa 0x144e0258aa4879b 0x39404d80570045))))) (q (q (q (q (w 0x6a400b8485061e 0x52417f899301e2 0x1a72011c0890096 0x1bea02bc69109c6) (w 0x1394014409b87b6 0x304330430f8b1e 0x18c236cc6710052 0x1ba635986a9124a)) (q (w 0x22b20c0c1050301 0x102415846eb81f2 0xb6463b44098ce6 0xa4621182908df3) (w 0x73e09e81cf1541 0x1ae2383c45304a5 0x41c65e43b5876a 0x2bc37d47138a92))) (q (q (w 0xacc61240af8c8e 0x1edc00c80aa8e37 0x1bdc65b802c8033 0xec40828bb88e43) (w 0x1ca62b4845e8e4f 0x1a7a157c2af0265 0xacc17d472d89ba 0x1d061038d0e85f7)) (q (w 0x181c5d080fd0885 0x1a445ca869e8e9b 0xb422286fc8e9f 0x10bc313475180f2) (w 0xcdc29e442f8c2a 0x1d463a884eb0db6 0x207a3a9c4dd0d09 0x5cc22c475987b6)))) (q (q (q (w 0x4cc0a487c48ebf 0x1d9e3ba84588ec3 0x1dae34f8a230c85 0xd1200dc01b0141) (w 0xa84606476d87b6 0xa86612858303a2 0x1d7e52a875f0529 0xac45381d50881)) (q (w 0x130407780bb0cae 0x2d043af82cb01e2 0xe4407342cb8096 0x195c05d82028883) (w 0xc0443442038cb2 0x9fe13f82f68eef 0x80c61282bb0eed 0xa2c14f8b41035a))) (q (q (w 0xbb413f80ef01ea 0x16ec30d42038ebe 0x16ee48c8bcb0266 0x4f432c82a10351) (w 0xa9c08485bb1a2a 0x9fc07780f50406 0x80e176875f0516 0x9fe32c82ed1849)) (q (w 0x79c1c789371229 0x12a432c85190a2e 0x16041a284290a62 0xd1421485310cb2) (w 0x14c43b6854a8543 0xa84341884b068a 0x9c3af827f0852 0x9fa101c2030602)))))))) (q (q (q (q (q (q (q (w 0x1ec3ab42a18602 0x1ffc271883a854f 0x3bc153816a8953 0x21a425480b501e6) (w 0x5240d481ad0542 0x1d7c101830105da 0x160a0b5c2cb0096 0x5ac180827f0b2a)) (q (w 0xada101c2cb0ebe 0x12c10181470ece 0x21040a08b268407 0xac0438bfb01e6) (w 0x22b20a0c6650052 0x3d4305862b07ba 0x1ef407b85910382 0x1b6433880bb0282))) (q (q (w 0x50610180290cbe 0x80e3fc88d90d75 0x9fe37880c10e19 0x2c9c0d081bd0d31) (w 0x4bc098812b1672 0xa86612827f84fe 0x13a43808d3d0051 0xa9e232846109c2)) (q (w 0x28bc38042cb984a 0x1c1426e84d90da2 0x1f8a176c2e108c2 0x4dc01c822100ee) (w 0xa41b58c231852 0x15643ec81e70cfe 0x19ec2be8d3d0da2 0x32c40488a2f0ae2)))) (q (q (q (w 0x118c170846708c2 0x4bc098812b08ca 0x12ea180c70504fe 0x12a623284610646) (w 0x1c2a28bcbb31845 0x1c322c0c1370ec6 0xc0618086f10ac2 0xc04380855f0e19)) (q (w 0x4ac0988cb08603 0x16542c045bb825e 0x1c0433f8d3d0052 0x1f74048855f0afa) (w 0x308c2dd867b03ce 0x119c230830104e2 0x4c4095891908ca 0x308a048c27f025e))) (q (q (w 0x1184014898d155e 0x4bc098812b08c6 0x186a180c09104fe 0x87403b80790fa6) (w 0x2b04678878d0c7a 0x79c13f89190b2a 0x4bc2b887d90cf6 0x15f433f812b0262)) (q (w 0xa822b8c46108ce 0x12a436842a18122 0x160618784eb0e02 0x16ee13f80290542) (w 0x16ec3da82cb1845 0x24413f846308c2 0x16ee098812f0256 0x1b442e78cf10a95))))) (q (q (q (q (w 0xa8415384e30dfe 0x118c2308d3d0e02 0x15e4385827f08ca 0x246456087dd0ae2) (w 0x4bc2dd812b0262 0xa42c08c248543 0x1654048827f0542 0x75c51985fa8543)) (q (w 0x4c40958919035a 0x33c22b8c27f025e 0x30942a582a715fa 0x4ac17082dd070e) (w 0x24413f812f0262 0x2d3436843878e16 0x16542bc83870702 0x9fc23185710a22))) (q (q (w 0x4bc09582a10de2 0x118469e87010262 0x1654560438788ca 0x4ac48c8217070e) (w 0x278a1c3c12f0262 0x19fc3da8c23054e 0x9fc2318461070e 0x4c4097812b0fba)) (q (w 0x131a153c2a10de2 0x33c421b438784fe 0x13ac3688afd0fb2 0x1bfc23e82e7070e) (w 0x4bc09584610262 0xe1e13f802908c6 0x16541c384e90889 0x4ac3ee82a10de2)))) (q (q (q (w 0xa9c0148131025e 0xb2c57e42a784fe 0x34f4380893d0da2 0x1bc415380db0602) (w 0xb8c23384610542 0x36e048827f08ca 0x18f430d81090f75 0x6fc49c8b97015a)) (q (w 0xc5419186f1082e 0x139c38086d10e96 0xa3c13f846109c2 0x4bc098812b1232) (w 0x1a64048827f184a 0x4bc09587dd01b6 0x6fe2ca870b0262 0x6fc150c2c90051))) (q (q (w 0x1a6413f846508c2 0xa820dfc12f01b6 0x36c34c827f08ca 0x19ea150c461025e) (w 0x224c153c13103ee 0xa843da867f1582 0x6fc37f847f026a 0x1a6423184610b2a)) (q (w 0x4bc095891901b6 0x137c3c040db8262 0xb74230813104aa 0x9fc23182e30256) (w 0x13d20dfc0db0e0a 0x1aaa150c23b07b6 0x136c2e342c9811a 0x4ac06d87051846)))))) (q (q (q (q (q (w 0x9c434c812f0262 0xc065c687008597 0xb2c15381bf1849 0x30920dfc09104fe) (w 0x36c048827f05da 0x34f443580288597 0x1c1413f846508c2 0xb2c37881bf01b6)) (q (w 0x1c14048827f0602 0x308a048c70d01b6 0x4c4014898d09d2 0x118c097812b08c2) (w 0x36c26c8d3e81b7 0x1c14612846508c2 0x1b44138851681b7 0xf6425487d919e2))) (q (q (w 0x202c37887010716 0x32c42b0855f0cf6 0x244015859701b6 0x4c4097812b0fba) (w 0x2ec193885a81b7 0x1994378810d1a7a 0xacc06088a70692 0x1194170846101ce)) (q (w 0x1f74048802b0cfe 0x36c098812f0256 0x1c1408f87dc8183 0x4ac098812f1626) (w 0x36e048802b0182 0x171a08fc5970121 0xb8c16e85cf04aa 0x304153869908c6)))) (q (q (q (w 0x4ac23080910056 0x22d43ec41bf8262 0x118451786f1037e 0x4c40978a8105c2) (w 0x1a6433f81eb0256 0x47c2ba80db0e02 0x24401580c1054e 0x36c0a886d081b7)) (q (w 0x1c140608699054e 0x2442cc80910056 0x30617881788123 0x9c06dc2070785) (w 0x24d41cc82e4823f 0x220c25082c508b2 0x4ae048800b090e 0x1a32097ccd90e55))) (q (q (w 0x1bca098c2030ff2 0x130a0a8c6f709b6 0x10f44ce41bf8906 0x101c56b42039a5e) (w 0xe2c03b811e84ab 0x2aea08fc5950112 0x4c02680110256 0x1aec5c5862684e3)) (q (w 0x2564359427f8d16 0xa9e46a86830c3e 0x9fc15385470e31 0x39c1cc8773068e) (w 0x2441b186170692 0x185c1a480e70caa 0x1cc13d80de84ff 0xeb4101881d0236))))) (q (q (q (q (w 0x1eec5eb8adf00b6 0x9fc01481210356 0x9541a480e706be 0x185c009804d0022) (w 0xca4205811f04e2 0xe7202dc0870112 0x328a08fc2df063a 0x16c191835f06c6)) (q (w 0x9c0268013023e 0x165c06d405b8112 0x9c1c5807701b7 0x231403d808900b6) (w 0x114c194405b8026 0x4409584870746 0x4c16283610112 0xd4612411f809a))) (q (q (w 0x13f44fe87270486 0x39c10385970b2a 0x13402d80f50692 0xf0c03d80890026) (w 0x224013838b00ee 0x1c9c1218020806b 0xca401a80db048a 0x1ec02d838b00ee)) (q (w 0x3ba010c089004e 0xb1408f80210816 0x3d4026801306c2 0x1774612402180b6) (w 0x10bc3a880ca806b 0xfdc1db405b85f6 0x47e04882e481b7 0x1dc2090c091123d)))) (q (q (q (w 0x244099412b8122 0x80e0488a688267 0x109a12ac0910e71 0x24453742718122) (w 0x9fe048852884f7 0x21ea153c091149d 0x2443b742cb8122 0xb86048888685bb)) (q (w 0x153a171c0910fa1 0x2441b942e58122 0xc060488bea85db 0x30ea18ec09111c1) (w 0x2442de43278122 0xd7e0488cac8653 0xd621b9c0910b71 0x24431443598122))) (q (q (w 0x76e04881da870f 0xe1218bc091062d 0x24451543858122 0xe8e04885a08717) (w 0x21ca1e1c0910ee5 0x2446a343d98122 0x101e0488baa87ef 0x1eda205c0910969)) (q (w 0x2445ce44278122 0x676048819c885f 0x99a13ac09104e9 0x24422742678122) (w 0x660488018886f 0x1d82157c091055d 0xc043cb40918122 0x23da227c12d049e))))))) (q (q (q (q (q (q (w 0x1b22230c2d305aa 0x846544463893a 0x157c36544659222 0x138c2cc850a88cf) (w 0x1afa23ec4670d7a 0x80c2324483893a 0x166410b8aca8953 0x208225ac30f08ce)) (q (w 0x130e02788190a1e 0x118223ec47d096a 0x298c17244618aba 0x28e41ac44b588a6) (w 0xb542b4889886b3 0x175c13344fd85a6 0xbe41ac426788a6 0x118a17cc32308ca))) (q (q (w 0xd6616982cf0b2a 0x12d423244638d7e 0x1b2c4f184eb0d7a 0x16643f3865b0d82) (w 0x85c231817704ce 0x1b2a133c47d0d8a 0x1b0416982d10a02 0x1b142298537096b)) (q (w 0x118c133821708fa 0x1b2423086ca84cf 0x1af2133c2670b2a 0x13a4273865b0596) (w 0x1fc2cf86c113c6 0xf9430983d50d96 0x17ca231c5950d92 0x144460e81db06da)))) (q (q (q (w 0x12e425986bd1522 0x133445d83050a1a 0x105413884250b66 0x2e61cd8b510172) (w 0x1b0405c84510d1d 0x1b2c3c6863313c6 0x1da41bf82708173 0x17ca0edc39b0646)) (q (w 0x343c083818115ea 0x1af40ed86c1082e 0x2e427484e70cb6 0x1654231878d0c66) (w 0x2e636585990d4e 0x1b040c0c39b0aa1 0x1b1422a84e113c6 0x1b2c2ca86c30172))) (q (q (w 0x1b2436584610906 0xb3c2cc85950556 0x127205cc26705a6 0x196a0edc2d3059e) (w 0x99e16a82cf08ea 0x1b2c3098b9f0c65 0x5dc088810d0d7e 0x10964c886c8860b)) (q (w 0x1b1c16a82d10955 0x1c6a228c6cb0172 0x1114365446189be 0x2e436384df0566) (w 0x11d62ae86ca88c7 0x3ca231c4630cb5 0x1b0405d87c90482 0x1b0c22986cb0ac2))))) (q (q (q (q (w 0x1144362846304ce 0x1b1c230865a84cf 0x99e13384518172 0x118616882cf0e69) (w 0x1144231c5630d95 0x315a133c2670d1e 0x14ac203445188a6 0xa9a23ec45308ca)) (q (w 0x99a241c4c1009e 0x39c3ad449d8596 0x136c0bc44ab8692 0x5e605c86c70d86) (w 0x15ac36288470ee9 0x1b04255868f02f2 0x1b0c26d82d5059e 0x99c02880b90d8e))) (q (q (w 0x1fac03b880e82f3 0x1276133849d0d7e 0xb54167801d0849 0x2ec61280b90d8e) (w 0x1b0c26d8179093a 0xd2407380b90d8e 0x109649f86c282f3 0x1af405c84610d8d)) (q (w 0xc14453417982f2 0xc1613382170556 0x2e438384630d1d 0x119c362446384ce) (w 0x118e0bc847508c6 0xc160d083050d1d 0x99c233c4530529 0x1b140bc84dd0d7a)))) (q (q (q (w 0x13f405c86c709b2 0x12761828463184a 0x1af424e83c90d1d 0x309426c84dd0d8a) (w 0x5e418280b90d8e 0x86a05cc46304ce 0x5e605c867708c2 0x99e05c83f30ced)) (q (w 0x136432d84670d89 0xbc4212826709be 0x1a3c0d084610d7a 0x1b1c05c867702f2) (w 0x18cc3c686ca82f3 0xca42cf80b707aa 0x19dc01586a70116 0x2ec10442678172))) (q (q (w 0x1afc1ac8178860b 0x7440d4417984ce 0x5e60bc84b484cf 0xdb445283d502f5) (w 0x3b407a810b0be6 0x5ee05c86770116 0x237c00a833107a1 0x5e405b80b50a72)) (q (w 0xf2605c86770116 0xfcc35e417b82f6 0x2e433b817b01ce 0x1b046ae86ca82f7) (w 0x1b1c36182f908ca 0xc3c26f84e90d8a 0xd421f9c0510cb6 0x5ec1f986bd06da)))))) (q (q (q (q (q (w 0xe407a810b0be6 0x22c1e487a501da 0x2e433b82d1059e 0x2ffc0ed86c882f7) (w 0x51c15b81cb0f2e 0x1b1c36186c50cb6 0x137427384e309d6 0x1afc05c867702f2)) (q (w 0x2e450486768397 0x184c1ee89d283b7 0x72c35e81db0212 0x5ec35f82d3059e) (w 0x2e406086768397 0xb4c16783c083b7 0x76c35e817b0d7e 0x5a432b817e83b7))) (q (q (w 0x1b24309807d0fa6 0xb540ed83db07ba 0x1afc05c867705a6 0x184a0bdc17902f6) (w 0xab432d83dd07c2 0x2e433b802b0d4e 0x72c0bd41db8782 0x339c0ed86be82f7)) (q (w 0xb3c07382ad0cb6 0x19dc01586a705a6 0x11d40bc41cb8172 0xb720e5c1cb184a) (w 0x196c27586bd07e6 0x2e433b808b0f9a 0x137c1ac86c683b7 0x76c35f85c50cb6)))) (q (q (q (w 0x1a9c0bd863301fe 0x72c05c86770056 0x89c126840c83b7 0x136c363817b028a) (w 0x196c043805101e2 0x1af405c867709d2 0x26920bdc1cb09ce 0x1440bd831703a2)) (q (w 0x1b1c36286bd0cb6 0x136c27084e709d2 0x2e60e580b90cee 0x5fc05c81db0d85) (w 0xb4c16a81cb0b0e 0x16ac09940b982f2 0xd920bdc44f02f3 0x5fe229845d067e))) (q (q (w 0x72e177831f023d 0x99a0e8cb5b08fd 0x1ba435d41db827a 0x68a113c349094e) (w 0x21429c41a38392 0xc9c19084d2810b 0x189c04689cd0242 0x8c411d82490d16)) (q (w 0x3cc0b189ec84cf 0x2ec2ee42ad8c8a 0x4dc15642b78cae 0x1c5c2ee85870b16) (w 0xadc2ae868b1426 0x19640b98644855b 0xa404482ac859f 0x17742c582b7059e))))) (q (q (q (q (w 0x5e412b8c7c855b 0x210419084d30266 0xf441ca89cd023e 0x1964046828d1376) (w 0xf5415685dd0aba 0x177432b80bb0cae 0x95e0b8830082f3 0x34dc2ca826719c5)) (q (w 0x1aec32b83af186e 0x23411682570056 0xadc32c855d0462 0x4fc1c542678bba) (w 0x234116825704ce 0x177432c86570462 0xac19e86ba827f 0x4fc01f825781ea))) (q (q (w 0x22c3d280ed01ea 0x79209fc2b70aba 0xf640d2851b0312 0x2340a288890efa) (w 0xa40b988af1552 0x162c01582b7027e 0x177209fc5dd0cb2 0x177405d813f0c8a)) (q (w 0xee435d41a58cae 0x216c67186070382 0x3cc3318203007e 0x2574044812107a2) (w 0x162c0b980290176 0x19642ee855d0cae 0xe5408f4267834a 0x177460f8656851b)))) (q (q (q (w 0x256c22b84ba855b 0xab41a186590112 0x175435d42ad84ce 0xa409f868b0b2e) (w 0x19642ee858b02e6 0xab41f786630aba 0xab60d2859519c2 0xbfc232804d0255)) (q (w 0x3d405d8ae28257 0x338409586dd0722 0x5e409b87170b32 0x5cc014813f0d16) (w 0x19642ae86570b16 0x177413382df034a 0x30fc4fc860684cf 0xe441f86dd0076))) (q (q (w 0x58c2c382670336 0x15742c581730052 0x66e0d286590bba 0x22407980391861) (w 0xa40b185870176 0x177432b858b02e6 0x4fc34581a50cb2 0x2ec50542678aba)) (q (w 0xb3e01f80f2856f 0xbfc29a42d18112 0x99c09a81370e2e 0x162c0b9802902f2) (w 0x8ec0d286590bba 0x4fc345819b0d76 0x4fe1568ce30aba 0x161c1a9803f1741))))))))) (q (q (q (q (q (q (q (q (w 0x4fc19186dd062a 0x177405d80f30cb2 0x3cc01c855d0cae 0x195c2ee80bb0112) (w 0x5e60ae8016827f 0x345456f8a910265 0x134153419b82e6 0x99e0858cc4834b)) (q (w 0x1a7a146c28d0639 0x183c351869b1256 0x82a156c1a10ce6 0xf6c371420b8e6e) (w 0x1924595874c85a7 0xbbe07c864885ab 0x1f0407a80b515c5 0x6dc63142ef85de))) (q (q (w 0x1b8c0ca81ad00c2 0x3d419d85870b16 0x84c050845d0776 0x11c42aa84cf0b32) (w 0x14fc0f986f904fe 0xa43e081710266 0xf5417983930b16 0x4d43e4853306be)) (q (w 0x58c0c58143000e 0x114c4ad82e50fca 0x50e17f83d30736 0x26dc17d8b831079) (w 0x52c1cd81430db2 0x14cc1af818b07a6 0xbfc3e4839307aa 0xf4a0a1c45312b6)))) (q (q (q (w 0x256c17f872f0962 0x2e401e859c832b 0x64439f8cce807b 0x182c159860c8427) (w 0xacc344427f8b22 0xacc2da867085e7 0x43459a80050196 0xac4ed80f70226)) (q (w 0xace0bb80f78b32 0x165c3518c7505d1 0x19cc35283130c1e 0xac0d080f70566) (w 0x165c2e586a281ef 0x3dc013860f0d4a 0xace01581a10ce6 0x4741598111111d))) (q (q (w 0x2f8465f42b38056 0x23ca174c0e70882 0x25ca17dc601196e 0x166407382fb05d2) (w 0x434088811301ea 0xac15982e9914e 0x5dc17440f781ee 0xbcc33742b38056)) (q (w 0x44c3cf85970706 0x229c07a82b304fe 0x166401580e70692 0x1664229830884ff) (w 0x9fc07b811d0b2e 0x9fc08e85130056 0x2d844b440f78056 0x1dc04482b3804e))))) (q (q (q (q (w 0x3dc34d888f01e2 0x47402581a10b2e 0xab208ec02b04fe 0x3dc2cb811d0222) (w 0x3de015827f0b32 0xaac0d081ef0ce5 0x47607b80670f3a 0x8bc04c820104d5)) (q (w 0x7b607b81ec83df 0x352c0d08cbb0881 0xaac33983e30342 0x47407a81a101ee) (w 0x22c13e822c823b 0xaac0d08673023a 0x19c3ce814501ee 0x68407b82ab0ce6))) (q (q (w 0x19c0a2879c823b 0x68407b82ab0ce6 0x21c0f7822c84ff 0x684339811d04fe) (w 0x1e5a0f7c0f70556 0xaac33981391696 0x7bc07b80670f3a 0x149c229427f8342)) (q (w 0x4e413f87970ba6 0x19cc033879d03de 0x9fe07b82ab0342 0x1dc03e808b0565) (w 0x19cc0f78139045a 0x3dc033879d0556 0x8b60d0869b0342 0x19cc0f781391489)))) (q (q (q (w 0x19c3ce82ab0342 0x474116815701ee 0x1f8c033c1ef04fe 0x34c40438bbd0db2) (w 0x476043877d01ee 0x56e043815b00cd 0x19c05d8d310db2 0x9f401341a181ee)) (q (w 0x287c07341ef823a 0x19bc5fb8670845b 0x8c40b88b2704b2 0x82408e8099132a) (w 0x3dc69881a100ce 0xfb4330427f83de 0xd24334844b045a 0x8240b1811d04fa))) (q (q (w 0x56c07b8d31010e 0x9fc07381a100ce 0x3dc69880870cce 0x11640e8422d82b6) (w 0x9f40a081ed02e2 0x34c40438209023a 0x7460d0806701ee 0x19c0e888410459)) (q (w 0x17aa0e8c1a1023a 0x3b407a82cf11e6 0x2c9c12c866f07be 0x3dc6988099132a) (w 0xa24112884103de 0x47403381a103a2 0x3cc18a8c108133 0x89404c818d097e)))))) (q (q (q (q (q (w 0x4742c78289050e 0xbac0d0806703a2 0x7bc07b8d310cce 0xfb436c409981ce) (w 0x47413e80e70692 0x18dc07b8d310342 0x2640e881a100ce 0x39e14480668133)) (q (w 0x7b407981b117d9 0x39c11280990282 0x18dc07b827d1a62 0x19c08e81a103a2) (w 0x60c1fb409982b6 0x56c07386d9126e 0x4740d080990446 0x32c03380f71a62))) (q (q (w 0x310c033c0f70556 0x39e0338c248133 0x19c4f140f792c2 0x56e3cf8b1e823b) (w 0x8720c1c0670d41 0x250c532418d80ce 0x237c1cd8b888343 0x3384583808d0a3a)) (q (w 0x4417f818a811b 0x2a1461241b18286 0x74603381b11712 0xb74027830f01cd) (w 0x1c6404481d10dae 0x1ad20e8cb890362 0x120c39b41ed83a6 0x13a407341ef8e7e)))) (q (q (q (w 0x88e0338d42843b 0x1c8a112c0670979 0x185c073422d8aee 0x1a7c39b85c684fb) (w 0xa1e4da872484ff 0x343a080c2390201 0x1c82155c785191e 0x32dc4a242ad856a)) (q (w 0xb760338c328567 0x1932174cb8901cd 0x19c69442f380ce 0xaf603382bc85f7) (w 0x87a15dc0670575 0x19c15c421f80ce 0x88603382208573 0x208a180c0670889))) (q (q (w 0x19c5ca431380ce 0xc9e05c87da863b 0x131a19dc0b90b4d 0x19c5cb433d80ce) (w 0xa6033802886a3 0xc421a9c0671331 0x2e4000431180ce 0x2c605c80b08003)) (q (w 0x13d21acc067127d 0x19c653435f80ce 0x33603380cc86cb 0x26821c1c06710c1) (w 0x2e41eb438b80ce 0xe4e0338aaa8173 0x27c21d7c0670ca9 0x19c4d143b980ce))))) (q (q (q (q (w 0xf06033845e8777 0x2ada1e4c0671529 0x19c2a043d780ce 0xeae03383aa87b3) (w 0x1d3a150c0670541 0x19c01a43df80ce 0xf860338728806b 0x8a2105c0670415)) (q (w 0x160c073406780ce 0xf8e0f3818c8453 0x9f215bc6b7056d 0x39a1f7c2b71712) (w 0xadc5c4814303de 0xadc0e883ee83df 0x130466141ef83de 0x4c00581d105f6))) (q (q (w 0x7460f782b71712 0x7be39b87070b05 0x7bc15bc2b705d1 0x13ac15b42fb83a2) (w 0x74436b82fb0052 0x206015808083a3 0x14e20b5c17702d5 0x303c07342b78296)) (q (w 0xfbe25184d485f7 0xfce34285ed0ce9 0x1c721fbc55f01cd 0x1a0c359869d08b6) (w 0xedc073440d8e3e 0x110600e80e6884b 0x39a222c39b081d 0xc7436e444b99ae)))) (q (q (q (w 0x16bc1f7444f8e4a 0x1f0c0ba8595024e 0xc7c16c837905ae 0x164c14582b885af) (w 0x239c12b80f085b3 0x19b4118802b11f2 0x95e28e81450052 0x9343138c7d169d)) (q (w 0x2d459582570fba 0x54c01586bb060a 0x21c35282090a3a 0xac16c86ba849b) (w 0xae611882b884af 0x15f4357855307a1 0x95c28e8b5d0d0e 0x93412c824f0fba))) (q (q (w 0x21c182823104da 0x21c104414f829e 0x2d407f8648849b 0xac35d814f049a) (w 0x1bbc6428b72829f 0x1bbc3138079049b 0xb66447802884af 0xc1612b86ef1652)) (q (w 0x424029834905a9 0x139c220812e85ab 0xa416a8b330856 0xdb412b83051982) (w 0x2cf45b642578dde 0xa401c83150fc6 0x115c5948c290e66 0x139c234836d029e))))))) (q (q (q (q (q (q (w 0x95c34586ef05d6 0x6ac0ce81a885ab 0x30a40148039028a 0x1bbc1b680771652) (w 0x1102182c2570d16 0x2dcc03e812f05aa 0x95c3458305049a 0x10aa126c6ef09ce)) (q (w 0x14e0298ba1020e 0x39a12bc8c101cd 0x10455a42d58e62 0x17f4081861c8083) (w 0x1b6c11f8614860b 0xfbe2cc862086f3 0x117602280510be9 0x1664300445f967e))) (q (q (w 0x117c231c4dd08c3 0x40c04780f5048a 0x11415187b088bf 0x11c42d68b6488e3) (w 0x73c18b44718692 0x23c4348b6518ce 0x13741a48045020a 0x4f42cc8710839f)) (q (w 0x16640b78a84827b 0x11c40e7813d0266 0x11408280f5034e 0x4f626e84e708be) (w 0x120d3c1d703d9 0x3e426e81a7027a 0x13da09ec45f020a 0x18c464581cf8022)))) (q (q (q (w 0x7b608280f9011e 0x73e0e78149134d 0x141c121851310a9 0x4f40f681cf0d52) (w 0x4f608280f508be 0x137468685070d51 0x6a40e981a709b2 0xc120d3c0f5008a)) (q (w 0x18042cb84db1056 0x11742fa81a903aa 0x4f40d382450206 0x914231808f020a) (w 0x40c047813d034e 0xb40c5413d820a 0x4437b8027196e 0x310403b80890026))) (q (q (w 0x1b5c40a804709ee 0x137c275808f0b32 0x166439f40478052 0x16646474047808e) (w 0xa426f808f008e 0x6cc3584047827a 0x41402388030d6a 0x4f401484e909be)) (q (w 0x11c2308244808f 0x40c09e802909be 0x17344134047811e 0x62c05680b5191a) (w 0x3bc30c8011004e 0x224009861f0c3a 0x283c02689011102 0x3d4014830f09d2))))) (q (q (q (q (w 0x20ac30e408f808e 0x754310859709b6 0x144078807b152e 0x23e02380f5011e) (w 0x2a1c30a84dd07dd 0xa42cc8a26827b 0x3d4047813d0096 0x283c2fa408f808e)) (q (w 0x306c07a860109ba 0x1209ec599011e 0x23e047813d01fa 0x17d409ec0f5141d) (w 0xec425b802909d6 0x200a0d3c08f008e 0x3d450780f5111e 0x23c1d881a7020e))) (q (q (w 0x239c1d841a7808e 0x16320d9c1a7008e 0x9ec05541cf88a6 0x137411641d584ca) (w 0x14b434241ed866e 0x1b3c26e86f6845b 0x1c9426e86dc8487 0x1d8c445827884cb)) (q (w 0x31d443a860e84f3 0xaf4354427b8d46 0xc5e02380e6860b 0x1f042b081c10c71) (w 0x3e414c831705de 0x834100847285df 0x83641580288403 0xa644fc808f02cd)))) (q (q (q (w 0x6c2047c0f505de 0x289c073429987fe 0xcde09f80e685df 0xa21f7c6e101cd) (w 0xbc07343ff85de 0x109c00d813288bb 0x20b41ec401b8106 0x289c35b801b00ea)) (q (w 0x1664440804b0052 0x6e3dc807f072e 0xffc3e0829b14f1 0xfba03ac55708aa) (w 0x7dc25882810fca 0x49c252848500ea 0x2e140148a270036 0x3c35b814d0242))) (q (q (w 0x165c0258881001a 0x29c3dc802b0b32 0x6e04780f500fe 0x78c050820f0599) (w 0x16644fc804b0006 0x3d43dc801b04ba 0xffa001c08f00fe 0x1ee403f804b1102)) (q (w 0x23c07a8599027e 0x1c4c69940038006 0x2d5427587d3105a 0xa404480031a0e) (w 0x13401f80f5111e 0xf4419883d28037 0x1ac408385fc80eb 0x3d400d80f08107)))))) (q (q (q (q (q (w 0xfc122401b8112 0x22400d8003136e 0x6e47f83368007 0xe8a047c8590051) (w 0x4860d481ab02ae 0x87a0a6c1d70051 0x239c68541d78472 0x1c620f1c6b31a1a)) (q (w 0xf0c1c286d5063a 0x2c050806f041f 0x7c52d805d00ca 0xa8c604826103ba) (w 0x17607a81e3054a 0x103c239802d0de9 0x344185811f0752 0xc013837b0016))) (q (q (w 0x30240ee829d0056 0xf540f182a50546 0x2840ea83b300ee 0x35406780330156) (w 0x98400f805d01ae 0x3d415182a51812 0x784112401f83c6 0x302412e82cd03a6)) (q (w 0x46452d80f50062 0x17a018c1e3003e 0x62019c9870016 0x9540194019822e) (w 0x302403680e10032 0x7c08c80f5022e 0x346a00cc03103c6 0x322019c255013e)))) (q (q (q (w 0x38420a8033166e 0xf6c01880f508f2 0xc01382630e3a 0x6412e8c0903b2) (w 0xce0f1801f0232 0x1bc04b820f00c9 0x97460481d90066 0x46452d80f50032)) (q (w 0x6601881e3003e 0x296c00c83170c3d 0x640d380e68033 0x3e468e401994b6) (w 0x6432080fd0bfe 0xdb450786d48033 0x17fc08880190856 0x84078401f91ce))) (q (q (w 0x283c4b0403180a2 0x1b9c1ed823c8067 0x7c01983d50e7a 0x9b41db80e70222) (w 0x223c3988028803f 0x2ec1f74033941e 0x7c34e803301da 0x187a00fc11100f6)) (q (w 0xafa019c01f05ea 0x20ac387405d87c6 0x1c641c883590daa 0x165c01980190b32) (w 0x19609a831080bf 0x1b9c036c0790319 0x1a0c00f861f047e 0x1be15f81e70056))))) (q (q (q (q (w 0x165c38e84550302 0x65204bc05f0cb2 0x36c171806f152e 0xafc32c80970b32) (w 0x31242cb871d00be 0xce01980191a1e 0x39c02fc5991029 0x190401981c1076e)) (q (w 0x17611f805c8067 0x343c01984230e3d 0x187c2cb871d07ca 0x1bf200fc019003e) (w 0xce31c86ad0f1a 0xa2037c16d0051 0x854014409795be 0x1a444cd86dc813f))) (q (q (w 0x2ae18480288143 0x9241a885730f11 0x1d541c140c981ce 0x11b418840cf88a6) (w 0x336066802881a3 0x26206ac19b0051 0x1aa435d86b10ac2 0x1c1c01440998d5a)) (q (w 0x38609a821e81af 0x15ea08bc28f0715 0xa8437b41198722 0xa3c02182ba82db) (w 0x2a643404043882e 0x1c54270871c8303 0x1b4c1c88710832b 0x75608e86a48337)))) (q (q (q (w 0x19e43168be10d09 0x27ec68286da83b3 0x78620186ce83bb 0x8d20f1c4530875) (w 0x214638420f8492 0x8562298502810b 0x33e2112c24301cd 0x9a11ec3d508ca)) (q (w 0x9561ea83db08ca 0x1aa20e5c3a50395 0x169405c425d863a 0x98667e86108173) (w 0x91e12482470c29 0x1b6c1ed8085004d 0x214123835e810b 0x21636d86d7028e))) (q (q (w 0x3412123c7650e45 0xd2c08f426387ae 0x9b622985d709e6 0x26a20f1c1e30051) (w 0xa6e01383db14c2 0x277a14ec3c10d3d 0x341401342a38646 0xaee4ef8028854b)) (q (w 0x9a059c0b301cd 0x4c417942cd8e76 0xbd63a9867885c7 0x1ad2184c399039d) (w 0x774391425d84ba 0x132405c41dd9a0a 0x2e622185850666 0xc6a185c81f0d49)))))))) (q (q (q (q (q (q (q (w 0x313407343178736 0xcc661080288637 0x1b72199c3c10e45 0xb24014434b89f6) (w 0xd6630b83ae8593 0x357a1afc24d0c0d 0x230466b828f0b6e 0x34145258bb286f7)) (q (w 0x48c0144385830e 0x152c2b982f28247 0xe6627386348717 0xe8e35185630e55) (w 0x1a420eac1d50d29 0x25c420840498092 0x62c0098b5a874b 0x6121d4c14b0c76))) (q (q (w 0x616234846507ce 0x20aa1d9c48f003d 0x1a421e1c30f0b32 0x14c437d43d18e5a) (w 0xb921ebc5190dfa 0xa1c32142e589e2 0x8b634f822d0dee 0xa1e39184dd0db5)) (q (w 0x47a187c30f0031 0xc2622983090bae 0x110a1f3cab306c1 0x3444ab43ff8eba) (w 0x14459f885881a3 0x220402684008807 0x109e3e083b70803 0x100402fc40300bd)))) (q (q (q (w 0x2e4a21dc42701ce 0x1c9420b821919ea 0x1014286445f8dee 0x6ac18a881d0972) (w 0x440138905154e 0x3c410c8bb10026 0x1eec0188051015a 0x16642cb873f02a2)) (q (w 0xa426f845e8063 0x109c07380311056 0x17c2cc85970876 0x32a0d5c42701ce) (w 0x47434542198056 0x6ac39b8034880b 0x11455344278b32 0x8e011802888bf))) (q (q (w 0x81c0624461944e 0x11840a4888f08be 0x6ac01a8a270052 0x3162cc84270b2e) (w 0x7ac32b856707ad 0xde61bc831887af 0x31bc592839b018d 0x2c1c6a0836b1256)) (q (w 0x6ac58287c10746 0x31e22080e7018a 0x109e12087c901e1 0x314063846188a6) (w 0xbc21340c78b32 0x31406381ab0e6e 0x6ac114402f8b32 0x32c2cc802f076e))))) (q (q (q (q (w 0x134301402f8056 0x28bc19f88e2818b 0x31e1918c570976 0x1a943518423069d) (w 0xa8c06241ab8d3e 0xaaa062c0c708ae 0x81c18142298606 0x6ae63a81aa8547)) (q (w 0xaae1ea84650e89 0x60c15184db0606 0x1c9442686f68547 0x140d582a30e46) (w 0x14bc0c241ab8306 0xddc67f8027030b 0xffa151ccef0bde 0x26d430c433f9656))) (q (q (w 0xc0c65f83dd190a 0x7ac19f8185004e 0x136c01480510546 0x6ac116818309be) (w 0x44c088802b018a 0x12b2028c02f021a 0x31634f85ef18ea 0x1e520d5c8e30051)) (q (w 0x39c22c8815052a 0x1460288659003e 0x8b6638831d0e8d 0x152c148823f0c4d) (w 0x7b4002822d1aae 0x17741ef80350b2e 0x144017810d0222 0x1a8c495869a80a3)))) (q (q (q (w 0xc1c4a0422d8c1e 0x8fe304863f0c8e 0x35041d1892b18dd 0x1d1c375429581ce) (w 0xa5431086430e4a 0xa560178111021a 0x31c1f28af30855 0x1f041d18c6f03fa)) (q (w 0x114c088811301ce 0xa56028802f052a 0x136c11f85c90e2d 0x1c943a388ac847f) (w 0x1d7411f42a38c86 0x2aa11fc2a309b6 0x1c92151c45309be 0xa8e00282a30b92))) (q (q (w 0x259c06382070451 0x8fc22982a30f3e 0xa540888113021a 0x1462cb8051005e) (w 0x8b2063c4670051 0x44402886170766 0x3254073410d805e 0x14430b810d0453)) (q (w 0x39c2b680c4821b 0x7c01781110226 0xf0c2c1402f80a2 0x14400f810d005e) (w 0xe6431f402f8b2e 0x189a062c29100a3 0x3394395410d865a 0x1e402e422d8c4e)))))) (q (q (q (q (q (w 0x8fe155820680bb 0xa2017c599005d 0xe407741d383a6 0x4e609c8028852b) (w 0xa20b7c16f0051 0x514014417382e6 0x13e0278028828b 0xa20a4c1490051)) (q (w 0x6a4014404b8096 0x5d60c881748353 0x1cfa0a3c1470051 0x73401442a38322) (w 0x1160228028839b 0xa20cfc19f0051 0x64440a41c98392 0xc0e48280288557))) (q (q (w 0x10b2183c8a30051 0x1fc4014432d8322 0xd3e5468028867f 0xa21ccc9e90051) (w 0x2bac01442cb8596 0xf0e56780288767 0xa21ffcb450051 0x1fac0144423957e)) (q (w 0x118e51e8028885b 0xa2233ca970051 0x2ec4014446d9572 0x11d65f7802888e3) (w 0x315a23cc1910bb5 0x644301447f8322 0xe1e1c380288907 0xa2247c1910bc1)))) (q (q (q (w 0x70c014449d8b5a 0x128e3ea80288387 0xa2255c7bb0051 0x2cc401441bd837a) (w 0x12ce5878028895b 0xa202ac0550051 0x141c01444b589f2 0x12f66b38028896f)) (q (w 0xa2263cb430051 0x67401443e987d2 0x132655a8028833b 0xa2266c9bf0051) (w 0x9d4014425384a6 0x6be0d7802884eb 0xa2267cbd70051 0x2c6401444c18982))) (q (q (w 0xd361a6802889a7 0xa2157c2af0051 0x2440144437886e 0xbde17b80288123) (w 0xa20bbc1770051 0x130c014416b82d6 0x76e0ed80288987 0xa20d1c1a30051)) (q (w 0x7bc014436786ce 0xb5e0c882d683df 0xa2090c1210051 0x290c01440418082) (w 0x11460c8845089ab 0xa20c8c191061d 0x100c014430f88be 0xf9e1f380288807))))) (q (q (q (q (w 0xa2042c0850051 0xc013402984f2 0x1f0401882b084f3 0x4c1878883104e) (w 0x13c0788a0f0022 0xf62018c02f01ea 0x3d401882a30802 0xc743694031805e)) (q (w 0xc3c0228b3e8803 0xe8c1888c6e861f 0xc3c09b88e70446 0xc4017827901ea) (w 0x31bc08181fc861f 0x40e07a82d90446 0x2c1c5828c3d03f9 0x1c42081c1030446))) (q (q (w 0x40a200cd410802 0xc40178279061e 0x165c2cc80310802 0x3d416c8c1a8063) (w 0xc420183b88207 0x39a187c02f01ea 0x7c18784e518b2 0x3d421d40318062)) (q (w 0x74c24e430f805e 0x39c0e9ca27034e 0x177423043b98b32 0xbc07a801f0772) (w 0x39a1dcc30f0062 0x316418785991152 0xee61ec830f8772 0x1dc010802d039d)))) (q (q (q (w 0x137c27b86f719ea 0x9e400183b9034e 0x1664017820d061e 0x7c01580310b2e) (w 0x3d402f83b8805b 0xb601684a7005e 0x166401781d30771 0xb610c802d0062)) (q (w 0x2ca017c0b10249 0x2f42564031805a 0xb6412d405f9422 0x2f6a058c0f5020a) (w 0x1dc1e940b3816e 0x1c4c073412585ce 0xb9e016859a83a7 0x1262187cb91160d))) (q (q (w 0x283c12d43b9805a 0xa92200c0f5008e 0x12d435684170596 0x1aec35883b909d2) (w 0x1aec2b1853b005a 0xa2152c02d0d1a 0x7fc3244029815a 0x2dc21743b98476)) (q (w 0x3443134403809e 0xb2c01383b91422 0x39c15286a50e2e 0x2844201854281a3) (w 0xb2c349878d0c5e 0x34422d80d1054a 0x87438b40d1854a 0x116c10e869a8773))))))) (q (q (q (q (w 0x34615280d10772 0xee620187f905e5 0x188a201c6930715 0x22416b837f051a) (w 0x1f041dc829b0646 0xa9417380d10bba 0x95c22d844b01a3 0x92a12bc2a501a2)) (q (w 0x38c05b82c70f1a 0x177426a839b09a6 0x100a071c6a50f82 0x4943a1428d8476) (w 0x11240718137043e 0x1a9414685370736 0x161c152823b042e 0x95c3e08d410bba))) (q (q (w 0x10402981fc81c7 0xe6c1e982c7002a 0x563e085dd0112 0x122408582a90a21) (w 0x1c2a6806300c2 0xd8c0a680450992 0x4bc126842b03fa 0x158c6a08b05002a)) (q (w 0x4dc13782f2800f 0x95c6a080e3000e 0xa9411d82e701a2 0xf9c0b18bac800f) (w 0x15ba00ac323085e 0x87435880f5096e 0x1a3435886bb0ac6 0x23fa020c007005a)))) (q (q (q (w 0x96c07a80e7141e 0x1c02080b1020a 0x92c05981fc80a7 0x41412d80530f82) (w 0x3d402080ff020e 0x3d416c4007800e 0x14e11a872a8083 0x5437d80af0049)) (q (w 0x31fc16c810f0c0a 0x139c0278a110c8e 0x1c5425380e71abe 0x14c431872b051e) (w 0x1ae435183a30162 0x1c5410e802d000e 0x190a003c0070746 0x252c130402583fe))) (q (q (w 0x2be01684c480c7 0x25f2058c441000d 0x10c38b40b38472 0x12c077404389b6) (w 0x38e08482d881a3 0xaca00ac04f0029 0x54402182cb00be 0x1cdc6b8828f002a)) (q (w 0xb40588cef11da 0x740338007003a 0x1144a84015800e 0x3d416c82450e4e) (w 0x23b420087368087 0x5600a802d0162 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2312449737668461176812097617125410),(1,1761313),(2,1277980),(3,1117021915640709175),(10,1080993118621745207),(12,15704342561),(13,1035946125620568111),(14,16711630971),(15,15705055338),(16,14161666199),(17,15503908910),(18,72541305065467644215754784),(19,1753174),(20,3144125100413867866788337904140334),(21,1581239),(22,1581242),(23,247615513096422299863840210971),(24,102262299803712),(25,981890282352754776),(26,12483190894),(30,14351922699557398528015),(32,10268033057),(33,120409408520225),(34,9731956782),(35,7449354265),(36,1080977172749492282),(37,1171502),(39,13892706350),(40,1035941174462767132),(41,9150125528253309845536),(42,977394928928890926),(43,1053955574985515066),(45,5030577385829137700545378296455215),(46,8633630235776529129497),(49,4665484109443462284756901238931511),(50,752167664063275033),(51,131956831371311),(53,594280739692317511422292131887),(54,391843957598208025),(55,102815948431406),(56,995415378846400626),(58,981902929555538035),(64,100612898152512),(65,1035933477075992609),(66,2765619114075678385712159451568635698395594784),(70,1080982120350834800),(71,1053944578527313966),(72,1085494515870269486),(73,8855473096552094556231),(74,614076294640189577247827910688),(75,842268248410013742),(76,1035947774888640576),(77,1117012560395837527),(79,1121523314097201198),(80,7600896294424714682393),(81,7969808679346279465096),(82,65289853522526062886723734),(83,118210453258393),(85,1117024664487215150),(87,12483256384),(89,4243142985858865881113),(92,1393962650483674276707636523979872927056412704),(95,131957033476273),(96,13893034094),(97,1085494517682487497),(98,569514683506932247335067836475),(99,1058472919917543470),(100,4612231014461278265369),(101,1490998),(102,765647674539360288),(103,581901638394836998065106395158),(104,10738679854),(105,1053962169773678616),(106,1058448727105191982),(107,8855495628299160141870),(108,119859250684024),(109,15704957051),(110,1053962171786944566),(112,91812979466262),(113,10537345070),(114,127006882013353),(115,999534),(116,117661637238967),(117,128654404575279),(123,128658297176186),(128,292764215503167505),(129,85771571019809),(134,8043465031458163974199),(138,8855139752660340957216),(139,69822218154087892726013984),(140,62266542452954806119759904),(142,8389509211),(143,14228750536),(144,833264898251276334),(145,113811735838766),(149,127008023150799),(152,105565599793213),(153,12081004712),(156,100616656707630),(157,118209782366265),(158,13892788257),(159,14429413491),(160,8523359635189950996526),(161,1058472920454709362),(162,12282290222),(163,127005875298350),(164,15503515694),(167,102816619135090),(172,1080977170468036632),(173,8855364976076781183008),(174,136355549880457),(175,4464621029225822429231),(176,9150621006128822747168),(179,119856968876056),(180,1121496924475826326),(181,74961924054142260064706606),(182,4868318083610231343231023448514592),(183,129204227498030),(185,129205167022126),(186,102266125508655),(187,14429937710),(188,74962256302709965386334350),(189,136901748514988),(190,33248743951704575952740366),(191,72544220187038820416839794),(192,1035941176207597622),(193,14630674542),(194,75264155648675650097758323),(195,120404644347993),(197,1058472919313989746),(198,30790016974870),(199,8855495625549374685325),(200,128650309918753),(201,34760712756848120325087279),(202,1117021365884354671),(203,3947959048583220944910),(204,66525755678752),(205,8855473096551423475744),(206,824256050064703534),(207,97318255845422),(208,1040449724912812182),(209,779216205164716078),(210,14430101654),(211,9664585761),(212,96768164479022),(213,114363102478382),(215,12550856750),(216,129208120172658),(217,12885811233),(218,136903627808882),(221,4612194984014454841361),(222,120409074098222),(223,71032730596361443035799634),(224,12953542813),(225,127558852730926),(227,614090802635468642497459511328),(228,97318390079534),(229,8671010159970490048597),(230,106114751733806),(231,8671010161618616500338),(232,1080982120619196528),(233,8043645209530065600545),(234,119859250577466),(235,292764214899187734),(236,72543150055177021295083552),(237,1085494515131858990),(238,9150666037726378909728),(239,50033684906013),(240,119860592861262),(241,1085496718315634734),(244,37783433386475137605541914),(246,9150666037728056860783),(247,8855364999715811614766),(248,100617462112370),(249,102816485367922),(250,102816619585650),(252,100067639189619),(253,8855364976076176875535),(254,102264246067216),(256,115461137539186),(257,136903762043084),(258,8523418198480667705551),(259,136353804386393),(260,842273745968218226),(261,1121528264047313082),(262,1117024664487059502),(263,4612230989720387321881),(265,1080990362593927215),(266,1058472919918108786),(268,1581110),(269,102816619053134),(270,8188125231),(271,30790016876566),(272,30239925518358),(273,131956832059514),(274,1080983771161772122),(275,58034195207588390975832123),(276,1080992565912535150),(278,74959009184814998086967351),(282,562985691509096480),(286,9150625505885796638778),(287,1117006517242740825),(288,15503999127),(289,1080983771161682010),(290,105563317993505),(291,74962255793730082788728864),(296,7600707144891780120623),(297,1080993118353317934),(298,127007485534297),(302,1080977173152481344),(303,1035941174194331672),(305,37783470306982682289438752),(306,131955220775023),(307,118209782194321),(308,14698127393),(310,72846451641947973993316466),(312,121510733349021),(313,549472143847866410),(314,8671005648673207074862),(315,549472143847800858),(316,704545),(317,9150422813661297328183),(318,131957100691578),(319,8855473096557060841584),(321,14429692049),(322,65893541281733675619713056),(323,1117024662808625263),(328,563016481592795165),(329,16711803063),(330,10738679823),(332,1058472920656568463),(334,1080966173338058799),(336,36876702119266618551230496),(337,131956831281199),(339,118211392749710),(341,131957099716655),(342,594277113210177731492072783959),(343,1049437680767713326),(344,8188182587),(345,72543445067957168524451872),(346,8855256894083166822423),(347,1040433780786118771),(348,101709188136992),(349,127007486197806),(350,35737886392352),(351,15704932475),(352,100615649960081),(354,113813212414094),(356,968376186747904046),(357,14430101550),(358,9150548936438680387616),(359,10335994001),(360,14429667473),(361,8043645173792112115744),(362,128656685875247),(364,10738671662),(366,4464575984431777832985),(368,986402131404865678),(369,58035302232925687024902176),(370,9150643533480527052914),(372,131956025983086),(374,132505379938511),(375,131955220758575),(376,13893034107),(378,1080977172481302582),(379,15503540270),(380,8892389116448727556303),(381,128658296487983),(384,8389550190),(385,113813011087406),(386,7600923292381502373920),(387,93469830922286),(388,596758131850837812301245366386),(389,6862733794202689683512),(391,72542411919651662488526880),(392,544983387358937113),(393,562985691307573277),(395,1040451924875731058),(396,74961001419664159903694904),(397,1053955574985506894),(398,8188207183),(402,8670987648019868508330),(403,1747451636638908488),(404,986406526230118514),(405,118211594109078),(406,103915862712367),(407,495447091603677254),(408,132506654482478),(409,1117024657171480623),(411,14429347950),(412,1067473522573025395),(413,1769969634775760968),(414,7718420571),(415,1085494517078237230),(416,770182610516664370),(418,1117021364273741935),(419,1080969473349263407),(421,62263849025630569878642720),(422,9150517408498549981230),(423,1058459725644046382),(424,66524816048153),(425,35738154893337),(426,495439944778039310),(427,495439394686681102),(428,131957100691571),(429,9150666051479267631254),(430,128653062004760),(431,7895855050070663225376),(434,9150404799259365212192),(435,86321998733358),(436,945869731537051763),(439,508954591950536729),(441,986399382491603098),(444,614080524773613966942903320631),(445,614087780321072748655905833025),(446,128656685883470),(449,69823804902845401920643094),(450,542278792425512632005058748448),(451,6936818037214422122542),(453,309522188754806636914709815328),(454,1117024664487215287),(456,62128313196576),(457,8389484591),(459,968391028141899890),(460,8375664079362954739758),(461,120410953375858),(463,8634112167668318134343),(464,981902930159517811),(465,136351925100664),(466,8855495625552529277082),(468,1121525515335164018),(469,126457662619695),(470,1080969475833340048),(471,15704416366),(472,105563317084184),(473,1053962173465280558),(474,1116998270368808993),(475,15704998011),(477,508942496047562769),(479,69521277962247903201845262),(480,8188207151),(481,11812552750),(482,10738679953),(483,563016479713525789),(484,8188157999),(485,8855473083357954695207),(486,8634062633025789968498),(487,1053962173465026702),(488,1080977172749738042),(491,74961444114490985252610103),(492,14631256174),(495,1080977172749828154),(496,63229502382127),(497,98410049232918),(500,1053962173465051182),(501,119856968982552),(502,8634062632476034154611),(503,15705260142),(504,1116981226327212048),(505,72542633564371650863349792),(506,1121523315976560841),(507,8389509227),(508,1121511768487010418),(510,4612203968122623287322),(511,93469830946862),(514,100062940848182),(515,1040455773166665935),(516,837769593967460406),(517,1067469673812541582),(518,74962034757126900153139232),(521,986405979695562867),(525,13892796569),(526,1017933376915914866),(528,1080993118353580239),(529,8670987648019868377134),(530,15704997998),(531,15503999136),(532,128656685891695),(533,5906235424),(534,113809789468718),(535,1058466322848104590),(536,8855419042363597078560),(537,9150512887854747279392),(538,292764765259038737),(539,1040449725315334190),(540,58035154640955402049216576),(542,113809990828177),(543,981870490338172944),(544,16711630958),(545,6174670880),(546,990912328974418034),(547,508957340729876505),(549,126457662636154),(550,194620672491619),(551,131955220775034),(552,71032915284523648157630511),(553,129208120270962),(554,15705358563),(555,15436898419),(556,15705333875),(557,4612230989720387510304),(558,1080988718964097138),(560,129208119722098),(561,12349530158),(562,127008090284239),(563,11812397102),(565,1053968771004096598),(566,114363102445614),(567,1058451475145834560),(568,114363102060590),(569,134154512908402),(570,113810863341614),(572,1080988712789991471),(574,1058472920455176306),(575,8670987648569691291695),(577,71032472508611135775072303),(582,134704402956403),(583,1053945129088532527),(584,9150548933143031603289),(585,981890280272543808),(590,127005405356078),(591,508963937866752047),(592,13960339607),(593,113811266027566),(594,1117024664621220008),(596,1121523315238363340),(597,113810192154670),(598,10336018478),(599,562985691509030944),(600,124808731189362),(601,113811266019374),(602,986402130733039662),(606,1058455326389551150),(608,129205166858286),(609,132506654990382),(611,127008761053230),(613,105561304195119),(614,128655344058414),(615,113811265994798),(616,1085496717980688557),(617,14429667374),(618,14429716526),(619,131957301805228),(630,118478862892864009660907566),(633,1017933926604423282),(637,4612194960923368480800),(639,833234654902837280),(641,127008761307319),(642,129207784317098),(646,1117016966630621298),(650,37178933583177474428526617),(654,842273746773524594),(655,119859653230656),(656,563016479713796125),(657,1058473471284658290),(658,124259109585010),(659,127006076756083),(670,544999332425162777),(671,1121520564580032626),(676,981890284366291008),(683,1117016964482875506),(684,129208187412594),(690,517972787932512298),(699,1080930438875078768),(701,927843786075037774),(703,846779546565165170),(705,131957100494959),(708,7084369463005371957271),(719,986407080079573106),(721,117269494144196338226946082),(724,3187043),(728,62127709175822),(735,127558852665510),(736,833228057832972320),(737,127558852665527),(739,7718420539),(740,68724845707293),(744,1058472919582457970),(747,1085496717980950733),(748,869297544567668850),(750,12483256435),(751,15503851727),(753,16174932169),(754,121503618818080),(763,4058639516323945988113),(797,1058473471284396146),(802,842273197286178931),(805,72543150055174819117801519),(811,14630740083),(812,15704481907),(814,119857237131296),(817,83571139043352),(821,1080983769819603056),(822,102816619290738),(835,109413957820530),(843,72543150100227313032085551),(880,15705260155),(881,981890277789138976),(886,9150404801458388541468),(892,136354006147224),(915,105563586494497),(920,128656685785135),(923,131956832059503),(928,1117010365533356064),(932,864776895731335200),(939,1116998272919207993),(940,563016481593024568),(949,8855274910680699592786),(950,9150639016129889771607),(964,66528238821432),(966,68725382848541),(967,9150512881256066572303),(971,12349530278),(973,481917598943272974),(975,131955220938833),(976,981902377316458576),(978,118209782169742),(979,544992185599778838),(982,544997684231733304),(983,102266998014131),(991,797172872199495712),(992,14631256187),(996,15503999119),(997,9150566914006234890272),(999,1117010367546597430),(1001,120407060586646),(1007,1080977173152391232),(1009,120409073827982),(1015,4464404830053214715921),(1017,113810192154769),(1024,927847083804196911),(1032,1080978823158759568),(1035,100615851294873),(1037,131957301846188),(1040,127007553347726),(1046,118210050629785),(1047,1116998273120780461),(1049,8486484158688973414439),(1052,126458467934310),(1057,1080983764853260320),(1061,9150639008432972570679),(1065,8855495625550381531290),(1066,1053968769527701568),(1073,1116976274834137143),(1075,100616052613262),(1076,1053955575388168256),(1080,120960977617083),(1083,563017031415726109),(1088,13892845718),(1103,4501523518525920698394),(1106,48383880978464),(1115,1117012564556595289),(1116,986399379404029984),(1118,7600878297068635430960),(1120,1035941176476033082),(1126,13892903066),(1128,475412501027287136226008105008),(1134,968389380955103382),(1138,396364600662482969),(1139,1253521),(1141,4501298320399321505818),(1148,1116998273120706712),(1151,126457662529583),(1161,4612194984014454988847),(1163,7933045809333962743950),(1165,116004383023174),(1171,1080977173152145472),(1173,544997684231462937),(1176,8523382168583667310797),(1179,120409141239986),(1181,495439394417811470),(1187,9150566958538603757600),(1188,15503655095),(1193,4612235493320014839850),(1194,62128581246993),(1200,128658297176175),(1201,128655075270710),(1222,15571149026),(1223,13355925646),(1225,15503917271),(1227,4464621008333423632416),(1236,129207314809039),(1242,562999985160208413),(1244,12282109985),(1246,13892796566),(1249,114363102445713),(1255,127008761258153),(1256,4501523518525920698442),(1257,48384350765126),(1259,100617193595030),(1260,8486430117692468551751),(1269,15503999081),(1273,13893034017),(1275,12282232977),(1278,1310874),(1281,12550668445),(1282,13355974798),(1283,12282232974),(1287,13892845721),(1288,13892821145),(1289,15503908953),(1291,1053962173397557326),(1296,14026506272),(1297,50033282474013),(1299,131955220668463),(1304,7600923328665922953231),(1307,105563586011200),(1312,4280162600086766542898),(1316,118211594076303),(1323,102266796204086),(1324,508942496047685664),(1327,972895730301067417),(1342,127005942538393),(1345,4169256924873861890073),(1348,563016479981961241),(1352,102816485294234),(1357,6309281904905026920462),(1361,14563278880),(1368,119861331804371),(1380,13893034138),(1392,136355146326136),(1405,563016479982411808),(1407,797205857883873312),(1410,113262180917326),(1419,120409141239978),(1422,47833453633558),(1423,66526292607008),(1425,45943756446828684319776800),(1429,14631010397),(1431,69519949639048609088847894),(1444,508963937866612783),(1450,105563586428961),(1454,128658095661223),(1457,1117024664621293736),(1458,1035941176878686272),(1460,136349643120727),(1461,131957099815024),(1463,1053962170042114076),(1466,544992735355478071),(1468,129206643695786),(1470,14698373280),(1471,119311374590104),(1474,14430126223),(1475,50583642439712),(1476,131956026073200),(1477,292764215570333721),(1480,508942495779250208),(1481,50583642505248),(1490,4612194960922563051549),(1498,1035941172315086919),(1503,1080993118353195178),(1536,9150512902143969075257),(1541,67077793128495),(1543,128658296397871),(1549,85772108693537),(1551,120960977551547),(1556,463918595744325646),(1557,549472143847866394),(1566,4169428079254035619857),(1570,7084234319281953177632),(1572,128657491050589),(1573,1035947767908466720),(1575,9150639005135377129515),(1576,1117021362931589240),(1577,1117021365079072888),(1578,1053968771272630374),(1581,72544182757539843632652302),(1583,128652525133840),(1585,119856432111632),(1591,102264782938136),(1598,136349643407449),(1599,136349911810141),(1602,117657945735257),(1603,1035911484024758359),(1604,8043708236831480209423),(1607,1080949682677350433),(1608,6641602578040793268257),(1609,837748703783444496),(1615,8855121781696299016225),(1617,981868287489605664),(1621,981897980947685454),(1626,9150449853955188408377),(1627,1080981568514555993),(1639,67077591801903),(1642,128658296504431),(1643,126457662636143),(1645,1053968769125048378),(1646,1053968767111782428),(1647,1053968771272532058),(1648,131949650665584),(1649,136347697217651),(1652,14430101658),(1654,1035947773545898086),(1657,1080966173405634672),(1658,1117024663345430617),(1659,1116994970424639603),(1661,10738679961),(1662,544983388365709337),(1664,7084387473003217420304),(1666,66526628208672),(1667,927847086018904097),(1668,544997683157917728),(1671,6174736416),(1672,119859653337152),(1673,1049405239469809719),(1680,8855491117553982341134),(1681,1261601),(1689,105561304449071),(1696,126456320450662),(1703,119857237065760),(1709,510086307918688286936800813088),(1711,1117019165250486383),(1712,1053962174002225294),(1713,12282208401)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2573325 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2e1a02fc341037d 0x288c32440b186c6 0x1bf41c7810d1422 0x18c4508843881ff) (w 0x41c147805e820f 0x17e1c789b5082e 0x5207fc0ff0d49 0xb62003c0070b2a)) (q (w 0xc8c15d4015821e 0x4960b686fa821b 0x324a097c20d000d 0xaf40d681c5093a) (w 0x1a3465a869f07be 0x2fc0d4414d805a 0x264c0a4804b0386 0x85c2e3814c817f))) (q (q (w 0x13520a8c007025e 0x2fc003416d8212 0x1ad468486a8817f 0x2c7c14341bf8d72) (w 0x2dc1b3879f02a2 0xa8401241c3825e 0x70c0a882870476 0x5342b48027037e)) (q (w 0xb4003812f042e 0x1140148366804b 0x544143815b050e 0x15a401381bf03d6) (w 0x1c016812f029a 0xa843b54029842e 0xe3c0148151050e 0x9c0df8025024a)))) (q (q (q (w 0xb4097814d0ad2 0x9605f8217000e 0x1c073820d07a1 0x1b628a806c8053) (w 0xa62e385dd0051 0xb640f6853d02b1 0x1c1068029050e 0x96012827901ea)) (q (w 0x18ba014c0e304f5 0xa42ee813110ee 0xb435186a50a62 0x1aec3ac80268053) (w 0x38c3ab40bf8046 0x2fe35c8217017e 0x2fc31882910d75 0xa401680070d72))) (q (q (w 0x49605b84d2817f 0x4944a38089086d 0x8b2092c28302da 0x9c11d823501c6) (w 0xb400382e3024a 0x218a092c0bf0052 0xcea029c05301c6 0x13b40d5846d0396)) (q (w 0xdc41b683750db6 0x54302844306c6 0x1cac63f823510c6 0x171c092870900a6) (w 0x11a42538029017e 0xa601284ef000e 0xa402083310489 0x960128007005a))))) (q (q (q (q (w 0x1a8c34689970d3d 0x1ad2014c02d004a 0xa4016802507c2 0xaf40c982b08083) (w 0x14e012823b0ad2 0x9419980410052 0x92014c0290ad2 0xc8c2094041853a)) (q (w 0x11fa092c0b7017f 0x290428c86f70892 0x171c26f8a270aee 0x942ee804103d6) (w 0x1c8a014c02904f2 0x9401486a307c2 0x10617c86e28053 0xc8c05b80c306e5))) (q (q (w 0x2bec14886ad0c62 0x95402080270d76 0xa401280311002 0xb400386b90d1a) (w 0x1a4411e830a8083 0x30e01686a3196a 0x1f2a097c3811385 0x1b6c23282f907aa)) (q (w 0x134241414d89d6 0x16a42d184ae82a3 0x56c22683d682b7 0x9c0a882350466) (w 0x1c2436d872b029a 0x85c06180530ca6 0xa40038469094e 0x9401a84eb0082)))) (q (q (q (w 0xb40d98034804b 0x12942ac4025804a 0xe740fb82db0252 0x289c23f81cf083a) (w 0x1742014c1b108a6 0x78c0554041864a 0x11440df405388a6 0x39a061c02d0dc6)) (q (w 0xf6c061823b061e 0x14c01481b1004e 0x30e0038025042e 0x30c35182470d71) (w 0xb4003802500a6 0xc2424a898c8187 0xbb42ef414d88a6 0x6c4169802682b7))) (q (q (w 0x2dd20b6c14d005a 0x114c0d8802713d6 0x30c0b68025000e 0x5b610b8007004a) (w 0x9cc6158165005d 0xbe11a82370466 0x1b6c0ad852503ce 0x1cac14780e709d6)) (q (w 0x1a8c35c86530e12 0x5343e0816d0df6 0xb402984530186 0x30e10b8007004a) (w 0x56e229815d1319 0x28c41781530265 0x28e10b807b0152 0xec40518d130c75)))))) (q (q (q (q (q (w 0x56c13c80f5020a 0x2a60d980e68147 0x54e061802d015e 0x30c00182e50145) (w 0x1c012802d02a6 0x28c1d180e68147 0x85c00380530052 0x1ebc0524029804a)) (q (w 0x28e2298525039e 0x1f04061802d0151 0x1c0128029029a 0xa62208025842e) (w 0x2960738151144d 0x30e016813104e5 0xbbc0a6c023000d 0x1c012801d0952))) (q (q (w 0xc8c0ba84be82a7 0x436086800682b7 0x38c061816305ed 0x1f7c0f580b302b2) (w 0x74016810d07a2 0x30e0138007004a 0xa4061815b144d 0x165426b81530187)) (q (w 0x5340614153804a 0xf441fe87de8187 0x1044056802904ca 0xce440d83431262) (w 0xc84003802d0186 0x289c01440c382a6 0xbba0adc0c302b6 0x56c19c881b1262)))) (q (q (q (w 0x9400e80070186 0x30e012859502a6 0x1a9434a841713a1 0x1ab20a9c025003a) (w 0x58c07f895300be 0x9400e802d177e 0x85c013815303d6 0x12e417b405f8186)) (q (w 0xaec18a800700be 0x17e00380250952 0x264a0a9c3d103a9 0x38c002415b8406) (w 0x57605989b502b2 0x90c0f5815b004e 0x54c01482650fbe 0x30c0038025005a))) (q (q (w 0x4c413b405f80be 0x2dfc02a8a11015a 0xeb40ab848d0ab6 0x11dc23d81a903ca) (w 0xb45bc84bb02c6 0x6ac181834f003a 0xb7c027840b030a 0x30c0128431063e)) (q (w 0x156003805f069e 0x1541228a1116a9 0x15602f802d069e 0x99202fc7df0a3d) (w 0x17c11280e702ba 0x54c0f58023004e 0x9400e8007005a 0xa202ac0c300aa))))) (q (q (q (q (w 0xba02fc69f09be 0x1c9437b828f03d6 0x137c32887030d6a 0x74016805f01ce) (w 0x7401680a9004a 0x30c02a802f804a 0x41a02ac0250b2a 0x7ac0a68027136a)) (q (w 0xb434686bb0d5a 0x128a054c10d042e 0x1540b784310392 0x2bfc25140c3821a) (w 0x30c0a6802701fe 0x1540b7810d0152 0x2a4052802e8153 0x942ca8025003a))) (q (q (w 0x2941778022814b 0x8e0038025003a 0x239c002879f0b91 0x2cc073815901c6) (w 0x9742278023004e 0x9400e80a507be 0x9400e82ef005a 0x8e0128595014a)) (q (w 0x8c01681510085 0xb41778042814b 0x2940118025003a 0xbda011c0250b2a) (w 0x10e02a800702de 0x940218595005d 0x42432140238046 0x2ac40f389b50146)))) (q (q (q (w 0x73c20e8021073a 0x137c39286f70566 0x31c0d8805f01ce 0x94229801d0842) (w 0xbe0118217000e 0xa601783d10051 0x99414787bf098d 0xb4014825d01ce)) (q (w 0x1c0128453003a 0xbc177802f0046 0x1a014c025003a 0xa407a802308c2) (w 0x39a003c0250b2a 0x81420340238556 0x96254846505be 0xa603b80e1011d))) (q (q (w 0x1ae425a82550dc5 0x12c01480f0805f 0x9f2014c0f5000e 0x1092021c007076e) (w 0x5240474055800e 0x1c02a8583009e 0xaac21240438086 0x327a021c0070086)) (q (w 0x23a02fc0f505b2 0x6b41b240a3809e 0x335422d8194814b 0x1c66d802d10aa) (w 0x2a602180550b2a 0x4140d380150c39 0x1540c8885509c2 0x1c01680a90032))))))) (q (q (q (q (q (q (w 0x218c00a83b48033 0xa601680290476 0x11c0d380150c21 0x21a200ac1910052) (w 0x15400c8007005e 0xb2c02b4029805a 0x23a017c055000e 0x183c017802700ca)) (q (w 0x13c3c6862f1422 0x15c35286a3047a 0xa402a8019000e 0xb407182e28033) (w 0xc4409a80a2805f 0xb2c013802f0c4e 0x15400384290e56 0x116c1a2402f8052))) (q (q (w 0x2e202bc2cb008f 0x194c63f878d051e 0x8dc42586ed0e12 0x284411a823b0466) (w 0x15c0138095042e 0x1540148019005e 0x85c0168007076e 0xa400c802f008e)) (q (w 0x103200cc055000e 0x1c10b801909ca 0x1c00a802d00aa 0x16fa003c02d00aa) (w 0x165400340158292 0x67423a40078086 0x32c04381450246 0x1c0654019800e)))) (q (q (q (w 0x1c01683f28053 0x10e0258a06805f 0x2f2023c9f30195 0x15604382cf1ac6) (w 0x64003821d0d01 0x15c0038a5680af 0x692032c0c100af 0xd8c0b0408f810e)) (q (w 0x6403284e9011e 0x26a4625409580ae 0x13a438a83db012a 0x23c013801900ca) (w 0xbc400c82fb00ae 0x66003804700ae 0x149c0144047842a 0xa4023801900af))) (q (q (w 0x1961c986ba808f 0x23e2e185090bbd 0x170c17e804d02f1 0xa4281808716ba) (w 0xa40478019008e 0x13ec34540198032 0xa4c01440478ce6 0x4c452c40198032)) (q (w 0x13404482a6811f 0x28e2b482ee812b 0x1ad433a80810b8d 0x206003802d0d1a) (w 0x6400382f50811 0x39c24881188153 0x2ce05482c90032 0x161c39b84dd0109))))) (q (q (q (q (w 0x2a404080190166 0x33cc2938222810b 0x21600c80a9010a 0x1a2c017828303b1) (w 0x992017c019000e 0x11041e88737022e 0xa404280810032 0x20400c827e8103)) (q (w 0xc2040c0290a4e 0xc600c8081144e 0x2d22042c3c10101 0x1245c883910a8a) (w 0x21467b85690af6 0x6404080310372 0x6417780808063 0x17c2018c031003a))) (q (q (w 0x1263a481bb1ac6 0x202042c02d011d 0xc400c869f0146 0x20600c82ee8063) (w 0x482047c0190415 0x12c231822f03e2 0xa4051c145010e 0x11c33a40a98062)) (q (w 0x2372023c007005a 0x61c1cd87ad0462 0x39c01686b10a92 0x64513802d0d72) (w 0x170446e40b38116 0x2a205cc08b0736 0xdac0af40bd8102 0x646558ced01b2)))) (q (q (q (w 0x11c05980b9017a 0x11e04780a90062 0x23e00c802d037d 0x122c473879f093d) (w 0x2ce36d81c70da6 0xf6c10388e70f1d 0xdac17583550856 0x23c059836b02c2)) (q (w 0x9c00c80a9144e 0x740404047808e 0x11e05480470103 0x358c1a38a31032d) (w 0x1acc18b86ad044e 0x1aa433a808b0286 0x64003802d0d1a 0x641a58690811f))) (q (q (w 0x348425784308167 0x2141338d010076 0x22c18b81430166 0xb404781b9005e) (w 0xc402380190152 0x6449382cd005f 0x12435d4085805a 0x2a401883a90d66)) (q (w 0x1c33a86a9008e 0x2140168019124e 0x19e43e783908093 0x2160178019000e) (w 0xe32047c0190635 0x289c018808f08a6 0x2c7c351408f8032 0x214047836b004e)))))) (q (q (q (q (q (w 0x2ce0548047005e 0x23aa05cc45306b5 0x3c407983f1015a 0x1c743cd85f70072) (w 0xdac0dc8b1f189e 0x30458f8c508183 0xc400c8a270172 0x214047836b004e)) (q (w 0x2a4023802f0092 0x2da41c840498166 0x214047804900fa 0x2a40178027008e) (w 0xc9a017c0a90102 0x1a41d38357007a 0x7744e98315065e 0x33d404983850f4e))) (q (q (w 0x664046866b004e 0x1c0c328871101ce 0xc400386850dae 0x1c8c00c80a9144e) (w 0x2e4342403d805e 0x645138229000e 0xbc01880a9007a 0x1c0178685010e)) (q (w 0xbc00e80bc805f 0xbe33580e6803b 0x1c00e89b90195 0x205c05b81d28063) (w 0x341c5aa824509ba 0x740658019005a 0xba01ec031000e 0x1f407d86430fa6)))) (q (q (q (w 0x1cdc0188c9f0c02 0x32c01680190d6a 0x316a017c007003a 0x149c0a5800f0316) (w 0x327c0fd834710ce 0x1a7c01789b900be 0x64016803d0d6a 0x1c00e80cb01ea)) (q (w 0x640038180803b 0x2d92017c0070812 0x31466b403186f6 0x1f4c01a88c11abe) (w 0xbe017807d0032 0x38c59580310069 0xbe00c802d005e 0x357c66b820f04bd))) (q (q (w 0x640168b651182 0xbe01785dd01ce 0x23fc01685dd1a65 0x15c01780190063) (w 0xd601d893a805f 0x3d400380430195 0x912021c02f007b 0x32a023c0f513ee)) (q (w 0x1f40188007056e 0x10c00c802d008e 0x1654003802f0196 0x101433e402f803a) (w 0x10e04583288063 0x35040648d6306bd 0x2bc58283a318de 0x10c013801901ce))))) (q (q (q (q (w 0xa405b8817005e 0x12647f80a28087 0x6401780290086 0x39c4528b048087) (w 0x275c01b806106c6 0x9ac08d86f911f2 0x80400480f1122e 0xf5446e83d31492)) (q (w 0xb4045859f0736 0xbc00c80290092 0x12407340098086 0xde00c802f0052) (w 0x7f4473835118dd 0x27641d180a3006a 0xdc09880af160a 0x1240168009004e))) (q (q (w 0x10c00c802f0052 0x243e080368013 0x51c0f184cc8013 0xbc0048029003a) (w 0x2dc136801c806b 0xb5401780090052 0xeda01bc0350032 0x7405b803704da)) (q (w 0xde01780090052 0xb435c8a371a09 0x4c415c89488087 0x9c01b8043005a) (w 0xa4004802f062e 0xb4400851e806f 0x28430a40498032 0x6407384eb0db6)))) (q (q (q (w 0x114c16a40498092 0x12408488670f92 0xdc3e08019006a 0xbe014802f0012) (w 0x1b8c0218a13004d 0xbc01b8009005a 0xde01b83d8805f 0x1a4436e84ff1291)) (q (w 0xd4017803709d6 0x2601480090032 0x239c393402984d2 0xb4014802f96aa) (w 0x132c68340298012 0x1f0400c802d00aa 0xf400380cb0052 0xd7c38b40078012))) (q (q (w 0x742ca80068013 0x1a00cc645000f 0xa7c003401d83e6 0xb60b880068053) (w 0x1a01ac173000d 0xa0400340378176 0x10e05a8006807b 0x1a024c289000d)) (q (w 0x1bc003405583ea 0x17e28e800680af 0x1a030c399000d 0x14fc003406990a6) (w 0x20658b800680df 0x1a042c423000d 0x15fc003408d812e 0x25e1fc8006811f)))))))) (q (q (q (q (q (q (q (w 0x1a050c387000d 0x20b400340a39406 0x2be0e080068153 0x1a059c48f000d) (w 0x307c00340b590e2 0x2e65be8006816f 0x1a05dc21b000d 0x82400340bd837a)) (q (w 0x30e26880068183 0x1a062c937000d 0x1a1c00340c78cda 0x38625e800681b3) (w 0x1a071c5d9000d 0x9d400340fb84a6 0x41e0d7800681ff 0x1a074c0e9000d))) (q (q (w 0x2a44003410d8982 0x4661a68006822f 0x1a090c177000d 0x504003412382d6) (w 0x35e06b80068263 0x1a09ac17b000d 0x1f8c003414182fe 0x35606a80068287)) (q (w 0x1a0a2c14f000d 0x7bc003414783a2 0x2341838132800f 0x4cc0e684b2811b) (w 0x1aea0a6c05701c6 0x1e5a0a7c55f0476 0x4d209cc2590272 0x159438e413580ae)))) (q (q (q (w 0x2600486dc82a3 0x54e02783cf099d 0x23608b804f0119 0x33208bc4570109) (w 0x67c6b040cd8476 0x1e2423580cd02a6 0x166429888550476 0x3ea066c19519aa)) (q (w 0x25840c140fb8b2a 0xdc01a801882a7 0x34140a8871482af 0x103c20a801902c6) (w 0x10b41708021062a 0x55c01b8027009e 0x55c32c80f70242 0x3d425583ec82a3))) (q (q (w 0x48401b815702a2 0x45c28284a282a3 0xfba0abc457006a 0x55c0658359019a) (w 0x55c32b80f702a2 0x28141d940cd82a2 0x3d40a98159809e 0x544066815382ae)) (q (w 0x54602580d4819b 0x12d423384ad0149 0xdc046842d029a 0x12b4103408d819a) (w 0x3da052c0370242 0x53601b8151011a 0x294286839f1235 0x48401384f3029a))))) (q (q (q (q (w 0x33401b815108aa 0x3d4068408d811a 0x23601b808d014b 0x46404681210f41) (w 0xd8c01a810d1102 0x46602780e108da 0x2d946af852100a1 0x1caa028c44b01ce)) (q (w 0x34140a6c6fb0ac2 0x12c59580ff00a2 0x9c0a880430232 0x1072028c08d0242) (w 0x4c2168455007a 0x1441f483b30242 0x3dc07fc0cd011a 0x193c000411980a2))) (q (q (w 0x10fc20c841f06da 0x10c5b788e71a0a 0xf6c67e80d3095a 0x285c62a8c5305d6) (w 0x484013811901ba 0x14407f808d019a 0x14637080f68003 0x3d404681510956)) (q (w 0x4340ac40cd8002 0x34c086805081a7 0x10c081804501e2 0x407a808d019a) (w 0x28842384001820e 0x10b4010840f082a 0xdc0a8408d806e 0xe7c58e835c819b)))) (q (q (q (w 0x12b40a1807701ce 0x23406689610096 0x23601b8121004e 0x10b406a80130765) (w 0x54402840cd809e 0x353a028c08d019a 0x336070846d06c6 0x7a466e40d3809e)) (q (w 0x9c0738cdf19aa 0xfa401e841d0242 0x23409080d308aa 0x34e0288043015a) (w 0x13c06980cd0dc1 0x3360288043011a 0x45c042859508b9 0x3dc066808d0002))) (q (q (w 0xa5c1dd4085819a 0xfaa069cc630012 0x6b406988e71716 0x165c1e1851f000a) (w 0x1b845c48031006a 0x33404285870b2a 0x48400080510086 0xdc0684035811a)) (q (w 0xd2028c03501ea 0x68c6484085814a 0xf41ff82d90022 0x43422a806f083a) (w 0x484081804501e2 0xd4028815301ea 0x4604280430002 0x195c07d829301ed)))))) (q (q (q (q (q (w 0x6241e1403588ae 0x93c01a808f0266 0x2f409c8463026a 0x1aea000c0010022) (w 0x53c42540118abe 0x11603186b8806b 0x1ad435488d10d75 0x26c01940518d66)) (q (w 0x76c007833e8067 0x2cac682400f8266 0x10a43b6878c80c7 0x39a042c0e710d2) (w 0x2cac44f4007800e 0x1a019c6570066 0x1641d6408d857e 0x133c4108021002e))) (q (q (w 0x1c0a482fd009e 0x18400980e4802f 0x4cc02580ab01e6 0x417b800100ae) (w 0x166010842c809f 0x8442398061800e 0x35c00e80a101b6 0x13c094812d0246)) (q (w 0x15c17b404f8002 0x23204dc001011f 0x35c17b820d007a 0x4027809b0246) (w 0x40478130809f 0x12c4c7408d8242 0x40278133013e 0x36c030408f80ae)))) (q (q (q (w 0x35c027808f012e 0x417b8001011a 0xabc00a800680c3 0xdc06b86e10136) (w 0x1840258001011a 0x1c00b8096800f 0xdc06b86e10b2e 0x40278061011a)) (q (w 0x4b40938090800f 0x1c09080010262 0x402b800e802b 0x3e00082f7000e) (w 0x84423980590109 0x2840148005003a 0x36c09080270252 0x16542cc8053001e))) (q (q (w 0x5e0038001002a 0x10c00284c30109 0x14c00780db002e 0x1c00a85950b32) (w 0x41c0908001004e 0x1e19b80268003 0x7a007c2d50001 0x29f430a40158792)) (q (w 0xac35482310492 0x5c0158304802f 0x23fc180401f8db6 0x12e51381828053) (w 0xdc17f808900e9 0x14e01b8182809f 0x1aa435d855d0639 0x15c1808b2280af))))) (q (q (q (q (w 0x15c20982ac80af 0x239c00c82410972 0xef400080cb059e 0x3aa003c3af000e) (w 0x2cc00c81f9025a 0x166551899280af 0x39c25c84130cad 0x90203ac7c900c3)) (q (w 0x6403a80f300c2 0xebc003879f00b2 0x1a2c64288e4800f 0x9c2ae8663176a) (w 0x1c47382d101ce 0xcdc014800880b3 0x14c0008059000e 0x1aec2e08948800f))) (q (q (w 0x39c000855d19c2 0xb046424029800e 0x1b74004836b114a 0x39c2ae8ce1027e) (w 0x1e02980070052 0x121c22c84b90031 0xbf4466804d06c2 0x18845d286088053)) (q (w 0x16608a82390c4e 0x26f4010836901cd 0x2241d04007800e 0x1e029800680c3) (w 0x1bdc59580b10bbd 0x3a203ac0370086 0xa8c03a8029012a 0x400384df144e)))) (q (q (q (w 0x3d402989fc800f 0x1e00381b3000e 0x1b434540298b2a 0x1d5c2ae8ce30cc6) (w 0x1b601388e701ce 0x1b403ac30104a1 0x419b8413062a 0x81c02d40298052)) (q (w 0xa40c1405b804e 0x104c18a80748053 0x419b8087059e 0x60a014c1830052) (w 0x15c014804d085e 0x14c0148ac90002 0x14e21a85f48053 0x7a036cc0105a2))) (q (q (w 0x1e9401f85f5036e 0x13c2ca800100da 0x1b6c6008318803f 0xb3c029403f8b2a) (w 0xf6c01f8087002e 0x1b6c400801f0d9a 0x13ac47f80070b2a 0x18d200bc0010052)) (q (w 0xdc02186cf03be 0x7c36683db002e 0x200447f85950db6 0x401484eb000e) (w 0x9c03d8ca2802f 0x26f4250836319d2 0x4bc08d8057024a 0x3a4077807b0026))))))) (q (q (q (q (q (q (w 0x1c02689bd19d2 0x9a00fc0170002 0x2b42ca804f0066 0x1c00f8043006e) (w 0xce01b8060800f 0x1064019889f0dc9 0x2b400386f30c7e 0x13a400f8043006e)) (q (w 0x5c01485870002 0x348c021802e800f 0xe541fd4007800e 0x264c0d08299170a) (w 0x6c00680890b2e 0x29c044805701e6 0x36003802b0002 0x94200bc1130789))) (q (q (w 0x1b6a00dc5870aba 0x39c275867906f2 0x81c20983150036 0x34015859700b6) (w 0x400b89fd0222 0x1664025400d800e 0x6e2cb805a802f 0x40068037002d)) (q (w 0x44c3f9400d800e 0x7e04a800c802f 0x13a43798c871725 0xc342cc83888053) (w 0x128446680170902 0x4c1b084b9058a 0x60a00bc04d137a 0x1ec59580170052)))) (q (q (q (w 0x2bc4de80bf0032 0x7c013800d0002 0x200bc0070056 0x1c00b8659002a) (w 0x660888a0e802f 0x6459585970e81 0x7c00b80370086 0x348c006c007001a)) (q (w 0x6e015801a802f 0xcf431c80fd0bf1 0x10c00d88e7034e 0x186200dc003006e) (w 0x137c19e863901f2 0x128460d8381191e 0xdc02180f51102 0x1c00680170036))) (q (q (w 0x400d8a0f0002 0x1c006801701ea 0x17c461e86b4800f 0x3601386a90d62) (w 0x156200bc2310229 0x51a00dc133092e 0xdf4073401f9722 0xae1ae80e68053)) (q (w 0xbe35983f70d75 0x6c2019c3c1028d 0x224194403f800e 0x1794222404b806e) (w 0xa14001804f806e 0x1aa400381470d76 0x15e2ca80538006 0xc003804b0dc5))))) (q (q (q (q (w 0x184402b86b907ca 0x16e0218d2280af 0x165449340618e4e 0x15c0138061188a) (w 0x114067802e80db 0x9c2c4806d0d72 0x4400800700ae 0x2017c6750c22)) (q (w 0x302022c6b300ca 0x15e0038037010e 0x1b8a032c415016d 0x21c06080430e4e) (w 0xf94003802f00ae 0xbe308806d0d72 0x3cc02480391535 0x111c1f540498002))) (q (q (w 0x289c0218b2b01ce 0x46c0c780de80af 0x1a4167802d065a 0x124258801d00e6) (w 0x6d451380ed0656 0x401781470372 0x15c003804b00e2 0x51c01780010112)) (q (w 0x6e445e80070096 0x1c000802f028e 0x47c4e781328093 0x1bc2798321005a) (w 0x1c22983a500d2 0x1a608283b080af 0x1b61ee8a83165d 0x30f42f3810b00b1)))) (q (q (q (w 0x4036860d0c3a 0x2c0778059804e 0x1dc01b802f1a46 0x1b61e581d68017) (w 0x1dc00586850c42 0xe42005c02f0002 0x9c1b5805902fa 0xe400080f5144e)) (q (w 0xe601b80ed0286 0x1a1431082b500d9 0xbc000800b0072 0xdc02b864b004e) (w 0x2e024802f0002 0xb4099849b0ab1 0x114c020845300de 0x1a41b58ca2805b))) (q (q (w 0x451382e9005e 0x124013800b0d2e 0xc00f400b8002 0x1d5c000802f000e) (w 0xf4020401f8016 0x9040a180f3083a 0xe600384530f92 0x18840498cfd0e45)) (q (w 0x1a40008b910d0a 0x2c3ab802f0072 0x13a005c01f004e 0x2e4200fc003000e) (w 0x8e4018403d8006 0x187a018c001144e 0xf401886271226 0x1c0a38001003e)))))) (q (q (q (q (q (w 0xc6ad802f0016 0x40178007028e 0xc601b83cc803f 0xa6014836f0055) (w 0xa45138b6b01cd 0x4513800b00c2 0x1654005c01f004e 0x251c1418b2a803f)) (q (w 0xe0018c7d1a1e 0x22dc1a885730a95 0xfac00185610df6 0xe003804b01ce) (w 0x400181b111fd 0xc43704003800e 0xc39880e70053 0x1d5c01780070002))) (q (q (w 0x12542ac4003803e 0xdc27985d7023e 0x6a018c00708a6 0x30c018841d003a) (w 0x31200dc00708a6 0x1e41a9828b07c6 0x189c1c58624803b 0x1d5c0178069003a)) (q (w 0x7c0018207004e 0x1a24064868a803b 0x9c017801d0c1a 0x7c001801b11fe) (w 0x87a00ec0010016 0x441983eb00f2 0xc00d80270eae 0x32c00e800b003e)))) (q (q (q (w 0xc00d88ff01ce 0x2005c0010016 0x1741ae401b8756 0x9c073801d95c2) (w 0x2c0008731003e 0xfaa001c0cb0006 0x2e2005cb891506 0x10c00b401f81ea)) (q (w 0x15400080c10456 0x21c0178003000e 0x5e00180470006 0x30402183130009) (w 0x51402a808b0276 0x1e340024031800e 0x81c04380c10086 0x1c0a285950062))) (q (q (w 0x11c0018017005e 0xb7435c40038006 0x5e30886750d62 0x333a017c4530841) (w 0x41558a8316d6 0x2a0c000402b8056 0xf6237842e8063 0x106073855f0d65)) (q (w 0x1aec1ee86e3005e 0x32dc42140478c22 0xc41f583c08093 0x1654000802f0092) (w 0x1654023802b000e 0x2ec0658025004e 0xae00380030692 0x50419a810b0711))))) (q (q (q (q (w 0x1e342ef84270c86 0x1ad465b872507ea 0xac26f82ab08f2 0xc00080250b2a) (w 0x2540014025800e 0x162417e83828057 0x32c229847d004e 0x1c00183490176)) (q (w 0x1aec02086b90c22 0x5545b1402f804a 0xbf4291818b0a12 0x1212018c0070bbe) (w 0xbf44668b6b0a12 0xd7401b8a830bbe 0xc401780010dc2 0xd2405d80250196))) (q (q (w 0xbe07380070006 0x10c21e81010bfd 0x1c7c11f878d0c82 0xbc27286b30c3e) (w 0x11a406580250062 0xc1a480bb0002 0xdc01e4025800e 0x1584033402f800e)) (q (w 0x435d802f0d5a 0xdc026842e807b 0x32c00580008083 0x10400383490176) (w 0x415180e70006 0xc2ca803d004a 0x116022800b804a 0x258c1ae8a8316d5)))) (q (q (q (w 0xd2405d80e7008f 0x1c2ca8001181e 0xc012800b008a 0x1b8401b8ce88017) (w 0x5c01380e7008b 0x1c00183490176 0x9435884e90016 0xbc24940178002)) (q (w 0x5c35d800109d2 0x5e00180250d62 0x20e41f582dd0299 0xac01380410093) (w 0xc012800b0002 0x410e8714809f 0x1c5c54486f280b3 0x104013800105ba))) (q (q (w 0x2c02780590056 0x1872005c003004a 0x4027800b043a 0xd2405d80cb004a) (w 0x46a005c0070006 0x2d409785e304e2 0x3bc0108013008e 0x1b8401b804d137a)) (q (w 0xc1a480bb0002 0xe0058017000e 0x94001800b05f5 0x165c001c0610002) (w 0xfac03c80ce8017 0x9040138143029a 0x1c22981b10f92 0x53449583ea8027))))))))) (q (q (q (q (q (q (w 0x12c2cc8b891072 0x2c0098003000e 0x155c0f38220802f 0xb0c4fe402180f2) (w 0x38c01084b90102 0x66c09b8007006e 0xdc45c80030002 0xc01380130b32)) (q (w 0x860058017040e 0x189c31283c70c11 0xc01380af0042 0x124020800b002e) (w 0x40098017004e 0x7401340138016 0x5c0228028802f 0x4e003800b0026))) (q (q (w 0x400185990065 0xbba00bc013000e 0x4c00085990062 0x6a00ec00b0006) (w 0x81c00e865d0082 0xc057800b002e 0x54001400b8026 0x2c00980158002)) (q (w 0x1182005c0030432 0x2c07a8013800e 0xa8c07c8166802f 0x2bc0008599000a) (w 0x5c001800b003e 0x1600f800a8007 0xc00286e10029 0x160f080e68007)))) (q (q (q (w 0x1aca005c03515c1 0xdc02b40118022 0x2cac4aa40158b2a 0x43c6318109002f) (w 0x165400a8b890026 0xc54032401b8006 0xddc01d85b10886 0x7e01b841a803b)) (q (w 0x7462f40218dc2 0xdf447380258dc2 0xc0008b6b0042 0xe200dc01b0b2a) (w 0x317a010c031007e 0x1dc076810f0fde 0x2b840058037031a 0x79c4b186e10022))) (q (q (w 0x400d8021057e 0x20440a0400b8006 0xb408783f50bbe 0x1c22980150026) (w 0x239c00140118006 0x40088022802b 0x2c07340118016 0x400880210556)) (q (w 0xe5c095800e8023 0x6e001800700fe 0x341200fc01f0005 0x39c272871d1892) (w 0x6c013800f003e 0x2c00885950042 0x239c5aa400b8002 0xc00580f50146))))) (q (q (q (q (w 0x3e08480a28017 0x14c00640118006 0x2c00a8001007a 0x2a40258d4e801b) (w 0x17a200dc0070006 0xc0078635003a 0x1b3a007c001174a 0x3c3798c891852)) (q (w 0x6c0138009023a 0x1e7c00680010546 0x9a004c00b002a 0x1e7c004814700d6) (w 0x40058015000e 0x302c00b8c628013 0x3400080150022 0x10417480090082))) (q (q (w 0x2c00082a30012 0x3650880028013 0x2400582a307dd 0x945b5400f8002) (w 0x7c028821306fa 0x2400a8347001e 0xa52004c00b0002 0x341c3cf8c290086)) (q (w 0x4f400a808316aa 0xc00480f504f2 0x318c07340098016 0x463f7814c801f) (w 0x32c04c800f01ce 0x165400088ff0096 0x2c0048015000e 0x9c2ca8432801f)))) (q (q (q (w 0x4240048015001e 0x3e001803713fa 0x39c688801118c5 0x242ca800f0196) (w 0x2c00088ff002a 0xbc688821c801f 0x2c00780010d62 0x53400680628023)) (q (w 0x25402080270b2a 0x36073800f0012 0x1a0438a87ef0bf9 0x1654008800d09d2) (w 0x54004800b0002 0x303c00f83ee8013 0x2c000800f0012 0x2402d8b548013))) (q (q (w 0x98c36f4009802a 0x26408e80e70df6 0x2d5404e8a5f028a 0x364473814b10ce) (w 0xdc0218231018e 0x8ac0b4834909d6 0x1f405d805f0182 0x1c000800900aa)) (q (w 0x25545c440078006 0x289c59580e718c6 0xdc67d40098002 0x2e00180070222) (w 0x2c00380af0011 0x4c1f74009802a 0x451380030222 0xefa006c00b000e)))))) (q (w 0x39c0008c630076 0x543cf800d000a 0x289c00482790016 0x6400385990002) (w 0x70006 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1.H2 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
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
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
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
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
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
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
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
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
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
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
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
  intro h48 h59 h67 h79 h95 h112 h126 h128 h136
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u3 := (R u67 Z88 67)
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
  have u142 := (R Z3452 u207 207)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have good : Claims4 f s2573325 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),(R u82 Z1316 82),(R Z2299 u173 173),Z3914⟩,⟨(R u67 Z546 67),Z1490,(R Z2643 u119 119),Z4044⟩,⟨Z794,(R Z1793 u97 97),(R u128 Z2896 128),Z4144⟩,⟨(R u82 Z1103 82),Z2047,(R (R Z3199 u64 64) u190 190),(R u82 Z1103 82)⟩⟩,⟨⟨Z185,(R (R Z1367 u59 59) u155 155),(R u48 Z2343 48),Z3936⟩,⟨Z612,Z1534,Z2696,Z4062⟩,⟨(R u18 (R u1 Z840 1) 18),Z1886,Z2948,Z4162⟩,⟨Z1161,(R (R Z2115 u73 73) u97 97),Z3325,Z1161⟩⟩,⟨⟨(R u67 Z332 67),Z1407,(R (R (R u48 Z2458 48) u64 64) u176 176),Z3956⟩,⟨Z674,(R u128 Z1647 128),(R Z2751 u125 125),Z4083⟩,⟨Z952,(R u98 Z1944 98),(R Z3017 u126 126),Z952⟩,⟨Z1199,(R (R Z2191 u59 59) u171 171),Z3663,Z1199⟩⟩,⟨⟨Z402,Z1437,(R u98 (R u82 Z2577 82) 98),Z4024⟩,⟨Z723,(R u98 Z1740 98),(R u63 Z2817 63),Z4116⟩,⟨Z1021,(R (R Z2010 u111 111) u119 119),(R u63 Z3127 63),Z1021⟩,⟨Z1228,(R u48 Z2235 48),Z3854,Z1228⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z118 65) 67),(R u82 Z1325 82),Z2309,Z3918⟩,⟨(R u79 (R u67 Z556 67) 79),(R (R Z1499 u95 95) u125 125),Z2647,Z4048⟩,⟨(R u79 Z804 79),(R u98 Z1828 98),(R u128 Z2902 128),Z4149⟩,⟨(R u82 Z1113 82),(R Z2063 u112 112),(R u63 Z3239 63),(R u82 Z1113 82)⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1389 u95 95) u123 123),(R (R Z2376 u112 112) u126 126),Z3941⟩,⟨Z616,(R u63 Z1557 63),Z2701,Z4067⟩,⟨(R u82 Z907 82),(R (R Z1903 u69 69) u97 97),(R (R Z2961 u123 123) u125 125),(R Z4166 u126 126)⟩,⟨(R (R Z1180 u95 95) u119 119),(R u98 Z2145 98),Z3495,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z336,Z1413,Z2488,(R Z3960 u126 126)⟩,⟨Z702,(R u128 Z1651 128),Z2762,Z4099⟩,⟨(R u67 Z962 67),Z1958,(R (R (R Z3093 u59 59) u64 64) u188 188),(R u67 Z962 67)⟩,⟨Z1211,Z2198,Z3703,Z1211⟩⟩,⟨⟨(R u1 Z421 1),Z1442,Z2594,Z4029⟩,⟨(R u79 Z761 79),Z1751,(R u63 Z2824 63),Z4120⟩,⟨Z1046,(R u48 Z2016 48),(R u63 Z3137 63),Z1046⟩,⟨Z1242,Z2253,Z3896,Z1242⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z128 65) 67),(R u82 Z1332 82),(R (R Z2326 u111 111) u125 125),Z3925⟩,⟨Z594,Z1510,Z2670,Z4053⟩,⟨(R u79 Z809 79),(R u98 Z1840 98),(R Z2908 u119 119),Z4154⟩,⟨Z1129,Z2086,(R u63 Z3246 63),Z1129⟩⟩,⟨⟨Z287,Z1394,(R u63 (R u48 Z2385 48) 63),Z3946⟩,⟨Z637,(R u63 Z1568 63),(R Z2726 u181 181),Z4073⟩,⟨(R u82 Z914 82),(R u34 Z1916 34),Z2966,(R u82 Z914 82)⟩,⟨Z1186,(R u98 Z2154 98),Z3613,Z1186⟩⟩,⟨⟨(R u79 Z346 79),Z1425,Z2513,Z4009⟩,⟨Z711,(R u34 (R u1 Z1666 1) 34),Z2783,Z4107⟩,⟨(R u82 Z997 82),(R Z1980 u167 167),(R u128 Z3110 128),(R u82 Z997 82)⟩,⟨Z1215,(R (R Z2221 u111 111) u123 123),Z3769,Z1215⟩⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z1455,(R (R Z2616 u59 59) u179 179),(R Z4033 u126 126)⟩,⟨(R (R (R u79 Z775 79) u95 95) u111 111),(R u67 Z1779 67),Z2862,Z4126⟩,⟨Z1058,(R u48 Z2026 48),Z3183,Z1058⟩,⟨Z1265,Z2265,Z3903,Z1265⟩⟩⟩,⟨⟨⟨(R u67 Z172 67),Z1347,(R u48 Z2333 48),Z3930⟩,⟨Z608,Z1527,Z2681,Z4058⟩,⟨Z820,Z1875,(R (R Z2934 u59 59) u185 185),Z4158⟩,⟨(R Z1154 u151 151),Z2096,(R u128 (R u127 Z3299 127) 128),(R Z1154 u151 151)⟩⟩,⟨⟨Z300,Z1400,(R u63 Z2396 63),Z3951⟩,⟨Z654,(R (R Z1629 u64 64) u160 160),Z2745,Z4077⟩,⟨Z948,(R u98 Z1937 98),Z2994,Z948⟩,⟨Z1191,(R u98 Z2163 98),Z3637,Z1191⟩⟩,⟨⟨Z398,Z1429,(R (R Z2539 u81 81) u97 97),Z4019⟩,⟨Z718,(R u98 Z1735 98),(R u63 Z2808 63),Z4111⟩,⟨(R u82 Z1009 82),(R (R Z2005 u111 111) u119 119),(R u128 Z3116 128),(R u82 Z1009 82)⟩,⟨Z1222,(R u48 Z2228 48),Z3813,Z1222⟩⟩,⟨⟨Z522,(R Z1473 u157 157),Z2630,Z4038⟩,⟨(R u48 Z790 48),Z1789,(R (R Z2880 u64 64) u184 184),Z4130⟩,⟨(R (R Z1074 u69 69) u81 81),Z2040,Z3187,(R (R Z1074 u69 69) u81 81)⟩,⟨(R (R Z1285 u73 73) u81 81),(R Z2274 u112 112),Z3908,(R (R Z1285 u73 73) u81 81)⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),(R u82 Z1319 82),(R Z2300 u173 173),Z3915⟩,⟨(R u67 Z547 67),(R (R Z1495 u95 95) u125 125),(R Z2644 u123 123),Z4045⟩,⟨(R u48 Z795 48),Z1799,(R u128 Z2899 128),Z4145⟩,⟨(R u82 Z1107 82),Z2053,(R (R Z3200 u64 64) u190 190),(R u82 Z1107 82)⟩⟩,⟨⟨(R Z193 u66 66),Z1369,(R u48 Z2345 48),Z3937⟩,⟨Z613,Z1538,Z2697,Z4063⟩,⟨(R u18 Z894 18),Z1892,Z2958,Z4163⟩,⟨(R Z1176 u95 95),(R (R Z2116 u73 73) u97 97),Z3327,(R Z1176 u95 95)⟩⟩,⟨⟨(R u67 Z333 67),Z1410,(R (R (R u48 Z2459 48) u64 64) u176 176),Z3957⟩,⟨(R Z695 u142 142),(R u128 Z1648 128),(R (R Z2752 u119 119) u125 125),Z4091⟩,⟨(R u67 Z953 67),(R u98 Z1948 98),Z3071,(R u67 Z953 67)⟩,⟨Z1200,(R (R Z2193 u59 59) u171 171),Z3665,Z1200⟩⟩,⟨⟨Z404,Z1439,(R u98 (R u82 Z2583 82) 98),Z4026⟩,⟨(R u79 Z751 79),(R u98 Z1742 98),(R u63 Z2820 63),Z4117⟩,⟨Z1023,Z2011,(R u63 Z3128 63),Z1023⟩,⟨Z1231,(R u48 Z2240 48),Z3866,Z1231⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z125 65) 67),(R u82 Z1328 82),Z2320,Z3922⟩,⟨(R u79 Z557 79),Z1500,Z2652,(R Z4049 u126 126)⟩,⟨(R u79 Z805 79),(R u98 Z1836 98),(R u128 Z2903 128),Z4150⟩,⟨(R u82 Z1115 82),Z2064,(R u63 Z3240 63),(R u82 Z1115 82)⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1390 u95 95) u123 123),(R (R Z2378 u112 112) u126 126),Z3943⟩,⟨Z617,(R u63 Z1560 63),(R Z2721 u181 181),Z4068⟩,⟨(R u82 Z909 82),Z1905,(R Z2963 u125 125),(R Z4167 u126 126)⟩,⟨(R (R Z1181 u95 95) u119 119),(R u98 Z2148 98),Z3496,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u79 (R u67 Z343 67) 79),Z1421,Z2499,Z3985⟩,⟨Z703,(R u128 Z1652 128),Z2767,(R Z4101 u126 126)⟩,⟨(R u67 Z963 67),Z1961,(R (R (R Z3094 u59 59) u64 64) u188 188),(R u67 Z963 67)⟩,⟨Z1212,Z2200,Z3706,Z1212⟩⟩,⟨⟨(R u1 Z426 1),Z1446,Z2595,Z4030⟩,⟨(R (R u79 Z771 79) u95 95),Z1763,(R u63 Z2826 63),Z4121⟩,⟨Z1048,(R u48 Z2019 48),(R u63 Z3138 63),Z1048⟩,⟨Z1248,Z2257,Z3900,Z1248⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z129 65) 67),(R u82 Z1334 82),(R (R Z2328 u111 111) u125 125),Z3926⟩,⟨Z598,Z1513,Z2678,Z4054⟩,⟨(R u79 Z811 79),(R u98 Z1841 98),Z2912,Z4155⟩,⟨Z1136,Z2089,(R (R (R u63 (R Z3247 u59 59) 63) u64 64) u191 191),Z1136⟩⟩,⟨⟨Z288,Z1395,(R u63 (R u48 Z2388 48) 63),Z3947⟩,⟨Z638,(R u63 Z1571 63),Z2732,Z4074⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u34 Z1917 34),Z2971,(R u82 (R (R Z916 u66 66) u81 81) 82)⟩,⟨Z1187,(R u98 Z2157 98),Z3632,Z1187⟩⟩,⟨⟨Z353,Z1426,Z2525,Z4013⟩,⟨Z713,(R u34 (R u1 Z1668 1) 34),Z2789,Z4108⟩,⟨(R u82 Z998 82),(R Z1982 u167 167),Z3113,(R u82 Z998 82)⟩,⟨Z1216,(R (R Z2222 u111 111) u123 123),Z3773,Z1216⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),(R Z1469 u157 157),(R (R Z2619 u59 59) u179 179),Z4034⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z1780,Z2863,Z4127⟩,⟨Z1064,(R u48 Z2028 48),Z3184,Z1064⟩,⟨Z1268,Z2269,Z3904,Z1268⟩⟩⟩,⟨⟨⟨(R u67 Z175 67),(R (R Z1363 u59 59) u155 155),Z2339,Z3933⟩,⟨Z609,Z1528,Z2682,Z4059⟩,⟨(R Z829 u112 112),Z1877,(R (R Z2935 u59 59) u185 185),Z4159⟩,⟨(R Z1155 u151 151),Z2102,(R u128 (R (R Z3316 u112 112) u126 126) 128),(R Z1155 u151 151)⟩⟩,⟨⟨Z310,Z1401,(R u63 Z2399 63),Z3953⟩,⟨(R u79 Z660 79),(R (R Z1630 u64 64) u160 160),(R (R Z2747 u119 119) u125 125),(R Z4078 u126 126)⟩,⟨(R u67 Z949 67),(R u98 Z1938 98),Z2995,(R u67 Z949 67)⟩,⟨Z1192,Z2166,Z3639,Z1192⟩⟩,⟨⟨Z399,Z1430,(R u34 (R u18 Z2551 18) 34),Z4020⟩,⟨Z720,(R u98 Z1736 98),(R u63 Z2811 63),Z4112⟩,⟨(R u82 Z1010 82),(R Z2006 u111 111),(R Z3121 u123 123),(R u82 Z1010 82)⟩,⟨Z1224,(R u48 Z2229 48),Z3816,Z1224⟩⟩,⟨⟨(R u79 (R u67 Z543 67) 79),Z1478,Z2636,Z4039⟩,⟨Z791,(R u67 Z1790 67),(R (R Z2881 u64 64) u184 184),Z4131⟩,⟨Z1076,Z2041,Z3194,Z1076⟩,⟨(R (R Z1286 u73 73) u81 81),(R Z2275 u112 112),Z3911,(R (R Z1286 u73 73) u81 81)⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),(R u82 Z1322 82),(R Z2302 u173 173),Z3916⟩,⟨Z548,(R (R Z1496 u95 95) u125 125),(R (R Z2645 u119 119) u123 123),Z4046⟩,⟨(R u48 Z796 48),(R u98 Z1826 98),(R u128 Z2900 128),Z4146⟩,⟨(R u82 Z1108 82),Z2056,(R (R Z3201 u64 64) u190 190),(R u82 Z1108 82)⟩⟩,⟨⟨(R u1 Z200 1),Z1370,Z2362,Z3938⟩,⟨Z614,Z1540,Z2699,(R Z4064 u126 126)⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z1900 u69 69) u97 97),(R (R Z2959 u123 123) u125 125),(R Z4164 u126 126)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2117,Z3328,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u79 Z334 79),Z1411,(R (R (R u48 Z2460 48) u64 64) u176 176),Z3958⟩,⟨Z698,Z1649,Z2753,Z4093⟩,⟨(R u67 Z960 67),(R u98 Z1949 98),Z3091,(R u67 Z960 67)⟩,⟨Z1202,(R (R Z2195 u59 59) u171 171),Z3670,Z1202⟩⟩,⟨⟨Z405,Z1440,(R u98 (R u82 Z2586 82) 98),Z4027⟩,⟨(R u79 Z752 79),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u63 Z2821 63),Z4118⟩,⟨Z1025,(R u48 Z2013 48),(R u63 Z3135 63),Z1025⟩,⟨Z1234,(R u48 Z2242 48),Z3868,Z1234⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z126 65) 67),(R u82 Z1329 82),(R (R Z2323 u111 111) u125 125),Z3923⟩,⟨(R u67 Z558 67),Z1503,Z2656,Z4050⟩,⟨(R u79 Z806 79),(R u98 Z1837 98),Z2904,(R Z4152 u126 126)⟩,⟨(R u82 Z1120 82),Z2067,(R u63 Z3244 63),(R u82 Z1120 82)⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z1392 u95 95) u123 123),(R (R Z2379 u112 112) u126 126),Z3944⟩,⟨Z618,(R u63 Z1562 63),(R Z2722 u181 181),Z4069⟩,⟨(R u82 Z910 82),(R u34 Z1906 34),(R (R Z2964 u123 123) u125 125),(R u82 Z910 82)⟩,⟨Z1182,(R u98 Z2151 98),Z3525,Z1182⟩⟩,⟨⟨(R u79 (R u67 Z344 67) 79),Z1423,Z2511,Z3995⟩,⟨Z704,(R Z1653 u95 95),Z2776,Z4103⟩,⟨Z970,Z1964,(R (R (R Z3096 u59 59) u64 64) u188 188),Z970⟩,⟨Z1213,(R (R Z2217 u111 111) u123 123),Z3756,Z1213⟩⟩,⟨⟨Z497,Z1447,Z2613,Z4031⟩,⟨(R (R (R u79 Z773 79) u95 95) u111 111),Z1777,Z2829,Z4122⟩,⟨Z1051,(R u48 Z2020 48),(R u63 Z3139 63),Z1051⟩,⟨Z1260,Z2258,Z3901,Z1260⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z1337,Z2329,Z3928⟩,⟨Z600,Z1515,Z2679,Z4055⟩,⟨Z814,Z1852,Z2919,Z4156⟩,⟨(R Z1151 u151 151),Z2091,(R u128 (R u127 Z3295 127) 128),(R Z1151 u151 151)⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),Z1398,(R u63 (R u48 Z2390 48) 63),Z3949⟩,⟨(R u79 Z647 79),Z1606,Z2733,Z4075⟩,⟨Z917,(R u98 Z1932 98),Z2977,Z917⟩,⟨Z1189,(R u98 Z2160 98),Z3633,Z1189⟩⟩,⟨⟨Z395,Z1427,(R (R Z2537 u81 81) u97 97),Z4017⟩,⟨Z714,(R u34 (R u1 Z1669 1) 34),Z2795,Z4109⟩,⟨(R u82 Z1000 82),(R Z1983 u167 167),(R u128 Z3114 128),(R u82 Z1000 82)⟩,⟨Z1217,Z2223,Z3774,Z1217⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R Z1470 u157 157),(R (R Z2620 u59 59) u179 179),Z4035⟩,⟨Z777,(R u67 Z1781 67),Z2869,Z4128⟩,⟨(R (R Z1070 u69 69) u81 81),(R u48 Z2029 48),Z3185,(R (R Z1070 u69 69) u81 81)⟩,⟨Z1274,(R Z2270 u112 112),Z3906,Z1274⟩⟩⟩,⟨⟨⟨(R u67 Z176 67),(R (R Z1364 u59 59) u155 155),(R u48 Z2341 48),Z3934⟩,⟨Z610,Z1529,Z2694,Z4060⟩,⟨(R u18 (R u1 Z836 1) 18),Z1880,(R (R Z2938 u59 59) u185 185),Z4160⟩,⟨Z1156,(R (R Z2112 u73 73) u97 97),Z3317,Z1156⟩⟩,⟨⟨Z316,Z1403,(R u48 Z2446 48),Z3954⟩,⟨(R (R Z669 u69 69) u73 73),(R (R Z1631 u64 64) u160 160),(R (R Z2748 u119 119) u125 125),Z4079⟩,⟨Z950,(R u98 Z1942 98),Z3001,Z950⟩,⟨Z1196,Z2170,Z3641,Z1196⟩⟩,⟨⟨Z400,Z1432,(R u34 (R u18 Z2557 18) 34),Z4022⟩,⟨Z721,(R u98 Z1737 98),(R u63 Z2814 63),(R Z4113 u126 126)⟩,⟨(R u82 Z1011 82),(R (R Z2008 u111 111) u119 119),(R u63 Z3125 63),(R u82 Z1011 82)⟩,⟨Z1225,(R u48 Z2230 48),Z3820,Z1225⟩⟩,⟨⟨(R u79 Z544 79),Z1479,(R (R Z2641 u119 119) u123 123),Z4040⟩,⟨(R u48 Z792 48),(R u67 Z1791 67),(R (R Z2883 u64 64) u184 184),(R Z4132 u126 126)⟩,⟨(R u18 Z1082 18),Z2043,Z3196,(R u18 Z1082 18)⟩,⟨Z1288,Z2276,Z3912,Z1288⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),(R u82 Z1323 82),Z2307,(R Z3917 u126 126)⟩,⟨(R u79 (R u67 Z555 67) 79),(R (R Z1497 u95 95) u125 125),(R (R Z2646 u119 119) u123 123),Z4047⟩,⟨(R u48 Z797 48),(R u98 Z1827 98),Z2901,Z4148⟩,⟨(R u82 Z1109 82),(R Z2059 u112 112),(R u63 Z3238 63),(R u82 Z1109 82)⟩⟩,⟨⟨(R u1 Z206 1),(R Z1388 u95 95),Z2364,(R Z3939 u126 126)⟩,⟨Z615,(R Z1552 u126 126),Z2700,Z4065⟩,⟨(R u82 Z906 82),(R (R Z1901 u69 69) u97 97),(R (R Z2960 u123 123) u125 125),Z4165⟩,⟨(R (R Z1179 u95 95) u119 119),(R u34 Z2122 34),Z3488,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u79 Z335 79),Z1412,(R (R (R u48 Z2461 48) u64 64) u176 176),Z3959⟩,⟨Z701,(R u128 Z1650 128),Z2755,Z4095⟩,⟨Z961,(R u98 Z1950 98),(R (R (R Z3092 u59 59) u64 64) u188 188),Z961⟩,⟨Z1210,(R (R Z2196 u59 59) u171 171),Z3697,Z1210⟩⟩,⟨⟨(R u1 Z420 1),Z1441,(R u98 (R u82 Z2587 82) 98),Z4028⟩,⟨(R u79 Z755 79),Z1746,(R u63 Z2823 63),Z4119⟩,⟨Z1038,Z2014,(R u63 Z3136 63),Z1038⟩,⟨Z1235,Z2252,Z3895,Z1235⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z127 65) 67),(R u82 Z1331 82),(R (R Z2325 u111 111) u125 125),Z3924⟩,⟨Z565,Z1504,Z2664,Z4051⟩,⟨(R u79 Z808 79),(R u98 Z1839 98),(R u128 Z2905 128),Z4153⟩,⟨(R u82 Z1121 82),Z2076,(R u63 Z3245 63),(R u82 Z1121 82)⟩⟩,⟨⟨Z262,(R (R Z1393 u95 95) u123 123),(R (R Z2381 u112 112) u126 126),Z3945⟩,⟨Z628,(R u63 Z1566 63),(R Z2724 u181 181),Z4072⟩,⟨(R u82 Z912 82),(R u34 Z1910 34),Z2965,(R u82 Z912 82)⟩,⟨Z1184,(R u98 Z2152 98),Z3561,Z1184⟩⟩,⟨⟨(R u67 Z345 67),Z1424,Z2512,Z3997⟩,⟨Z705,(R u34 (R u1 Z1663 1) 34),Z2782,Z4104⟩,⟨(R u18 Z985 18),(R Z1979 u167 167),(R u128 Z3108 128),(R u18 Z985 18)⟩,⟨Z1214,(R (R Z2219 u111 111) u123 123),Z3765,Z1214⟩⟩,⟨⟨Z498,Z1454,(R (R Z2615 u59 59) u179 179),Z4032⟩,⟨(R (R (R u79 Z774 79) u95 95) u111 111),Z1778,Z2859,(R Z4123 u126 126)⟩,⟨Z1053,Z2021,(R u63 Z3140 63),Z1053⟩,⟨Z1262,Z2259,Z3902,Z1262⟩⟩⟩,⟨⟨⟨(R u67 Z139 67),Z1341,(R u48 Z2332 48),Z3929⟩,⟨Z605,Z1516,Z2680,Z4057⟩,⟨Z817,Z1866,(R (R Z2933 u59 59) u185 185),(R Z4157 u126 126)⟩,⟨(R Z1153 u151 151),Z2093,(R u128 (R u127 Z3297 127) 128),(R Z1153 u151 151)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z1399,(R u63 Z2394 63),Z3950⟩,⟨(R u79 Z648 79),(R (R Z1628 u64 64) u160 160),Z2736,Z4076⟩,⟨Z935,(R u98 Z1936 98),Z2978,Z935⟩,⟨Z1190,(R u98 Z2161 98),Z3635,Z1190⟩⟩,⟨⟨Z396,Z1428,(R (R Z2538 u81 81) u97 97),Z4018⟩,⟨Z717,(R u34 (R Z1729 u2 2) 34),(R Z2805 u126 126),Z4110⟩,⟨(R u82 Z1007 82),(R Z1984 u167 167),(R u128 Z3115 128),(R u82 Z1007 82)⟩,⟨Z1218,(R u48 Z2224 48),Z3794,Z1218⟩⟩,⟨⟨Z512,(R Z1471 u157 157),Z2623,Z4036⟩,⟨Z789,(R u67 Z1782 67),Z2875,Z4129⟩,⟨(R (R Z1072 u69 69) u81 81),(R u48 Z2031 48),Z3186,(R (R Z1072 u69 69) u81 81)⟩,⟨(R (R Z1282 u73 73) u81 81),(R Z2271 u112 112),Z3907,(R (R Z1282 u73 73) u81 81)⟩⟩⟩,⟨⟨⟨Z184,(R (R Z1366 u59 59) u155 155),(R u48 Z2342 48),Z3935⟩,⟨Z611,Z1532,Z2695,Z4061⟩,⟨(R u18 (R u1 Z838 1) 18),Z1881,Z2946,(R Z4161 u126 126)⟩,⟨Z1158,(R (R Z2114 u73 73) u97 97),Z3318,Z1158⟩⟩,⟨⟨(R u79 (R u67 Z331 67) 79),Z1404,(R (R (R u48 Z2456 48) u64 64) u176 176),Z3955⟩,⟨Z671,(R u128 Z1645 128),(R (R Z2750 u119 119) u125 125),Z4081⟩,⟨(R u67 Z951 67),(R u98 Z1943 98),(R Z3016 u126 126),(R u67 Z951 67)⟩,⟨Z1197,Z2179,Z3661,Z1197⟩⟩,⟨⟨Z401,Z1436,(R u34 (R u18 Z2560 18) 34),Z4023⟩,⟨Z722,(R u98 Z1739 98),(R u63 Z2815 63),Z4114⟩,⟨(R u82 Z1012 82),(R (R Z2009 u111 111) u119 119),(R u63 Z3126 63),(R u82 Z1012 82)⟩,⟨Z1227,Z2233,Z3823,Z1227⟩⟩,⟨⟨(R u79 Z545 79),Z1481,(R (R Z2642 u119 119) u123 123),Z4043⟩,⟨(R u48 Z793 48),(R u67 Z1792 67),(R (R Z2884 u64 64) u184 184),Z4142⟩,⟨(R u18 Z1094 18),Z2044,(R (R Z3198 u64 64) u190 190),(R u18 Z1094 18)⟩,⟨(R u18 Z1290 18),(R Z2297 u173 173),Z3913,(R u18 Z1290 18)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
