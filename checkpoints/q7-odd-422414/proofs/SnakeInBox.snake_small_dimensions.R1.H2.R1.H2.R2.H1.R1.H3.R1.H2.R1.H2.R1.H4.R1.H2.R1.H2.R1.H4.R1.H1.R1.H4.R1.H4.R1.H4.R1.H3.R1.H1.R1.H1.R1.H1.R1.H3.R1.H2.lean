import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2460556 : Store4 := (node (node (node (node (node (lf 90119) (lf 97318524510375) (lf 53332555817045) (lf 3178861)) (node (lf 113809185431687) (lf 103916399648939) (lf 1630362445917470794) (lf 113260301500446)) (node (lf 1269787) (lf 58829174300683) (lf 7047159865) (lf 1269787)) (node (lf 123155906789520) (lf 132505178595473) (lf 3375405) (lf 123155906789520))) (node (node (lf 11208302727) (lf 132503030849709) (lf 123709890977949) (lf 3449251)) (node (lf 10035244958226898321416) (lf 103916399665309) (lf 13429788193594314408012) (lf 123157785346106)) (node (lf 87421711769747) (lf 6241787981) (lf 1139544861982818492) (lf 87421711769747)) (node (lf 1384489) (lf 1744981) (lf 3473723) (lf 1384489))) (node (node (lf 5033287691) (lf 7852171315) (lf 6510338079) (lf 3539327)) (node (lf 10403111059) (lf 14228750536) (lf 62129722695729) (lf 138553095848026)) (node (lf 8043492070650799079562) (lf 12322785372643846045710) (lf 3285391) (lf 8043492070650799079562)) (node (lf 58827831894059) (lf 1630359) (lf 3342667) (lf 58827831894059))) (node (node (lf 43431850270731) (lf 1396149972701069334) (lf 876643) (lf 113259898847256)) (node (lf 1677910023) (lf 14564270279) (lf 203417436569650) (lf 1677910023)) (node (lf 86441664369572064459407374) (lf 53331750412361) (lf 3375385) (lf 86441664369572064459407374)) (node (lf 7315234859) (lf 12765570287955625001034) (lf 3318163) (lf 7315234859)))) (node (node (node (lf 1204359) (lf 96768768688294) (lf 51133398294557) (lf 3375473)) (node (lf 96217938911371) (lf 846779546229620890) (lf 15839617226) (lf 131951999451166)) (node (lf 50029859676187) (lf 129207314784459) (lf 1693423835615526968) (lf 50029859676187)) (node (lf 1482921) (lf 123709085524113) (lf 3457327) (lf 1482921))) (node (node (lf 13355835527) (lf 797232803100295312) (lf 121510733389981) (lf 3219847)) (node (lf 11879456911) (lf 139100905971869) (lf 139104396091627) (lf 1785946)) (node (lf 120407060603027) (lf 14027432139) (lf 210015311609918) (lf 120407060603027)) (node (lf 7046766601) (lf 14832804051) (lf 3350935) (lf 7046766601))) (node (node (lf 11476770955) (lf 12685058227) (lf 1843297) (lf 102264245534736)) (node (lf 14161240211) (lf 1468216364308684806) (lf 13577380161131920359472) (lf 131957099724906)) (node (lf 10478020865789331144716) (lf 114912858300559) (lf 3416479) (lf 10478020865789331144716)) (node (lf 10994736881380184383498) (lf 53332287332377) (lf 3440975) (lf 10994736881380184383498))) (node (node (lf 43433863553039) (lf 466969) (lf 196819561267238) (lf 138548666662936)) (node (lf 87421443301523) (lf 15638077641) (lf 1024117) (lf 87421443301523)) (node (lf 87421510402190) (lf 62127843434513) (lf 3522845) (lf 87421510402190)) (node (lf 11879686315) (lf 12765570287405265141786) (lf 3514795) (lf 11879686315)))) (node (node (node (lf 4764803079) (lf 96218677297294) (lf 53332555767837) (lf 3359091)) (node (lf 113810124955783) (lf 846779546229620890) (lf 1941613) (lf 113261375242286)) (node (lf 50029859659795) (lf 129207314768011) (lf 14020102025498824900668) (lf 50029859659795)) (node (lf 3154452519) (lf 1728595) (lf 3408183) (lf 3154452519))) (node (node (lf 7305658333200028598407) (lf 3959857203) (lf 139103322218653) (lf 3441021)) (node (lf 1812111379) (lf 4228341791) (lf 139104127639725) (lf 2064508)) (node (lf 102815008776339) (lf 15906513101) (lf 1056881) (lf 102815008776339)) (node (lf 11879653513) (lf 16443482325) (lf 3227973) (lf 11879653513))) (node (node (lf 11476885643) (lf 16443187381) (lf 12987084341976450695256) (lf 128652524994576)) (node (lf 10182981059645284720658) (lf 13893165191) (lf 132506990739632) (lf 10182981059645284720658)) (node (lf 14832345237) (lf 936862535504150670) (lf 3547567) (lf 14832345237)) (node (lf 129205167055019) (lf 5973286937) (lf 3359067) (lf 129205167055019))) (node (node (lf 25840603750407) (lf 33539064487979) (lf 7584161865) (lf 113260167282716)) (node (lf 10268893319) (lf 15638012041) (lf 8389566517) (lf 10268893319)) (node (lf 10671562897) (lf 123709085573325) (lf 3522847) (lf 10671562897)) (node (lf 15906250925) (lf 120410684874907) (lf 3424615) (lf 15906250925)))) (node (node (node (lf 2617434119) (lf 26941189333009) (lf 105181121517887267174711324) (lf 3252619)) (node (lf 7600770206283894702214) (lf 33539064438813) (lf 68726792478797) (lf 138550143057966)) (node (lf 50031738707987) (lf 1679437) (lf 139104597410012) (lf 50031738707987)) (node (lf 96218610196615) (lf 14698586323) (lf 3522871) (lf 96218610196615))) (node (node (lf 900812294652559497) (lf 102816485367955) (lf 9298154428528259072156) (lf 3408255)) (node (lf 3422773267) (lf 178126521466952) (lf 1080994218401956012) (lf 131955220676686)) (node (lf 120409073901723) (lf 44535523106831) (lf 3187075) (lf 120409073901723)) (node (lf 1400875) (lf 1777815) (lf 3211591) (lf 1400875))) (node (node (lf 42333143965709) (lf 4228325415) (lf 15101305049) (lf 86871619387416)) (node (lf 1237015) (lf 7047028807) (lf 7852548147) (lf 1237015)) (node (lf 17044242358287) (lf 1712209) (lf 3375377) (lf 17044242358287)) (node (lf 1053944578930204810) (lf 15101272217) (lf 3490139) (lf 1053944578930204810))) (node (node (lf 81605370651179753903570950) (lf 11584834534455804051498) (lf 15638003880) (lf 138548935098396)) (node (lf 48932092846103) (lf 58829174317131) (lf 16443408564) (lf 48932092846103)) (node (lf 15100780689) (lf 132505178595529) (lf 3326245) (lf 15100780689)) (node (lf 26941189316623) (lf 120960977551514) (lf 3391851) (lf 26941189316623))))) (node (node (node (node (lf 155659) (lf 97318524510351) (lf 53332555817037) (lf 3244397)) (node (lf 96217938927759) (lf 103916399648923) (lf 1630362445917470762) (lf 119857371365406)) (node (lf 17044376608787) (lf 12175328513094859710474) (lf 1693423836420964440) (lf 17044376608787)) (node (lf 123155772539024) (lf 132506252353741) (lf 3359023) (lf 123155772539024))) (node (node (lf 13355786375) (lf 97318524493969) (lf 139103053766869) (lf 3506553)) (node (lf 10035389090457605750796) (lf 139100906021045) (lf 13429734148749316948012) (lf 128655343566906)) (node (lf 102815008792731) (lf 7315529805) (lf 1056863) (lf 102815008792731)) (node (lf 3825541159) (lf 5973385299) (lf 3506491) (lf 3825541159))) (node (node (lf 2885902347) (lf 4094107701) (lf 6376087631) (lf 83572547584016)) (node (lf 12013723795) (lf 1630279) (lf 13577380161132188991568) (lf 128657893703776)) (node (lf 8043618171440365453450) (lf 12322848423588720623630) (lf 3293443) (lf 8043618171440365453450)) (node (lf 58827026554891) (lf 118761350283414) (lf 3457357) (lf 58827026554891))) (node (node (lf 43431850270727) (lf 1515577) (lf 7047241767) (lf 119856968712216)) (node (lf 2080563219) (lf 15638012103) (lf 203417436438578) (lf 2080563219)) (node (lf 10671579287) (lf 62127843434569) (lf 3522841) (lf 10671579287)) (node (lf 7315267629) (lf 12765570287955625000986) (lf 3375457) (lf 7315267629)))) (node (node (node (lf 1204363) (lf 792729753094504590) (lf 51133398229021) (lf 3441009)) (node (lf 113810124955787) (lf 103366643826858) (lf 15839617194) (lf 138549069316126)) (node (lf 50029725442059) (lf 129207314800843) (lf 2072701) (lf 50029725442059)) (node (lf 1482925) (lf 132506252353681) (lf 3522863) (lf 1482925))) (node (node (lf 11208417415) (lf 1080961228892078224) (lf 139103053766813) (lf 3375485)) (node (lf 14026940559) (lf 851282596235411612) (lf 132507057873101) (lf 1835104)) (node (lf 102814874558603) (lf 14832738507) (lf 1056893) (lf 102814874558603)) (node (lf 11879653543) (lf 16443416787) (lf 3547567) (lf 11879653543))) (node (node (lf 10403045515) (lf 12148170901) (lf 53332690051161) (lf 1179664)) (node (lf 14161436819) (lf 13893181639) (lf 132507057856689) (lf 138554169589866)) (node (lf 10478164998020038606860) (lf 114912858267791) (lf 3449251) (lf 10478164998020038606860)) (node (lf 102816082665643) (lf 5973385241) (lf 3457359) (lf 102816082665643))) (node (node (lf 25840603750411) (lf 3825639449) (lf 196819158614054) (lf 86871887822876)) (node (lf 10268893331) (lf 14027399305) (lf 958549) (lf 10268893331)) (node (lf 10671595673) (lf 62128917192781) (lf 3408159) (lf 10671595673)) (node (lf 12684992683) (lf 121510733439179) (lf 3539297) (lf 12684992683)))) (node (node (node (lf 1543626759) (lf 1450033) (lf 68725987057741) (lf 3391859)) (node (lf 113811198697607) (lf 102816283967642) (lf 68727060930667) (lf 119858445107246)) (node (lf 32437673615371) (lf 981897982156300426) (lf 14020102025498824769596) (lf 32437673615371)) (node (lf 335911) (lf 6107603027) (lf 3424567) (lf 335911))) (node (node (lf 22541666230281) (lf 483379) (lf 139103053717661) (lf 3539325)) (node (lf 1812127763) (lf 516143) (lf 139104396091597) (lf 119860592590926)) (node (lf 120407194820755) (lf 15906611405) (lf 1056865) (lf 120407194820755)) (node (lf 15637815465) (lf 16443416725) (lf 3293509) (lf 15637815465))) (node (node (lf 13624369291) (lf 12685058197) (lf 12987084341976450695248) (lf 131951059927056)) (node (lf 117108257235091) (lf 113263121064070) (lf 132506990543024) (lf 117108257235091)) (node (lf 14832607389) (lf 114363102478478) (lf 3383707) (lf 14832607389)) (node (lf 129204361715851) (lf 15101272277) (lf 3391835) (lf 129204361715851))) (node (node (lf 43432789794823) (lf 33539064487963) (lf 860233) (lf 119857237147676)) (node (lf 10671546515) (lf 8560262142083443769480) (lf 8389566517) (lf 10671546515)) (node (lf 15100797081) (lf 132505178595533) (lf 3178789) (lf 15100797081)) (node (lf 15906349229) (lf 120960977617098) (lf 3457383) (lf 15906349229)))) (node (node (node (lf 4764917767) (lf 62125695688721) (lf 123709890978005) (lf 3375481)) (node (lf 7600842263877932630150) (lf 68723570860077) (lf 68726792478765) (lf 1523770)) (node (lf 50031738707979) (lf 5436448843) (lf 139104597409980) (lf 50031738707979)) (node (lf 11678318759) (lf 14295916691) (lf 3359035) (lf 11678318759))) (node (node (lf 1138699) (lf 12081062034) (lf 9298167940976408625308) (lf 3441023)) (node (lf 5570256915) (lf 1679561) (lf 1135037413930401964) (lf 138552290541646)) (node (lf 120409073868947) (lf 52232104534087) (lf 3195139) (lf 120409073868947)) (node (lf 58827026571307) (lf 1728711) (lf 3260743) (lf 58827026571307))) (node (node (lf 1171471) (lf 1396149973103820838) (lf 15101305041) (lf 95667712540696)) (node (lf 17044108140563) (lf 5973352521) (lf 7852417075) (lf 17044108140563)) (node (lf 10551960982613777399830) (lf 53331750412365) (lf 3178773) (lf 10551960982613777399830)) (node (lf 3288703019) (lf 14564270233) (lf 3539291) (lf 3288703019))) (node (node (lf 81605370723237347941498886) (lf 11584834534455804051482) (lf 1925227) (lf 95668115193886)) (node (lf 10330573028832560988180) (lf 58829040082955) (lf 7852597337) (lf 10330573028832560988180)) (node (lf 15100747921) (lf 114912858284177) (lf 3162411) (lf 15100747921)) (node (lf 11142112670088899674150) (lf 990912328639266970) (lf 3441003) (lf 11142112670088899674150))))) (node (node (node (node (lf 141838208024582) (lf 97318524477583) (lf 68725987057755) (lf 3309933)) (node (lf 113810124972175) (lf 103916399583387) (lf 1630361895557480490) (lf 123155906297886)) (node (lf 17044376608779) (lf 120410416455883) (lf 1693423836420964408) (lf 17044376608779)) (node (lf 160532187676712) (lf 123709085556881) (lf 3408175) (lf 160532187676712))) (node (node (lf 10134610055) (lf 132503030849705) (lf 121510733455517) (lf 3539321)) (node (lf 10035389090457605734408) (lf 139100906021037) (lf 13429788191944845393964) (lf 131953878499386)) (node (lf 120407194837147) (lf 7315628109) (lf 1056831) (lf 120407194837147)) (node (lf 7046832169) (lf 7852433491) (lf 3522875) (lf 7046832169))) (node (node (lf 5033385995) (lf 7852171285) (lf 6376087583) (lf 85771570872336)) (node (lf 14161207443) (lf 5302198343) (lf 13577380161132188991536) (lf 131956428636256)) (node (lf 1286173) (lf 12322848423038629232654) (lf 3326211) (lf 1286173)) (node (lf 58827831861259) (lf 1777753) (lf 3359055) (lf 58827831861259))) (node (node (lf 25840603766799) (lf 466997) (lf 196819561496646) (lf 123155503644696)) (node (lf 2080563207) (lf 13490512009) (lf 203416228479026) (lf 2080563207)) (node (lf 10671579279) (lf 62128917192783) (lf 3244315) (lf 10671579279)) (node (lf 7315365933) (lf 12765570287955624935450) (lf 3408225) (lf 7315365933)))) (node (node (node (lf 9799024774) (lf 96768768688270) (lf 68725718605853) (lf 3457393)) (node (lf 113811198697611) (lf 103366643826842) (lf 129758144315562) (lf 102266258800686)) (node (lf 50031738724379) (lf 120410416439435) (lf 68727329366109) (lf 50031738724379)) (node (lf 12081004712) (lf 8855378520966094717072) (lf 3211569) (lf 12081004712))) (node (node (lf 13355901063) (lf 1466419) (lf 139103322218709) (lf 3391869)) (node (lf 14027202705) (lf 1135011022027194524) (lf 132507057873069) (lf 1917034)) (node (lf 120407060603019) (lf 15906480331) (lf 8658067569) (lf 120407060603019)) (node (lf 11342766217) (lf 14832836821) (lf 3178821) (lf 11342766217))) (node (node (lf 11476787339) (lf 16443154611) (lf 53332690051153) (lf 119856431841296)) (node (lf 7748434236364146507923) (lf 113812943986823) (lf 132507057660081) (lf 138554572243056)) (node (lf 12684861595) (lf 113813078204559) (lf 3482023) (lf 12684861595)) (node (lf 129204361732267) (lf 6510288969) (lf 3490127) (lf 129204361732267))) (node (node (lf 43432789794827) (lf 3825541145) (lf 1908841) (lf 102265050841116)) (node (lf 87421443301511) (lf 15638143177) (lf 958517) (lf 87421443301511)) (node (lf 10671595665) (lf 62128917192777) (lf 3473695) (lf 10671595665)) (node (lf 15906218155) (lf 121510733439131) (lf 3359079) (lf 15906218155)))) (node (node (node (lf 2617368583) (lf 26941189365777) (lf 53332555702301) (lf 3424627)) (node (lf 113811198828687) (lf 1548349) (lf 62129722712141) (lf 123156980039726)) (node (lf 50029859659787) (lf 1053955576194228362) (lf 14020102025498287898684) (lf 50029859659787)) (node (lf 385063) (lf 6107586579) (lf 3473719) (lf 385063))) (node (node (lf 110511187370119) (lf 417811) (lf 139103053652125) (lf 3359103)) (node (lf 3422740499) (lf 516127) (lf 139104396091565) (lf 123159127523406)) (node (lf 102815008776331) (lf 1695823) (lf 8657969249) (lf 102815008776331)) (node (lf 15637881001) (lf 1777875) (lf 3342661) (lf 15637881001))) (node (node (lf 13624500363) (lf 16443220149) (lf 12987084341976450662480) (lf 138548129792016)) (node (lf 954862087250813074) (lf 1646665) (lf 132506722107568) (lf 954862087250813074)) (node (lf 8117414155484147122316) (lf 114363102445710) (lf 3211535) (lf 8117414155484147122316)) (node (lf 837765199746654346) (lf 14564368537) (lf 3440987) (lf 837765199746654346))) (node (node (lf 43433863536647) (lf 33539064422427) (lf 860201) (lf 123155772080156)) (node (lf 10671546503) (lf 1663051) (lf 139104664330421) (lf 10671546503)) (node (lf 15100797073) (lf 114912858316945) (lf 3195173) (lf 15100797073)) (node (lf 1433647) (lf 990912328639266970) (lf 3506535) (lf 1433647)))) (node (node (node (lf 4765048839) (lf 62125695639569) (lf 123709890977997) (lf 3408249)) (node (lf 1187857) (lf 68723570860061) (lf 68727060930637) (lf 113262180548666)) (node (lf 85231410240267290920763402) (lf 6241755211) (lf 139104597278908) (lf 85231410240267290920763402)) (node (lf 11275657350) (lf 14698569875) (lf 3391803) (lf 11275657350))) (node (node (lf 1812062219) (lf 1482805) (lf 6510338139) (lf 3473791)) (node (lf 5570453523) (lf 1745097) (lf 1135039063399170220) (lf 123159932829786)) (node (lf 120409073868939) (lf 43435743043599) (lf 3219847) (lf 120409073868939)) (node (lf 58827831877675) (lf 14161600663) (lf 3342663) (lf 58827831877675))) (node (node (lf 17043571204107) (lf 1396149973103820822) (lf 15101272273) (lf 102264782405656)) (node (lf 1677910035) (lf 5436416009) (lf 6644457523) (lf 1677910035)) (node (lf 10551960982613777399822) (lf 62127843434573) (lf 3277079) (lf 10551960982613777399822)) (node (lf 4094009387) (lf 1794139) (lf 3244381) (lf 4094009387))) (node (node (lf 113809185431691) (lf 11584834534455803985946) (lf 59930565173291) (lf 102265185058846)) (node (lf 10330573028832560988168) (lf 58829979639883) (lf 7852597305) (lf 10330573028832560988168)) (node (lf 86871888822416) (lf 132506252353743) (lf 3309867) (lf 86871888822416)) (node (lf 11142112670088899641358) (lf 120410617757850) (lf 3457387) (lf 11142112670088899641358))))) (node (node (node (node (lf 1138823) (lf 96218744414351) (lf 53332555816989) (lf 3342701)) (node (lf 113811198713999) (lf 102816351084699) (lf 130307900137643) (lf 128653464518686)) (node (lf 32437673631771) (lf 129206509478091) (lf 1693423836420833336) (lf 32437673631771)) (node (lf 1417385) (lf 132506252353737) (lf 3440943) (lf 1417385))) (node (node (lf 11208351879) (lf 132503030849681) (lf 139103053766861) (lf 3187075)) (node (lf 9731956873) (lf 139100906021021) (lf 13429788193594314162220) (lf 1687630)) (node (lf 102814874558611) (lf 100344827939109294114947084) (lf 778303) (lf 102814874558611)) (node (lf 7046897705) (lf 6241820693) (lf 3178813) (lf 7046897705))) (node (node (lf 5033517067) (lf 12416622771) (lf 6375989279) (lf 86871082516496)) (node (lf 12013756563) (lf 5302181895) (lf 13577380161132188794928) (lf 138553498501216)) (node (lf 51131384569869) (lf 114912858300615) (lf 3350935) (lf 51131384569869)) (node (lf 10994520702001000833034) (lf 6510288981) (lf 3408207) (lf 10994520702001000833034))) (node (node (lf 43432789811215) (lf 466985) (lf 196819561496614) (lf 128653061865496)) (node (lf 10256524826167014998022) (lf 14564335817) (lf 2007157) (lf 10256524826167014998022)) (node (lf 10671546511) (lf 53331750412305) (lf 3375389) (lf 10671546511)) (node (lf 90673421238059478307651596) (lf 12765561280206010400794) (lf 3440993) (lf 90673421238059478307651596)))) (node (node (node (lf 1105927) (lf 96768768655502) (lf 68725987057749) (lf 3482023)) (node (lf 96217938911367) (lf 103366643761306) (lf 15772237994) (lf 1425454)) (node (lf 32437673615379) (lf 129206509461643) (lf 14020102025498824900700) (lf 32437673615379)) (node (lf 1368103) (lf 8855446076609772716176) (lf 3359031) (lf 1368103))) (node (node (lf 13356032135) (lf 434227) (lf 139103322218701) (lf 3416479)) (node (lf 1204243) (lf 516155) (lf 139104127639757) (lf 1966192)) (node (lf 120409073885339) (lf 14832771277) (lf 8658067553) (lf 120409073885339)) (node (lf 15637749927) (lf 16443449557) (lf 3195205) (lf 15637749927))) (node (node (lf 13624270987) (lf 12685090997) (lf 53332555800657) (lf 123154966773776)) (node (lf 15944596496403) (lf 13490512007) (lf 132506990739664) (lf 15944596496403)) (node (lf 14832345243) (lf 114363102478534) (lf 3514795) (lf 14832345243)) (node (lf 102816082649227) (lf 6510288921) (lf 3162451) (lf 102816082649227))) (node (node (lf 43433863536651) (lf 1531963) (lf 925801) (lf 1277980)) (node (lf 10671562903) (lf 14564270217) (lf 8389566549) (lf 10671562903)) (node (lf 15100797085) (lf 62128917192721) (lf 3490079) (lf 15100797085)) (node (lf 12685025453) (lf 121510733373595) (lf 3408231) (lf 12685025453)))) (node (node (node (lf 4764852231) (lf 62125695688749) (lf 68725987057693) (lf 3506547)) (node (lf 6420178585566483398790) (lf 68723570860085) (lf 62129722712109) (lf 128654538260526)) (node (lf 50031738740763) (lf 1053962173263995018) (lf 139104127525053) (lf 50031738740763)) (node (lf 319495) (lf 1522266157712302098) (lf 3506487) (lf 319495))) (node (node (lf 900812294115631238) (lf 3959840787) (lf 8265136760400524181660) (lf 3383707)) (node (lf 5570224147) (lf 4228243487) (lf 1135039063399416012) (lf 128656685744206)) (node (lf 120407194820747) (lf 44535523139599) (lf 3162371) (lf 120407194820747)) (node (lf 15637749897) (lf 1777863) (lf 3162439) (lf 15637749897))) (node (node (lf 24740957921293) (lf 16443154581) (lf 12987084341976316444752) (lf 85772107743256)) (node (lf 954862087519273109) (lf 5973286983) (lf 7852548179) (lf 954862087519273109)) (node (lf 1302559) (lf 113813011087502) (lf 3244303) (lf 1302559)) (node (lf 1053937981860438154) (lf 15101272265) (lf 3473755) (lf 1053937981860438154))) (node (node (lf 43433863667727) (lf 32439015923739) (lf 132506789159081) (lf 128653330300956)) (node (lf 13745439023113) (lf 50033081294923) (lf 16913440948) (lf 13745439023113)) (node (lf 15100780697) (lf 123709085573321) (lf 3309861) (lf 15100780697)) (node (lf 26941189349391) (lf 120960977617050) (lf 3359083) (lf 26941189349391)))) (node (node (node (lf 9597689991) (lf 11216124826914795126824) (lf 139103322218715) (lf 3424633)) (node (lf 26939175854093) (lf 11658900734477227950124) (lf 68727060930605) (lf 119859250413626)) (node (lf 85232590957988797898440714) (lf 7315497035) (lf 139104060407996) (lf 85232590957988797898440714)) (node (lf 11678310534) (lf 119860996235410) (lf 3440955) (lf 11678310534))) (node (node (lf 2885804043) (lf 4094074931) (lf 6510338127) (lf 3506559)) (node (lf 12013707411) (lf 1745101) (lf 1974385) (lf 128657491050586)) (node (lf 6862900449933387776138) (lf 12322848423588720623686) (lf 3227907) (lf 6862900449933387776138)) (node (lf 32438747488267) (lf 1728663) (lf 3162443) (lf 32438747488267))) (node (node (lf 25839664226315) (lf 1396149973103722518) (lf 123709823844560) (lf 1245208)) (node (lf 2080579607) (lf 14027399367) (lf 203417436569682) (lf 2080579607)) (node (lf 10551960982613777367054) (lf 44535523155985) (lf 3293463) (lf 10551960982613777367054)) (node (lf 3020251149) (lf 50033349713947) (lf 3293533) (lf 3020251149))) (node (node (lf 87420906365063) (lf 11584834533905444192282) (lf 59930564976683) (lf 1294366)) (node (lf 7969822186296669536392) (lf 50033081278475) (lf 7852466233) (lf 7969822186296669536392)) (node (lf 123155906789528) (lf 123709085573265) (lf 3326251) (lf 123155906789528)) (node (lf 11142112669538808283150) (lf 1810525) (lf 3506539) (lf 11142112669538808283150))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b3e325821b0d1d 0xd4a368c2e70581 0x1322369c35705be 0x18842c346d58d9e) (w 0x1b66060828c8daf 0x182a36dc6210c3d 0xb0236ec61f0c42 0x18dc2c143db87b6)) (q (w 0x187c31085e68dbf 0x140a371c4550dc3 0x18fc29446e588de 0x1ba62b7854f0dcf) (w 0x18d429446eb82be 0x1bbe30d86ed8aa6 0x18d2378c6370c35 0x1bce29485e30c6e))) (q (q (w 0x18dc2cd46f588aa 0x15da37cc5e30def 0xae40c285b30bc2 0x1bf637785068df7) (w 0x11ac37fc54d0be5 0x1b9637786e48e03 0xfca378c6f10b1d 0xca436847038616)) (q (w 0x1c1e31b86088e0b 0xdec16047098c6a 0x1b84283437586ea 0x15c62a8857086f7) (w 0x14a4320811702ba 0x16c430c86028dc3 0x842252c2b9094a 0x6540fd470b83a2)))) (q (q (q (w 0x1c3e0dc828e8e1b 0x19f236fc6df0c11 0x1152388c67b03a2 0xad433f471386de) (w 0x1c5e08b815c8e2b 0x1a0a36ac46f0da9 0x1a1238cc43d0882 0x1c6638c86bd088a)) (q (w 0x14ac27982970a21 0xb4c1b982c0852f 0x37c0af44f385be 0x7b428d471b856a) (w 0x5dc355471d83d6 0x1aac20f86b08e3f 0x12a426747218d52 0x1c9625484888e47))) (q (q (w 0x1c9e35882a70d35 0x1796316862f0bc9 0x172a394c5530c55 0x17a42e6472b8c1e) (w 0x1cb62a585928b9b 0x4a6094812d0019 0x178c2e8c6370ba1 0x1cc6317859c8e5f)) (q (w 0x49e093812b0019 0x4ae20e83770581 0x14a2399c39d0019 0x10b4160463b8c76) (w 0xf541ed4735885e 0x1a4c04a86b287b7 0x3404586b28d27 0x3404586b48e6f))))) (q (q (q (q (w 0x1cee045800c8e73 0x1cf635a80950d29 0xd5a399c73307f9 0xdc4160473f8782) (w 0x323a1c6a70e83 0x1d1e0998745826e 0x1d26363843d0d81 0x1d2e28386f104bd)) (q (w 0x14a42c4860f0c79 0x162a3a6c1fd0b13 0x109c160458b8aa2 0x1d46317862c8e9f) (w 0x5a22a7c54f0add 0x106c1604753812a 0x1d5e04a820c8eab 0x15e23acc5ad0571))) (q (q (w 0xfe22a3c1850a8e 0x1bcc2294579861a 0x1d760e7800c8eb7 0x1d7e04580890d21) (w 0x1d8609a81310019 0x1d8e09a808902d1 0x1a3a39dc73b0d4d 0x1a9c04a87658566)) (q (w 0x1da60e8848c8ecf 0x115a3b5c30d0019 0x186c283437b86f6 0x1dbe20f83f68edb) (w 0x178c3b8c6370b89 0x1dd631785d28ee7 0x1dde39a82cb06a9 0x1aaa3bcc72b0ad9)))) (q (q (q (w 0x1b5c2c9477b8a66 0xd3c02780968daf 0x18842e4477d86aa 0x1e0623784688eff) (w 0x1b0a3c1c4610d0d 0x1e163c1844108c2 0x19ac345841708ad 0x73c10647878d0a)) (q (w 0x13cc26a4789811a 0x1344174847889e7 0x17a431f478b89a6 0xbb426a456f8ade) (w 0x1534306463f85ce 0x1b1c20686bc8c1b 0xafc1c7478d8cea 0x18dc2fb478f857a))) (q (q (w 0x14223c9c61b0f23 0xf0a36ec4c30dba 0x1e5e16187958722 0xa2c14780c70475) (w 0x1e6e31086148f33 0x8cc13d84e10b3e 0x7b425d479d853a 0x135426882090662)) (q (w 0x63c0ca86c50d2a 0x141412d846d08de 0x154c2a4861b0b22 0x148c27086110c26) (w 0x13a436184610a4e 0xca418b479f8d8e 0x1e8e1aa87a186ae 0x1412383c7070bed)))))) (q (q (q (q (q (w 0x124c23784830f26 0x18dc30847938a46 0x1e9e24884d08f4b 0x135426883310975) (w 0x1eae23c84d48f53 0x1e2c25d82bb0662 0x1ebe16883548f5b 0xff43d8c32b0629)) (q (w 0x1ed604a87b387ee 0xd5a3dbc1f50d26 0x1eee1fe87b98776 0x110421f87190d02) (w 0x1efe16880308f7b 0x323e0c43d0d51 0x1aac21f86a70122 0x54e0a982ac8f87))) (q (q (w 0xf0a3e2c43f0d4d 0xc141a687c787b6 0x1f261ce80eb07fa 0x1f2e249846f0985) (w 0xde42a986890c12 0xe6426f82c10c22 0xd541e183590722 0x13a429182d101e2)) (q (w 0x4bc14947cd87b6 0x6e411682330cfa 0x17dc308848509c2 0xf3c283861b0aa6) (w 0xbd418287cd0cb2 0x1a0429182d106ae 0x1f3e22084e9087e 0x12043c8c7910c55)))) (q (q (q (w 0xde434484930a1e 0x109416082cb06aa 0x341ce83f707fe 0x1ef417a830d060a) (w 0x1c6429187cf0252 0x1104274843f0d02 0x8cc149867c8f9f 0x121427081b9045a)) (q (w 0x186c2a985f70c22 0x1f2432c83cf0a0e 0x148c17a830d001a 0x1f46220843f0d02) (w 0xb041bc87cb0d11 0x1f2e291832f06b2 0x18243e583bb0ef9 0x184403e808d0aa6))) (q (q (w 0xe741cc84df001a 0x1f441fe83f90722 0x13a421f86810252 0x1e94304477d8882) (w 0xe441cc87cb09be 0x13a41fe83f9069e 0x124426986888f97 0x7f424082130436)) (q (w 0x1f4e29385830bee 0xf0c17983990581 0x141c28283c508da 0xd243e985530c36) (w 0x16c29182f5060a 0x1f5631785908fa7 0x138412d87d78c26 0x4bc33e87d98466))))) (q (q (q (q (w 0x191c0ca87d30f96 0x20400f80250cf6 0x1f3c3be82d10126 0x10fc34087190a4e) (w 0xa2a00fc44109d2 0x96c14a81b9045a 0x16142c8851303fe 0x184c2a985490c56)) (q (w 0x1df629385230c22 0xfcc1d6832f0875 0x1df426f83910786 0xb44012813f069e) (w 0x1c6402580970012 0xff209fc19500b6 0x18423bec7cb0776 0xa7427085130e52))) (q (q (w 0x19ea394c5230466 0x340498081027e 0x1ca433e813b0096 0x4fe38c868b0cd6) (w 0x343e5c2d106ad 0x4ec09f813d0f9f 0x1ca433e87190efa 0x4fe34584e90cd6)) (q (w 0x19641ac83cf06f5 0x148c16887cd06aa 0x1104274843f0d02 0x4ec3e8437b882e) (w 0xeb41e147cd8012 0xfdc182834d0876 0x3cc099839d07fa 0x144c2a586308877)))) (q (q (q (w 0x1343d847d18c3e 0x4e414983fd07ee 0x8b411983910d3a 0x323d8c4e109be) (w 0xc343e9c0f501e6 0x1b723edc3fd02d2 0x1b76291849308de 0x1f76123824f0519)) (q (w 0x1f7e28787510c39 0x1f6e0b483bf0fb5 0x7040ff86d704b5 0x75a36bc5270466) (w 0xa3414987e183d6 0x22c04887610fc7 0xa4c02687e08fcb 0x110c35e47e1851a))) (q (q (w 0x189c29b47e78d6a 0x61400285730fd3 0x6ee0dd81c30fd7 0xf24275c4eb0a0d) (w 0x70c24282fb0572 0x14ec2ae800501ce 0x14e429e85410b5a 0xb242db85b90b76)) (q (w 0x119c23582d90036 0x17e42c985f104be 0x154c2a4854b0c36 0x148c2c185850b0e) (w 0x1184220843f0a4e 0x19f404286488387 0x1fc32642d98d3a 0x3203fc1390ec2))))))) (q (q (q (q (q (q (w 0x1a04323813b0102 0xa4c025807f0e32 0x110421f843d05b2 0x25c00781ba80ff) (w 0xa4c025816503ea 0x86434d81b9045a 0x7f40dc807f013a 0x8d411781c303fe)) (q (w 0x8b402d85270dae 0x1f94351407f8d56 0x110411986b70d0e 0x7d403f86c3087e) (w 0xf3c283407f845a 0x7f4109879e813b 0x96c2c9854b0b0e 0x70e293805b00fe))) (q (q (w 0x14e42b984ed0309 0xe940d283970b9e 0x118427284e108ce 0xa3c124823b015e) (w 0x69604887610526 0x1acc27484610f61 0x152430981a50d76 0x16542a685f30b22)) (q (w 0x10f40fe81db0372 0x161c0ff81c3087e 0x1fc12d85930a96 0x70434d805b0a4e) (w 0x152c2c381ff0d5a 0x149c03f825b0b26 0x13a427041a580b6 0x11040d2868b0f06)))) (q (q (q (w 0x16442a486130386 0x1fe293807f04b6 0x1ca409f87cd0d35 0x13a4006866b082e) (w 0x19ec049808d003e 0x1104340868b0d0e 0xa3209fc719087e 0x18ac0618513052a)) (q (w 0x163c1e285530786 0xd3406f825f0e96 0xfdc1fe866507fe 0x149c291813b0f92) (w 0xe7422386b509d2 0x70e3178612834b 0x340d287d90d41 0x13a435a8093011a))) (q (q (w 0x1b1c34a8685088e 0x149c38c8785027e 0xe743d941a580fe 0x1af4006813305f7) (w 0xcd42218089011e 0x1eda1cbc73d0d2a 0x23c0068133073a 0xf263af86930d22)) (q (w 0x8b428386f104b5 0x54432d80cd079e 0xe7421d87c907ee 0x34274813301e6) (w 0xf2404a80910d32 0x10f421f86930ebe 0x148c03f81a5072e 0x1e9430d407f8a4e))))) (q (q (q (q (w 0xf3c116850709c2 0xfdc0a8865b019a 0x3cc1ce843b0f92 0x3423084e90266) (w 0x25404886970d32 0x10fc349875f0792 0x5462918397087a 0x149c27087d704b9)) (q (w 0x12ec26986c4834b 0x6e410181eb0f26 0x8cc350828d0526 0xd2406f81a5045a) (w 0x1f241fe8665060a 0xe7436384e90d86 0x1ad40468093001a 0x4fc34a8685088e))) (q (q (w 0x6540a887190f0a 0x1e7435041a580fe 0x404094813b0cea 0x24c046800d034a) (w 0x1a1422384e90d6a 0x1e1409f86c70d2a 0x1fc0ca81510e32 0xf24340407f8a4e)) (q (w 0x11040b2867e827f 0x1f2432f41518d56 0x69639d86a70d52 0x19643be87c90ed5) (w 0xf260d287190d02 0x1a9a21dc4410cfd 0x5441e4843b0122 0x1aac220843f087a)))) (q (q (q (w 0x1ac4230807f04d2 0x54627486b080ff 0x1ab21e4c4e90d15 0x14dc002407f80fe) (w 0x1cc42f745418a72 0x16de01683548abb 0x5242b980cf0a81 0x86404f805f030a)) (q (w 0x149c0fd81ff042a 0x27e27484e280bf 0x84410781e903b1 0x197c13486dc8433) (w 0x16ee35686b10d5e 0x66c3df82eb0071 0xf0c1e285ba8337 0x60c1f883590702))) (q (q (w 0x3d4168835706aa 0x4dc0998125001a 0x16ee03f87db00fe 0xd5c18283f10f8d) (w 0x4dc099800d05a2 0x1fc2dd80ef02d2 0x1aec21f86c68b77 0x191e09c83f68b9f)) (q (w 0xff2326c7c50d55 0x16ec326465b80aa 0x10f421f86b28b77 0x92411d46658fce) (w 0x1a663e086aa8d2b 0xb443d145bb8b76 0x144c3c884848d67 0xa3414982950372)))))) (q (q (q (q (q (w 0xa5438746bd8a46 0x18ac2fd8513090a 0x184430a85530a96 0xbd435e822d09c2) (w 0x148c1fb83fd07fe 0x1b760ca825e8d7b 0x115a378c30506ad 0x19ac2a584170bce)) (q (w 0x9a4283801f0c3e 0xc141ac83db0cb2 0xf141db835706aa 0x10fc34087190a46) (w 0x144a00fc44109d2 0xa2c3358295082e 0x8cc33e86bd025e 0x179e2208523045a))) (q (q (w 0x63c0ca82110cf5 0x36416183c28cf7 0x16442f7826108d6 0x138430985490cf6) (w 0x110427485270bce 0x4ec14e867c8bcf 0x4a400685130cd6 0xfcc168805107fe)) (q (w 0x121417a83570f7a 0x17ec31885e70372 0x10fc34087190a46 0x179e00f844109d2) (w 0x3c41bd82690cb1 0xb441ab83c3060a 0x4bc09e800d0cd6 0x8cc33e86bd0276)))) (q (q (q (w 0x179c2a5861509c2 0x13a421f86810e32 0x1a2200fc01f0882 0x17ec1bc84810926) (w 0xbd4182854b0582 0x137c1ab83550c2a 0x7c1c883bb0732 0x1a04345868709d2)) (q (w 0x1e14355843f0882 0x7e03f85bb0e32 0x4bc094809303a9 0x113422583f90f0e) (w 0x178c315850f07fe 0x124434584e90a46 0x123c026848903da 0x10fc34087190616))) (q (q (w 0xb0203fc01f0882 0xd3c25e837b86f2 0xfe41dd83990666 0x304006444b87fa) (w 0x8cc13f444d804a 0x6540ff45bb8a4e 0x166c2dd87110bcf 0x16c03f85530b06)) (q (w 0x112c08081b90a4e 0xc2c244848f03da 0x110421f8681003e 0x15442d2407f8e32) (w 0x19f431985bb0aa3 0x341ff813b0a1e 0xd5c1dd82d107e6 0x112c080807f00a2))))) (q (q (q (q (w 0x13a424881ed0372 0x1a2c1858489091e 0x7c29187190d02 0x144a03fc441087e) (w 0x105c14e844b89d2 0x343e585cf0ce2 0x10fc2918133024a 0xa7433945a580fe)) (q (w 0x124400685110242 0xd5c24482d109d2 0x148c2d287490cca 0x169603f843d003e) (w 0x148c20b829d0a25 0x198c13485068bdf 0xb441e1816b078a 0x19cc090800d01ea))) (q (q (w 0x13a427183910bde 0x10f429187490cca 0x18ac30d823300fe 0x152c30a859b0aa6) (w 0x13a42f741218b3e 0xc2c09285cf0ce2 0x7c02885a50242 0x154c315807f087e)) (q (w 0x1f6c33841218b36 0x10fc3ed86a68b4b 0x9a433145ef80fe 0x36412e85ef01de) (w 0x10f4293812102d2 0x15242c8823300fe 0x179c34941218b3a 0x6922f7c05b0a4e)))) (q (q (q (w 0x1a4413481a5811e 0x138c1c883fd0616 0x10fc21e801f02a2 0x694348463180fe) (w 0x69603f843f087a 0x196618580910e65 0x173c0d284e90139 0x7c29186310cb2)) (q (w 0x166c2a9861b0466 0x1342cf854b0c2a 0x15242c281210bde 0x10f421f81b90b3a) (w 0x24434841a580fe 0x694099800d011e 0x161409085ef009a 0x10fc0dc859d0a92))) (q (q (w 0x149c2f3807f087a 0x16742a485850372 0x272090c12100b6 0x1964353409d84d2) (w 0x1fc21f801f009a 0xefc32d800c834b 0x6940b480f501e6 0x10f435481a580fe)) (q (w 0x6e409085bb0202 0xc2c04887ca8243 0x144099869d001a 0x10fc00f81a50272) (w 0x1fe3e0812100fe 0x123c090c30b0f89 0x18aa00fc01f00fe 0x1f0203fc27b0dee)))))))) (q (q (q (q (q (q (q (w 0x123a00fc6ab003e 0x144a0d2c05100a6 0x96a03fc29d00fe 0x149c291850508c6) (w 0x17be18583568b9f 0x18c6026804f091d 0x132232dc6df03f9 0x1422331c36f0436)) (q (w 0x12a4245467b88de 0x1a6409086aa8dbf 0x63c0dc82108243 0x163c2cd825b04fe) (w 0x74410646f78a4e 0x6ac0d887be8e1f 0x139c14a851c8e23 0x186c2ce809d04f6))) (q (q (w 0x163c2c885530a92 0xe238cc5270a46 0xedc01882ef0362 0x1cce25485188363) (w 0x19663ed808b0cb1 0x1cf609981650f9d 0x1cf221dc43b0d55 0x10fc3538659026e)) (q (w 0x1a6421d81210d56 0x1966211874e8243 0x1d1c1fe473d87e6 0x1d2e1dd82cf0e93) (w 0x1d3e1f683bf02d1 0x4ec3b5c39d07f9 0x179e29385e68efb 0x1e160c584f90e39)))) (q (q (q (w 0xfda3c3c3af09f1 0xf0a094c42b0252 0x1b5a3c8c3db01d6 0x93428e4793832a) (w 0xa3c151823a8f3b 0x139c28e479f8fc2 0x4ec1fb47a587fe 0x1ede168800c8f63)) (q (w 0xd5c1f982cb0cb1 0x1f1e30785fc8f7b 0x7042dd84850b42 0x7b40f8820c8f9b) (w 0x7ac0f7820c8f9f 0x1f663e7851f0faf 0x6743f2c1ab0419 0x6ac015819c8fcf))) (q (q (w 0x1ef23f6c20d0422 0x1fbe1ab87bd8776 0x1fc610c80510421 0x1ef600f87bd0d31) (w 0x108c213874b0581 0x7c3de866507e6 0x13e23dec3bb0876 0x1fce28f851904aa)) (q (w 0xfbc15f87f5865a 0x48400f8665062a 0xcac3fa47f780a6 0x48400f8317057e) (w 0x15762ae85ba8feb 0x1fd409987b70fed 0xf040b487bd00a6 0x8cc13d47b78876))))) (q (q (q (q (w 0x8342a6868d0b42 0x12040ec84cd0bfa 0xa5424881f30972 0x1c141d7851d0a32) (w 0x48429380f50786 0x7c21d81390202 0xfc43fb8355060a 0xbd402987f507de)) (q (w 0x1fd4099800d0f6e 0x17a2d0c43b00a6 0x96c27680b50376 0x16142c8850704be) (w 0x15240d085670c36 0x17e4324819b0aa6 0x12e424083810bee 0x9a414a849103e6))) (q (q (w 0xebc32e851d0a32 0xf0c1e283db0e0a 0x19b400687d3001e 0x16840fa81950f9a) (w 0x40409085270a46 0x10ec09281330272 0x1fdc1aa8305003e 0x14c3fa83ef07e2)) (q (w 0x1a5a02fc7b705ea 0x7642668195041a 0x1c640f984b904b6 0x199c28e851904d2) (w 0xf0c1ed8705075e 0x66e35187d30466 0x404090852700be 0xc1400f843b0272)))) (q (q (q (w 0xfc435587f706aa 0x1edc02987f507de 0x484293819b08c2 0x7c21d81390202) (w 0x1aac3fb8355060a 0x14c3fa83ef07e2 0x440dd405f8f6e 0x11ac12280cf0352)) (q (w 0x3f404e8509090a 0x186c2fc85f301f6 0x154c2a4854d0ac2 0x97c2c785910b2a) (w 0x11841e78269032a 0x169435b86610d22 0x10fc3e087db0252 0x48400f85270a46))) (q (q (w 0x3bc1df80d905ea 0x3cc00680550fda 0x10ec02f816901ea 0x18bc2fc40118d56) (w 0x5a41df83fc80bf 0x441ab87c4813b 0xd52008c6ab0f6e 0x93411d40cf86f2)) (q (w 0x6a626684b88337 0x120430a86210bf5 0x154413c424589be 0x1f2404281828ac3) (w 0x60c3e487c08b43 0x169621d8011010a 0x32c2d287b30cc9 0x7c3f1828f054e)))))) (q (q (q (q (q (w 0x169600581f50242 0x1964352863f0785 0xff41fb821b069a 0x1a7c34e82d9073a) (w 0x440ab801f0b4a 0x10f4109843b01e6 0x1d8434f42d9887e 0x10ec21e82d90266)) (q (w 0x6540fe86ab0012 0xb66008805b0a4e 0x1e7c34e843f0d41 0x7c006804b0116) (w 0x17de008843b0242 0x24439c843d0e6d 0x1a722fec665066a 0x1a842fb843f0122))) (q (q (w 0x1e7a2fbc0110876 0x7c2fe85f70272 0x17de008843b0242 0xfdc19585a10629) (w 0x2c008812107fa 0xa9c34c85a18876 0x7c3f0828f0196 0x7d42fb80110242)) (q (w 0x185624884808bfb 0xd2435282f5099e 0x11b4237839d07fa 0x1184233869f0d3a) (w 0x1a840ca843d087e 0x15242fc80110bfa 0x161c2a585f10b0a 0xb660fa85f705b2)))) (q (q (q (w 0x4c434f843d0d41 0x17dc16c81318266 0x6e40fa843b0382 0x84c26a86c88bef) (w 0x161c22b81fd06de 0x164c2a9854b0bc6 0xf0c12d82ed0b1e 0x196413483cf0466)) (q (w 0x1a8c1a4834d07fe 0x16941fe83f70cce 0x1944099839d0f92 0x24404287d3001a) (w 0x65435f86b70116 0x17dc361843d087e 0x7c29385230372 0x4402d843b0242))) (q (q (w 0x2409485a088af 0x168634c839d003e 0x16142a4859d0b75 0x16c2d081010bce) (w 0x1a8a22bc4570022 0x4c409082d90bfa 0x147a098c43b08ae 0x7b43c282d98762)) (q (w 0x4c40eb81eb0e3a 0x7d4090801f0016 0x10ec3e180108263 0x10ec045864c83af) (w 0x4c609881d70022 0xe743e481290305 0x244042800d0266 0x10fc09f86930ebe))))) (q (q (q (q (w 0x7c0988397087a 0x4421d81570242 0x7e31385be8023 0x117a090c41b0255) (w 0x84c107412986fa 0x4c618583fc8257 0x11b409fc4d50d5d 0x25434741d78436)) (q (w 0x10ee291867a872f 0x1bdc30586cf0989 0x186c30f85530a96 0x147c27384910a0a) (w 0x1dda22bc5230a3a 0x1ac4237845708b6 0x1a9c13d8295053a 0x442938443021a))) (q (q (w 0x13843ef85ce88af 0x122c27482690922 0xe7432f83f707fe 0x110c35586a902e6) (w 0x224353800d087e 0x148c04a808f02ca 0x96a2d0c6110b1e 0x1d122d2c52704d2)) (q (w 0x16fe1f983f90192 0x5a22e7c4cf0d5d 0x322fbc0910056 0x5a22fec0530192) (w 0x19fc354864987e2 0x11aa326c4470886 0x17e42f884850676 0x16142c385490a96)))) (q (q (q (w 0x149c23081c103fe 0x1b3c32d86d48677 0x17e631085f088d7 0x188635383770e85) (w 0xb2c160841d07f1 0xd4a32dc34f0732 0x188432d865d8096 0x1a9c1ce8399001a)) (q (w 0x199620e82c08cb7 0xfca333c41b07e5 0xa74337466d883a 0x3cc39d873e8cf7) (w 0x6e42ae468d866a 0x1d8410684690d36 0x5a40d5846f0202 0xb0c1a5819f033a))) (q (q (w 0x1abc346818f0786 0x111433f83d306fa 0xcd431086670d52 0xac01783c28abb) (w 0xcd431083d30aba 0x2541a9455d8022 0x199c33682c08d1b 0x19fc16584450d52)) (q (w 0x440cf868d069e 0xbc1a846678aba 0x15743338351804e 0xf0c22c83f28abb) (w 0x1aa43a4802b005e 0x10fc221867f0d56 0x15762ae86a7088e 0x1884333c2cb069d))))))) (q (q (q (q (q (q (w 0x24439d466d8d4e 0xbc1ab46918d4e 0x19fc34887b88d27 0x1aa422184450d4e) (w 0x1a5e2ae83990736 0x1aa434684450cfd 0x18841a8865b033e 0xd4634b855d0d4e)) (q (w 0x340cf80890e9d 0xe74223867f0b7e 0x15741a884430d52 0x139c28e86b08cb7) (w 0x9ec2718295053a 0x16442a4859d0c26 0x19bc32f82330b4a 0x4e409281730d36))) (q (q (w 0x9c04e874f0202 0x110c33f86a90cb6 0x63c2938351088e 0x276008855d0722) (w 0x8cc2cf872d0b49 0x1aac0b9865f0b76 0x4cc34d86a9087a 0x1f4c0b481010ec2)) (q (w 0x8340dc8055001a 0x117a1a8c09d031e 0xc1416083d30836 0x111435586a90abb) (w 0x6ac1a8867f0882 0xd1c165819f033a 0x5a21a8c02f013a 0x67a2cfc02f0e8e)))) (q (q (q (w 0x1f4c309c0550fce 0x110c33f86a90b3e 0x2741a886a7088e 0x12f42454351805e) (w 0xc541fb84f3083e 0xb8c1038205030e 0x67c0ce82bb057a 0x341ce834d05a6)) (q (w 0x1aa4099802f009e 0x10fc221867f0d56 0x13c353800d088e 0x2740178351069a) (w 0xe240798098840f 0xf5c17983c30692 0x13c00682070022 0x6740d681af013a))) (q (q (w 0x111404a867e835b 0x6b41ce86a90626 0x274027800d0576 0xd242ae41ad833e) (w 0x111c35586a90d4e 0xbce04e8441088a 0x4cc1e1845907ed 0x110c35586a9073a)) (q (w 0x1f4c04a86a7087e 0x67c0d682f30cfe 0x81c04e804f001a 0x6b60998168833f) (w 0x18841cd83d30785 0x10f435386ab06aa 0x1f4c0d686a90886 0xbce006819f040e))))) (q (q (q (q (w 0x106c1e180c107ed 0xe741aa862107a6 0x111c35586a90d4e 0xbcc33f8441088a) (w 0x184c006819f040e 0x8aa0cfc19f013a 0x136428242f38316 0x17b430f85a508ce)) (q (w 0x182c2a9854b0b1e 0x63c29183518c12 0x84c387438984d2 0x50c1c486d50992) (w 0x5a40b9816f0cbe 0xc5c23784450cfe 0x1abc1e183990d52 0x18841be837f07a6))) (q (q (w 0x2400382070a46 0xcd40cf802b004e 0x4404e832906b2 0x119c23e84c48287) (w 0x50c1aa438983f6 0x50e0cf8027040e 0x142421d846d0b9d 0x163c19685530c36)) (q (w 0xf5c22e85a50582 0x9a411983c507a6 0xfc432f869b0786 0x1aa40b481730272) (w 0x10fc221867f0d56 0xac0a186a7088e 0x274103819f004e 0x1ab204ec523031e)))) (q (q (q (w 0x1a9c0ca80690676 0xb041aa868f0612 0xbbc1e9845d041e 0x27401883c30362) (w 0x5d4325874702e6 0x5a409c869b0022 0x67e108868e8287 0x16ec1a081b900d2)) (q (w 0x15242a5859d0b92 0x81e04e85910b26 0xa6405280f70291 0x14e42b9818500ae) (w 0xd0403080050a6e 0x167411e85490b8e 0x15642b385bb031a 0x6e40e68213044a))) (q (q (w 0x1bdc108820f0aa6 0x64c0ca80dd0d1e 0xc5410385a504ba 0x117c1ac8329071a) (w 0xb4416783b70d4e 0x9a411981430586 0x19bc32f800f0d36 0x1d1c1f781390c96)) (q (w 0x5bc0b9810100a6 0x274293816902ea 0x117a052c01105ea 0xedc1a382cb0eaa) (w 0xf4c31040f7860a 0x1a9c07b83c306aa 0x44052867f088e 0xf0c22e8354814b)))))) (q (q (q (q (q (w 0x1ac4274807e81ef 0x1a6c1ff87350466 0xd1c165876108be 0x19bc07b82d1076e) (w 0x19fc0b4810102de 0x1aa422184450d4e 0x442938523014a 0x1b540ca835080ff)) (q (w 0xe4388820f0d1e 0x17f432f87bf04d2 0x111433f816902e6 0xe6435786a908de) (w 0xddc310837d06fe 0x148c353835506b2 0x1fc1dd8011013a 0x11e201cc07f0c9a))) (q (q (w 0x1fe26784d30366 0x29635384430d51 0x3de1e983d70581 0x1db20a1c2e10581) (w 0x163c358855309d2 0x8b43c385a50a32 0x1b5c34d87e30472 0x1a3c2918269032a)) (q (w 0x5cc32f83c50d5a 0xcb4183845f02ca 0xd24027805b0656 0x19fc04a83350d22) (w 0x1282103c039088a 0x79c051846f0646 0xb2402b821508d2 0x15cc30085b9030a)))) (q (q (q (w 0x14dc29d85390a7a 0x42c11780e1000a 0x17c41f385a504be 0x15642c085d30b26) (w 0x161c2a985490a96 0x179c0d085830b0a 0xa5415181b9031a 0x149c1468293054a)) (q (w 0x15e134850b032a 0xf9c2d287d50ba5 0x15c34d810d0466 0x19bc21c865f05aa) (w 0x32c0b781730582 0xffc1d483910bfa 0x65407b845f0786 0x2bc103831708f6))) (q (q (w 0x244348868f0c96 0x111433f8095010a 0x13c02d82f50d52 0xe41a4834d066a) (w 0x28e07b83c280af 0x15c18280e187d6 0x117a085c039069a 0x15c182810b01ee)) (q (w 0x1a4202bc0390692 0x1104354867f073a 0x15c008410b887a 0x68624885ce80af) (w 0x18b41a0850f06d2 0x18742a985490b8a 0x1a6a0f3c5230c36 0x168411682330526))))) (q (q (q (q (w 0x121c287862b0aa6 0x11bc35784cf0922 0x13a413481e70a0a 0xc5432f864b0136) (w 0x5cc0ba83ff0e42 0xfdc15d82df05c6 0xeec014874705a6 0x16c17a85230586)) (q (w 0x111c33f8039009e 0x110c354843f0d56 0x38204dc0570d4e 0x5941fb40e18656) (w 0x11ac35741e781c2 0xb043478387032a 0xd6419480ab011e 0xe641ce845f001a))) (q (q (w 0x26c07081e7076a 0x110c33f86ab0d52 0x15c3538447087e 0x148c01c805b009e) (w 0x59401840398a4e 0xbac223867f0b7e 0xb0422f83f90cda 0x15e01c809d01ee)) (q (w 0x9a434780690f25 0x4e432f869b0432 0x1ab40b28173026e 0x111c244864b0cfe) (w 0xfe43108331070a 0xe6404e83b508be 0xfcc01c839900ae 0xd3a02bc0110072)))) (q (q (q (w 0xd5c348839b0c42 0x1a9c01c843d0d56 0x1aa4222867f0886 0xdc41a7409b80ae) (w 0x1a9c355809b0146 0x15c3548443087a 0xea405140578072 0x15c008832f0c42)) (q (w 0x26e01c86a7069e 0x143c236846f0341 0x148c30d862b0a0a 0x7442f3868e8157) (w 0x1ab434d848f0372 0x137c27184610466 0x2ac2a985830c22 0x5cc274865f04d2))) (q (q (w 0xe443a7805b08b6 0x1aa4390841d0146 0x10fc221867f0d56 0xffc01c809b088e) (w 0x106c332405780ae 0x11a410981d68137 0x149c2c185ed03fa 0x1aa43a5809a8147)) (q (w 0xe422384430cfe 0x9a405540e180ae 0x5cc051865f0aa6 0x1cd4358819509d2) (w 0x192c1ff82c30596 0x16c34680850d1e 0xe407086a706a6 0x26c35440a380ae))))))))) (q (q (q (q (q (q (q (q (w 0x28c33f84450596 0x28e02b80e10d4e 0x15c05183b708bd 0xe41dd83f28147) (w 0x4ac26440ab80ae 0x166c2a986090daa 0x197c119826908ae 0x5cc237869b0cde)) (q (w 0x5a4357876102de 0xd2c1bf837d05a2 0x110c22286a70cfe 0x27429180ab0d52) (w 0x116c051835900ae 0x42c1fe40a38146 0x19fc168874702d2 0x10f435480390882))) (q (q (w 0x15c355843f0d4e 0x8b414940398146 0x28e23086ac80af 0x18242c385f30711) (w 0x16542a9854b0a9a 0x11bc12f858f0b26 0x654293852304d2 0xc3c3e940ab8436)) (q (w 0x6e4032848f0cfe 0x154c2c181fb03fa 0x1abc10d86d50c12 0x148c1bf837d0c96) (w 0x7d400880390a4e 0xff2070c359032a 0x1f4c07a87470622 0x111c221867f0d52)))) (q (q (q (w 0x1aa2085c039077e 0x59c185867f088a 0x1a9c0708355069e 0x38601c83c10216) (w 0x1af433787290d35 0x1c8421083ef09d2 0x112401c83bf07fe 0x42e35484610022)) (q (w 0x3405580f10cbd 0xdf4060864b0d5e 0x42c22f83f706fe 0xefc00880d9061a) (w 0x38435680390772 0x116c1a7412b8d52 0x44354812b07e6 0x4ae01c83bf0782))) (q (q (w 0xdf432580ab0d5d 0x22c32f835506fe 0x111433f87d301de 0xf0400880d90256) (w 0x2ae07086ad0072 0x1d1c1fb810b07f9 0x110c33f86a901ea 0x1ab405586a7088e)) (q (w 0x2ae01c83bf01c2 0x1441ab83fd0149 0x1f4c04487ed00aa 0x1a3c01c83bf0782) (w 0x23422640a58156 0x5f2070c35707fa 0x1fc4006812f01e2 0xfdc1bf83490182))))) (q (q (q (q (w 0xc34356810b08be 0x1aa435380e10616 0x29433f8445088e 0xefc1dc80ab0d1e) (w 0xe404e80110782 0x14740f984b88023 0xddc3a040398a32 0x29604a8356813b)) (q (w 0xae400287e90b59 0x3861c382c08157 0xd3a085c3af0a31 0x107c28e412b8616) (w 0x686317856a82cf 0x11420ebc4e90df9 0x1dd431c41e78de6 0x85629483e1040f))) (q (q (w 0xbae17b82ff0155 0xfdc1f980530629 0xbde12684f885df 0x139217fc3330975) (w 0x120213bc48504ee 0xac40ad43098926 0x6842e9430f822e 0x3861c180e08343)) (q (w 0xcee17e810907c9 0x135426781f105fd 0x93412a828a8683 0xac4083815a849b) (w 0xf3c371850886a3 0x10141f2437788de 0xe263f28210870b 0x5721d7c0530cb9)))) (q (q (q (w 0x185a1f3c5290ade 0x10762ec84df0bd2 0x115221dc6e902b5 0xf3c228444d86c2) (w 0x11ae08b843a88af 0x75223ec6390a51 0x10140f344a183da 0x18b4317863889e7)) (q (w 0x14de28785238a52 0x14a229cc5b50571 0x1526307853d8c7a 0x152e25e81ed091d) (w 0x18d431b85e308a5 0x9fc2a886408a9b 0x16ac2cc45538a52 0x14a412e86410abb))) (q (q (w 0xd4c014834e8ad7 0x160614e827a8adf 0x114a2c1c36508a5 0xcc422f45858e5e) (w 0x1c2429445878666 0x164623784648b1f 0x11f22c9c5b10571 0x9f42ccc59d0c5e)) (q (w 0x13ce21e84f28b37 0xae22cec11707c9 0x1114294459f8b66 0x12960f184a48b43) (w 0x16961a1877308a5 0x172a2d6c5e90bb1 0x166413d45498a92 0x122402a83128b33)))))) (q (q (q (q (q (w 0x1dfc2f845b18916 0x10142a685a08b67 0x14a410383e28a9b 0x142412c8466840f) (w 0x57212cc5f50c46 0x110438d45a180ce 0xc3e222830e8b6b 0x1c4a1c2c43d0709)) (q (w 0xee40d845bb8a6a 0xee6220854c8363 0x121bbc53306ed 0x151400244418a86) (w 0x14ee29d80048a87 0x612002c53f0009 0x15d40c2453f8ae6 0x6162bb81848a8b))) (q (q (w 0xc9a15cc5af0571 0x190429443278b86 0xc9e30783268a53 0x15a22a6c5ab0ac5) (w 0x189c2bd45638b56 0x14ee314853a8ad3 0xae22a2c6290a89 0x186400242b98c52)) (q (w 0x15ce30c8592800b 0x177a2afc5e10abd 0x178422045758bc2 0x15de2f0859e8883) (w 0x150a2bdc5a90afd 0xeac17b45438b52 0x6a619881a885ef 0x13ca2bfc5310da9)))) (q (q (q (w 0x14bc1dc44f38a5e 0x7c40c387aa8773 0x167e03f85938976 0x8522c0c10d0b01) (w 0xccc269421585fa 0x11cc23a86fa8b53 0x2c06487e28b57 0x131e2c784c68b5f)) (q (w 0x1fa2dfc6db0a11 0x13c18b45c38966 0x12ea2e2c355069e 0x172e26784d503e2) (w 0xd0a2c7c58f0985 0x17c24045498a92 0x131e24984c68b9f 0xbaa2e9c39107ed))) (q (q (w 0x173c2e342eb872a 0x160426d83e28b9f 0xeac28e44db8a26 0x152e2a584888b03) (w 0x141a2ecc0270019 0x12a42d845df8fa2 0x15de2bb86048bc3 0xf9a251c1e50946)) (q (w 0x4e41fc43e780ce 0xebc2b7800c8bcf 0xc2c2a543af87e2 0x103408684da8a97) (w 0x95612a851e89b7 0x133a20ec41d07c1 0xcac244456f88da 0x12040f084a68bd3))))) (q (q (q (q (w 0x10cc21a82c08bdb 0x10d62a386068867 0x42e3f983ad0215 0x17c617182df099d) (w 0xba626982e909a1 0x10622f9c32d0629 0x1bd22eec5730bba 0xc9425245f586ca)) (q (w 0x129623784c30992 0xc76192831d0901 0xa322b7c56f08c9 0x105c22845fd825e) (w 0xa4c34a828e8c0f 0xb9c17687228c17 0x3c4075800c85cf 0x183e291851285db))) (q (q (w 0x130a2d7c0cb0b5d 0xbd41fc4611893a 0x186625987f28c27 0x109621484250581) (w 0x1b42214c4ab0911 0x133a30ec3ad065e 0xa9428f461f8956 0x15a40e346218962)) (q (w 0x1e6c26f46238a7e 0x7a411446278c76 0x18b607087228c53 0x187a175c39305d5) (w 0x37c0ad461f81c2 0xccc19683f28c5f 0x18de09c828e8c6b 0x110231cc4b50a35)))) (q (q (q (w 0xa7426d40b38166 0x20403e800c89b7 0x1d6400f83028c7b 0xec41d58702803f) (w 0x193621283f88c83 0x12be16084af0fe5 0x10a2290c2f70a41 0x3241d74429860e)) (q (w 0xebe185870307f2 0x119a15cc2b90b71 0xdea2dcc4750326 0xde4333437386e6) (w 0x1fc196859286f7 0x196e0e284848b27 0xb0230cc2bf0c31 0xafc25c43318662))) (q (q (w 0x132623784c88cbb 0x1422257c735095d 0x17342ff46658dde 0x149427485de8cdb) (w 0x1a360e882928bbf 0x43e08781130a85 0x1a5e08881150881 0xff234cc323094d)) (q (w 0x924149469d8272 0x10b428f469f851e 0x1b46097828e8d7b 0xa3a36ac2a70a3d) (w 0x133410646d783a2 0x5a2371c1d10ed2 0xd5a074c13301d2 0x67410846e9811a))))))) (q (q (q (q (q (q (w 0x3241f946ef8712 0x76410446f387f2 0x1c1604a83548def 0xcb418947098f42) (w 0x16fa388c48f0916 0x50a2dfc5fb08de 0x50e1a983550656 0xa2a389c1af0339)) (q (w 0x134a063c28f018e 0x11140ae471983de 0x63c108471b8212 0x15be37f856e8e3b) (w 0x206168808106a9 0x1e2a394c65907ed 0x6b2397c1870442 0x92415641ad81e6))) (q (q (w 0x1ce6061800c8e6f 0x182a39dc1dd0fd5 0x154377473f839e 0xccc25e474186a6) (w 0x123c25084888e87 0x1d16185848e8943 0x15a3a4c46109bd 0x15e0fd82610372)) (q (w 0xe3a15cc2b90591 0x70c271438f865e 0x1d2e2c581fa89c7 0x12f23a7c23304b5) (w 0x3140b4475583e6 0xb3406740c58266 0x172c1718354819f 0x1604394413386f2)))) (q (q (q (w 0x31a166c2bd0846 0xcb424744238372 0x16240ff45818916 0x16260ca874c83ff) (w 0xd0a2e5c4f30d51 0xd94353474d86ca 0x122c3aa828e8ebf 0x158429447558b02)) (q (w 0x1a9c03b867e8ac3 0x101c2c283e48edb 0x15f22c2c5270a4a 0x323bbc1c70882) (w 0x824013804b018e 0x17623bfc28f041a 0x176610682090096 0xea61f683a9073d))) (q (q (w 0x147c28d83b109f1 0x1e16047800c87db 0x1e1e17e83670b09 0x1aaa3c2c0890f09) (w 0x32c1fe478b82e6 0xd9c17e85a48f27 0xa2a2d2c5270a4a 0xa943cc479f849e)) (q (w 0xb6616c84f88f43 0x1cba2d2c4070b49 0x12c424547ab896a 0x23c0b441cd839a) (w 0x72c3eb828e8963 0x91e123879e8f6f 0x19e216cc2d909ed 0x195a27bc405080e))))) (q (q (q (q (w 0x38426a4657879e 0x1e7e17e833e8cf3 0x6b23dcc0f50961 0x1ee4006839d0f6a) (w 0x1ed60e881cf0272 0xa323dec02902d1 0x3d43de47bf8476 0x1efe3ee87be8f7b)) (q (w 0x13dc33984170d81 0x19ce19984b889ef 0x123a360c1d10e21 0xaf421c471183a2) (w 0x13dc3c644398576 0x1e36249868689ef 0x19ce28d86730a39 0x1f06012802b041d))) (q (q (w 0x1f0e11282210319 0xcbc39a8659086d 0xfe21d8c3b10866 0x1312219c311025a) (w 0xa9c368443788de 0x12a412a87328da3 0x146c1d8851e84ab 0x110c17e85488763)) (q (w 0x1f16070845e8a93 0xf923e4c05f0905 0x124c2c747cd85fa 0x704241458f8a5a) (w 0x1f5620286828fa3 0xd4a3ebc3ff0a3d 0x1c0429e47db8616 0x134104470188c2)))) (q (q (q (w 0x1f7e1ac845e8fbb 0x83a3a0c08d0e81 0xaec09947dd8fba 0xaec18b86d28267) (w 0xffc1fb84f68fc3 0x14e4035854289ef 0x1f9627a82c08fc7 0xea20d4c1f10351)) (q (w 0x1d9c38a40c98192 0x1676222859c8753 0x1d92225c52b0895 0x110c19d47678f0a) (w 0x168622385a08677 0x160a222c4450e2d 0x1c3a045838a6a 0x50e1d681428e2f))) (q (q (w 0x75a372c5310dc9 0x149412c41d78a56 0x1d063b3871484b3 0x1d32158c2b10889) (w 0x10fc2c14445887e 0x50e30e81428b07 0x85239fc00b0e7d 0xaec2f042158886)) (q (w 0x1c2604a87088e9b 0x12e2252c5310949 0x155c03d41ed83da 0x1184233407b800a) (w 0x1d9e18587ba8aaf 0x19523f3c02f0e25 0x19c23f4c6bb06ce 0x19ba3f6c64506ce)))))) (q (q (q (q (q (w 0x5d432547f582de 0x1fe604383548fef 0x122c244805503a9 0x1fee046800c83ab) (w 0x24c2db47fd8126 0x122c2c084bc8b6f 0x1ffe18687ba897b 0x1212400c2fd07d1)) (q (w 0xaf4169480385fa 0x201e22f86aa900b 0x164a060c0c10281 0x9b437d48098652) (w 0x12d416c863884db 0x18e60e8848a85b3 0x502405c4e90d99 0x14e063828f00a6))) (q (q (w 0xa32406c46f0a09 0x1dfa3c9c13b0f26 0x40c2a1480f83a2 0x4bc1fc4103820a) (w 0x2046113820c820b 0x115e293852508ad 0xbde17b80c90a39 0x19cc1f6865d09f1)) (q (w 0x12f40f8848a89f3 0x197617a83fc8a4f 0x148e29585230895 0x9722ecc13b0bb1) (w 0x19c37048138466 0x20560e580c68dc3 0x1bd240bc5330eb5 0xabc3a748198a66)))) (q (q (q (w 0x9c0ec820c8e9f 0x1d2c294481b800e 0x7ec01f873a8e97 0xabc2cc41fd83fa) (w 0x7ee0dc81fa8b33 0x131a367c6cf0d5d 0x83a39dc52d06d2 0xdac308481d8332)) (q (w 0x18460f9877e86d7 0x207e209840f0a71 0x1132410c311091d 0x9942a3444d879a) (w 0xf3415c454784ce 0xc341a94823878e 0xabc376482580fa 0x1e9e23687a6904f))) (q (q (w 0x1502414c3ff08bd 0x6e4105482b81ca 0x20b60d0833a8417 0x1c4a417c2e90cb1) (w 0x27422f4713804e 0x3461d380d09063 0x1662124c2490f39 0xe3c1a9479d8466)) (q (w 0x14c4406438f8da6 0xabc203875a901b 0x18fc19982c09067 0x64412d433389a6) (w 0x38c415419184ce 0xabc0e085609057 0x20ac132853e8ac3 0x1c40358440906b))))) (q (q (q (q (w 0x20e625484d2906f 0x14fa199c3ad0665 0xdf426a43ad9056 0x18c402887ba9077) (w 0x1f7437b4631891e 0x10d621a84a68def 0x118423e805f0909 0x20f623b82c08fbb)) (q (w 0x1ea22e5c5cb0d61 0x7ac156483f8396 0x47a420c28d0526 0x1a3a08fc0050aca) (w 0x7e60fc8843841e 0x2116109805b031e 0x1c2a423c08d0711 0x20443574849831e))) (q (q (w 0x1a3c3b686ea9023 0x24c108484b8cfe 0x183e202860e909b 0x1f8a427c2690cbd) (w 0xe541d1831b00e2 0x15c41f183e50e36 0x14a40f3877505b6 0x424203847d0eb6)) (q (w 0x15424385f28747 0x1a9c034864a890f 0xee61dc86a880d3 0x18022f9c7d50d15) (w 0x20b438d46018a82 0x105420885388fab 0x144c19184a28823 0xc6c1f244158a1e)))) (q (q (q (w 0x100c23e875b0eea 0x1c00481408947 0x142b2811c8283 0xf8a05dc0bb000b) (w 0x1ae208ec3e505d6 0x19ba1f1c6b70926 0xe441fd45138e4e 0x1596203866e87f7)) (q (w 0x1f8e0d981e90319 0x32416c1950aad 0xaa40c643118622 0x19861e786608553) (w 0x19841b383cf0c85 0x19a2321c45108a6 0xf8c35d4661879e 0x128618584a08cd3))) (q (q (w 0x198a0eac4a903a9 0x124c29b466388de 0x1fa420b87ec90a3 0x1b3e0fa86ce8fd3) (w 0x9f213dc2af04f5 0xabc13f427d855e 0x9e6157827884ff 0x1b623cfc4430f3d)) (q (w 0xad431746d98186 0xdae296836a8c5f 0x10da21fc43f0899 0x14c433144378a62) (w 0xb660c582d8889b 0x154a2c4c2b30b11 0x14bc3074553855e 0x166e157859a8c1f)))))))) (q (q (q (q (q (q (q (w 0xf9a26dc2af09b5 0x10f41d143e7888e 0x111e15788128747 0x64221fc533087d) (w 0x110c3e641918566 0x131e29684c68cc7 0x47221ec43d0c1d 0x110c370411d8886)) (q (w 0x183e1b383428887 0x196428e86190fc9 0x1f3624986c28dc3 0xae20f9c1f30979) (w 0xb2225ec467003a 0x118436547e58b7a 0x195e32b86748d97 0x9ee14e810704f5))) (q (q (w 0x16aa33ac7350a3d 0xb0c2c847ed89da 0x10f6274843c9027 0x2082093c1270cdd) (w 0x1594354482183a6 0x214e21583f68acb 0x1ab435488010d4d 0xef61de83f49003)) (q (w 0x1ab242ac2df05a5 0x170c16048578e02 0x1b7c0f582d88b87 0xcb403f41d583aa) (w 0xaee2e2834f0576 0x20ba196c4ad0e5d 0xb9407f472f8a2e 0xdcc1a742e185c2)))) (q (q (q (w 0x1ac420b866e85cb 0x216609d800c905f 0xc4a37cc6f904f9 0x214c358485b8692) (w 0x217e230880290bb 0x1aa435688618d4e 0x20961c0882490c7 0x130a432c1cf0525)) (q (w 0xf5c2e147078e0e 0x8a2433c37d07a6 0xe743d8422983a2 0x21ae0e8868e90d3) (w 0xc1407b486d8916 0x21c618380f690df 0xf5c03f84ab01ed 0xb2c39a48738252))) (q (q (w 0x14e029848e90eb 0xa4a257c3d3095d 0xedc15d48778f6a 0x6cc0f4822890f3) (w 0x7a6269848b099e 0xf0a114c18f0e9d 0x73c377487b8736 0x174e2e9809e90fb)) (q (w 0x21fe07a809102d1 0x22060e885270e1d 0x1ce232ac0670ca9 0x5ac32f488381ea) (w 0x440ca81fe910b 0xcbe19785a883ff 0x64e133819304bd 0x1d6a2d4c78d0d11))))) (q (q (q (q (w 0x1f34362475b8022 0x79e00881e68f1b 0x1aba3e6c2fd0611 0x4441345318a62) (w 0x44427856a904f 0x221e25482e88ad7 0x1142444c5350d5d 0x14ac35844518022)) (q (w 0xf403180ba9117 0x17441a183e10cc6 0xd9c22985e30ee2 0x2072031c01105fa) (w 0xf8c24140bb844a 0x1b1a1f1c6bb0d6e 0x48c3dc46bb8f1a 0x7ee10981fa8d8f))) (q (q (w 0x18ea3b8c011102d 0x1f54356463b8022 0x44376478d8cde 0x81a3eac5e30ddb) (w 0xec403f42078022 0x440ad48178952 0x57e008815e82b7 0x57222ac01108a9)) (q (w 0x440b0415d8022 0x16ee00885ba82c3 0xf821f2c01107c9 0x4422943e18022) (w 0xfa600883e888a7 0xcfa1a1c0110685 0x441a2433f8022 0x1bae00886ea868b)))) (q (q (q (w 0xd420ebc01103ad 0x441bb43518022 0x1bf600886fc86ef 0x11f2294c0110a51) (w 0x44373447d8022 0x14f6008853c8dcf 0x154a20ec0110839 0x4421d45538022)) (q (w 0x136e00884da8877 0x163a37ac0110de9 0x44380458f8022 0x189e00886268e03) (w 0x18ba372c0110dc9 0x4429b462f8022 0x148e00885228a6f 0x1cea2ccc0110b31))) (q (q (w 0x4440c473b8022 0x158600885609033 0x20ca263c011098d 0x443ee48338022) (w 0x1d2e008874a8fbb 0x212a2c4c0110b11 0x44251484b8022 0x166e008859a8947)) (q (w 0x1e72321c0110c85 0x44428479d8022 0x183e008860e90a3 0x1992303c0110c0d) (w 0x4442b46658022 0x2006008880090af 0x11aa2fac0110be9 0x9c0ce40118022)))))) (q (q (q (q (q (w 0x1c4c1064027841a 0x19c0af446b8412 0x14e0e880528e27 0x22361ad840308a5) (w 0x2aa447c10702b9 0x1c621d3c3a70162 0x2c40ad44b5896a 0x14a2058c0db01f6)) (q (w 0x5860b080db8ae2 0x154a38cc75108f9 0xca442d47518382 0xd7e1af87f690b7) (w 0x117a3efc7df067d 0x8340f8822b0dc6 0x1ab40e887690712 0xbd42f386a905fa))) (q (q (w 0x1b8e42687fa8bcf 0x1bba3fbc3690c95 0x10343fa47fb83a2 0x1aba206c4050d56) (w 0x1dcc307484d844e 0x1494307c36708a6 0x103420385128ee7 0xd52448c715055e)) (q (w 0x5941aa489388b6 0x1884115489585a2 0x74438788810712 0xdf41ab8765062e) (w 0xb44449889506e2 0x1d8409c81350d4e 0x5d40b282af0d36 0x90431146218e2a)))) (q (q (q (w 0x139426f806103c2 0xd0c2dc88630902 0x1cac37f87c70f36 0x200423085d70baa) (w 0xacc36085e70d5a 0x11741e183910eca 0x4d4080835908b6 0x1a6c3b080f50272)) (q (w 0x5d43258165055e 0x18631083350e2a 0x141c27581e10fd9 0x1b6c12c88630902) (w 0x175c2ea85ad0f8e 0x90635684610a4a 0x12041b4846f0e0d 0x1fcc25984910d5e))) (q (q (w 0x904331840d0d62 0x1ab418c82fd08c2 0x1b041e283d301ee 0x4d4080852508be) (w 0x5d432581390d52 0xabc34d8621066a 0x5cc030884f0eca 0x3241e140618e2a)) (q (w 0x3d403084590483 0xabc34d87150ec2 0x16442d9879e80c3 0x19b4431425986d2) (w 0x8440d881b90fbe 0xcd40ba8173041e 0x1c2c35682fd0586 0x1d940b28061005e))))) (q (q (q (q (w 0x1c5409c86a90ec2 0x6c631082af0d36 0x1f1c10881b910c5 0x6c41ff86630bae) (w 0x184017870b0d5a 0x59431083350eca 0x4e435487610202 0x186157869b0e2a)) (q (w 0x6c624584ad0ea9 0x1cdc0d887530f65 0x220c1ce87b1083e 0x18dc149873f0d2a) (w 0x1c54030816f0f6a 0xc663b282af0d36 0x10e435785170be1 0xf0c16182d304b2))) (q (q (w 0x5d4325816f08b2 0x32c04783a90d52 0x1ab423081690e82 0x1cfc44187530d82) (w 0xc643b2871500c2 0x117a12cc2af0d36 0x120221cc3c310aa 0x170c24886af0b7e)) (q (w 0xf1423085250216 0x1ac420685de8217 0xf5c1e9845d0216 0xa5412c8439078a) (w 0x32c0478173109e 0x1b0435682fd0e82 0xea418c86a90ea6 0x1d9439f888302d2)))) (q (q (q (w 0x1c54157869b00c2 0xf0c199851c8217 0xda416186b10d5e 0xd1427384e906b2) (w 0x1e6c2e684e10686 0x80c43185fb0bfe 0x118408580c70372 0x1b0406586ad05fa)) (q (w 0x1d4c02d87410752 0x192c116888302d2 0x1cfc18c86a902ea 0xabc34d871500c2) (w 0x3343a0410b8eca 0x1f4c38a425982d2 0x10b41e9843888b3 0x964129884101ae))) (q (q (w 0x1d4c146817302de 0x35e3b28169011e 0xe441da882907c1 0x16b41a180d706b2) (w 0x218c17e85ff0b9a 0x5a43a9805b0752 0x1a340dc86ad08b2 0x18439f810b0526)) (q (w 0x1d94157869b0e2a 0x1162030c3190d52 0x58c39f40d790ca 0x1d94157869b1106) (w 0xbf4356410b8e2a 0xbd41fe86a90d82 0xea406587530ec6 0x42c0b487410eca))))))) (q (q (q (q (q (w 0x966157869b0e2a 0x1b04448842310c5 0x171c323805f0d52 0x9643b9834307fe) (w 0x20c065864b06ce 0x1d4c02d87410752 0x1d8c03086ab02d2 0xabc34d810b0eca)) (q (w 0xd9440842598e2a 0xbf43c385850c96 0x4043b280610d56 0x48c337828702ca) (w 0x1c5412c81390d52 0x1ab20b2c2af0d36 0xcd40b283198d82 0x4e408587650ec6))) (q (q (w 0x1c54157869b04b2 0xd6417a85848217 0xb4444a8165814a 0x19bc354810b0d4e) (w 0x4043b081230272 0x1a6c38a876504b2 0x42e03086ab055e 0x225433781650d51)) (q (w 0x1d84091813905a2 0x1aac157869b0202 0x59638a876500c2 0x2b40c682a10305) (w 0x1e2438b828903de 0x3bc22c81cf108e 0x1a9c1d4816502d2 0x1d9403082af0d36)))) (q (q (q (w 0xa320b2c7150216 0x55c29280631122 0x1ab40b280610d56 0x51408587650d1a) (w 0xabc34d816d0c96 0x169432540638e2a 0x184355805b0106 0x19bc34686ad02ca)) (q (w 0x1d9443b86a900c6 0xabc34d87150216 0x18c06b816880c7 0x42c3b282af0d36) (w 0x115c32f40638e2a 0x192c2e881710bc6 0x4040b287870cc6 0x1aa4091866f080e))) (q (q (w 0x1a6c38a80630272 0xc6403086ab055e 0xcd403181350272 0x1a6c38a876502ca) (w 0x221c33a4061855e 0x68431740638952 0x42e41e862c81af 0x51608b81090a25)) (q (w 0x197a0b2c24f0a39 0x89434741a18e3e 0x93e30084a683df 0xc4a12cc2030c51) (w 0x222435542898656 0x221c12c848a8627 0xd5415d84a90216 0x10b421787350596))))) (q (q (q (q (w 0xdf44338129083e 0x42e445877b0a62 0x822123c2470f31 0x57433f4027804e) (w 0x966379800c8413 0x43408b87f50cfd 0x222c43385308633 0xc4a195c77b08be)) (q (w 0xc4e085838106fe 0x134c2f880a906a9 0x12a416585c48153 0x1cd420f80a9085e) (w 0x42c189832b0ef6 0x1a9c054c5311116 0x7140de824e8217 0x7940f0827c849f))) (q (q (w 0xcae07b877a8627 0xcac1d4c42f0c31 0x10d2195c77b1116 0xcac29843d383c2) (w 0x108e0bd864a8657 0x198a055c40b0155 0x8bc21a442d87fe 0x120427085b903c2)) (q (w 0x17e43318863063a 0x17243ba805f0386 0x14643ef84e70b8e 0xcac054888b0a16) (w 0xbf41ee8531097e 0x175a217c6ad08c2 0x1cd433183870ade 0x14c4445842f07fe)))) (q (q (w 0xa7a217c6ad08c2 0x111c43181e1047e 0x1f1c193814b04ba 0x176c2eb85630aba) (w 0xd7c02c840b0cc6 0x150c2a085390b4e 0x3bc006884f0076 0xf0c06c80f301ea)) (q (w 0x149416182c7058a 0xf741c880a90a16 0x5bc33783950726 0xcac3bd81750c96) (w 0x16635682fd1116 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,17530531315172179787726854),(8,4722776344524556066838),(15,32039633624114613744893962),(19,96768768688296),(28,9335151511563212128460),(41,71032435529555147406688412),(43,6288294749438710144517871759573014),(44,579403997946557494380674474010),(47,3416427),(48,63),(49,9335137998014946705584),(52,113259361722383),(61,23575750664013640577925126),(63,132506990543048),(64,114363102011527),(77,123709890977992),(78,123709286916303),(79,203418040418354),(81,1917027),(82,932356186829086879),(84,1695873),(85,230284353468854243445463662598),(88,708186330525516752222712700947),(89,1823972694035611654),(93,1085463728806281351),(96,8043492070650799120522),(98,986404327542382734),(99,103366643761299),(100,14832787611),(103,1085481323139809415),(104,10183021592041931055122),(107,190767348006937),(109,19261292606),(112,132506252378321),(116,986375739837407374),(123,15101272268),(129,1841989291971141638),(130,990912328102273181),(133,1056846),(135,1842004685268148230),(142,104575478007445987801645062),(143,27202970889757340920266758),(144,1013431426891784399),(147,102814740168732),(148,1085491220020134095),(149,1058466322915647686),(152,1058466323049865370),(153,9298244509316563935374),(159,127557308907632),(160,981871590655615111),(161,121510599188622),(162,851248505401106459),(168,2064501),(169,1135028614817284268),(173,1288063580369010710),(174,1288063580369010702),(175,1288063580368977934),(176,4722645723090717425678),(178,1139544860908789941),(179,1139544861244612796),(194,222104838832168),(200,170427658133545),(201,170428463390742),(205,16443138194),(207,93469629595694),(208,10536878104),(210,15771852939),(212,130307833077937),(214,120407194755214),(216,9298217461877994504346),(221,32340684347767820887670790),(225,3416435),(230,139103992930477),(234,1139543212647989422),(235,68725382823992),(243,576514084792107070),(244,8892393622246639755408),(246,1080994218401956011),(247,132503030800430),(249,9298240007368082956458),(252,6494001589552519897103),(253,11142630651667019063334),(254,50179614501320403205255507223513284614),(255,576494840318345230),(259,4722780864068645797914),(260,1288116359007518734),(261,792729752825872427),(266,38689574245281106435366974),(268,8633913992245169733770),(276,170435509968952),(288,995414278193504406),(290,4280131072690821414986),(291,103366643884202),(292,139102986346675),(294,134702725243050),(295,2515296122368783587787465577086982),(298,1139543212648267957),(300,990912328101871750),(310,25390246441296929262764057),(315,916185040805901156987932467227),(316,1414163272303001642),(317,11585118260681968443421),(318,1414163272302936090),(319,1414162721943142426),(324,995415378242396298),(331,1711436585125765173),(340,1139514621117661341),(344,1288079525166702606),(348,3099404326940413845510),(349,8892384605701536342214),(358,1139531116543705242),(364,139104395690157),(368,7416487435122425118868),(370,1085484072322023622),(371,1139543212648243401),(372,132506990485680),(373,3357681263619953197062),(374,10268893322),(375,8634067138824709456076),(377,1080963428250878096),(379,1139526716819398811),(381,8634062628074497925258),(383,1135037413930541228),(388,13356005721448725102666),(391,1288079525166702614),(392,1058466322579603590),(393,1414190210337841178),(396,123701165514779),(398,1630361895557636173),(405,1777793),(406,132506923163821),(407,132505983885488),(408,130306356682952),(409,1085489020795486384),(413,104576031414278396255133725),(415,1504246261309063238),(416,9298244509318241820880),(417,1504246261309063182),(418,1504245711217672206),(424,1288061931101593622),(437,13577366650333038387277),(441,132505379938511),(442,116562259992721),(443,508960089575981081),(445,132505044336841),(450,12765709902292852490266),(452,96218677321870),(455,72543814313632103021019278),(459,113810124955694),(465,38689205305880087349157917),(467,28110329535413350150782982),(468,139104395993293),(470,1918659564041710788618),(471,1058466873409667279),(472,1139540462124204220),(476,8043343419422468980767),(478,8117553791814627180695),(484,138549069258782),(489,37480832969660159670706216),(493,14564294809),(496,1558296054712647754),(497,896344759624742151614636867626),(498,1558296054712582170),(499,4722722301327148531729),(500,1558295504352788506),(502,139104060145844),(509,990912328102002771),(518,87419563778139),(520,1837521980522823709),(522,63140926257732844179407098236942032968),(526,4280086028447740739658),(529,15100747792),(530,121510733349021),(532,132506923425997),(534,12766142253354638237722),(535,584378429004762793113417203738),(537,1058466873409249419),(538,37480832969660159670714408),(539,202317723697200),(541,576494839244472342),(542,563003285842673724),(543,193520556695625),(544,222652312666118),(545,38688983890908008111398929),(546,12322934001327489499150),(547,170428262187030),(549,208915598639164),(550,1657386791789256721),(552,1585337444088905816),(553,1585337444088905808),(554,1585337444088873040),(565,128104917229738),(574,27918336062),(579,130305953980587),(592,8670956116773820547210),(593,4722803382066447106074),(594,911161349783889529181959749704),(599,1139539913442271432),(600,788217356300238983),(602,1139543210836074669),(606,886396503815582440888140890183),(611,4612194984014522073136),(612,1657395039200477232),(621,940939013525417482114432458781),(625,229255959691314),(633,563003285842886718),(635,9298167934925336166493),(636,9335133493863080427692),(656,9335115471769533120691),(657,68725651259452),(659,1135039063264731306),(660,28992077886),(664,1966209),(667,4722929496601989447742),(668,224306009833544),(669,216055242899462),(670,28455206974),(671,213308745809960),(672,213856219643910),(673,224851335921670),(674,216057524879400),(675,27447992364),(676,38689574240771459292577806),(677,9298240006267497734348),(678,3547417),(679,3514655),(680,3547451),(681,576493191252230170),(683,196819762872358),(686,3547447),(687,3318039),(688,4722848401019082522671),(690,119857237205085),(692,3186987),(693,684617516265652246),(696,3547423),(697,218258695880776),(698,3318109),(699,200666509836360),(700,990912328437547147),(701,3350827),(703,1657420330048561232),(704,15772262570),(705,1585329197751697487),(707,130307229155533),(708,70371965788174),(709,3547439),(711,4612194984016132833342),(712,196820165476422),(713,9298244509316631060680),(716,576493741612089370),(717,576493741612023834),(718,12765561280205473407007),(719,9298244509316631068872),(720,10551893428619366842385),(724,8855491084563197567006),(725,472924145462968364),(726,3514715),(727,1053958323832209555),(728,1062978719307120844),(730,1288082821822488590),(731,936862533691826311),(732,24025776169),(733,1585329197751664657),(738,8634058125577939419334),(741,1135026959375073342),(742,3514703),(743,1508765255978467402),(744,3383643),(745,13651581526869948735538),(748,8080516174183870578843),(750,37480131907821365445066780),(752,9335137998014477091020),(754,3121505),(756,129758144471245),(758,7383693401798483610300883088785451),(759,1058466322848465038),(760,132506990485703),(761,9298140884736309698590),(762,4722875442959758254142),(763,932336942758183047),(764,3449191),(766,986391685037965469),(771,12987084357369814777885),(773,102815746965650),(774,3481969),(775,38689205310393034637189134),(776,8744598960837414461610),(777,120960977158219),(778,1630433364417462346),(780,139104395952333),(782,14832836817),(783,8892389116998885998797),(785,17531343052985563827470346),(787,576524530555174974),(791,157232243359769),(792,1058466322848497803),(794,130306826453197),(796,129758144192687),(797,28186771518),(798,113809252556943),(799,132505715417264),(800,1103511116020621519),(801,106393072869272052497653852),(803,990912328639144095),(804,8080624275417260540046),(806,986399382491603098),(810,9297807599670978142223),(811,1008892088639234076),(812,139103053766856),(813,13355924648406880313355),(814,120410617364555),(816,1134990677303369817),(817,12765628834750780792858),(818,576517932814155832),(819,114363102478537),(820,9298240005716868702286),(825,9335151511563211866284),(828,1085495068646342832),(829,85770296074299),(838,1058448728716075162),(840,87420973473870),(841,932356184748441735),(843,1824007878944710662),(844,13429788193594314203180),(846,986403780672577695),(847,102816485294234),(857,8634058125023820988551),(861,9298240005718076661856),(862,1139540463198052540),(864,8670951612624504479882),(867,842269348257308807),(869,138554169589859),(871,131951059410991),(872,1139531114798727325),(873,113813011112078),(874,1139540462862295197),(875,1058449279075868826),(876,103366643605651),(878,1396149973103796246),(879,139104396075178),(880,9335137989217175961781),(881,7637740269920173834383),(882,63779258433598),(883,28723642430),(884,932356186829086859),(885,576494839244439566),(886,27717009470),(887,96218677100678),(888,986402131606552718),(889,120960977551507),(890,576514084523606078),(891,8633913992795529773222),(892,1589803657770385434),(893,3099395317540793450536),(894,576524529883922488),(895,3481959),(896,576519580873637926),(897,1058466873409683663),(898,936862535235526815),(900,70730204160225930347012234),(901,1058448728514674830),(902,1360121175547961386),(903,1058448728581857422),(904,129206173786287),(905,10551893428619366809617),(906,1294399),(907,114363102257291),(908,25569525822),(909,10551947471814895312910),(910,96218677100583),(911,10537345120),(912,121504357154906),(913,1139543212648366288),(914,139104396075210),(915,103914385932346),(916,1139531116342476954),(917,3481935),(918,3449143),(919,9335137990317962666160),(920,3416379),(921,1139544862318485724),(922,139103322218696),(924,98416425255046),(925,37783101309046415067316241),(926,1139531116342493384),(927,102816082509963),(929,1135039063399309484),(930,129207314800810),(931,120407194820742),(932,203417436643410),(933,4722645732437975711782),(934,9335137998014477091017),(935,170428262187046),(936,4722848400468722704410),(937,932341340804694166),(939,932341891634380959),(940,213310893555784),(941,576514084792041534),(942,842269349062525062),(943,113257281757265),(944,102815008776326),(947,1058466322848104590),(948,1062978718233223343),(949,120410080493715),(950,113260301246479),(951,1139534415481421978),(952,53332488618046),(954,3416411),(955,17531121683048928624328710),(956,2744607),(957,1835137),(958,120410080764051),(959,846779546095444138),(960,196820165247014),(961,128653464461342),(962,96217938935951),(965,10671562848),(966,579403089887133719754122190862),(967,1080987070167130256),(968,945868085222645907),(969,986399381686542483),(970,118760544583763),(971,118757322809415),(972,103366643843242),(973,3449203),(974,70372771192858),(976,1139513522142945450),(977,8634058125027579117706),(978,139100838338653),(979,132502963200105),(980,9298244509318241452204),(981,139104395583661),(982,9298244509314483323048),(983,114363101986951),(984,990912328639144083),(985,8634062630277010899082),(987,842269349196808334),(988,96217939001479),(989,986402131404865678),(990,109412078534791),(991,846779546699251858),(992,96768768532615),(993,132503232192687),(994,1085491220020134100),(995,3481963),(996,1878060425422848042),(997,113813010628743),(998,109412398870107956041179215),(999,130303873360014),(1000,13355929156955920621615),(1001,10671546506),(1002,23690477630),(1003,139104060145757),(1004,1139531663749259406),(1005,1058466322915647630),(1006,576519581142073386),(1007,100953607963565375965708358),(1008,8634058125027780444298),(1009,128105185681579),(1010,1837511533753065478),(1011,15637995687),(1012,76169927396920719559073873),(1013,1918659564040838266886),(1015,1139531116141166734),(1016,8633913992245169840270),(1017,139104060408020),(1019,79172421165135),(1020,936862535235526801),(1021,1058448728514478214),(1022,113811198722191),(1023,986402128183541899),(1024,12766200861180406939674),(1025,13355924648408021327914),(1026,117111814414470),(1027,120960776274016),(1028,9298244509316429734088),(1029,138554572185712),(1030,206715971575864),(1031,1058449279075877039),(1033,196825936961634),(1034,846779546028318867),(1035,1139543212648104124),(1036,53332220182590),(1037,70729023428980979902242951),(1038,792729753027199111),(1039,1837537373954220104),(1040,129207314538635),(1041,3579069213552543326214),(1042,1085487920612253835),(1043,27717009467),(1045,213857092165642),(1046,196819762872367),(1047,138548934877277),(1048,1013430876934668495),(1049,4722803382066648408093),(1050,2103127004778806304778),(1051,1823983689688825871),(1052,1139543212648169648),(1053,1085495068646301872),(1054,1085495617529675945),(1055,623994626214584604382704558251),(1056,9298001285247925452954),(1057,96768164479022),(1058,3288653839),(1060,1058448728514478119),(1061,7600842271573506768918),(1062,97318524297328),(1063,1245241),(1064,38690238436166247341850686),(1065,1139531116342124698),(1067,1053912686247002150),(1068,986391133134340230),(1069,981899631356141706),(1070,986403777652408444),(1071,1630361895087759402),(1072,1630416321987174442),(1073,1630431722599989290),(1076,120960977428627),(1077,129205167022126),(1078,129758144192558),(1079,1013430327245922507),(1080,1058469622054510795),(1081,8892389113150259724495),(1082,1139534415615615175),(1084,8892384605702140330191),(1085,972894630789169299),(1086,842269347116310662),(1087,113810125045895),(1090,10671595544),(1091,1139543212648112304),(1093,2064513),(1094,12987084341976249262157),(1095,10551816865776434126862)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2460556,get4 s2460556 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2460556 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17342d6842d0fbd 0x10bc24884810bfe 0x1ab417e846100b2 0x1dec1d485e10656) (w 0x222c054853107ba 0x178419481e880b3 0x2a444584a90912 0x12140dc860a83d3)) (q (w 0x65412f85950f8e 0x3d4006873f0d1e 0x3d629280d901e6 0x17c41a284910b9d) (w 0xb0c3de82d300b6 0x118407a83c302d2 0x5cc42781e90d5a 0x1dec0ba83190d36))) (q (q (w 0xf74298832b0152 0x1641ef80f58202 0x7ac36f40598722 0x12a412a86bd0556) (w 0x1f1422f832905de 0x5bc20f83f30c8e 0x2a4445877b0d52 0xe4402c81e98656)) (q (w 0x8940c640598a62 0x8fe3e1868e83d7 0x1a6a12ec2fd0839 0x11dc0c682a30466) (w 0x124428d84cf096a 0x14c4230848109ca 0x1e6c2eb87c71116 0x16417e83e10baa)))) (q (q (q (w 0x1cd422d874d0d5a 0x222c29880a907fe 0x1d6214fc6a90ef6 0x2ac00242ab8816) (w 0xb1c162803d0632 0xd0c1f483e10172 0x17342d684e5067e 0x12042fd85ff0f36)) (q (w 0x1ab424882fd08c2 0x1ccc28c83590742 0x55c14f845f0f8a 0xcac298877b00b2) (w 0xfa2002c6a91116 0x1fcc2d683ab01ea 0x137c24883ff0c2e 0xbf4230824504ba))) (q (q (w 0x16405485e10d5a 0x222c298877b0752 0x1600284e70d52 0x107c0f483990f89) (w 0xcac298800507ba 0x1aa2002c77b1116 0x1d3439a405985fa 0x42406b40ab883e)) (q (w 0x1c8433786ad0676 0x142c1ff84310156 0x1124002867f0152 0x2ae44585310ef6) (w 0xbbc35680590685 0x15b41d584a90e56 0x19c389851d0a3e 0xe2c0be864b054e))))) (q (q (q (q (w 0x2ac22f87c506b2 0x14941d484470d36 0xcac298877b0152 0x197c06f884f1116) (w 0x117a02cc0050cfe 0xcac055864b0716 0x153c389877b0a62 0x197c06f80590b2e)) (q (w 0x166002867f0a4a 0x1cd4390874d0f19 0x142c29283ff083e 0x1124002867f0152) (w 0x2ae44585310ef6 0xd0c17e85e10d59 0x1aa438d856d0e56 0x19c44580a90a4a))) (q (q (w 0xe0c1ac80050cfe 0x1dec298832b08be 0xd0c3bc85a08153 0xfcc39482f50202) (w 0xd641c380a90732 0x19c055845f0f8a 0x19fc292864b0cde 0x14c40bd8177000a)) (q (w 0x1643bd888b0656 0x1660a6851e800b 0x572002c0050215 0x40421d40a980ca) (w 0x1841ac875a8157 0x12a41d840b9800a 0x122419485b081af 0x13843cd863a81eb)))) (q (q (q (w 0x42e38c85108213 0x5720a6c0050dcd 0x11f20bec6e70a9e 0x101422841e989c6) (w 0x9763e3853c848b 0x42e249852d0215 0x15e2c5855d00ad 0x6001800101cd)) (q (w 0x114a001c0cb0475 0x14376429f86de 0xc6620383e485a7 0x146a193c4dd07d1) (w 0x1b7a126c2a3049a 0x18443d4432b83a2 0x9a437e433b89a2 0x20e40fd86de867f))) (q (q (w 0x216042835483f7 0x5740af80e50205 0xd7e00285288207 0x57219dc83f0675) (w 0x6f43f5438380b6 0x57413e803f0026 0x1cc4373854f0876 0x14e213ec2af08fa)) (q (w 0x4a21aec36306ba 0x105c3ad436381ee 0x43418c43df8a5e 0xfce17e87dc8633) (w 0x1da2205c4e90a6d 0xf5c257441d8952 0x1403086ea885b 0x14030847c885f)))))) (q (q (q (q (q (w 0x1412e84848873 0x115e002856084bb 0xac222cc2330aa5 0x190439942b181b6) (w 0x116e1bc83730cb2 0x1eca242c30b0c61 0x12b6005813b0b5e 0x3fa082c42b0209)) (q (w 0x6cc3914035806a 0x6ac38541b39072 0x3fa0d5c1d1041a 0x13c42d40a7814e) (w 0xcce30e8332841b 0x1312084c4610211 0x12be344868b0b52 0x1b9a259c1450d51))) (q (q (w 0xe7a25ac00500c2 0x11843e4439f8756 0x36c44744dd88fa 0x46157801081b7) (w 0x87e2a2858d043d 0x5860ab871502c1 0x8aa26fc02f0f45 0xca41aa44e3899a)) (q (w 0x424356432986ae 0xa142ec4109800a 0x144e0c587a089d7 0x1862292c83d0cf1) (w 0x3dc3e24427884e 0x144c25c4531883e 0xb4437841ed83da 0x3fc0bf44b98126)))) (q (q (q (w 0xf0c16882ee8a6f 0x158607880348a8b 0x187a2b1c2a70bf9 0x14bc303456d857e) (w 0x1616159870c8adf 0x91214fc535053d 0xabc44742458a5e 0x14be0308856855f)) (q (w 0x12da2c6c37d10e5 0x14b442841ed83da 0x40e15a8102896f 0x212a084c0610211) (w 0x142b542b580c2 0x15ae00281e68a5b 0x14ba15bc2b70745 0xacc0ff43a3800a))) (q (q (w 0xace295840a83ff 0xad2205c5350be9 0x18429642b5800a 0x6c60e881b08a57) (w 0x207215bc533056d 0x3b4258452d8126 0xdd61ba808081db 0xcc6369833106a5)) (q (w 0x1a2a258c3990a61 0x1fa40f3452f8caa 0x1bd435545318dea 0x14d6124818c8a67) (w 0x3d426987e3099d 0x1d6a07ac5810956 0x3d42f044ab86ce 0x5f6080817c81eb))))) (q (q (q (q (w 0x1dc0fb84830d6d 0x1b9c02f854f02ba 0x110c34d407788fa 0x1435486a70c96) (w 0x1aac1dc86b08887 0x184221867e8773 0x133e00287d48887 0x842075c0eb0199)) (q (w 0xa412c45958dc6 0x4ac18587db0866 0xffc202882f0d52 0xb8c03f40298a16) (w 0x10ce38f866e84b3 0x1a3c0dc805b03fd 0x1224388848f0662 0x9b2198c307057e))) (q (q (w 0x9ae1e583d104d6 0x184136c00509b9 0x1fc1eb845e8797 0x213c06c86dc87a3) (w 0x1ba21ebc06102d2 0x6b4006830d077a 0xffc20686a910fe 0x25403080050eb6)) (q (w 0x3a400643bd8ea6 0xd641de40e981da 0x1f6435840ed8d1e 0xd6405683df1036) (w 0xbc052835507de 0x1d1c10c866f0306 0x2540308139024a 0x16dc32443bd8d56)))) (q (q (q (w 0x60a206c09506a6 0x2b40d483eb0daa 0x1f0410c86b1014a 0x1d4c2fb80ed005a) (w 0x3420686ab03ea 0x8620d4c095018a 0x6a409c83f10d26 0x6a604a80c5001a)) (q (w 0x1aac0c180ed10b9 0x86405686470242 0x4c42fb85b70f82 0x2540fa875301d2) (w 0xef422e854481db 0xfbc194835502c6 0x25410c802f014a 0xf0a098c0ed0272))) (q (q (w 0x5cc35586f5078a 0xbc1aa83590262 0x25403080050432 0x4c607681630272) (w 0xa740dc86f908a5 0x48435882110d56 0x1cf41ac802f07fe 0x1f6c2f787030da6)) (q (w 0x25400281310616 0x19bc09c869b0202 0x32076c0ed024a 0x3b604a80ed035a) (w 0x1abc01c84c70d61 0x6a404e837d0756 0x17bc10983eb0d5a 0xb43e080a50652))))))) (q (q (q (q (q (q (w 0xd64030875301d2 0x254062800d081a 0xfc43e540a581da 0x2543a3813701da) (w 0x3143ff80a4818b 0x1422c40a5812a 0x1ac2074c69b018b 0x3b61ff84050e66)) (q (w 0x4c60c78195033d 0x207a0b1c75f0d5d 0x60e228845506c2 0x1aba0d4c0070f45) (w 0x166a0d6c0050992 0x1f1c24043bd8382 0x1aa435682fd0a7a 0x15b407b43eb800a))) (q (q (w 0x117625e8464881b 0x13c1a682ed0785 0x5961288164897b 0x12f4128c39107c1) (w 0x1dd41aa834f05ea 0x120225ec06108fa 0x119a18dc31b0646 0x6a20d1c1a70346)) (q (w 0x25410886ef005e 0x6a60e08584834f 0x1a6a263c1a70d4d 0x97c264c05b1092) (w 0x15c42ae85b5061e 0x184002852900c2 0xc3e32f80df109e 0x111c00a803d023d)))) (q (q (q (w 0x16d40ad80b104be 0x18942b8854d0aba 0x1ac4274856f0a0e 0x1422a83590e46) (w 0xf606f83cf00c2 0x16d412f84470991 0x37c03085710aba 0x192c379863c8163)) (q (w 0x58c2dd830b0fb6 0xffc236803d0d5e 0x1154228850906b2 0x1aa405885eb0c4a) (w 0x213c1e78005061e 0x1841af403d8cbe 0x1ac16e83a68163 0x3f407d825f002a))) (q (q (w 0x15342ae85b502b6 0x114419080b10ae2 0xf3c030800508aa 0xf434784cf01be) (w 0x56427865f00c2 0xf6c1ea830705c9 0xe4407683e0807b 0x1b9c1e183ab0b5a)) (q (w 0x1aa41ed82c105ea 0x33c2f7832906ae 0x3ee1688061000a 0x1aa41cf80ed0979) (w 0x3b6002830b0692 0xd641cc84a90771 0x3b41a782e50912 0xb4400480610786))))) (q (q (q (q (w 0x3ec22480910cfe 0x172a01ec2d1007a 0x6d407f40ed80c2 0x80c26a8479036e) (w 0xf0c1a581ff0d1e 0xf4006839b01a6 0x140dc804d05da 0x34e21482c100b6)) (q (w 0x13c1a6887b0019 0x10a4160803d091e 0x19fa027c6a701a6 0x13c06c80ef0dd6) (w 0x13e02d8061000a 0x182c34781b903fd 0x34e02d80050f0a 0x1b0435383f30d59))) (q (q (w 0x140ff868f0ea6 0xf4a07dc3dd00c2 0x12042dc832306d2 0x13b4274805f0bf2) (w 0x18ec17e84610a92 0x192c356810908fa 0x1d4c04186c1098e 0x6e41ee8061000a)) (q (w 0x1c0207ec05b01f6 0x39c00081c90036 0x61429f855f0ad2 0x98412d826504d2) (w 0x14a40ed855d0322 0x3f434781950b12 0x3ec0dc8293045a 0x14069800b015e)))) (q (q (q (w 0x16c137815700c2 0x15f40e4400182d2 0x76c08a8697022e 0x34e0ff858902c2) (w 0x36e030800501b5 0x39e25485e90bc1 0x1a6c33f87d30001 0x40401d811b022a)) (q (w 0x4e403b867e81f7 0x1a6c256860b0202 0x11840e0847f0d52 0xbd424786ad05fa) (w 0x7fc0dc858900c2 0x1de35381f5000a 0x3f6236846f027d 0xad432f80df0cfd))) (q (q (w 0x1b3c355817b02ea 0x201a08fc1f502c6 0xffc28183c5089e 0x1b7c35882b309d2) (w 0x1ab42458491023e 0xd0c1ac80fd105a 0x16240dc821300ee 0x1bfc39586a703fe)) (q (w 0x184376861b0a7a 0x16343554077800a 0xacc1ff8029023f 0xdf4367402980c2) (w 0x14030853306fe 0xdf4299413f86b2 0x18341ac813f035a 0x4fe03080050a7a)))))) (q (q (q (q (q (w 0x61400d80fb0165 0x13b4133826107d2 0x140c33284d909ae 0x76c10980fd08ce) (w 0xbd402d81ff0b12 0xb0c09f834f06aa 0x16b429e86ff032a 0x1574376861b0dce)) (q (w 0x6e03080050a52 0xf5a059c171109d 0x1d3a07dc1710272 0x102415540b38166) (w 0x8d408e866f0a82 0x1aa412d81010246 0x5c407d884f07ae 0x1a403a80b30d36))) (q (q (w 0x1dc02d806f0eda 0x1b9c2d681950d4e 0x18400285290aba 0x1abc1bb86aa80d3) (w 0x2041ac838106fe 0x213c32f83d70ec2 0x3bc1eb406f82e2 0x47c357407582d2)) (q (w 0xf942bf83ff0aca 0x183418b82f506b2 0xca41ab83550b5a 0x1aa416886e70a7a) (w 0x4d409c87610246 0x157403780750202 0x7d403080050162 0x3dc0f386aa80df)))) (q (q (q (w 0xd341e183ff078a 0x1dac1ce87b1060a 0x1f4c3b080010d52 0x1bc04580910d22) (w 0x1be19a8061000a 0x6ec1ed83310d59 0x98c4278265014e 0x644130825b01ca)) (q (w 0x8b439c80bf012e 0xa4c004800b015e 0x7fc2ae81b90c16 0x7d403080050a52) (w 0x22e02d867f032a 0x1d3c0c8883504c1 0x16242ae81db037e 0x1a6c119852903fe))) (q (q (w 0x2460ca8061000a 0x16c048808b00ed 0x1402d817d0cfe 0x822045c67f00c2) (w 0x18400286e70a9e 0xadc09340978202 0x37c32f817b0d56 0x1403086a90876)) (q (w 0x25c032864b0202 0x38c0fe40a78cfe 0x7dc0c8826104ca 0x3a4119874f0f3a) (w 0x25c03880a70d36 0x162c33f81950202 0x1403085290aba 0x9940ee83ac812f))))) (q (q (q (q (w 0x1e7422c819104c2 0x157411981170e9e 0xe1439340a78a52 0x6e40dd828f0606) (w 0x7ec01486b0815f 0x1abc1e583810d5a 0x2bc3a5821703c6 0x6541338265030a)) (q (w 0x162c37385ad066a 0x1403086a90a52 0x2be2a185c10d36 0xa3414a843d0e4d) (w 0x19bc057825b045a 0x5ec35584a3056e 0x564071865f106e 0x1c4294855d01be))) (q (q (w 0x29c34d80650c96 0x1840ca86a900d6 0xa43934071800a 0xf2c33783810d5a) (w 0x85c0f182b70d5e 0x20dc0bd81850d56 0x8d442781f7051a 0x64c02b822d045e)) (q (w 0x1a6c038826104be 0x194035864b014e 0x1aa4294855d032a 0x572014c00500c2) (w 0x39413281850d2e 0x8b40c8826104b6 0x16240dc81db0526 0x25c014809103fe)))) (q (q (q (w 0x1b9c2a7867f032a 0x18435485290aba 0x1e541f44029800a 0x182c32f810107b6) (w 0x34c0dc80d901be 0x1b9c2d6809103fe 0xf0a02bc061000a 0x3c41ed840304a2)) (q (w 0x5400d82d70572 0xe8435786ab0f02 0x192c1ba838106fe 0xbd423d805700ca) (w 0xca41ab8355062e 0x1c004800f05a2 0x14f42d686ff0052 0x18400286a90dce))) (q (q (w 0xcd4045867f032a 0x1abc237882c8037 0x2042f783810d5a 0xe04357402985a2) (w 0x20b4161846f06aa 0x65403080050e02 0x69442c84a080af 0xa402b86ad0ece)) (q (w 0xbd430a402983ea 0xb0c236835709a2 0x1ab41d18461105a 0x6e410986cf0e8a) (w 0x192c03281ff0b12 0x14f437f87c70052 0x65403080050036 0x1da00dc08b0cfe)))))))) (q (q (q (q (q (q (q (w 0x11a200dc01b0eda 0x1a437f82c508e6 0x65403080050a7a 0x13f441640298d4e) (w 0x172a02bc6ad0212 0x13c28080750e8e 0xf416182cb08d2 0x5cc1c886ab0786)) (q (w 0x10a435883db013e 0x70c19a81f503aa 0x98406c884f08fa 0x14a42ae874f00ae) (w 0x1429e86ff032a 0x1bc34d823300c2 0x1e2a01ec01b0052 0x192c01e86af089a))) (q (q (w 0x15743a7884f0166 0x1a6c41385290c12 0x65400d802900de 0x1bd200dc061000a) (w 0xdcc15d402986ce 0x1c046887c807b 0x15e0c482f2809f 0x203a032c1f30915)) (q (w 0x1960e880650a4e 0x1282034c0610155 0x2dc1f4406b890a 0x1b9c2d681110876) (w 0x1a6002806880df 0xae01580250e15 0x1c603080050875 0x35a03ac72f0e65)))) (q (q (q (w 0x142cd4077910e 0x22e00285528103 0x1e8a048c1cb0a25 0xd5204bc35700aa) (w 0x20e204fc20f0fce 0x27c26a407780ee 0x29e265846a813f 0x9da055c10d0cdd)) (q (w 0xa7429140af85ea 0x2fe274810a8167 0x1d62069c4610f99 0x197a06bc4010806) (w 0x8c01b40df81be 0x8e1e180ff05c2 0xd4a01bc2f506ad 0xb8c01e40e986fa))) (q (q (w 0x1b4a01ec479057a 0x3be3a2830b0406 0x161a078c0d90785 0x143431340fb90f2) (w 0x14f43e38481042a 0x3f600282fd00c2 0x1aba07fc00507cd 0x2fe35886ad017e)) (q (w 0x79a085c5910d5d 0x141e7833f0f4a 0x47e00285028223 0x130a091c0050a09) (w 0x142874127800a 0x4fe0028514826b 0x14420acc0050989 0x142294161800a))))) (q (q (q (q (w 0x646002863a82fb 0x136a0c9c0050a79 0x1441341b5800a 0x6ee0028700836f) (w 0x16620dfc0050c4d 0x1441941c3800a 0x76e00284148393 0x1e720f3c0050c85)) (q (w 0x1400841f3800a 0x7de00281fe8023 0x22320fdc005040d 0x1413e41fd800a) (w 0x81e00284ae83ff 0x7a2104c0050a61 0x143a841e9800a 0x856002833e841f))) (q (q (w 0x60a10bc0050561 0x141de4183800a 0x97e00284aa84a3 0xa2131c0050c1d) (w 0x140374029800a 0x1c1688708800b 0x9a643086a880df 0x64c13bc7c710c5)) (q (w 0x84438581b900de 0x1ee409c8061011e 0xfac0f085aa8423 0x9a41c98663063a) (w 0x200435384610aae 0x96c11786a90d5a 0x63c0808173109e 0x1bfc0a685ad0422)))) (q (q (q (w 0x64439681930f8e 0x1ee409c806f00c2 0x1a9c2b2866284b7 0x16b408086a90d56) (w 0x1b1c037825b029a 0x9f603087b90272 0x1adc203843f0239 0x9f436186bf0cee)) (q (w 0x1b1c007806f04b6 0x16b416985e30202 0x1ee409c8061029a 0x1f3c05684e280df) (w 0x1c3c36086390e0a 0x844017819900de 0x23c3dc8139000e 0x32047c76100df))) (q (q (w 0x124409f406f80de 0xbd413186390e42 0x1aa4434869d07fe 0xb4c31580010c96) (w 0x5a4041805b00c2 0x1bc063829501e6 0x23c34f82930006 0x3cc04787530d4e)) (q (w 0x1ab2041c6ad00de 0x1aa2041c08303a2 0x1d4c3d980018002 0x11ec047806f01e6) (w 0xe7400040838106 0x23c03780f30106 0x1bba000c08f0e7e 0x1be003808903a6)))))) (q (q (q (q (q (w 0x1ada041c25f0d4d 0x155a044c06104da 0x20b4351408f88de 0x4e61198108823b) (w 0x83a09fc82d0d59 0x12440b041998466 0x2ce20b80b2841f 0x1dc2108c173109d)) (q (w 0x115c356425b880a 0x754347869b0466 0xb6415282950f56 0x61c0e5802684bf) (w 0x2ae05586a8804f 0x1ac2131c69f0319 0x124c136427d8cf6 0x9f613e869a84db))) (q (q (w 0x1a2a00ac0150cfd 0xd5214ec5f3096e 0x6a204ec399013a 0x193c35086c50436) (w 0xd7c3b8858b0d86 0xaae0dc80808437 0xaf420f82e70f89 0x1b408a815c8563)) (q (w 0x184051825c822b 0x1e5c27242b588f6 0xc2c3f742b788ca 0xaf6124823a8573) (w 0x7440d587b704c5 0x9142f2813483a3 0x39c12a4245880a 0x98e161878081cf)))) (q (q (q (w 0x133a16bc4870fe5 0x18416942d980c2 0xb76030881885a7 0xd8408a882b01ad) (w 0x53440c856b0a9e 0x39c07a414d80c2 0x3d611284d481cf 0x5f2170c4610d91)) (q (w 0x1842b542d985b2 0xbf42f6880285c7 0x56e030815a85cf 0x5720afc06102bd) (w 0x184130415d80c2 0x75e03081d684c3 0x642179c06109e5 0x1840c9419180c2))) (q (q (w 0xc0e03085a08327 0x163a183c0610e35 0x1840dd430f80c2 0x6fe03081be8377) (w 0x148a18bc0610dc9 0x18439d432180c2 0x3fe03080fe8647 0x7ea194c0610815)) (q (w 0x18415941fb80c2 0x976030825c8567 0x822198c06107bd 0x1840f4420980c2) (w 0xcfe03083ea83d3 0x85a10ac0610429 0x184054421780c2 0xa603080288153))))) (q (q (q (q (w 0x2fa002c0610009 0x18408840bf80c2 0x2ce03080b28223 0x9b2041c0610105) (w 0x18414e426d80c2 0x86e030821a853b 0x45212dc06104b5 0x1841c1411580c2)) (q (w 0x6c60e681b080c3 0x36e34d80db0cdd 0x1bba0c3c1870339 0x1e046800700a2) (w 0x1eea028c1f30d35 0x1e046830d000e 0x15e404d81210ccd 0x182c10d408d861a))) (q (q (w 0x2c172834f06b2 0x12141cc804d00fa 0x23418683f907fe 0xeec003868f0ffe) (w 0x1a2a005c30d07fa 0x136342866b0662 0x2a432881950375 0x1cf425a854f009a)) (q (w 0xb0c1ac83730732 0xd5c07486d306a6 0x4b4080830d104a 0x121400581370096) (w 0x6ea025c0070d1e 0x6542a184710fca 0x1ab40cc86a5023a 0x17e40ae801301c6)))) (q (q (q (w 0x12d40c880710a9e 0x1a3c080803b066a 0x4f4242804b000e 0x66433e403b8016) (w 0x1a3c242803b0d0e 0x4dc09e8101000e 0x7843bb40078016 0x2e17e88030902)) (q (w 0xee2ab86ff0325 0x196a025c41f04a9 0xffc05c407d8602 0x7640c38218811b) (w 0x2e623184e08153 0x47603982c70689 0x4b635481170d35 0x1d6209bc4050565))) (q (q (w 0x454415814d078e 0x9820a6c4b50a9e 0x8643474187831e 0x67613e81f28333) (w 0x43a0ddc2270d1d 0x11412e410f80e6 0x72c34740438086 0x6ae0d5868e8397)) (q (w 0x1a3a00ac0150d55 0x10c0ae41cd83a2 0x746388868e8087 0x9a0ecc3ff07f5) (w 0xdb416e40278442 0x86e1ff83208433 0x5f61ad841302f9 0xb0403a83ab0e51))))))) (q (q (q (q (q (q (w 0x1d62138077110e 0x88622d8659075d 0x107c390827d0895 0x11241ee83ff0842) (w 0x14e41e3818284ab 0x20aa0bec17d087e 0x1d64157835100da 0x3940af41838bba)) (q (w 0x10bc0878070855f 0x3940718542821f 0x14127410f821e 0x85c009825d0902) (w 0x12042ce83250022 0x82e105868e8023 0x2ba15bc4fb056d 0xf3425240af8722))) (q (q (w 0x1292163c609078e 0xca42c1843f078e 0xf340ed42e586ca 0x101412d82f3078e) (w 0x120a0edc2d30c56 0xa22179c1bd0936 0xac41c385f106aa 0x18c40b851f0406)) (q (w 0xbba031c1d30952 0x74e213841f0962 0xac618d8495024d 0x167404180ef0d51) (w 0x147c42683ff0c96 0x12a425f8077102e 0xaa203bc72505ea 0x41c03a866f044a)))) (q (q (q (w 0xa540408101025a 0x1b7c19681b900ee 0x12d42d6869b03aa 0x7741d6807080ef) (w 0x12041e5804704ea 0x90c0c885f90346 0xc6c19282d881df 0x90c07781e5086a)) (q (w 0x68c21c805f0d36 0x4b2112c1910bf2 0xaa615a81010c26 0xb8c177c4ff0271) (w 0xfe4096430d8d36 0xffc02883458202 0x120417a830d00a3 0x1ab4051843900be))) (q (q (w 0x78415483128697 0x8c408442a98d36 0xc74154843509da 0x8941a5830d07fe) (w 0x1dc05186ad0346 0x17e425f86b10d36 0x17c05885510322 0x7ac03a42258872)) (q (w 0x204080812d0096 0x1c940dc8063052a 0x1a6c0ea86df065a 0x18e390851e8097) (w 0x10d4192831f0b3a 0x90c077849103ca 0x12d42d686b1052a 0x17e40d1843900be))))) (q (q (q (q (w 0x107c1a240ef8322 0x8c40ff41eb825a 0x2d603881c3016a 0x4b40f580af0edd) (w 0x3bc05a81ff8202 0x12c05186ad0346 0x1ac434d82250d56 0x6443cd85f9097e)) (q (w 0x1aaa077c43900be 0x612025c0770096 0x13b405b84410b72 0x57408484e50026) (w 0x9d40ee827100e2 0x1a6c24083cb008e 0x1e6c2fc84b50a9e 0x28c21c805f0322))) (q (q (w 0x10ac3f940778d5a 0x4b408382cd0cde 0x15da05bc69b0202 0xc6c16d8699078e) (w 0x1f5c0c2c2d905c6 0xa5403b849103ca 0x10e402f86b1097e 0x111a03bc6ad0146)) (q (w 0xb6c1e387591056 0x1cb416c82e30636 0x1204023869b0322 0x1441e5843900be) (w 0x10e402f848105ea 0x19ba023c6ad0146 0xaa409681070856 0x1fca028c69b0626)))) (q (q (q (w 0x45c08384190742 0x45e1ff86b10d36 0x5740098237049d 0x45c03880810386) (w 0xc7425386050aea 0x11c2488051030a 0x153c25f869b00ee 0x17c0588551096a)) (q (w 0x1ab405180ef0872 0x1a9a023c6b10096 0x139c0748167067e 0x9c40ae810900b6) (w 0x12041e582f504ea 0x10e402f84b50a9e 0x14614a86ad0146 0x9a2031c0630d61))) (q (q (w 0x4417a847f01d2 0x57402d806307ba 0xa540288491016e 0x16b42a784bf0d36) (w 0x28c21c805f096a 0x1aac358804b0d5a 0x7fc34d4011808e 0x10e402f81910f36)) (q (w 0x11d438e803a80a3 0x2d434781b900b6 0x144128808102ba 0x1ab402386ab0022) (w 0x12d42a7804b0146 0x1aa2008c6b10d36 0xd54095805b042e 0x49c19288228077)))))) (q (q (q (q (q (w 0xec1ac82d905ba 0x42c23382c3003a 0xb4c30486af08de 0x1a9c35581910bf2) (w 0x1d9c043806a808f 0x15ca025c101025a 0xc9c04540518802 0xc2c0dc86a9025a)) (q (w 0x1a6c244848b05ea 0x57203bc4b50b5a 0xb0c0258781108a 0xd641b7803b0c96) (w 0x1dc2488437024e 0x1aac17286a7008e 0x178c357846f0d36 0x12d42a782d30c12))) (q (q (w 0x11ec00881910bf2 0x192c0bc80da808f 0xec35383690672 0x44357869b0586) (w 0x7e201dc359008e 0x12d42a7815d00b6 0x1a9a025c18f0426 0x19bc18581790fee)) (q (w 0x12c096810703d6 0x10dc093803b0f02 0x1824357846f0d36 0x440c885f905a6) (w 0x1fca01dc6b1008e 0x1dbc20f85190756 0x7a025c101025a 0xe4c020831f05d6)))) (q (q (q (w 0x1cd40fd859d05aa 0x1ac4031851f07fe 0x124422484b50b5a 0x2040dc848a803f) (w 0x574009801f052a 0xec248804b00e2 0x1ac434d847b008e 0xd1200fc4b50a9e)) (q (w 0x19bc2158853015e 0x1a6c080812d020e 0x10e402f81910f36 0x1a9c21f814c8077) (w 0x16ea023c2d30bc6 0x150406b807b079a 0x142ce81c1038a 0x16b416985e3056a))) (q (q (w 0x11c19a8037096a 0x17c35682b10d36 0xb0c16986090872 0x11bc0518467003a) (w 0x7602d81910bf2 0x160c21f83c70305 0x11e34d86a70652 0xde02d80370569)) (q (w 0x1c01b81c10331 0x1a6c00e86a9008e 0x10e402f82b10bc6 0x42c16182d30c12) (w 0x1abc2378467031e 0x16c03881910bf2 0x28c356803b02ba 0x7625a854f0d62))))) (q (q (q (q (w 0x1f441e582130415 0x5ec06f4047886e 0xec03881570886 0x67a025c0a30d5a) (w 0x12c01b81b90382 0xec0ae805b0586 0x119c0c784b50a9e 0x28c0c885f908de)) (q (w 0x48a01bc6ad0d36 0xa5427380b50346 0xf7420f80630a32 0x1aac0238491006e) (w 0xec0ae805b003a 0x1ab40858467031e 0x17e402f801f0146 0x11bc304861b0a9e))) (q (q (w 0xb4c25a81910872 0x1a6c35880110d5e 0x9cc10d83f68023 0x13a40df84e10722) (w 0x7608081910f36 0x5841ff82730ba5 0x7e08084e90566 0x1dc353810f02f9)) (q (w 0x44c00e801f0922 0x18ac2f180110d36 0x760c8879b05a6 0x13a434d823309c1) (w 0x207a01bc1910f36 0x48c08f83cd0a8e 0x104c207829b0b56 0x1a6c1598161052e)))) (q (q (q (w 0xb4c315861b09d2 0x1b411b85428077 0x6e4353808b02fa 0xec248848b00ee) (w 0x1c40ae8013006e 0x1a6c0ed86a9003a 0xb4c2f1801109d2 0x12fc23d84b50a9e)) (q (w 0xd0c1ac83d0803b 0xbd418586a700ce 0x5e41fc84910c96 0x41c12a866f003e) (w 0x18ac34d8101025a 0x1e6c25a85cd05a6 0x5dc06f40378322 0x1a6c35481b50cde))) (q (q (w 0x15442d682d30c56 0x11e25a80710162 0x5e4269827d041d 0x1a3c325838b044e) (w 0x55c353876d0606 0x1f6a025c15d0a16 0x16c023804b06fa 0x74355803702ba)) (q (w 0xb4c315801109d2 0x14e200ec4b50a9e 0xf1c1e6849f0a8e 0x11bc304803b06d6) (w 0xc5c169861b101a 0xde00884e90d5e 0x127424f826b0341 0x4b4083866f003e))))))))) (q (q (q (q (q (q (q (q (w 0x1e6c169862b0d36 0x6d4219401f8322 0xb4c315869b0d52 0x12d405885510b5a) (w 0x1a9c18184228077 0x152c1b887da808f 0x16c32f803b008e 0x7c038815d01f2)) (q (w 0xc5c40680370d56 0x13a4285801d0d5e 0x153c169861b0022 0x442748139096a) (w 0x96439140118d36 0x1cd4418401d8952 0x4cc2c980e8803f 0xb1c16c403786fa))) (q (q (w 0x42a01dc2d30652 0xc0c32740478146 0x18e03982ae8097 0xe4401c86350a31) (w 0x19e27084e509ce 0x1e02039c3c708b9 0x3940cb842f002e 0x86200bc1910bf2)) (q (w 0x21c04f4077879a 0x11422240818702 0x1552022c06d02ba 0x1b600980790a76) (w 0x88425485f10255 0x25415c407988b6 0x197412e406b80d6 0x6443cd84e50722)))) (q (q (q (w 0xf2c10987a6810f 0x22e0e081a9105a 0x191432b80290ce1 0x198420b81e6812b) (w 0x48a04ac209012a 0x8cc274874f0172 0x24e049868e815f 0x1a3a05ac1cf0d1d)) (q (w 0x80c34740b7840a 0x35e111868e8173 0x1a3a06dc2010d1d 0x1bbc34740e58712) (w 0x3be38b868e81d3 0x1a3a07cc73f0d1d 0x1b0434741078efe 0x45e3fe868e8227))) (q (q (w 0x1a3a08fc7530d1d 0x1c1434741238f82 0x4b640a868e8257 0x752099c5d90d1d) (w 0x2084347414d83ea 0x586235868e82af 0x1a3a029c0530d1d 0x1a3434741678dae)) (q (w 0x65e0d8868e8307 0x1a3a0d0c7570d1d 0x203c34741a38656 0x6d619d868e8363) (w 0x1a3a0e0c41d0d1d 0x13ac34740bb8176 0x73e387868e8387 0x1a3a0eac4b90d1d))))) (q (q (q (q (w 0x29434741db8a5a 0x7962ca868e814b 0x1a3a0d3c1a70d1d 0x194347404f809e) (w 0xae015868e80cb 0x1a3a048c0910d1d 0x27c34740a7814e 0x7ae3ae868e813f)) (q (w 0x1a3a013c0270d1d 0x4347406f80de 0x7d63f8868e8003 0x1a3a0fcc6f70d1d) (w 0x3d434741fb8ff6 0x2a6054868e81eb 0x1a3a040c0810d1d 0x4433f41ff8ff2))) (q (q (w 0x2140ca82628403 0xdbc109864b0342 0x1244093815906b2 0x14aa042c46f0916) (w 0x56608f816b01b2 0x11340fb806d04c1 0x4640558159032a 0x6e406281010236)) (q (w 0x18242ae85f9010a 0x8cc0db80b10322 0x1a6c35586af0d52 0x1ac19a82010022) (w 0xec353406b8402 0x11ec35586af02c6 0x16201dc06b0a16 0xc641f2866f07fe)))) (q (q (q (w 0x40413f85a30b5a 0x1f4c3548233023e 0x1e4254869b0d56 0x6e439282f500de) (w 0x80401d814d0dbe 0x1d405c816880b3 0x1a6c3e980c50202 0x53436f81b900de)) (q (w 0xec02c806b81ce 0x74095403b8402 0x19bc0b5884e803b 0x186c35580b3015e) (w 0x1e6c058855d05a6 0x1a6c01d86b10322 0xdf400e403b8402 0x3140dc8130803b))) (q (q (w 0x2941cb80ab0e9e 0xaac246405982de 0x107c1448295021a 0x124428c851b0e42) (w 0x1643538369024e 0x5bc0ba866f0c96 0x142c224880d09ce 0x1574169861b0c12)) (q (w 0x1abc108846f0162 0x1a6c100803b00de 0x16400e806a80b3 0x7600d82010076) (w 0x1574169861b015d 0x1a6c0c8879b0162 0x80401d82110d62 0x11c437d401d803a)))))) (q (q (q (q (q (w 0x58c12d86a88077 0x221433740598d62 0x1b60dd808080d7 0x1be41780830c95) (w 0x1aa03ac0a50cfd 0x1aa419481c9079e 0x1aac35781630d4e 0x16602c86aa80d7)) (q (w 0x31408083c1023d 0x2940d381b9012e 0x19a03cc01d072e 0x58c05182d907fe) (w 0x2060c8879b0d56 0x1b0c36482e50d6d 0x20e16986090bc6 0x1e400e82330101))) (q (q (w 0x1e403582010d36 0x672035c69b0402 0x61a040c101024a 0x1c08f819901b2) (w 0x762003c01d072e 0xc242c184e505ea 0x1abc35386ad0146 0xb4c2f186ab0d62)) (q (w 0x10e402f81910f36 0x2c42ae8081000e 0x1a6c1198201003a 0x15c06a400780d6) (w 0x210c3c7838f02aa 0x3cc07780550092 0xb413080a9031e 0x47c0b5816d01b2)))) (q (q (q (w 0x9e4080829504fa 0x69c0dc8097018a 0x2c42a8855d072e 0x1a6c1198201003a) (w 0x1c02c800700d6 0x28c033400780d6 0x740c8879b083e 0xb634d8233000e)) (q (w 0x10841fa80df00d1 0xbd4337839102ee 0x28c184827b09ca 0x1ac435780750d5a) (w 0x6443cd80b10aa2 0x1c00e843900be 0x126016869b0466 0x14e41ae8471061d))) (q (q (w 0x1f427782f9021e 0x1ab405181390612 0x1ac435786a70cfe 0x1a6c00e843900be) (w 0xea02ac049005a 0xc8c17c830f043a 0xc2427884ef06d2 0x28c09c864b05e6)) (q (w 0x1ac435786a70d5a 0x1540ba843900be 0x7434d802d0092 0x1e41004007800e) (w 0xb1437d402d8d36 0xe942c885b909da 0xcfc2728497092a 0x1a9c35680a30272))))) (q (q (q (q (w 0x1e6c11985f90d5e 0x1a6c003801d0322 0x34c3564007805a 0x1ac435786a70d52) (w 0x6a426087d0805b 0x1abc35680a3027e 0x17e4058858b0d36 0x7421c805f0322)) (q (w 0x213c1144007800e 0x740dd817103f2 0x4433f80070d36 0x6f414c82788077) (w 0x9940b5821f0cde 0x63c3a7884f04ce 0x1ab425f821303f2 0x4433f8007003a))) (q (q (w 0x15442ae869b0466 0xe5c0fa811e8093 0x42405182b680ab 0x1a9c1b382dd078a) (w 0x111c0c780d900aa 0x157434d82330e9e 0x6443cd85f90162 0x15941864059803a)) (q (w 0xbbc16e405f80ea 0x16402f86a706ce 0x192c34d80110cfe 0x74058855d0076) (w 0x1a9a02cc00704be 0x3640c7802900aa 0x197c295874f079e 0x192c02c816b109e)))) (q (q (q (w 0x97c058855d0076 0x1c008867f003a 0xa6355869b0466 0x16c29f80330141) (w 0x6e40e2819f0a82 0x3143318299028e 0x74c35480ab03e6 0x7bc353818d047a)) (q (w 0x63c33781f900aa 0x3640b7801901ba 0xec325852b0e9e 0x15642ae80490b5a) (w 0x97c0db80b1096a 0x197c42782330d5a 0x4433f802902e6 0x4600e80070d36))) (q (q (w 0x17e4058858b0115 0x4434d80070322 0x422003c01d0d5a 0x1a6c119801182a2) (w 0x10a003c01d000e 0x66058857100ba 0x1ab435880a30611 0x9bc003401d8d5e)) (q (w 0x31c28b88688053 0x21ac0ab886d001a 0x10dc3574033800e 0x2430581330426) (w 0x124443580650066 0xb4c304800710da 0xee049800c8067 0x10e003830b03a1))))))) (q (q (q (q (q (q (w 0xb72024c19b0ce5 0xac41a7835900e6 0x1dc23782f50586 0x1aac05182b50216) (w 0xb4c30486ad0d5e 0xcd40c987c70dfe 0x10ac12484f880ab 0x16600382a70ac6)) (q (w 0xd5c0f683ef0fe5 0x13d4168809303aa 0x4ec33984f9001a 0x1c05a81cb050a) (w 0x17e0dc805480bb 0x40c20840678066 0x10fc034c583067a 0xad4353866f0216))) (q (q (w 0x1abc33f86ab0146 0x2c42b882d30bc6 0x164035c1930dfe 0x16628580830372) (w 0x10ac42984870a41 0x4bc15381050ac6 0x19c02c4073800e 0x16600381cb0066)) (q (w 0x4c42de805b0205 0x5c03b808f0592 0x1aac051866f0216 0x15c435686af0cfe) (w 0x19e0c986ff0162 0x15ec0e34075866a 0x6b4093841103c6 0x11403b846f0b06)))) (q (q (q (w 0x1a9c0b1806b0cde 0x178c357867f0d56 0x2c42b882d30c12 0x11601481930e56) (w 0x1b44285806b8106 0x1643688075000e 0x1a2a02cc0070066 0xf8c12e859100d2)) (q (w 0xb4c2f1846104da 0x1f1c37f80b10ae2 0x40a034c0770326 0x5f4198825d066e) (w 0x1ae434486cd05c2 0x15c416985e300d2 0x9b435840698162 0xb8440581be80ef))) (q (q (w 0x4bc3d9839100ee 0x1c35680690cde 0x1a435d83ca80d3 0x6e405a805f0d5a) (w 0x4bc0334069800e 0xcd405f8295051e 0x1c02c803300d2 0xa3c097804480cf)) (q (w 0x1ab403480bf052a 0xcc02c8067000e 0x3e400187b28067 0x116003869f0526) (w 0x1a02cc26d0d15 0xa8c00340678472 0x1de150800680d3 0x1a03cc86b000d))))) (q (q (q (q (w 0x4ec003407d827a 0x21609780068103 0x1a045c287000d 0xa2c003408f8506) (w 0x29614780068143 0x1a054c291000d 0xa9c00340ab851a 0x2ce1498006815f)) (q (w 0x1a062c1cb000d 0xa0400340b5816a 0x356152800681a7 0x1a06ec285000d) (w 0x31c00340e78f62 0x3be07c8006818f 0x1a079c0290eed 0x1efc00340f9820e))) (q (q (w 0x41608980068207 0x188a083c6d9000d 0x1e4c00341098052 0x43609680068217) (w 0x1a087c133000d 0x91c00341139082 0x46e3cc80068233 0x1a029c053000d)) (q (w 0x60c003411f82ce 0x49e0cb8006824b 0x1a095c24d000d 0x68c003412d90da) (w 0x4c60d88006825f 0x1a099c1b5000d 0x6ac00341398382 0x4f60f680068277)))) (q (q (q (w 0x1a09fc869000d 0x73c00341478386 0x5463058006829b 0x1a0aac513000d) (w 0x194003404f809e 0xae015800680cb 0x1a048c091000d 0x7ac00341598d3e)) (q (w 0x9e013800682c7 0x1a000c001000d 0x7ec00341678efa 0x1e0e6800682d3) (w 0x632005c0290015 0x7bc397402981ca 0x9c034818d027e 0xde423b80f482d7))) (q (q (w 0x1dc0c6813f084a 0x197a0b6c163004e 0x13dc07582e3079e 0x5b40898253073a) (w 0xcc055816302d6 0xd5404683f681d7 0x76a046c2d10732 0x234160411383de)) (q (w 0x24c06787bb060a 0xfe2046c03301d6 0x63418a81ef0e5e 0x2d403c8069084e) (w 0x193440482c081d7 0x6340f7813308ee 0x1e43d9839900ee 0x9c05580eb016a)))))) (q (q (q (q (q (w 0x1be0dd806e80ef 0xab2099c0790f5a 0x3ac03b81330312 0x9c05586ab011a) (w 0x3c403840778066 0xd6416e804d078a 0xb4416083550732 0x24c067809303aa)) (q (w 0x1b84355804d8066 0x24c08980cf031a 0x14da046c033004e 0x8428e816504ae) (w 0x48c31f88430482 0x3406e86e1059e 0xcc04280b50102 0x3ae0dd81808043))) (q (q (w 0x57427387490d0d 0xf0c02d851d0722 0x48c31f80210482 0x15c437082cf01d6) (w 0x340c8879b0162 0x37404280b50102 0x8601980790202 0x16c0ae83cb0d0d)) (q (w 0x6341f680bb0922 0x6e401980270042 0x20400680b10ae2 0x1e408080dd016a) (w 0x57419b82d88043 0x19fc353882f04ba 0x2c42b880a30d5a 0x3404681b90042)))) (q (q (q (w 0x37404280b50102 0x1dc35580790202 0xd341a3809e8043 0x1ecc11f83330786) (w 0x32c033810b01ce 0x2d401981630e72 0x1e401080d30116 0x27e116801080ef)) (q (w 0x8ec06980cf0dc2 0x1dc04980790012 0x5fa05dc0330042 0x1b841da83bf006a) (w 0x92c069810300e6 0x2d400487b30476 0x1b2a01ac0790116 0x1e6c272803509d2))) (q (q (w 0x1ecc1c8819103d2 0x1e401980770176 0x84045822d016a 0x51c03786aa8043) (w 0x10c05080b3010a 0x54c0734035825e 0x47c0a881590196 0x178c011809480e7)) (q (w 0x1de10482d3078a 0x15c4342804b0d69 0xac12580b100ee 0x8ec08c81bb03de) (w 0x23c08783f1001a 0x1cc08080850102 0x4bc0ab848f006a 0x10c0108033004e))))) (q (q (q (q (w 0x5841a480f48057 0x8fc0c6802907fa 0x1140ac80b30196 0x3201ac02702a2) (w 0x40411f8069009a 0x43c040807d010a 0x1aac0198021006a 0x1a40c6404b8056)) (q (w 0x9c355804b00de 0xd408781ef010a 0x12e01980210056 0xb8c0f383c50ac1) (w 0x1b841ff82d30bc6 0x4412580270a6a 0x8b4006808d0d56 0x12c08c80a10236))) (q (q (w 0x20408781bb03de 0xd4080808500fa 0x8601580210066 0xae02d815d0cfd) (w 0xd3400187910029 0x494247815902a2 0x5603c8581000e 0xce069806709f1)) (q (w 0x1d201ac01500bd 0x5401a80a5015e 0x142c1348082802b 0x6e40c987c7006b) (w 0x8400a80ef020a 0x294057806a8097 0x3bc00a81050096 0xb200ac0210a16)))) (q (q (q (w 0x4da016c1930f8e 0x1aa400e86b108fe 0x64c35687c700aa 0xb200ec6ab00ca) (w 0x8400a801d00ca 0x104071807a802b 0xa7c18383e500e2 0x15943378017028a)) (q (w 0x2c42b886a90cfe 0x12d42d682d30bc6 0x160a00bc50b015e 0x178c05780170aca) (w 0x17a00bc6af05a6 0x204c3d1401d80f2 0x15c40ae805b08c2 0x1060c986ff0162))) (q (q (w 0x102025c3c90539 0x7fa020c04b009e 0x3402b802f015a 0x4c4063811b03ca) (w 0xbe032804f002e 0x79400680b709bd 0x13c00b80c701f2 0x1ab402086ae801b)) (q (w 0x404010802f001a 0xb2006c01d002a 0x1f1c0dc8079006a 0x7600680210326) (w 0x282017c1a50209 0x55400b80c70092 0x54006802f003a 0x84017802d0042)))))))) (q (q (q (q (q (q (w 0x36355800d002a 0x5601780ef0209 0x1a00bc6690111 0x56c0af810100b6) (w 0xa410681b2803b 0x12a409c812b031a 0xd34003402d80f2 0xf941c881010786)) (q (w 0x7406c82f507c2 0x18cc31585710ba2 0x10141228135078a 0x124435486b109d2) (w 0x9c016848b091e 0x19fc010800d00f2 0x7601080150d56 0xec416c80af0ac9))) (q (q (w 0x12441bd807f06b2 0x1ab415a83cb05ea 0x184014402d8372 0xbe2858069028a) (w 0x2dc0a182ed0045 0x79429a824b0cbe 0x31c08c81ef05ee 0x294050811b0222)) (q (w 0x2c42b8802f01f2 0xb4013806d009e 0x74010867f0d52 0x1bea011c6ab001a) (w 0xf341e3849b0932 0x3b41e585b9045e 0x1ab405180110d62 0x422016c1930dfe)))) (q (q (q (w 0x8bc09b80190936 0x1ac4325802d0b72 0x1bfc35680a30022 0x6603686a90326) (w 0xb601381610f51 0x8c00680190cfd 0x663558021003a 0x3ca011c0210d51)) (q (w 0x454031800503c2 0x28c17e833f10be 0x15c401186a70d5a 0x840c987c70162) (w 0x612002c01d0032 0xb9c0f0860300a2 0x10fc17e81fd0902 0x1a0c340878310be))) (q (q (w 0x178c3e380050d0e 0x12fc01082d30326 0x142c00e8019001a 0x45411a8542800b) (w 0x1aa4008817d00c6 0x2c42b886b10d4e 0x2a006c2d30bc6 0x3433f4023872a)) (q (w 0x7400c8021000a 0x8c07e40058d56 0x28c356811500c6 0x2c42b886b10d4e) (w 0x432006c1930f8e 0x2a00cc18d01aa 0x2e17e8461023a 0x1a2a002c0010009))))) (q (q (q (q (w 0x41c14a8321085e 0xd541e1805b01b2 0xffc090809b0596 0x59c09f876f10de) (w 0x760b18005073a 0x8b4001876f0021 0x1400e81590166 0x4841fb40038086)) (q (w 0x24c1688355013a 0x58a001c0050006 0x1492008c07905f6 0x1dbc20d874301ae) (w 0xe7409f818d0132 0x1c2c0812d024e 0x44022815102b2 0x46001800501de))) (q (q (w 0x7620f82d707f1 0x2ac1168461010d 0x6e435680bf052a 0x1ecc0028399003a) (w 0xc077815100f2 0xc2010c0110012 0xba417880b901b6 0x1f1404d82ff0682)) (q (w 0xed41dd802101c2 0xe6400e80c5077e 0x54407780790f66 0x1400180110012) (w 0x145c438845e8007 0x8fc0b0883a8023 0x564106801100ca 0x1c08f848f025a)))) (q (q (q (w 0x332003c079002a 0xe428f83b301a6 0xedc41882bf027a 0x25c39a83bb0782) (w 0x2aa00ec0b50fc2 0x19fc0ae850b0966 0x12d42a7801d00b6 0xcc0018005000e)) (q (w 0x140628003000e 0xd8c43a85c4803b 0x25a010c37d0752 0x740b1809305a2) (w 0x1400180070042 0x6e413b8192803b 0xc600280070047 0xce1e188050a49))) (q (q (w 0x76001801d0061 0x2fa018c0590d0d 0x1c0558035852a 0x25c16180468073) (w 0xe2020c1930dfe 0x14003801d013e 0x3ec25d40398006 0xdf401b80b909a6)) (q (w 0x1400180070072 0x210a00ec01d018a 0xe63d487ad035e 0x14003801d0045) (w 0xbc354401d8006 0x2a2011c091014a 0xbe05f8295013e 0x7401780230cfd)))))) (q (q (q (q (w 0x1400384b50a9e 0x8401940238006 0x32c0618019047e 0x56405980f70012) (w 0x1400383a902a2 0x213c0eb86b08013 0xd0409483c507b2 0x1aa200cc37d007a)) (q (w 0x7bc00c867f001a 0x740118009005a 0xe0018005000e 0xf0a003c07900b9) (w 0x37c1ec82d1013a 0x1a22004c07101b2 0x1c004800d8062 0x1404081630126))) (q (q (w 0x1e40dc80030202 0x1f841db801e800f 0xac05a80790f46 0x1433984f909ea) (w 0xc06e80c50202 0x1c03c84b50a9e 0x57402d80408033 0x1e425a854f0202)) (q (w 0xc0038019001a 0x1eba003c0790372 0xcbc2cf40198126 0xdc16581290172) (w 0x20401082bb10f2 0x1c1be801902c6 0x1e0018079000a 0xf141ec82150cbd)))) (q (q (q (w 0x147c273813d0b0e 0x194200ec41f0ce6 0x5ec297865304da 0x574038830301be) (w 0x5c00684b50a9e 0xc0c325400d803a 0x16c01c81bb0d4e 0x5e25a854f02ba)) (q (w 0x2f411783010fd5 0x138412e85b90936 0x1a043c183cb037e 0x5c343868b0792) (w 0x58c007800d03a6 0x6e408080050102 0x1bfc00180dd018a 0x1c0c8879b0326))) (q (q (w 0x64c3e3886300f2 0x1e0dc8079000e 0x4ec18880250785 0x2b41c6822b05be) (w 0x14097842d08be 0x7c42c0848f0086 0x103422f400f825a 0x3c03280a7099a)) (w 0x4b408783ef07e2 0x3e0408005091e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1302574),(1,10604462126),(2,1835054),(3,11476910126),(4,68010157959550373112045594),(5,7343059252810270665414944552534026),(6,39881586514533944645943769784016781338),(7,1058466320365084718),(8,626469297404197724800308306109),(10,129207247683630),(11,623994626214467502537330384922),(12,114363101929518),(13,47),(19,16174653486),(20,810742502336348206),(21,157240767143962),(26,138554573144253),(27,9298244509317771944078),(29,932325396812218414),(39,13892673582),(41,8670951602726953517102),(50,138554573152302),(52,16980091061),(56,2080587798),(62,14698111115),(64,14698111123),(66,14698127515),(72,16979959854),(80,12617924778),(83,1085497817961938990),(96,8043492070650799120522),(100,14832787611),(104,10183021592041931055122),(111,10200801303),(114,93469830922286),(116,93468018917422),(121,1697298636805591089158),(127,43432789884945),(135,986385086827159598),(139,113809252540462),(141,12617941162),(150,15839617070),(160,981871590655615111),(166,129204428587054),(174,157232243359758),(180,129202146820142),(201,424),(259,911200040096166688525549699102),(262,119860794843279),(350,139102986330258),(361,413),(518,1085496718383653081),(602,428),(672,213856219643910),(679,3514655),(710,1085496717913850063),(742,3514703),(791,157232243359769),(857,8634058125023820988551),(995,3481963),(1073,1630431722599989290),(1080,1058469622054510795)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2460556 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (w 0x192a00ec1170051 0x37c0bd86a701fe 0x1400e867f00e2 0x1a400180810202) (w 0x24420f82bd0142 0xc0038081000a 0x16c00480e8803b 0x2625a854f02ba)) (q (w 0x24344846f040d 0xda004c2d30c12 0x43c10980090076 0x20403e8101000a) (w 0x740018007001e 0x52431780d08013 0x156c0ee81df0296 0x3401f854101e6))) (q (q (w 0xd408d818b047a 0x57403880e30026 0xb4c2b38101000a 0x3c00484b50a9e) (w 0x21400e866f000e 0x19fa006c67f0006 0x240068027002e 0xc080800f003a)) (q (w 0x5e41154009800e 0x5a4072814d0282 0x117c2188052801b 0x21c4006820d0022) (w 0x4b424780650122 0xd3406083c2801b 0x163407480c9029e 0xdf40538019081a)))) (q (q (w 0x14247812d001a 0x1acc0744005809e 0x12d42a7802b009e 0x1c0018101000a) (w 0xfc00540058012 0x218c35486ad0d4e 0x64c3e384b50b9a 0x1c40ae80e3002a)) (q (w 0x40433f84b50a9e 0x400480050006 0x36 0x0) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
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
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1981 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  intro h32 h55 h59 h61 h80 h95 h96 h107 h123 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u123 Z3249 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u97 := (R (R Z4066 u32 32) u96 96)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have u124 := (R u127 (R u123 (R u107 Z3050 107) 123) 127)
  have u121 := (R u127 (R u123 (R u107 Z3056 107) 123) 127)
  have u115 := (R u127 (R u123 (R u107 Z3061 107) 123) 127)
  have u91 := (R u127 (R u123 (R u107 Z3063 107) 123) 127)
  have u27 := (R (R (R Z4035 u32 32) u91 91) u96 96)
  have u51 := (R (R (R Z4073 u32 32) u96 96) u115 115)
  have u57 := (R (R (R Z4076 u32 32) u96 96) u121 121)
  have u60 := (R (R (R Z4077 u32 32) u96 96) u124 124)
  have u113 := (R (R (R (R (R Z2538 u81 81) u97 97) u114 114) u115 115) u121 121)
  have good : Claims4 f s2460556 := ⟨⟨⟨⟨⟨(R u1 Z8 1),Z1156,Z2330,Z3810⟩,⟨Z333,Z1478,(R (R Z2721 u55 55) u61 61),Z3969⟩,⟨Z618,Z1868,(R u60 Z3091 60),Z618⟩,⟨(R (R u80 Z827 80) u96 96),Z2047,Z3527,(R (R u80 Z827 80) u96 96)⟩⟩,⟨⟨(R u65 Z117 65),Z1212,Z2359,Z3861⟩,⟨(R Z374 u16 16),Z1532,(R Z2774 u50 50),Z4056⟩,⟨Z645,(R u34 Z1916 34),(R Z3228 u125 125),Z645⟩,⟨Z970,Z2117,Z3594,Z970⟩⟩,⟨⟨(R u1 Z207 1),(R u18 Z1297 18),(R u63 Z2392 63),Z3886⟩,⟨(R u65 Z443 65),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2872,Z4132⟩,⟨Z666,(R Z1981 u55 55),Z3324,Z666⟩,⟨Z1038,(R u123 (R u107 Z2216 107) 123),Z3670,Z1038⟩⟩,⟨⟨Z304,(R (R u27 Z1367 27) u59 59),(R u57 (R u51 Z2499 51) 57),Z3928⟩,⟨(R u27 Z520 27),(R u98 Z1827 98),(R (R (R u57 Z2934 57) u59 59) u61 61),(R u27 Z520 27)⟩,⟨Z750,Z2016,Z3432,Z750⟩,⟨(R u18 Z1083 18),(R Z2297 u61 61),Z3756,(R u18 Z1083 18)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z1177 u95 95) u119 119),Z2336,Z3826⟩,⟨Z340,(R Z1494 u95 95),(R (R (R Z2747 u113 113) u119 119) u125 125),Z3977⟩,⟨Z622,Z1886,(R u60 (R Z3096 u59 59) 60),Z622⟩,⟨(R u82 Z907 82),Z2055,Z3540,(R u82 Z907 82)⟩⟩,⟨⟨(R u65 Z127 65),(R Z1229 u96 96),Z2364,Z3868⟩,⟨(R u80 Z387 80),Z1545,Z2781,(R (R Z4069 u32 32) u96 96)⟩,⟨Z651,(R u98 Z1932 98),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),Z651⟩,⟨(R u18 Z986 18),(R u98 Z2148 98),Z3613,(R u18 Z986 18)⟩⟩,⟨⟨(R u65 Z226 65),(R u82 Z1319 82),Z2435,Z3902⟩,⟨(R u65 Z450 65),(R (R Z1768 u33 33) u43 43),(R Z2884 u55 55),Z4158⟩,⟨(R Z692 u16 16),Z1988,Z3331,(R Z692 u16 16)⟩,⟨(R Z1048 u17 17),Z2236,Z3683,(R Z1048 u17 17)⟩⟩,⟨⟨Z310,(R u60 (R u27 Z1404 27) 60),(R (R (R u51 Z2619 51) u55 55) u59 59),Z3939⟩,⟨Z539,(R u98 Z1837 98),(R u60 (R u57 Z2966 57) 60),Z539⟩,⟨(R (R Z776 u95 95) u111 111),Z2021,Z3458,(R (R Z776 u95 95) u111 111)⟩,⟨(R u82 Z1103 82),(R Z2302 u61 61),Z3763,(R u82 Z1103 82)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z1181 u95 95) u119 119),Z2342,Z3833⟩,⟨Z344,(R Z1498 u125 125),Z2753,Z4022⟩,⟨Z631,Z1898,(R Z3199 u61 61),Z631⟩,⟨(R u27 Z922 27),Z2064,Z3574,(R u27 Z922 27)⟩⟩,⟨⟨Z139,(R u57 Z1242 57),Z2371,Z3876⟩,⟨(R u1 Z411 1),(R u63 Z1569 63),Z2788,(R (R Z4078 u32 32) u96 96)⟩,⟨Z656,(R u98 Z1943 98),(R u63 (R u60 Z3269 60) 63),Z656⟩,⟨(R u82 Z1008 82),(R u98 Z2160 98),Z3635,(R u82 Z1008 82)⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1329 82),(R Z2458 u16 16),Z3913⟩,⟨(R Z483 u2 2),(R u107 Z1790 107),(R (R Z2907 u119 119) u128 128),(R Z483 u2 2)⟩,⟨(R u80 Z710 80),(R Z2006 u111 111),Z3339,(R u80 Z710 80)⟩,⟨Z1064,(R u60 Z2243 60),Z3733,Z1064⟩⟩,⟨⟨Z317,Z1452,(R u51 Z2653 51),Z3949⟩,⟨(R u107 Z547 107),(R u98 Z1841 98),(R u57 Z2972 57),(R u107 Z547 107)⟩,⟨(R u80 Z808 80),Z2039,Z3467,(R u80 Z808 80)⟩,⟨(R u82 Z1115 82),Z2320,Z3787,(R u82 Z1115 82)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1188,Z2354,Z3854⟩,⟨Z348,Z1508,Z2761,Z4033⟩,⟨Z637,Z1905,(R (R Z3224 u125 125) u128 128),Z637⟩,⟨Z949,(R u107 Z2091 107),Z3579,Z949⟩⟩,⟨⟨(R Z193 u66 66),Z1267,Z2380,Z3882⟩,⟨(R u1 Z423 1),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R Z2802 u114 114),Z4110⟩,⟨Z660,Z1965,Z3318,Z660⟩,⟨Z1023,(R u123 (R u107 Z2206 107) 123),Z3644,Z1023⟩⟩,⟨⟨Z262,(R u27 Z1346 27),(R u80 Z2474 80),Z3919⟩,⟨Z512,(R u34 Z1802 34),(R u57 Z2921 57),Z512⟩,⟨Z735,Z2011,Z3392,Z735⟩,⟨(R Z1074 u81 81),(R u107 Z2256 107),Z3739,(R Z1074 u81 81)⟩⟩,⟨⟨Z322,(R Z1469 u61 61),(R (R (R Z2697 u114 114) u115 115) u124 124),Z3960⟩,⟨Z575,Z1855,(R (R (R Z3015 u114 114) u121 121) u124 124),Z575⟩,⟨(R u80 Z818 80),Z2043,Z3496,(R u80 Z818 80)⟩,⟨Z1135,(R (R Z2326 u111 111) u125 125),Z3803,Z1135⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z1158,Z2331,Z3813⟩,⟨Z334,Z1479,(R (R Z2722 u55 55) u61 61),Z3971⟩,⟨Z619,(R Z1875 u33 33),(R u60 (R Z3092 u59 59) 60),Z619⟩,⟨(R (R u80 Z829 80) u96 96),Z2051,Z3536,(R (R u80 Z829 80) u96 96)⟩⟩,⟨⟨(R u65 Z118 65),Z1214,Z2361,Z3863⟩,⟨(R Z377 u16 16),Z1533,(R Z2776 u50 50),Z4060⟩,⟨Z647,(R u34 Z1917 34),(R u63 Z3235 63),Z647⟩,⟨(R u18 Z972 18),(R u34 Z2119 34),Z3595,(R u18 Z972 18)⟩⟩,⟨⟨(R u1 Z211 1),(R u18 Z1299 18),(R u63 Z2396 63),Z3895⟩,⟨(R u65 Z446 65),Z1746,(R Z2880 u55 55),Z4136⟩,⟨Z669,(R Z1982 u55 55),Z3325,Z669⟩,⟨Z1039,(R (R u107 Z2218 107) u111 111),Z3675,Z1039⟩⟩,⟨⟨Z307,Z1394,(R u51 Z2598 51),Z3930⟩,⟨(R u27 Z524 27),(R u98 Z1828 98),(R (R (R u57 Z2935 57) u59 59) u61 61),(R u27 Z524 27)⟩,⟨(R u80 Z751 80),Z2017,Z3439,(R u80 Z751 80)⟩,⟨(R u18 Z1089 18),(R Z2299 u61 61),Z3758,(R u18 Z1089 18)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z1178 u119 119),Z2338,Z3828⟩,⟨Z341,(R (R Z1495 u95 95) u125 125),(R (R (R Z2748 u113 113) u119 119) u125 125),Z3980⟩,⟨Z627,Z1892,Z3177,Z627⟩,⟨(R u82 Z910 82),Z2057,Z3543,(R u82 Z910 82)⟩⟩,⟨⟨(R u65 Z128 65),(R Z1234 u96 96),Z2365,Z3873⟩,⟨(R u80 Z388 80),(R Z1547 u96 96),Z2782,(R (R Z4070 u32 32) u96 96)⟩,⟨Z652,(R u98 Z1936 98),(R u63 (R u60 Z3265 60) 63),Z652⟩,⟨(R u82 Z997 82),(R u98 Z2151 98),Z3620,(R u82 Z997 82)⟩⟩,⟨⟨(R u65 Z231 65),(R u82 Z1322 82),Z2436,(R (R Z3903 u32 32) u96 96)⟩,⟨(R u65 Z452 65),(R u107 Z1777 107),Z2898,Z4161⟩,⟨(R Z695 u16 16),Z1991,Z3333,(R Z695 u16 16)⟩,⟨Z1051,(R u60 Z2239 60),Z3684,Z1051⟩⟩,⟨⟨Z314,(R u60 Z1410 60),(R (R (R u51 Z2620 51) u55 55) u59 59),Z3940⟩,⟨(R u107 Z542 107),(R u98 Z1838 98),(R u60 (R u57 Z2968 57) 60),(R u107 Z542 107)⟩,⟨(R u80 Z804 80),Z2025,Z3462,(R u80 Z804 80)⟩,⟨(R u82 Z1107 82),Z2307,Z3764,(R u82 Z1107 82)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1182,Z2343,Z3835⟩,⟨Z345,(R (R Z1499 u95 95) u125 125),Z2755,Z4024⟩,⟨Z632,(R Z1900 u97 97),(R Z3200 u61 61),Z632⟩,⟨(R u51 (R u27 Z926 27) 51),(R u57 Z2070 57),Z3575,(R u51 (R u27 Z926 27) 51)⟩⟩,⟨⟨Z158,(R u57 (R u27 Z1248 27) 57),Z2374,Z3879⟩,⟨(R u1 Z417 1),(R u63 (R u27 Z1571 27) 63),Z2793,Z4104⟩,⟨Z657,(R u98 Z1948 98),(R u63 (R u60 Z3270 60) 63),Z657⟩,⟨(R u82 Z1009 82),(R u98 Z2163 98),Z3639,(R u82 Z1009 82)⟩⟩,⟨⟨(R u65 Z238 65),(R u82 Z1331 82),(R Z2459 u16 16),Z3914⟩,⟨Z489,(R (R Z1795 u97 97) u115 115),(R (R Z2909 u119 119) u128 128),Z489⟩,⟨(R u80 Z713 80),(R (R Z2008 u111 111) u119 119),Z3341,(R u80 Z713 80)⟩,⟨Z1065,(R u107 Z2250 107),Z3735,Z1065⟩⟩,⟨⟨Z318,Z1453,(R u60 (R u51 Z2655 51) 60),Z3951⟩,⟨(R u107 Z551 107),Z1850,(R u60 Z2978 60),(R u107 Z551 107)⟩,⟨(R u80 Z810 80),Z2040,Z3488,(R u80 Z810 80)⟩,⟨(R u82 Z1120 82),(R (R Z2323 u111 111) u125 125),Z3789,(R u82 Z1120 82)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1192,Z2356,Z3858⟩,⟨Z349,Z1509,Z2762,(R (R Z4050 u32 32) u96 96)⟩,⟨Z638,(R u34 Z1906 34),(R (R Z3225 u125 125) u128 128),Z638⟩,⟨(R (R (R Z965 u81 81) u91 91) u115 115),(R u107 Z2094 107),Z3589,(R (R (R Z965 u81 81) u91 91) u115 115)⟩⟩,⟨⟨Z194,(R (R (R Z1285 u81 81) u91 91) u121 121),Z2381,Z3883⟩,⟨(R u1 Z424 1),(R u98 Z1735 98),(R Z2804 u114 114),Z4113⟩,⟨Z663,Z1969,Z3319,Z663⟩,⟨Z1027,(R u123 (R u107 Z2210 107) 123),Z3647,Z1027⟩⟩,⟨⟨Z300,(R (R u27 Z1363 27) u59 59),(R u80 Z2476 80),Z3922⟩,⟨Z513,(R u34 Z1810 34),(R u57 Z2922 57),Z513⟩,⟨(R Z747 u16 16),Z2013,Z3412,(R Z747 u16 16)⟩,⟨(R u18 Z1077 18),(R u107 Z2258 107),Z3741,(R u18 Z1077 18)⟩⟩,⟨⟨Z323,(R Z1470 u61 61),Z2700,Z3963⟩,⟨(R Z588 u16 16),Z1862,(R u60 Z3085 60),(R Z588 u16 16)⟩,⟨(R u80 Z821 80),Z2044,Z3517,(R u80 Z821 80)⟩,⟨(R Z1151 u55 55),(R Z2327 u125 125),Z3805,(R Z1151 u55 55)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1161,Z2332,Z3816⟩,⟨Z335,Z1481,(R (R Z2726 u55 55) u61 61),Z3972⟩,⟨Z620,Z1880,(R u60 (R Z3093 u59 59) 60),Z620⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2052,Z3538,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩⟩,⟨⟨(R u65 Z125 65),Z1215,Z2362,Z3864⟩,⟨(R Z379 u16 16),Z1535,(R Z2778 u50 50),Z4061⟩,⟨Z648,(R u34 Z1922 34),(R u63 Z3236 63),Z648⟩,⟨(R u18 Z983 18),(R u34 Z2125 34),Z3596,(R u18 Z983 18)⟩⟩,⟨⟨(R u1 Z212 1),(R u18 Z1308 18),(R u63 Z2398 63),Z3896⟩,⟨(R u65 Z447 65),(R u51 Z1752 51),(R Z2881 u55 55),Z4137⟩,⟨Z671,(R Z1984 u55 55),Z3327,Z671⟩,⟨Z1043,Z2223,Z3680,Z1043⟩⟩,⟨⟨Z308,(R u60 (R u27 Z1398 27) 60),(R (R (R u51 Z2615 51) u55 55) u59 59),Z3931⟩,⟨(R u27 Z529 27),(R u98 Z1829 98),(R (R (R u57 Z2938 57) u59 59) u61 61),(R u27 Z529 27)⟩,⟨(R u80 Z752 80),Z2019,Z3445,(R u80 Z752 80)⟩,⟨(R u18 Z1094 18),(R Z2300 u61 61),Z3759,(R u18 Z1094 18)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R Z1179 u95 95) u119 119),Z2339,Z3829⟩,⟨Z342,(R (R Z1496 u95 95) u125 125),(R (R Z2750 u119 119) u125 125),Z4018⟩,⟨Z628,Z1893,Z3194,Z628⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2060,Z3546,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩⟩,⟨⟨(R u65 Z129 65),Z1235,Z2367,Z3874⟩,⟨(R u80 Z399 80),(R Z1552 u96 96),Z2783,(R (R Z4074 u32 32) u96 96)⟩,⟨Z653,(R u98 Z1937 98),(R u63 Z3266 63),Z653⟩,⟨(R u82 Z999 82),(R u98 Z2154 98),Z3632,(R u82 Z999 82)⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z1323 82),Z2437,Z3908⟩,⟨Z455,Z1779,Z2901,Z4164⟩,⟨(R u80 Z700 80),Z1997,Z3335,(R u80 Z700 80)⟩,⟨Z1053,(R u60 Z2240 60),Z3686,Z1053⟩⟩,⟨⟨Z315,(R u60 Z1414 60),Z2647,Z3945⟩,⟨Z543,(R u98 Z1839 98),(R u60 (R u57 Z2969 57) 60),Z543⟩,⟨(R u80 Z805 80),Z2028,Z3464,(R u80 Z805 80)⟩,⟨(R u82 Z1109 82),Z2309,Z3784,(R u82 Z1109 82)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1185,Z2344,Z3837⟩,⟨Z346,Z1500,Z2756,Z4025⟩,⟨Z633,(R Z1901 u97 97),(R Z3201 u61 61),Z633⟩,⟨(R u51 (R u27 Z935 27) 51),(R u57 Z2083 57),Z3577,(R u51 (R u27 Z935 27) 51)⟩⟩,⟨⟨Z176,(R u57 (R u27 Z1251 27) 57),Z2375,Z3880⟩,⟨(R u1 Z420 1),(R u63 (R u27 Z1572 27) 63),Z2794,Z4105⟩,⟨Z658,Z1958,(R u63 Z3272 63),Z658⟩,⟨(R u82 Z1011 82),(R u123 (R u107 Z2199 107) 123),Z3641,(R u82 Z1011 82)⟩⟩,⟨⟨(R u65 Z239 65),(R u82 Z1332 82),(R Z2460 u16 16),Z3917⟩,⟨(R Z509 u66 66),Z1799,(R (R Z2910 u119 119) u128 128),(R Z509 u66 66)⟩,⟨Z722,(R (R Z2009 u111 111) u119 119),Z3384,Z722⟩,⟨(R Z1070 u81 81),(R u107 Z2253 107),Z3737,(R Z1070 u81 81)⟩⟩,⟨⟨Z319,Z1455,(R u60 (R u51 Z2656 51) 60),Z3952⟩,⟨(R u107 Z556 107),Z1852,Z3010,(R u107 Z556 107)⟩,⟨(R u80 Z812 80),Z2041,Z3489,(R u80 Z812 80)⟩,⟨Z1129,(R Z2324 u111 111),Z3791,Z1129⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1201,Z2357,Z3859⟩,⟨Z353,Z1510,Z2767,Z4053⟩,⟨Z639,(R u34 Z1910 34),(R (R Z3226 u125 125) u128 128),Z639⟩,⟨(R (R (R Z967 u81 81) u91 91) u115 115),(R u107 Z2103 107),Z3591,(R (R (R Z967 u81 81) u91 91) u115 115)⟩⟩,⟨⟨(R u1 Z205 1),Z1288,(R u63 Z2385 63),Z3884⟩,⟨(R u1 Z426 1),(R u98 Z1736 98),(R Z2805 u114 114),Z4124⟩,⟨Z664,Z1971,Z3320,Z664⟩,⟨Z1032,(R u107 Z2211 107),Z3651,Z1032⟩⟩,⟨⟨Z302,(R (R u27 Z1364 27) u59 59),(R u80 Z2479 80),Z3924⟩,⟨(R u27 Z515 27),(R u34 Z1812 34),(R u57 Z2932 57),(R u27 Z515 27)⟩,⟨(R Z748 u16 16),Z2014,Z3427,(R Z748 u16 16)⟩,⟨(R u18 Z1081 18),Z2276,Z3745,(R u18 Z1081 18)⟩⟩,⟨⟨Z330,(R Z1471 u61 61),Z2707,Z3965⟩,⟨(R Z590 u16 16),Z1866,(R u60 Z3086 60),(R Z590 u16 16)⟩,⟨(R (R u80 Z824 80) u96 96),Z2045,Z3524,(R (R u80 Z824 80) u96 96)⟩,⟨(R Z1154 u55 55),(R (R Z2328 u111 111) u125 125),Z3806,(R Z1154 u55 55)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1167,Z2333,Z3817⟩,⟨Z336,Z1490,Z2736,Z3976⟩,⟨Z621,Z1881,(R u60 (R Z3094 u59 59) 60),Z621⟩,⟨(R u82 Z906 82),Z2054,Z3539,(R u82 Z906 82)⟩⟩,⟨⟨(R u65 Z126 65),Z1218,Z2363,Z3866⟩,⟨(R u80 Z384 80),Z1536,(R Z2779 u50 50),(R (R Z4067 u32 32) u96 96)⟩,⟨Z650,Z1929,(R u63 Z3246 63),Z650⟩,⟨(R u18 Z985 18),(R u34 Z2135 34),Z3598,(R u18 Z985 18)⟩⟩,⟨⟨(R u1 Z213 1),(R u82 Z1316 82),(R u63 Z2402 63),Z3897⟩,⟨(R u65 Z449 65),(R u51 Z1765 51),(R Z2883 u55 55),Z4140⟩,⟨Z691,Z1985,Z3328,Z691⟩,⟨(R Z1044 u17 17),(R u60 Z2235 60),Z3682,(R Z1044 u17 17)⟩⟩,⟨⟨Z309,(R u60 (R u27 Z1403 27) 60),(R (R (R u51 Z2616 51) u55 55) u59 59),Z3935⟩,⟨(R Z534 u43 43),(R u98 Z1836 98),Z2965,(R Z534 u43 43)⟩,⟨(R u80 Z755 80),Z2020,Z3451,(R u80 Z755 80)⟩,⟨Z1100,(R Z2301 u61 61),Z3760,Z1100⟩⟩⟩,⟨⟨⟨Z88,(R (R Z1180 u95 95) u119 119),Z2341,Z3830⟩,⟨Z343,(R (R Z1497 u95 95) u125 125),(R (R (R Z2752 u113 113) u119 119) u125 125),(R (R Z4019 u32 32) u96 96)⟩,⟨Z630,Z1894,(R Z3198 u61 61),Z630⟩,⟨Z917,Z2063,Z3572,Z917⟩⟩,⟨⟨(R u65 Z130 65),(R u57 (R u27 Z1239 27) 57),Z2369,Z3875⟩,⟨Z406,(R u63 (R u27 Z1566 27) 63),Z2787,(R (R Z4075 u32 32) u96 96)⟩,⟨Z654,(R u98 Z1942 98),(R u63 Z3267 63),Z654⟩,⟨(R u82 Z1000 82),(R u98 Z2157 98),Z3633,(R u82 Z1000 82)⟩⟩,⟨⟨(R u65 Z233 65),(R u82 Z1325 82),Z2446,Z3909⟩,⟨Z460,(R u107 Z1781 107),(R (R Z2906 u119 119) u128 128),Z460⟩,⟨(R u80 Z701 80),(R (R Z2005 u111 111) u119 119),Z3337,(R u80 Z701 80)⟩,⟨Z1063,(R u60 Z2242 60),Z3697,Z1063⟩⟩,⟨⟨Z316,Z1447,(R u60 (R u51 Z2652 51) 60),(R (R Z3946 u32 32) u96 96)⟩,⟨(R u107 Z545 107),(R u98 Z1840 98),(R u57 Z2971 57),(R u107 Z545 107)⟩,⟨(R u80 Z807 80),Z2031,Z3465,(R u80 Z807 80)⟩,⟨(R u82 Z1113 82),Z2311,Z3786,(R u82 Z1113 82)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1186,Z2345,Z3840⟩,⟨Z347,Z1507,Z2757,Z4029⟩,⟨Z634,(R Z1903 u97 97),Z3223,Z634⟩,⟨(R u51 (R u27 Z937 27) 51),(R (R Z2086 u33 33) u43 43),Z3578,(R u51 (R u27 Z937 27) 51)⟩⟩,⟨⟨(R Z190 u66 66),(R u57 Z1254 57),Z2377,Z3881⟩,⟨(R u1 Z421 1),(R u63 Z1573 63),(R Z2800 u114 114),Z4109⟩,⟨Z659,Z1962,Z3317,Z659⟩,⟨(R u82 Z1012 82),(R u123 (R u107 Z2204 107) 123),Z3642,(R u82 Z1012 82)⟩⟩,⟨⟨Z261,(R u82 Z1334 82),(R Z2461 u16 16),Z3918⟩,⟨(R Z511 u66 66),(R u34 Z1801 34),(R u57 Z2920 57),(R Z511 u66 66)⟩,⟨Z724,(R (R Z2010 u111 111) u119 119),Z3385,Z724⟩,⟨(R Z1072 u81 81),(R u107 Z2254 107),Z3738,(R Z1072 u81 81)⟩⟩,⟨⟨Z320,Z1464,Z2692,Z3956⟩,⟨Z567,Z1854,(R (R (R Z3013 u114 114) u121 121) u124 124),Z567⟩,⟨(R u80 Z816 80),Z2042,Z3495,(R u80 Z816 80)⟩,⟨Z1132,(R (R Z2325 u111 111) u125 125),Z3801,Z1132⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z1204 u32 32),Z2358,Z3860⟩,⟨Z356,(R Z1522 u32 32),Z2768,Z4055⟩,⟨Z643,(R u34 Z1911 34),(R (R Z3227 u125 125) u128 128),Z643⟩,⟨(R (R (R Z969 u81 81) u91 91) u115 115),(R (R Z2115 u97 97) u121 121),Z3593,(R (R (R Z969 u81 81) u91 91) u115 115)⟩⟩,⟨⟨(R u1 Z206 1),(R u18 Z1293 18),(R u63 Z2390 63),Z3885⟩,⟨(R u65 Z440 65),(R u98 Z1739 98),Z2859,Z4128⟩,⟨Z665,(R Z1979 u55 55),Z3321,Z665⟩,⟨Z1037,(R u123 (R u107 Z2212 107) 123),Z3661,Z1037⟩⟩,⟨⟨Z303,(R (R u27 Z1366 27) u59 59),(R (R Z2482 u111 111) u128 128),(R (R Z3925 u32 32) u96 96)⟩,⟨(R u27 Z518 27),(R u98 Z1826 98),(R (R (R u57 Z2933 57) u59 59) u61 61),(R u27 Z518 27)⟩,⟨(R Z749 u16 16),Z2015,Z3428,(R Z749 u16 16)⟩,⟨(R u18 Z1082 18),Z2294,Z3747,(R u18 Z1082 18)⟩⟩,⟨⟨Z331,(R Z1473 u61 61),Z2710,(R (R Z3966 u32 32) u96 96)⟩,⟨Z615,Z1867,(R u60 Z3087 60),Z615⟩,⟨(R (R u80 Z826 80) u96 96),Z2046,Z3525,(R (R u80 Z826 80) u96 96)⟩,⟨(R Z1155 u55 55),Z2329,Z3808,(R Z1155 u55 55)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
