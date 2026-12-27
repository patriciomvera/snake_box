import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2576109 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 13087506460) (lf 155659) (lf 155659)) (lf 1482925) (lf 1663051) (lf 139104127393965)) (node (node (lf 97316510998665) (lf 105565330604086) (lf 97316510998665) (lf 97316510998665)) (lf 130853696299178) (lf 132505178595473) (lf 16846315755)) (node (node (lf 101715094462601) (lf 133054732320846) (lf 101715094462601) (lf 101715094462601)) (lf 3825655859) (lf 123709622509781) (lf 3457327)) (node (lf 10738720922) (lf 139100906021021) (lf 123709622460577) (lf 3482023))) (node (node (node (lf 13355786375) (lf 10603749406) (lf 13355786375) (lf 13355786375)) (lf 15637749927) (lf 8043708269824413548682) (lf 132507192107185)) (node (node (lf 12013707411) (lf 119859250413626) (lf 12013707411) (lf 12013707411)) (lf 97318524526737) (lf 133605361361107) (lf 139104664395965)) (node (node (lf 50031738707979) (lf 128657491050586) (lf 50031738707979) (lf 50031738707979)) (lf 35737953542169) (lf 121510733373595) (lf 3408193)) (node (lf 53328528777241) (lf 1441187618913386528) (lf 1908965) (lf 3539325))) (node (node (node (lf 1138699) (lf 12885426211) (lf 1138699) (lf 1138699)) (lf 102815948431499) (lf 8707854109071898132620) (lf 68727597867093)) (node (node (lf 954862087519248530) (lf 15369502784) (lf 954862087519248530) (lf 954862087519248530)) (lf 8855301943827497320616) (lf 14832804051) (lf 3482023)) (node (node (lf 120409073868939) (lf 15705350250) (lf 120409073868939) (lf 120409073868939)) (lf 1414163272303001642) (lf 123709890977997) (lf 3277139)) (node (lf 123705863954577) (lf 11953940565911115726914) (lf 59930564976683) (lf 9664512016))) (node (node (node (lf 112709673787531) (lf 16107044899) (lf 112709673787531) (lf 112709673787531)) (lf 12684992683) (lf 44535523123217) (lf 843863)) (node (node (lf 118209782161559) (lf 1597542) (lf 118209782161559) (lf 118209782161559)) (lf 7852171315) (lf 119311441649815) (lf 3440927)) (node (node (lf 121508719763613) (lf 133057014022256) (lf 121508719763613) (lf 121508719763613)) (lf 35738222026781) (lf 8265136760400524181660) (lf 3539297)) (node (lf 352291) (lf 927851487757353094) (lf 1941613) (lf 117657945423896)))) (node (node (node (node (lf 1335431) (lf 123155772080156) (lf 1335431) (lf 1335431)) (lf 1368103) (lf 99739700883462732043010058) (lf 16175194347)) (node (node (lf 936836693155217544) (lf 119858981978166) (lf 936836693155217544) (lf 936836693155217544)) (lf 35737416622125) (lf 123709085524113) (lf 16846250171)) (node (node (lf 7969714099905612644488) (lf 123159664394326) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 101717107957927) (lf 119311441666201) (lf 3277107)) (node (lf 18144022470681) (lf 139101174472877) (lf 123709555343520) (lf 3309941))) (node (node (node (lf 891803995751907463) (lf 123155906297886) (lf 891803995751907463) (lf 891803995751907463)) (lf 12416524425) (lf 5436448843) (lf 1085498367650955440)) (node (node (lf 12013756563) (lf 128655343566906) (lf 12013756563) (lf 12013756563)) (lf 132503030849705) (lf 133605361344659) (lf 1139548160517701820)) (node (node (lf 120407194837147) (lf 138553095848026) (lf 120407194837147) (lf 120407194837147)) (lf 106115288719541) (lf 1126020867820175514) (lf 3522881)) (node (lf 35736342700049) (lf 106115288670369) (lf 7047274567) (lf 86871082516496))) (node (node (node (lf 352267) (lf 13825761358) (lf 352267) (lf 352267)) (lf 129205167055019) (lf 114912858300615) (lf 139104664576213)) (node (node (lf 17044108140551) (lf 12885884992) (lf 17044108140551) (lf 17044108140551)) (lf 102816619602099) (lf 16443449557) (lf 3244301)) (node (node (lf 8043618172539944263818) (lf 983141) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 103916399648939) (lf 121510733455517) (lf 3359067)) (node (lf 123705863938201) (lf 1679561) (lf 1630361895557480490) (lf 9664659472))) (node (node (node (lf 95118293082253) (lf 1335416) (lf 95118293082253) (lf 95118293082253)) (lf 11879686285) (lf 62128917192781) (lf 8121131097)) (node (node (lf 100615985488007) (lf 16241942642) (lf 100615985488007) (lf 100615985488007)) (lf 7852171285) (lf 118761685926038) (lf 3178789)) (node (node (lf 8117288054694580748428) (lf 16912449656) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 68723570860061) (lf 9298167940976408625308) (lf 3342697)) (node (lf 1400995) (lf 5973352521) (lf 68727060930605) (lf 15369175064)))) (node (node (node (node (lf 1597579) (lf 131951865233436) (lf 1597579) (lf 1597579)) (lf 100616656707719) (lf 129207314784459) (lf 16040943791)) (node (node (lf 7674638256168252833928) (lf 128655075131446) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 62126769446959) (lf 8265082710607389065360) (lf 1711436585663037532)) (node (node (lf 7969822190145161560200) (lf 128657222615126) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 828762948696850582) (lf 1008925627771322520) (lf 3359035)) (node (lf 18144022437905) (lf 7084401006900703232156) (lf 1053967672365564066) (lf 3449251))) (node (node (node (lf 84122371432583) (lf 128653464518686) (lf 84122371432583) (lf 84122371432583)) (lf 32438747504683) (lf 14027432139) (lf 138005018468531)) (node (node (lf 1220629) (lf 138550948364346) (lf 1220629) (lf 1220629)) (lf 106114751766673) (lf 5973385299) (lf 3162371)) (node (node (lf 120407060603019) (lf 128657893703776) (lf 120407060603019) (lf 120407060603019)) (lf 101717107875993) (lf 53332555817037) (lf 3227973)) (node (lf 88521357631641) (lf 106115489988768) (lf 62129454243881) (lf 102264245534736))) (node (node (node (lf 13624254603) (lf 15033172003) (lf 13624254603) (lf 13624254603)) (lf 8633913991695816810658) (lf 1071971074416656582) (lf 1103514964915290292)) (node (node (lf 84023517546404981246148614) (lf 14362001475) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 133603213631667) (lf 16443416725) (lf 3277079)) (node (node (lf 85837127663781805736280084) (lf 16107044966) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 138001260044443) (lf 139103322218709) (lf 3539291)) (node (lf 106113677861009) (lf 1876173) (lf 138004616011947) (lf 10200834072))) (node (node (node (lf 5301854225) (lf 13087653934) (lf 5301854225) (lf 5301854225)) (lf 15906218125) (lf 123709085573325) (lf 8120901689)) (node (node (lf 6715326495144419672198) (lf 117661569302606) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12148170901) (lf 66526963769431) (lf 3309861)) (node (lf 8117414157133615890572) (lf 106115557187765) (lf 1585320401323098192) (lf 3260781)) (node (lf 434221) (lf 15638012103) (lf 132507057873101) (lf 133051108442136)))) (node (node (node (node (lf 1105927) (lf 10940039198) (lf 1105927) (lf 1105927)) (lf 7046832169) (lf 120410416439435) (lf 1657386792527921232)) (node (node (lf 5570224147) (lf 105565599039546) (lf 5570224147) (lf 5570224147)) (lf 62126769446953) (lf 102158438002440724053245970) (lf 139105067245789)) (node (node (lf 50029725442067) (lf 138552827412566) (lf 50029725442067) (lf 50029725442067)) (lf 100617260679318) (lf 1558296054712582170) (lf 3522875)) (node (lf 53328528793617) (lf 1581121) (lf 860261) (lf 3391869))) (node (node (node (lf 110511187435657) (lf 138549069316126) (lf 110511187435657) (lf 110511187435657)) (lf 90068884532266470469812234) (lf 14832771277) (lf 1126034063570387122)) (node (node (lf 86321931657363) (lf 117660629778496) (lf 86321931657363) (lf 86321931657363)) (lf 132504104607913) (lf 7852466261) (lf 3260675)) (node (node (lf 102815008776331) (lf 138553498501216) (lf 102815008776331) (lf 102815008776331)) (lf 833265998702641304) (lf 68725987057749) (lf 3359055)) (node (lf 88521357598865) (lf 1630403) (lf 132506789159081) (lf 117657408552976))) (node (node (node (lf 909820593553113227) (lf 835619) (lf 909820593553113227) (lf 909820593553113227)) (lf 3288703019) (lf 130855776895174) (lf 991319)) (node (node (lf 100615985504407) (lf 15033983072) (lf 100615985504407) (lf 100615985504407)) (lf 8929061900174174208146) (lf 5973401623) (lf 3490077)) (node (node (lf 103914386186381) (lf 131957099724906) (lf 103914386186381) (lf 103914386186381)) (lf 1126002723126591642) (lf 139103322218653) (lf 3440993)) (node (lf 8264866511433774596240) (lf 43435608825863) (lf 9224444023324234498218) (lf 105563317338136))) (node (node (node (lf 5301854215) (lf 131953073193006) (lf 5301854215) (lf 5301854215)) (lf 1360113478899417126) (lf 132505178595529) (lf 16980599027)) (node (node (lf 48932092846101) (lf 15369617486) (lf 48932092846101) (lf 48932092846101)) (lf 16443187381) (lf 66526963769417) (lf 3326247)) (node (lf 88521357615255) (lf 103916399665309) (lf 12986944727638820388896) (lf 3375473)) (node (lf 1482915) (lf 14027399305) (lf 130307900154029) (lf 10940022812))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 113260167282716) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1876141) (lf 50033081294923) (lf 8855504637150434525356)) (node (node (lf 114910844559497) (lf 13087719478) (lf 114910844559497) (lf 114910844559497)) (lf 130853696299174) (lf 132506252353741) (lf 16846315739)) (node (node (lf 119309428007061) (lf 13825409102) (lf 119309428007061) (lf 119309428007061)) (lf 3825655847) (lf 119311441764505) (lf 3506479)) (node (lf 10738720918) (lf 106115557138589) (lf 123709823844560) (lf 3506545))) (node (node (node (lf 11208417415) (lf 13087522846) (lf 11208417415) (lf 11208417415)) (lf 12416589993) (lf 8634004080183119200394) (lf 1085498367919587536)) (node (node (lf 10403111059) (lf 123157785346106) (lf 10403111059) (lf 10403111059)) (lf 132503030849709) (lf 133605361377491) (lf 1139548161054703836)) (node (node (lf 87421711769747) (lf 131956025983066) (lf 87421711769747) (lf 87421711769747)) (lf 66524816023593) (lf 1126020867820241098) (lf 3440961)) (node (lf 35736342732817) (lf 1441187618644951072) (lf 1941733) (lf 3383707))) (node (node (node (lf 106507) (lf 12886237248) (lf 106507) (lf 106507)) (lf 129205167038635) (lf 1695823) (lf 68727597867061)) (node (node (lf 954862087519273109) (lf 12885737536) (lf 954862087519273109) (lf 954862087519273109)) (lf 8855234388183685070992) (lf 16443416787) (lf 3514795)) (node (node (lf 6862900449933387776138) (lf 16107044965) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 1414163272303001626) (lf 139103322218715) (lf 3293523)) (node (lf 123708011454623) (lf 1646787) (lf 1630362445917470794) (lf 128652524994576))) (node (node (node (lf 95118293049483) (lf 16107462768) (lf 95118293049483) (lf 95118293049483)) (lf 11611234445) (lf 62128917192783) (lf 843831)) (node (node (lf 100615985488019) (lf 15704342595) (lf 100615985488019) (lf 100615985488019)) (lf 3825639445) (lf 118211661586583) (lf 3473695)) (node (node (lf 121506572181645) (lf 16107110512) (lf 121506572181645) (lf 121506572181645)) (lf 68723839311931) (lf 9298167940976811344028) (lf 3162467)) (node (lf 417827) (lf 963880284776317062) (lf 68727060930667) (lf 119856968712216)))) (node (node (node (node (lf 1597575) (lf 15369207836) (lf 1597575) (lf 1597575)) (lf 56628003282983) (lf 120410416455883) (lf 16175194319)) (node (node (lf 936845489248239752) (lf 123157516910646) (lf 936845489248239752) (lf 936845489248239752)) (lf 35737416622121) (lf 132505178546321) (lf 16846119099)) (node (node (lf 7969822190145161576596) (lf 14362124374) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 101717107957911) (lf 123709622493337) (lf 3309875)) (node (lf 18144022470673) (lf 139101174472861) (lf 1013430876934635680) (lf 3342709))) (node (node (node (lf 1122313) (lf 10604027934) (lf 1122313) (lf 1122313)) (lf 15637881001) (lf 7315529805) (lf 1085497268139327664)) (node (node (lf 14161240211) (lf 131953878499386) (lf 14161240211) (lf 14161240211)) (lf 106114751783057) (lf 8043744303020015894674) (lf 1139544861982818492)) (node (node (lf 102814874558611) (lf 15033213024) (lf 102814874558611) (lf 102814874558611)) (lf 101717107974297) (lf 1126020317460381850) (lf 3547567)) (node (lf 53328528744465) (lf 869298094524989600) (lf 6913024039) (lf 10939924496))) (node (node (node (lf 614411) (lf 14362001443) (lf 614411) (lf 614411)) (lf 129204361715851) (lf 131405666967755) (lf 139104664576181)) (node (node (lf 30238650343447) (lf 138551351017536) (lf 30238650343447) (lf 30238650343447)) (lf 133602945179827) (lf 14564368533) (lf 3162383)) (node (node (lf 8043618171440365453450) (lf 1876088) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 138001394393267) (lf 139103053766861) (lf 3391835)) (node (lf 106113677893777) (lf 1745097) (lf 131407546245347) (lf 138548129792016))) (node (node (node (lf 112710479126669) (lf 16912449571) (lf 112710479126669) (lf 112710479126669)) (lf 15906250925) (lf 62127843418129) (lf 8121131065)) (node (node (lf 118208171532423) (lf 983107) (lf 118208171532423) (lf 118208171532423)) (lf 93091568025198314593337364) (lf 118761685827734) (lf 3195173)) (node (lf 8117414157133615939732) (lf 68723839311925) (lf 1843297) (lf 3359083)) (node (lf 1466531) (lf 7047159881) (lf 110016382146554406048989228) (lf 10201382936)))) (node (node (node (node (lf 1335443) (lf 133051376877596) (lf 1335443) (lf 1335443)) (lf 100617059360903) (lf 120410282221707) (lf 16040714415)) (node (node (lf 1543675923) (lf 131953610063926) (lf 1543675923) (lf 1543675923)) (lf 62125695688721) (lf 8855378520966094717072) (lf 1711436585663037500)) (node (node (lf 1269787) (lf 131955757547606) (lf 1269787) (lf 1269787)) (lf 101167352135846) (lf 51133398212635) (lf 3391803)) (node (lf 35736342749209) (lf 9298023808194401697964) (lf 1089996469384528034) (lf 3187075))) (node (node (node (lf 110510650499207) (lf 131951999451166) (lf 110510650499207) (lf 110510650499207)) (lf 58827831877675) (lf 14832738507) (lf 133605898215603)) (node (node (lf 15944596496403) (lf 12885450816) (lf 15944596496403) (lf 15944596496403)) (lf 132504104607917) (lf 6241820755) (lf 3187075)) (node (node (lf 120409073885339) (lf 131956428636256) (lf 120409073885339) (lf 120409073885339)) (lf 106115288703129) (lf 68725987057755) (lf 3293509)) (node (lf 88521357631633) (lf 106115221553312) (lf 66528037642313) (lf 105562780467216))) (node (node (node (lf 11476885643) (lf 15033720928) (lf 11476885643) (lf 11476885643)) (lf 8633859947400709554314) (lf 114363102478534) (lf 1135041811574325428)) (node (node (lf 100615582834835) (lf 14362894422) (lf 100615582834835) (lf 100615582834835)) (lf 133602945163411) (lf 9003002018649834406036) (lf 3424537)) (node (node (lf 85837127663781805736280076) (lf 16241279078) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 1126003273486450858) (lf 123709890928797) (lf 3318163)) (node (lf 123705863905425) (lf 1876181) (lf 131407411962059) (lf 10939990040))) (node (node (node (lf 5301985297) (lf 113261375242286) (lf 5301985297) (lf 5301985297)) (lf 8707709976289488486540) (lf 132505178595533) (lf 66528306077785)) (node (node (lf 7895918115861830975622) (lf 119860592590926) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 16443154611) (lf 53332287348761) (lf 3326245)) (node (lf 1302559) (lf 106115557187757) (lf 1585320401323098144) (lf 3309933)) (node (lf 10773348927599370633250) (lf 13490512009) (lf 132507057873069) (lf 10201530392)))) (node (node (node (node (lf 188423) (lf 100066161770526) (lf 188423) (lf 188423)) (lf 11879653543) (lf 129206509461643) (lf 1657386792527921200)) (node (node (lf 3422773267) (lf 13087752250) (lf 3422773267) (lf 3422773267)) (lf 62125695639569) (lf 120410953392339) (lf 139105067180253)) (node (node (lf 50031738724379) (lf 123159932829786) (lf 50031738724379) (lf 50031738724379)) (lf 1515577) (lf 1558295504352788506) (lf 3244349)) (node (lf 53330676293663) (lf 35738221944865) (lf 893029) (lf 3416479))) (node (node (node (lf 110512261177481) (lf 11678277678) (lf 110512261177481) (lf 110512261177481)) (lf 102816082665643) (lf 15906513101) (lf 1099011914909499570)) (node (node (lf 99516339658901) (lf 119859653066816) (lf 99516339658901) (lf 99516339658901)) (lf 132503030800529) (lf 5973385237) (lf 3293443)) (node (node (lf 120407194820747) (lf 835685) (lf 120407194820747) (lf 120407194820747)) (lf 864792845361676440) (lf 68725987057741) (lf 3408207)) (node (lf 106113677910169) (lf 1663171) (lf 131957033566376) (lf 119856431841296))) (node (node (node (lf 9887797121270329483274) (lf 1335398) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 3288702989) (lf 1712209) (lf 991287)) (node (node (lf 118208171548823) (lf 1597541) (lf 118208171548823) (lf 118208171548823)) (lf 1482805) (lf 5839151127) (lf 3522845)) (node (node (lf 121506572230797) (lf 133056611369066) (lf 121506572230797) (lf 121506572230797)) (lf 1548349) (lf 139103053717661) (lf 3473761)) (node (lf 8265006124671624741008) (lf 118211393167559) (lf 9224444023324234301610) (lf 10201096216))) (node (node (node (lf 5301985311) (lf 11677925422) (lf 5301985311) (lf 5301985311)) (lf 131403384971431) (lf 114912858284177) (lf 16980599019)) (node (node (lf 84628054252200188107210772) (lf 13825261646) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 12685058197) (lf 53332287234073) (lf 3244331)) (node (lf 87971601793174) (lf 139100906021045) (lf 123709890961617) (lf 3408241)) (node (lf 1417385) (lf 15638143177) (lf 139104396091597) (lf 100066027552796))))) (node (node (node (node (node (lf 1138823) (lf 117658213859356) (lf 1138823) (lf 1138823)) (lf 1876149) (lf 58829979623499) (lf 9298226494919463764140)) (node (node (lf 114910844690577) (lf 113261912113206) (lf 114910844690577) (lf 114910844690577)) (lf 130853629149350) (lf 123709085556881) (lf 16846315707)) (node (node (lf 119309428072601) (lf 138552290541646) (lf 119309428072601) (lf 119309428072601)) (lf 3825655831) (lf 123709622509769) (lf 3522863)) (node (lf 10671571094) (lf 139101174472885) (lf 123709823844512) (lf 3539313))) (node (node (node (lf 13355901063) (lf 113260301500446) (lf 13355901063) (lf 13355901063)) (lf 11879653513) (lf 8634058123378647646346) (lf 1085498367919587504)) (node (node (lf 12013723795) (lf 15369453626) (lf 12013723795) (lf 12013723795)) (lf 106114751783081) (lf 120410953375891) (lf 1139548161054703804)) (node (node (lf 87421711769739) (lf 133055537627226) (lf 87421711769739) (lf 87421711769739)) (lf 66524816023577) (lf 990912328639266970) (lf 3473729)) (node (lf 53328528777233) (lf 106115557171377) (lf 2007269) (lf 83572547584016))) (node (node (node (lf 2885787659) (lf 1597603) (lf 2885787659) (lf 2885787659)) (lf 129204227498123) (lf 5302214727) (lf 112434528969722038816768052)) (node (node (lf 1237015) (lf 128655746220096) (lf 1237015) (lf 1237015)) (lf 1466419) (lf 14295916693) (lf 3547567)) (node (node (lf 8043492070650799079562) (lf 16108003440) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 1414163272302936090) (lf 123709890977949) (lf 3342675)) (node (lf 88521223381137) (lf 1679555) (lf 1630362445917470762) (lf 131951059927056))) (node (node (node (lf 112710479093899) (lf 16241680498) (lf 112710479093899) (lf 112710479093899)) (lf 15906218155) (lf 53331750412305) (lf 712759)) (node (node (lf 118208171532435) (lf 15705071722) (lf 118208171532435) (lf 118208171532435)) (lf 7852204085) (lf 118761685926086) (lf 3490079)) (node (node (lf 121508719730837) (lf 138554572243056) (lf 121508719730837) (lf 121508719730837)) (lf 68723570860085) (lf 9298167940976811278492) (lf 3309923)) (node (lf 811043) (lf 1646665) (lf 68726792478765) (lf 123155503644696)))) (node (node (node (node (lf 1204363) (lf 10469818396) (lf 1204363) (lf 1204363)) (lf 88859811120682653817520134) (lf 129206509478091) (lf 16175194287)) (node (node (lf 936845490254913676) (lf 15369420854) (lf 936845490254913676) (lf 936845490254913676)) (lf 62125695688745) (lf 132506252353681) (lf 2072701)) (node (node (lf 7969822186296669536392) (lf 15369683030) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 101717107859607) (lf 123709622395033) (lf 3473717)) (node (lf 35736342749213) (lf 139100905971869) (lf 1859683) (lf 3252619))) (node (node (node (lf 13745036271623) (lf 15369224222) (lf 13745036271623) (lf 13745036271623)) (lf 8560118009301034123400) (lf 5436448781) (lf 1990771)) (node (node (lf 14161436819) (lf 133053390143546) (lf 14161436819) (lf 14161436819)) (lf 132504104607919) (lf 8929206032956583854226) (lf 2056431)) (node (node (lf 120407060603027) (lf 15369764960) (lf 120407060603027) (lf 120407060603027)) (lf 106115288719529) (lf 1810525) (lf 3178821)) (node (lf 53330676293657) (lf 106115490054320) (lf 66528037642343) (lf 95667175669776))) (node (node (node (lf 10403029131) (lf 14362632278) (lf 10403029131) (lf 10403029131)) (lf 129205167022219) (lf 131405666967751) (lf 134706483601589)) (node (node (lf 47830836387863) (lf 13825065027) (lf 47830836387863) (lf 47830836387863)) (lf 133603213615283) (lf 16443482325) (lf 3277077)) (node (node (lf 8043618172539877081226) (lf 16913309820) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 103916399583387) (lf 121510733389981) (lf 3473755)) (node (lf 123705863938193) (lf 1876169) (lf 131407546245291) (lf 85772107743256))) (node (node (node (lf 112711552966797) (lf 16912769148) (lf 112711552966797) (lf 112711552966797)) (lf 12684992653) (lf 62128917192777) (lf 8121032793)) (node (node (lf 118209782210711) (lf 1597560) (lf 118209782210711) (lf 118209782210711)) (lf 12416622771) (lf 118211594469526) (lf 3227941)) (node (lf 8117414157133615939724) (lf 68723839311901) (lf 53332555800657) (lf 3457387)) (node (lf 1859747) (lf 14027399367) (lf 110016824881924623227781164) (lf 128653061865496)))) (node (node (node (node (lf 1597587) (lf 10469965852) (lf 1597587) (lf 1597587)) (lf 783718705347707014) (lf 129206375243915) (lf 1080995317913600174)) (node (node (lf 5570207763) (lf 12214796342) (lf 5570207763) (lf 5570207763)) (lf 62126769446957) (lf 8855446076609772716176) (lf 1711436585662906428)) (node (node (lf 32437673631771) (lf 133055269191766) (lf 32437673631771) (lf 32437673631771)) (lf 101167352135830) (lf 1558296054712647754) (lf 3473723)) (node (lf 53328528793625) (lf 9298010295745849426076) (lf 1876069) (lf 3219847))) (node (node (node (lf 110511187370119) (lf 133051511095326) (lf 110511187370119) (lf 110511187370119)) (lf 58827831894059) (lf 15906480331) (lf 1126034063570518226)) (node (node (lf 46731190542357) (lf 13087801408) (lf 46731190542357) (lf 46731190542357)) (lf 132503030833297) (lf 7852433491) (lf 3195139)) (node (node (lf 102815008776339) (lf 133055940280416) (lf 102815008776339) (lf 102815008776339)) (lf 106115288604825) (lf 53332555816989) (lf 3342661)) (node (lf 106113677910173) (lf 680003) (lf 66528037642281) (lf 13087408144))) (node (node (node (lf 13624369291) (lf 1335397) (lf 13624369291) (lf 13624369291)) (lf 8633913990596238000266) (lf 130855844045002) (lf 991347)) (node (node (lf 118207768879251) (lf 14631329882) (lf 118207768879251) (lf 118207768879251)) (lf 133603213598867) (lf 1761367) (lf 3522841)) (node (node (lf 103914654638235) (lf 983142) (lf 103914654638235) (lf 103914654638235)) (lf 1126003273486450842) (lf 139103322218701) (lf 3375457)) (node (lf 123708011454617) (lf 1026937276964864194) (lf 131407411962027) (lf 100065759117336))) (node (node (node (lf 5301854219) (lf 15369355310) (lf 5301854219) (lf 5301854219)) (lf 1433647) (lf 114912858316945) (lf 66527500640313)) (node (node (lf 1253401) (lf 123159127523406) (lf 1253401) (lf 1253401)) (lf 12685090997) (lf 66526426882073) (lf 3162407)) (node (lf 2080595991) (lf 106115557187741) (lf 1585320401323032608) (lf 3342701)) (node (lf 1384611) (lf 14564335817) (lf 139104127639757) (lf 138548666662936)))) (node (node (node (node (lf 319495) (lf 102265185058846) (lf 319495) (lf 319495)) (lf 12416524455) (lf 129207314768011) (lf 1657386792527724592)) (node (node (lf 5570453523) (lf 113262180548666) (lf 5570453523) (lf 5570453523)) (lf 62126769446929) (lf 133605092925651) (lf 139105067180221)) (node (node (lf 50031738740763) (lf 15369715802) (lf 50031738740763) (lf 50031738740763)) (lf 35737953558553) (lf 121510733439179) (lf 3350935)) (node (lf 18143888220177) (lf 1441187618913452080) (lf 958565) (lf 3473789))) (node (node (node (lf 900812294115631238) (lf 12215148598) (lf 900812294115631238) (lf 900812294115631238)) (lf 96218878664843) (lf 15906611405) (lf 1126033512673722546)) (node (node (lf 117108525703317) (lf 123158187999296) (lf 117108525703317) (lf 117108525703317)) (lf 132504104607889) (lf 7852433429) (lf 3326211)) (node (node (lf 120409073901723) (lf 1876070) (lf 120409073901723) (lf 120409073901723)) (lf 1531963) (lf 68725987057693) (lf 3457359)) (node (lf 123705863954585) (lf 1728707) (lf 128108407095464) (lf 123154966773776))) (node (node (node (lf 86321394720907) (lf 15704342563) (lf 86321394720907) (lf 86321394720907)) (lf 7315234829) (lf 53331750412365) (lf 942183)) (node (node (lf 100615582834823) (lf 1876163) (lf 100615582834823) (lf 100615582834823)) (lf 3825639475) (lf 119311441748167) (lf 3359007)) (node (node (lf 121508719730843) (lf 15704457322) (lf 121508719730843) (lf 121508719730843)) (lf 35738222026805) (lf 139103053652125) (lf 3490145)) (node (lf 8265006124671490523280) (lf 118210990497927) (lf 9224435015574619766954) (lf 13087473688))) (node (node (node (lf 9961593105863934033926) (lf 138550143057966) (lf 9961593105863934033926) (lf 9961593105863934033926)) (lf 96768768688294) (lf 132506252353743) (lf 16980599003)) (node (node (lf 84628054252200188107210760) (lf 128656685744206) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 16443220149) (lf 66526963769369) (lf 3359023)) (node (lf 87971601793174) (lf 103916399599773) (lf 123709890961569) (lf 3441009)) (node (lf 1482921) (lf 14564270217) (lf 139104396091565) (lf 102265050841116))))) (node (node (node (node (node (lf 1204359) (lf 119857237147676) (lf 1204359) (lf 1204359)) (lf 1026919682631073954) (lf 58829979639883) (lf 9298240007367613317292)) (node (node (lf 792721505079361672) (lf 117659958689846) (lf 792721505079361672) (lf 792721505079361672)) (lf 1450033) (lf 132506252353737) (lf 16846250203)) (node (node (lf 6789122479188201341064) (lf 119861129461846) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 3691405351) (lf 123709622509721) (lf 3162419)) (node (lf 1318945) (lf 106115557073053) (lf 123709823778976) (lf 3178869))) (node (node (node (lf 13356032135) (lf 119857371365406) (lf 13356032135) (lf 13356032135)) (lf 15637815465) (lf 1679437) (lf 1085498367919390896)) (node (node (lf 14161207443) (lf 12483084346) (lf 14161207443) (lf 14161207443)) (lf 97318524493969) (lf 133605092909203) (lf 1139548161054572732)) (node (node (lf 102815008792731) (lf 14630715482) (lf 102815008792731) (lf 102815008792731)) (lf 94300641405253634983526424) (lf 1126020867820241050) (lf 3506497)) (node (lf 53330676293661) (lf 106115557171361) (lf 7047274595) (lf 85771570872336))) (node (node (node (lf 221195) (lf 13825064995) (lf 221195) (lf 221195)) (lf 102816082649227) (lf 1504246261309063238) (lf 112434676543674628493180980)) (node (node (lf 17044108140563) (lf 131954281152576) (lf 17044108140563) (lf 17044108140563)) (lf 92487031301390908245950482) (lf 14832836821) (lf 3383707)) (node (node (lf 8043618172539944263826) (lf 16242221170) (lf 8043618172539944263826) (lf 8043618172539944263826)) (lf 1414162721943142426) (lf 139103053766869) (lf 3211609)) (node (lf 106113677893785) (lf 1745091) (lf 1630362445917274154) (lf 133050571571216))) (node (node (node (lf 112711552835723) (lf 983075) (lf 112711552835723) (lf 112711552835723)) (lf 12685025453) (lf 62127843434513) (lf 8121131113)) (node (node (lf 118209782145171) (lf 16107724912) (lf 118209782145171) (lf 118209782145171)) (lf 7852236853) (lf 972895731106496662) (lf 3522847)) (node (node (lf 6936696433977169445004) (lf 16241328242) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 68723570860077) (lf 9298154428528259072156) (lf 3342691)) (node (lf 1368227) (lf 7047028807) (lf 68727060930637) (lf 10201374744)))) (node (node (node (node (lf 1335435) (lf 128653330300956) (lf 1335435) (lf 1335435)) (lf 100617059377319) (lf 113813212455051) (lf 16040943823)) (node (node (lf 936845490254913672) (lf 12214648886) (lf 936845490254913672) (lf 936845490254913672)) (lf 35737416622097) (lf 8855446076609906966728) (lf 68727329235005)) (node (node (lf 7969822190145161576584) (lf 14362132566) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 100617327796375) (lf 977398781112287384) (lf 3211577)) (node (lf 53328528793629) (lf 139100905906333) (lf 106994141352965631956762658) (lf 3424633))) (node (node (node (lf 40133852274697) (lf 10604036126) (lf 40133852274697) (lf 40133852274697)) (lf 1400875) (lf 7315496973) (lf 134706483585203)) (node (node (lf 7748434236364146507923) (lf 12483231802) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 132503030849681) (lf 1744981) (lf 2048238)) (node (node (lf 102814874558603) (lf 15033221216) (lf 102814874558603) (lf 102814874558603)) (lf 106115288719513) (lf 53332555817045) (lf 3195205)) (node (lf 53330676293649) (lf 106115490054304) (lf 62129454243913) (lf 100065222246416))) (node (node (node (lf 11476770955) (lf 14631067738) (lf 11476770955) (lf 11476770955)) (lf 6862972516324592599178) (lf 131405532717255) (lf 1135041812513980596)) (node (node (lf 47830836371475) (lf 13826023502) (lf 47830836371475) (lf 47830836371475)) (lf 102816619585683) (lf 14832803989) (lf 3211543)) (node (node (lf 85837127537679366701088780) (lf 15704342630) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 102816351084699) (lf 139103053766813) (lf 3490139)) (node (lf 123708011454621) (lf 1745101) (lf 130307900334251) (lf 86871619387416))) (node (node (node (lf 3154370577) (lf 105564793733166) (lf 3154370577) (lf 3154370577)) (lf 15906349229) (lf 62128917192721) (lf 8121032761)) (node (node (lf 118209782145159) (lf 16913031292) (lf 118209782145159) (lf 118209782145159)) (lf 12685058227) (lf 1777753) (lf 3260709)) (node (lf 8117414155484147122316) (lf 95509714830349899516968988) (lf 53332287299617) (lf 3539307)) (node (lf 434217) (lf 14564270279) (lf 139104396091627) (lf 131951596797976)))) (node (node (node (node (lf 873787397950750854) (lf 138548935098396) (lf 873787397950750854) (lf 873787397950750854)) (lf 3825606697) (lf 129207314800843) (lf 1974385)) (node (node (lf 3422740499) (lf 138550679928886) (lf 3422740499) (lf 3422740499)) (lf 62125695672337) (lf 1728595) (lf 1711436585126035516)) (node (node (lf 50029859676187) (lf 14362280022) (lf 50029859676187) (lf 50029859676187)) (lf 101167352037526) (lf 1558296054712647706) (lf 3506491)) (node (lf 35736342749201) (lf 9298023808193998979228) (lf 827491) (lf 3375485))) (node (node (node (lf 92919001391241) (lf 10604183582) (lf 92919001391241) (lf 92919001391241)) (lf 90068884478223274941366282) (lf 13758980237) (lf 1126034063570518194)) (node (node (lf 10182981059645284720658) (lf 113262583201856) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 106114751733905) (lf 5704933397) (lf 3227907)) (node (node (lf 120407194820755) (lf 15033368672) (lf 120407194820755) (lf 120407194820755)) (lf 864792845495992488) (lf 68725718605853) (lf 3162443)) (node (lf 123705863954589) (lf 811075) (lf 108807751456828358694338600) (lf 113259361976336))) (node (node (node (lf 13624500363) (lf 1876131) (lf 13624500363) (lf 13624500363)) (lf 1417261) (lf 130855844044998) (lf 991335)) (node (node (lf 87421443301511) (lf 15033172035) (lf 87421443301511) (lf 87421443301511)) (lf 6863008549520194945170) (lf 5973401683) (lf 3391773)) (node (node (lf 121506840682651) (lf 16912449638) (lf 121506840682651) (lf 121506840682651)) (lf 1126003273486385306) (lf 123709890863261) (lf 3408225)) (node (lf 123708011454609) (lf 1630279) (lf 9224444023324234498250) (lf 102264782405656))) (node (node (node (lf 3154370567) (lf 11677777966) (lf 3154370567) (lf 3154370567)) (lf 3288719403) (lf 123709085573321) (lf 13872496542763149099064)) (node (node (lf 31337759301653) (lf 13825253454) (lf 31337759301653) (lf 31337759301653)) (lf 12416622741) (lf 53332287332377) (lf 3309863)) (node (lf 1288047087694594070) (lf 139101174472891) (lf 1585320401054597152) (lf 3285391)) (node (lf 1417379) (lf 15638077641) (lf 139104127639725) (lf 86871887822876)))) (node (node (node (node (lf 11208302727) (lf 105563719991326) (lf 11208302727) (lf 11208302727)) (lf 11342766217) (lf 8634058124478226456770) (lf 1657386792259289136)) (node (node (lf 10134659219) (lf 117660227125306) (lf 10134659219) (lf 10134659219)) (lf 106114751783085) (lf 118211795902611) (lf 139104664527037)) (node (node (lf 50031738707987) (lf 14630568026) (lf 50031738707987) (lf 50031738707987)) (lf 66524816023607) (lf 121510733439131) (lf 3375425)) (node (lf 35736342732825) (lf 1441187618913452064) (lf 1876195) (lf 3506557))) (node (node (node (lf 900812294652502150) (lf 12483584058) (lf 900812294652502150) (lf 900812294652502150)) (lf 129204361732267) (lf 14832738445) (lf 2007157)) (node (node (lf 954862087250813074) (lf 12885729344) (lf 954862087250813074) (lf 954862087250813074)) (lf 7084346957107568115856) (lf 14564368595) (lf 3350935)) (node (node (lf 120409073868947) (lf 15704342629) (lf 120409073868947) (lf 120409073868947)) (lf 33539064422427) (lf 123709890978005) (lf 3162451)) (node (lf 106113677910161) (lf 1859779) (lf 1925227) (lf 15369109520))) (node (node (node (lf 95117487743115) (lf 15704809578) (lf 95117487743115) (lf 95117487743115)) (lf 11879686315) (lf 53331750412361) (lf 942167)) (node (node (lf 118207768879239) (lf 835651) (lf 118207768879239) (lf 118207768879239)) (lf 4094074931) (lf 119311441748119) (lf 3408159)) (node (node (lf 103914654638221) (lf 138554169589866) (lf 103914654638221) (lf 103914654638221)) (lf 35738222026797) (lf 9298167940976811344076) (lf 3514795)) (node (lf 319523) (lf 118211393151111) (lf 9224444022773874507946) (lf 113259898847256))) (node (node (node (lf 1187857) (lf 102266795671606) (lf 1187857) (lf 1187857)) (lf 1071953480082866342) (lf 123709085573265) (lf 16980598971)) (node (node (lf 101715631349911) (lf 131955220676686) (lf 101715631349911) (lf 101715631349911)) (lf 1499191) (lf 103972048106303450790821912) (lf 3408175)) (node (lf 87971601793174) (lf 139100906021037) (lf 123709890896033) (lf 3457393)) (node (lf 1876137) (lf 8560262142083443769480) (lf 132507057627309) (lf 105563585773596))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x21ba4b5c4a309c9 0x1eca4b6c293053a 0x1eb64b687ad0522 0x240c4b6c463088d) (w 0xf524b7c963126e 0xfb422a497187ea 0x198448b497388b2 0x25de03787c092eb)) (q (w 0x1c7c36ec7a30db9 0x25ee27e87ea92f3 0x1fba4bec7a30e3d 0x25fe4b1893309fa) (w 0x66c4c0c11d02ed 0x260e4938837115e 0x1ca24c2c47508a9 0x25ec49747298d8a))) (q (q (w 0x1e443c7497b92aa 0x261e1fa85108f1f 0x1bf24c4c50907a9 0x66c2bb498b8f46) (w 0x263e36e8754931b 0x1f02388c7a30e21 0x1bc24c8c95108de 0xf040f987330ea6)) (q (w 0x265610e83149327 0x148a37ec97d0df9 0xc6c18a4997882e 0x266e21889709333) (w 0x11ec1ea499d88ae 0x1b14373499f88ea 0x268614883a28dcf 0x268e49185351021)))) (q (q (q (w 0x60a4d2c0c50629 0x37c27549a781ae 0x195c32c890e9353 0x26ac4ba89549357) (w 0x26764ce845892eb 0x26b632b865b111d 0x26be44a866312a9 0x65c3de49b1935a)) (q (w 0x19d430f49b38336 0x1d543bc83a30aee 0xb5400b46758e3e 0x7040c149b583d6) (w 0x26e632b891e936f 0xb1c37487930e0d 0x3b40c2470783e6 0x26f61f885bc9377))) (q (q (w 0x194a4dfc3630739 0xd9434949c185f2 0x16d430d49c38c86 0x7c01f428d851a) (w 0xfb41fa84ea938b 0x27260138214938f 0xfb41f0847307a9 0x273615182809397)) (q (w 0x99435249cf847e 0x1c4438f49d184c2 0x22f42a188ca93a7 0x17bc31149d59176) (w 0x161c25f899a93af 0x266e29485270b0a 0x1d5a4ecc50d0b11 0x60a4edc7990f36))))) (q (q (q (q (w 0x36c44349dd81b6 0x5a443c17f01b2 0x1d724efc8d3109a 0x278e39389e18ebe) (w 0x279e1d089e58aea 0xeca39ec7810e79 0x121c2c449e98572 0x27b64c7857493d7)) (q (w 0x27be3cc879b0e41 0x1d544f8c7a30e91 0x27d6361871693e7 0x1b7c4fbc79b0e25) (w 0x27d64fa874e93f3 0x213e46a884f002d 0x5a4fdc9f10f2d 0x5a4fec86d11de))) (q (q (w 0x5a421c8b51086 0x5a429c85311b2 0x1bba41fc89b107e 0x2dc0f986cd0eee) (w 0x154423b83d4816f 0x1b362c285890aaa 0x27fe2aa855107a9 0x19f42a5840b0a51)) (q (w 0x262628189889403 0x1c02501c9e30741 0xe4435247018d82 0x80c10285a30b4a) (w 0x5240068146940b 0x22dc309886e828f 0x21be23883d48293 0x281e00880150285)))) (q (q (q (w 0xf5442bc857002d 0xeec1de85229413 0x283616283429417 0x283e2d185a50d45) (w 0x284648c865912d1 0x284e481865b1109 0x20f6441883d002d 0xec2382c6c50e09)) (q (w 0xf5250ac389053e 0x1e6c3cc4a178a96 0x1b0e36186e48f33 0x222c45e831f126d) (w 0x1c3c3ca86ea8dcb 0x4e40c046eb83e6 0x243442682068e1f 0x286639683c0909b))) (q (q (w 0x286e2d185a50d49 0x21b64a6886d040d 0x287644f8659115d 0x287e40d865b106d) (w 0x1afe0f986bf0de5 0x18da379c67f0d5d 0x12942744a218b4a 0x79c0f583189447)) (q (w 0xee41de84ec944b 0x1a2412485da944f 0x220432d88c88493 0x222c32d89369103) (w 0x28ae30986ae9453 0x70c516c0ed0305 0x28c615683ac945f 0x1aba519c9db0af1)))))) (q (q (q (q (q (w 0x4dc0bf4a358cfa 0x1ce63d18738946f 0x1e6c3a54a398eaa 0x28f61ed84569477) (w 0x121c46788f913fd 0xab44b24a3f88fa 0xacc1d8487d90fa 0x302521c3891483)) (q (w 0x59617d84cf02ca 0x59217dc3b907c5 0x51c02c409f813e 0x148a1f1c4330a82) (w 0xd8440b4a458832 0xd844064a4786c6 0x1bac1934a49914e 0x21c400b43279292))) (q (q (w 0x289400b46eb9076 0x212400b483b944e 0xbc40604849919e 0x167c2d2863485e3) (w 0x233e24f84e890e3 0x79c10a4a258a06 0x18941fb85bc842b 0xa941414a4b8c4e)) (q (w 0x4544064a4d841e 0xd4a527c8a7105e 0x18a2528c3710592 0x1252529c3f507f6) (w 0x115c22c83f50862 0x295e360877e94ab 0x202449c85371235 0xf2c1e7849494b3)))) (q (q (q (w 0x1dae3d1876a892b 0x1e8e1b482350689 0x21a52dc28f0745 0x10ec3024a5d809e) (w 0x7fc11586290c4a 0x29861ef845694bf 0x298e06d81b102fd 0xa215fc223057d)) (q (w 0xef42734a6587be 0x27bc1cf4a678772 0x29ae091817e94d3 0xe52536c22b07fd) (w 0x168c3024a6f85ea 0xbb417a835494e3 0xe7c4e9834294e7 0x29de3c986b094eb))) (q (q (w 0x1ac635986b10005 0x1dea359c3ed05f5 0x18fc349477b8f32 0x29ee09b885294f3) (w 0x1ace22c86b308a9 0x95253ec9d30741 0x1e6c37f4a7f84be 0xc7c3f946ff8e26)) (q (w 0x274c1cf4713863a 0x274e4e983449503 0xae4541c3950759 0x2a1e0fd81fd150b) (w 0x2a26457823510f5 0x1c62545c47907a9 0x178434b46c58d8a 0x2a361b488068e33))))) (q (q (q (q (w 0x164e0f6859f0b25 0x1762547c7110f2d 0x1b043924a918bde 0x17bc35146c18efe) (w 0x151e2a38a168eff 0x13243284a178a46 0x20a403787bc9527 0x2a5e3c0876c952b)) (q (w 0x2a6613082670501 0x171a54dc21b0501 0xcb41d64a9d846a 0x2a8626686a8953f) (w 0x2a8e1dd83bd0a55 0x1cfe39687930e7d 0x102439687930e6d 0x11f42c144098782))) (q (q (w 0x21e414787c48e6f 0x2a9613a829110f3 0x1a5a43cc7ad10f1 0x14041ea4aa78bc6) (w 0x2aa627684e907b6 0x1414555c3db09d5 0x1a0c251852a955b 0x2ac62f1861c955f)) (q (w 0xf524cac9950429 0xda43ff4ab38a82 0x8c01384ec956b 0x2ae626383d4956f) (w 0x114a55dc61308a9 0x14c1404abd804e 0x2b0609b8184957f 0x16f2561c073116d)))) (q (q (q (w 0x2b163118627044e 0xf52563c4c907a9 0xe42564c5010a0a 0x182c3574acb84ce) (w 0x2b3e1ef84ec959b 0xf52568c1fb0675 0x14fc5594ad38982 0x2b5e02a845495ab)) (q (w 0x116223bc47710dd 0x11f4228486f8c26 0x87410a44518c16 0x2b6e4ca831895b3) (w 0x1f4e3ee87d3002d 0x2b761d982f50761 0x2b7e0fe82010586 0x1b1e36387970d2d))) (q (q (w 0xf040018a770e59 0x2cc017802d0e5b 0x67407d80fd016a 0xbe17783ae805b) (w 0x194a53bc6110b21 0x5a570c6a105fa 0x121c1ea41f583ea 0x2b9609d818095c7)) (q (w 0x1612573c2d10631 0xd62574c5890872 0x2bb63568aeb85a2 0x2bbe1d98267075d) (w 0x2bc62c383f50b09 0xd0a579c4c90d45 0xa3c4394af58d8a 0x21ce43c860b0f6e))))))) (q (q (q (q (q (q (w 0xe5a57bc1c10301 0x164257cc6a105fa 0xec1ea45918b3e 0x280c2b9403b83fe) (w 0x158c1e785649407 0x159623785768ac7 0x13a257dc75f0f05 0x26244d44afd8946)) (q (w 0x2bfe26686349353 0x13a2580c4a10a4e 0x22a581c4ed07de 0xa02582c439087e) (w 0x263c2b94b078556 0x149a585c1771613 0x18f2586c52b0866 0x1b7a587c68505a2))) (q (q (w 0x27e41a24b118f36 0x148c02a842293f3 0x18bc3284b138a4e 0x7342494b1585e6) (w 0xf3c1e585830b0a 0x181621e8604962f 0x1d2258cc13d06a9 0x1892363c5150d8e)) (q (w 0x178c2e14b1b8572 0x841f9803e8b87 0xeba58ec2290043 0x2c443a54b1f838e) (w 0x47428c89810e97 0x143428583d49623 0x120e2418ae29643 0x2b8e20381170a31)))) (q (q (q (w 0x18a4311826b0c09 0x1db43c0874c9647 0xbcc17e83528edb 0x2c964c785768f03) (w 0x1aba593c11502ed 0x62c3e64b298d0a 0x19e43514b2b8f4a 0x184c54d8284965b)) (q (w 0x2cbe20084549537 0x145c598c9f30ae5 0x2cd60dc81829667 0x18da3aecafb0eb9) (w 0x11b430c4afb85a2 0x49c0c04b378b5e 0x5ee0dc817a9673 0x28e62bb8a39088d))) (q (q (w 0x2baa592cb2502ed 0x21da575c681049a 0x15ca59dc87b0cae 0xadc1d94b3d89fa) (w 0x2d061c583ae967f 0x2b6a5a1c7570ae5 0xcc418b4b458146 0x1cd41e04b478422)) (q (w 0x2d2634086ae8e6b 0x183c3574b4b8c1e 0x2d3e4f78696969b 0x1d545a8c45b0ae9) (w 0x11f422a4b5388aa 0x2d5e0e9858896ab 0xeca4c7c98f02ed 0x942744b5983a2))))) (q (q (q (q (w 0xda41a14b5b89ca 0x2d6c1f084e496bb 0x2d86231861c96bf 0xc545b1c0230429) (w 0x7f45b14b658626 0x15d25b1c313062a 0x18243574b6793e6 0x10f421d858296d3)) (q (w 0x2db6196831296d7 0x1a42398c7310781 0x19a45b7c6190ef6 0xbf41aa4b718cda) (w 0x2dd620d845496e7 0x1772597c45b165d 0x27428b4b77882a 0x2dee3aa857496f3))) (q (q (w 0x148a5bec11d068d 0x1462208c4110a82 0x3842884b7f823a 0xf025c0c4e509da) (w 0xbcc32947338e66 0xc5a5c1c6350c7a 0x70c5744b85956e 0x2e263048b48970f)) (q (w 0x1d3a39fc73f0781 0x131c291474f8ebe 0x1d264be87489717 0x134a4bec6091589) (w 0x14045af44d3817a 0x2e3e06c8182971b 0x1622596c5511659 0xe8a5c8c587098e)))) (q (q (q (w 0xefc2c94b93863a 0x271610f89c48b27 0x1642050c0a105e1 0x7ac16c42f183da) (w 0x12ae1de84aa85b3 0x12b22c8c5a50ca1 0x7a412744ad877a 0x9460f48250849f)) (q (w 0x94a12ac1e904a9 0xeec210425383d2 0x19462d089bc8843 0x193a1f0c3b907c1) (w 0x7ac16b464f8b4a 0x26f62d289c085af 0x1092329c5a50ca5 0x168c30144258776))) (q (q (w 0x108e1dd84228c07 0x16ea20fc3bb083d 0x168c30345bb8b42 0x16f62d085bc8c0f) (w 0x2a4a43cc39910f1 0x7a453f49c18b4a 0x29de0f68a7694ff 0x2b82549c5a51629)) (q (w 0x78411b4ae1899a 0x27260f389c8846f 0x8e2323c59d0c8d 0x16642db423983c2) (w 0x19162ce86448b6f 0x17b2163c1e3058d 0x166c2f545ed8b36 0x12661da84988bd7)))))) (q (q (q (q (q (w 0x163a0efc1df0419 0x35451241e583ca 0x163e1cc8872841b 0x273a439c0dd168d) (w 0xee44e549cf8c1a 0x28963418b009397 0xc9a0f1c1e30e0d 0x154c58b432790ce)) (q (w 0xf8e2ab83e28e0f 0xa554ca271551 0x1af400146bb8d76 0x1ad635a80028d7b) (w 0xa35bc6b70005 0x1ba40f940038d72 0x1ba637681f28d73 0x7ca376c6ef03e5))) (q (q (w 0x1c3417541f38de2 0xf0639783c085d7 0x1b4a36bc79b0dad 0x1d7c36c46d38f22) (w 0x1b5639586d48db3 0x1d8a36dc72b0db5 0x1e4c36546ef8f26 0x1bc63c986f48d97)) (q (w 0xf0235ac7950d69 0x1e3435b43c18f2a 0x1ba63c686e88d6f 0x1dc237ac78d0e61) (w 0x1ddc001470d8eee 0x1bb63bb86ec8007 0x1aea395c7530e85 0x1d4c39946bb8ea6)))) (q (q (q (w 0x1be638e86f88e5f 0x5a35ec71d0d79 0x7e400b41e783ce 0x7b60f6801683f3) (w 0x5a0f4c1e9002d 0x7dc00b41eb83d6 0x1c7642a801683ef 0x5a398c819002d)) (q (w 0x219400b473390b6 0x1d4e43180168e87 0x5a3afc7f9002d 0x217c00b476390d2) (w 0x5e3d580168ee3 0x81a004c009040d 0x4c103400f801e 0x81e42282068027))) (q (q (w 0x7962cb83b703c9 0xbc21dbc8dd10ad 0x88432842f1877e 0x1dde2cf8a768ca3) (w 0x2b823c6c4c31525 0xefc0f647918b4a 0x1c7646d871c83db 0x2d52103c8dd040d)) (q (w 0x1a1c4cb47938c16 0x1cc641187308f2b 0x1d0a399c8e10e65 0x239c3a9474391d2) (w 0x1d7e400875e8ea7 0x1dc23b1c8ed0ec5 0x1ed400b477191ca 0xf8e21f83e2802f))))) (q (q (q (q (w 0x18a239dca3b0e75 0x29c413581fb0b7a 0x2d723d5cac50f37 0x19e435747b58236) (w 0x206600f82148ff3 0x2116007800903d5 0x189a42ac361073d 0x1cac3854857887a)) (q (w 0x94a395c2c70932 0x29c56d485b80a6 0x984129485f800e 0xcfc2e3486386aa) (w 0x21a6305845690cb 0x146446dc1130301 0x23962608afe91bb 0x265e31b84c30c79))) (q (q (w 0x188c314826b14e1 0x1a9c137860294ef 0x1462570cb2d1527 0x14dc08d869713f6) (w 0x4940c04aff86d2 0x3a407181ec9603 0x2c5e1c383b0962b 0x12aa596c53715c5)) (q (w 0x163431e4b47814e 0x12140e6858696ab 0x3ac0c14b5d8aae 0x2e5e14383a0972b) (w 0x3c00980090dd5 0x2e6624b86388dd7 0x1c0a54b9b858a 0xb1424b8b54973b)))) (q (q (q (w 0xb4c071831496ab 0x26661628998973f 0xc4a5d0c3770d51 0x218c5764ba38436) (w 0xd6c1d8486385a2 0x145a5d3c287174b 0x101c3634ba98e9e 0x1d2c28b46c78bc6)) (q (w 0x1a5c2f086269757 0x27c428b4bad850e 0x5dc4bc839e975f 0x269616289a49763) (w 0x1dce2f5872f0ee5 0x27725d9c0e90305 0x179c4c94bb5837a 0x99c16145e78bd2))) (q (q (w 0x18625dbc3b3075e 0x1b143da4bb98bc6 0x44c0bb4bbb8ea2 0x2a4e54986a2977b) (w 0x187a5dfc49709d1 0x145a5e0c3a30d82 0x217a5e1c1170a6e 0xcbc58f485f815a)) (q (w 0x1bae43a86ea978b 0x126243ac1a71405 0x101c28a473f8e7e 0x27842b84bc7892e) (w 0x2f2e06d84e89793 0x2f362ad855d07a9 0x134e324849d09a5 0x2bca3bac6bf0ee9)))))))) (q (q (q (q (q (q (q (w 0x6b41cf4af3898e 0xf5c24b84e4979f 0x125c28b4bd18a2a 0x2f5634486ae97a7) (w 0x188a5ebc2bd0761 0x18925ecc3f107da 0x13aa1fbc62707ee 0x127431a4bdb81b6)) (q (w 0x13aa5eec6790c92 0x192c31b4bdf81c2 0x72c15e83b297c3 0x2f9621b808897c7) (w 0x1da24ebc60913ad 0x1a1c35747698d7e 0x1a544ed857297cf 0xe7c4f1857297d3))) (q (q (w 0x286050810c97d7 0x4361ac837f04a5 0xd5a576caed1651 0x26f45b14bed86ee) (w 0xd8443a4b638ca6 0x2fbe17e865290eb 0x5da5f8cbd909c9 0xfec4eb49ed93da)) (q (w 0x17bc5f889d787ea 0x4bc1ab4bf18c12 0x2ba5fac24d17e7 0x2a418a4bf78172) (w 0x2fee241858697f3 0x179c19182990739 0x1a5c34a86430c82 0x43c04f81108bcf)))) (q (q (q (w 0x14042c2409f875e 0xb441894bfd97f6 0x2eae5d5817697ff 0x15d23c5c6bf0f15) (w 0x15241ea4c018a7a 0x1bec11b4c038a9a 0xf7427542378dd2 0x30164ed86968dd3)) (q (w 0x301e29e83690aea 0xc6418b82ed05b1 0x131c21c89709813 0x302e1b1839e92e3) (w 0xe82606c12d0a4d 0xdfc3544c0f86c6 0xb3c18c4c118bee 0x30560c381829827))) (q (q (w 0x19ec2fb838f0d51 0x306601b810e982f 0x280a60dc9f50a2d 0x19ec3574c1d86c6) (w 0x30860c38088983f 0x1a52611c9f30a31 0x278c2bb4a6994d2 0x309e13786a6984b)) (q (w 0x148a614c0cb02ed 0x2d7a615c43d086a 0x10e41ea4c2d87e2 0x30c61688354985f) (w 0x1a925dcc4631771 0xdcc1d64c338bfa 0x30de1688b64986b 0x1a9261cc1750a2d))))) (q (q (q (q (w 0x130c3ca4c3b8bee 0x183c5f34c3d899a 0x31060528354987f 0x1dfa621c75d0c39) (w 0x183c5ba477f8cf6 0x31161e5856096eb 0x311e14a82990d7d 0xb740f14c498746)) (q (w 0x31360e583ae9897 0x1e2639787890c89 0x1912627c4331571 0x12e43c446458f16) (w 0x39c27442e785ce 0xb9c348478b894e 0x265457342e78d2e 0x10344c24c5185a2))) (q (q (w 0x314e21a8622930b 0x13a2545c4731515 0x2bcc1ea4c55894e 0x1fe24ebc5ef13ae) (w 0x10d43cd4c578c16 0x314e6298a768f37 0xd623cdc79b1589 0xfc453b42d585aa)) (q (w 0x182c3408c5988ae 0x2b4a62dc4790792 0xb1431b4ad38866 0x317e3ae857698bb) (w 0x303634184a91819 0x187a630c3cf0c05 0x318e23785650eba 0xd525edc98917b5)))) (q (q (q (w 0x38c0bf4c65936a 0x31a64fa834498cf 0x1392635c6830d5d 0xc4a636c4a307b6) (w 0x32c5884c6f858a 0x31ce602857298e3 0x310e2378c430ac9 0x79a63ac11b0a2d)) (q (w 0x61263bc023014e 0xf7c2754c7981d6 0x30762998c1c98f7 0x31f61cf866b0d29) (w 0x12ec1718095016d 0x145c10b825b01f2 0xe7c1d0815302a2 0x1d5439486db13e2))) (q (q (w 0x13aa05bc3610ec2 0xc9444a40f98a0e 0xb8e02981e884b7 0x12ee29989e5181d) (w 0xa024f2c3690d2d 0x267263fc345045e 0x2b3c1ef84eb097e 0x320e5a78c0e9903)) (q (w 0x2ac2642c24d06b1 0xc945f54c878d82 0xb9434a4c8989fa 0x1ae2172c36b073e) (w 0x303a1b5c2890516 0xf52645c36313a6 0x160c646c5570aa6 0x324629a8874991f)))))) (q (q (q (q (q (w 0x324e1ae8321073d 0x2234009800f1079 0x325e29a8b32992b 0x18d264ac0091929) (w 0xf5464cc4c9097e 0x327615782809937 0x327e0d7828f0975 0x308e08e8c230ae1)) (q (w 0xa12559c4c71565 0x1aa2650c28314fe 0x6dc0c04ca38cfe 0x2d1e25f8b46994b) (w 0x1452653c4310849 0x20f2654c57313e6 0x3252655c139026a 0x11fc2c34c95911a))) (q (q (w 0x32be19a83b2995b 0xccc1d74cb1856e 0xac458b4cb38706 0x32d61c183ae962f) (w 0x2212339c6730d21 0x2a41a94cb780e6 0x46c3d14cb986ae 0xccc19a8c949977)) (q (w 0x32f60d287f6992b 0x114a50bc67d142d 0x2a3c5534cbf87be 0x18f2547c3690f46) (w 0x28cc5534cc18d06 0x13744ce4a3388de 0x139463b84ea933b 0x330e132828098ef)))) (q (q (q (w 0x33160fd82a31495 0x7aa663c9d30741 0x13046174cc9814a 0xb5a617c52b0a52) (w 0xb5e31e863505e6 0x329e4378ca708ad 0x332e14280531941 0xf8251bc0e5146d)) (q (w 0x333627684e907de 0x18f2667c4a30c79 0x3346251863505e6 0x321e14e8c87181d) (w 0x334e0f481e70509 0x33561dc83bb10dd 0x60c07580e5109d 0x3366092817c99af))) (q (q (w 0x60a66dc1ad0fc5 0x129c5fb4cdd81ca 0x2b3c25f84ea97ef 0x4ec53d4cdf87be) (w 0x1bfe37f834094f7 0x1f4a670c0e502fd 0x30ba671c7e101ca 0x30be22c845507da)) (q (w 0xc52672ca970b91 0x8540fe821d05b2 0x1d742bc4c099812 0x10f42b045799562) (w 0x2f52673c6a70d4a 0x116c5ba4ce98c1e 0x33b6382827899d7 0x1a92677c60f183d))))) (q (q (q (q (w 0x12fc4ce4cf185e6 0x1bf637e8278933b 0x13aa61ac2b31869 0x2e2a679c3fb07e2) (w 0x1b2402d4b8b8ba6 0xda44084cf58d6e 0x994138805899ef 0x127c26384e899f3)) (q (w 0x28f64e38a3c99f7 0x33f607480e313bd 0x612086c10d06a9 0x8246374cff99fa) (w 0x1c1436282790682 0xc4c0748cc898df 0x11e462c4d01862e 0x86c5414c598c16))) (q (q (w 0x8540fe8a8383f6 0x340e18a831301d2 0x34162c4855308ed 0xbea683c6010d51) (w 0x2cc0a84d0987de 0x10d42ef40b38232 0x1ec3d441198bb2 0x1bc3db4d0b80e6)) (q (w 0x342e6858d0d904a 0x2542687c66311f5 0x20a2688c8930cc6 0xdb44044d1380f6) (w 0x207c0cc87b29a2b 0x4544014d17917a 0x15ca68cc89d104a 0x342c59d4d1b8a7a)))) (q (q (q (w 0x2e8633f8ba09a3b 0x251c00780090e85 0xa9414f8008928f 0xa9414f88449a3f) (w 0x3c004883e9a43 0x1a2c1ac4d23914a 0x79c13f4d25827a 0x81c007800903d2)) (q (w 0x348e0098d229a4f 0x349a694c13906ad 0x13042564d278026 0x3c3984d2b8a3e) (w 0x20b4009882d0012 0x1a9426685909a5b 0x3c00988429a5f 0x2732698c8c10012))) (q (q (w 0x37418c49cd8c1a 0x265c4de4d338426 0x10ec5384d358c6e 0x60a21dc6250c52) (w 0x34e65e58d37820a 0x34ee09a81391085 0x9fa69ec2f506a5 0x304213fc223043a)) (q (w 0xdfc2fb867b1a5e 0x34fe26084aa9a5f 0x422550caa10b21 0x18343014035806a) (w 0x1a9c3528253087a 0x94a4e8c6ad13a2 0x1aa413286030c1a 0x274435683cf099a))))))) (q (q (q (q (q (q (w 0x3506054831893a3 0x17f4662c60d1989 0x351634585289a87 0x9f269ec2ed1a79) (w 0x193a6a3c223043a 0x11bc47f464f9542 0x14d440b4aa188ca 0x4d44294d498a66)) (q (w 0x60a6a5c8a30272 0x36469c4d4d837a 0x9c69b8c769a73 0x4d41a781e90632) (w 0x353e06c8a2700a6 0x6c469c84a30295 0x1c69989a705b2 0x1ddc31b49a78656))) (q (q (w 0x184c1404d398d5a 0x205427e87cc9aa3 0x249c27e87e29aa7 0x355e67985bc9aab) (w 0x1a926acc0731139 0x1d9c0f24d5b8c02 0x101c2234d5d8d7e 0x35860918ce09abf)) (q (w 0x33826b1c4a71999 0x2c342114ce1826a 0x3b441d44238a56 0x1d3439e84469acb) (w 0xc62223c51b08ce 0x101c2234d678426 0x127c1ea4447918e 0x32de65b87ae9ad3)))) (q (q (q (w 0x24a26b5c5d505e1 0x35266a488070a7a 0x35b63dd807311e5 0xbc26b7c0730f91) (w 0x2ba42b34d718c12 0x1e6438c4d738b0a 0x35d621e86028e33 0x2e626bbc37b06a5)) (q (w 0xf2c2b34b998c7e 0x352452c4d798792 0x35ee6bc8af094b3 0x1a946bacd750d4d) (w 0x14b427785849afb 0x13f40d58c429aff 0x13a45ad80f09b03 0x121424483d49b07))) (q (q (w 0x27fc2a385609b0b 0x361e2668bcd0872 0x362620e81310a51 0x15d26c5c3cf0921) (w 0x16b430d4d8d88c6 0xad415d8d2c9b1f 0x364e01c81089b23 0x1aa26cac3770759)) (q (w 0x50a6c3c6a51b0e 0x16f43154d9780aa 0x366e24185829b33 0x35ca6cec4070a31) (w 0x1a9a6cfc585099a 0x7bc163438d871a 0x1aec37b870b03be 0xd041a2801d0136))))) (q (q (q (q (w 0x1c7c4c5871104f2 0xd120f7c235073a 0x1c7c023c711008e 0x7be11a839d03de) (w 0x1712023c235008d 0x14cc41345c5846a 0x1c2e69a83148def 0x11526d0c0550299)) (q (w 0x182c3144da388fe 0x369e0138c769b4b 0x36a6101826f1495 0x13c627884f50fc9) (w 0x13c43f984f3126d 0x242427e87e089e3 0x242619683b289eb 0x35046334dab854a))) (q (q (w 0x2b416c4d4181c6 0xbce179862f015b 0x18340a484471189 0x13d448b44478c22) (w 0x20ec4ef44f189e2 0x1504209852489eb 0x30b661684e48a4b 0x36b614f83890759)) (q (w 0xc5c18980a505b1 0x154430186aa814b 0x184460f4daf879e 0xf61fc803c9b63) (w 0x1ea43fb846f1801 0x30060c381d1038e 0x36ce1e48b2113d5 0x36d615c82b31a59)))) (q (q (q (w 0x36de23e848d1a15 0xc4a6dcc657105d 0xa0a1a5c0a50696 0x36f61138dbb8442) (w 0x26ec09c813509e9 0xf2462c4dbf81da 0xf24212897298b3 0x30a60c48c289b83)) (q (w 0x26cc3d481af1051 0x266e2a2899a9367 0x4426e1cac90b11 0x118c2bb4dc58176) (w 0xd840d389e69b8f 0x2ace2828ab293cf 0x1dda6e4c3910d51 0x137c5a34777877e))) (q (q (w 0x34ae0558d2a968f 0x922302c5a30c09 0x3b467e42498c22 0x32561978c9499fb) (w 0x32ca4d9c9b31a2d 0x7446584cb3838e 0x313e1dd8c4e9a2f 0x368a569c3bd15a5)) (q (w 0x1a0c6674da38c26 0x10463438410999f 0x30425fac68917e9 0x1a1416a4c118cf6) (w 0x307e3048c1e85ab 0x2cd2422c0131089 0x80c6a140d781ae 0x359e0778d669a87)))))) (q (q (q (q (q (w 0x1b92269c50309a5 0x26ec67f46e58732 0x34be1008d2e99ff 0x2c4a4d4c00b1351) (w 0x21c45c14b139416 0x218e34288629707 0x275a39fc3b50e7d 0x16743c449d78cf6)) (q (w 0x26761de899c8f13 0x2b82640c00b1901 0x9d42234ae18cf2 0x176402b8420888f) (w 0x1a0c66845d78bae 0x2116103884499a3 0x134a5f6c67f17d9 0x184c66644d38ab6))) (q (q (w 0x33161018cc48ab7 0x269a644c1ad1911 0x6ec60049a7800a 0x2de08d80b69803) (w 0x372e02a85210849 0x373649c818f102d 0x18da691c8a51a45 0x50a6e7c9970ca6)) (q (w 0x2e720a1c005000e 0x37460c28b9d800a 0xeb26e9c9e10ae5 0x29346938329070a) (w 0x241423287ca949b 0x375e19483ac9bab 0x376619683291a4d 0x2bfa538c3c914e1)))) (q (q (q (w 0x83c6934ddb880e 0x168c2eb4ddd8506 0xcb419486ea8baf 0xb6400382148dd7) (w 0xd2e177834b05b3 0x377e2d085a30c49 0x16f26f0c3e109d5 0x48c6334a7194e2)) (q (w 0x329c6e082fa9bc7 0x329e0d087fe85f7 0x37964ab85ad12d1 0x2fe60718bf918cd) (w 0x2d026f3c0d902fd 0x1040164b41836a 0x16de3b485b6805b 0x79a3b4c1b51969))) (q (q (w 0x334a680cd010426 0x23d26f4c0e301d2 0x181a6f5c7bd08ce 0x1cca08cc5d90232) (w 0xa7c68f800f0026 0x4c3b14607854a 0x252c68fc009001e 0xa7c6f7c3291bdb)) (q (w 0x178c6214df18446 0x277c67e8a269be7 0x101c28d4df58016 0x2f8633c8be09bef) (w 0x13a2326c64d0c75 0x27ec34a44c38986 0x216c1aa4bc39786 0x37e61b8820114a2))))) (q (q (q (q (w 0x1c05182150621 0x2a7e15c8a9e8623 0xd4a6fdc0e10629 0xb4469a4dfd8d0a) (w 0x1db63b685c89bff 0x373a700c5fd0d51 0x193c6194e0385e2 0x150c3544c338bfa)) (q (w 0x381e2ab8ac89c0b 0x382661b821b17fd 0x37662cf87771bb1 0x1ab413e830906a5) (w 0x4c0f64e0b8502 0x38362cf8009001e 0x79a707c2c91089 0x81c0078e118026))) (q (q (w 0x205429b89269c27 0xd5c02a81449c2b 0x128c31a4e179972 0x386e2518b5a9c33) (w 0x1cd470ec0c90d79 0x2a9c3bd8ab09c3f 0x32763068c9c8ef7 0x383a710c5930bb9)) (q (w 0x37f2711c2b1056e 0x97c1d84dfd85a2 0x2ffc01183149c4b 0x311c39a402385a2) (w 0x38a633f86a49c4f 0x38a2715c2f90c6d 0xfbc55c464f8c9e 0x2ae627484ed144e)))) (q (q (q (w 0xdcc1218dfd1a5d 0x35d66ba8e289a5f 0x35d2716c51f0955 0x31842c84d758cfe) (w 0x31866ba867f0c9e 0x385a6bacc2b0c05 0x18442ef45218a42 0x3184135864e8bbf)) (q (w 0x3006600882898c3 0x10ea70bc20f0505 0x39c18a4a7194e2 0x20bc32b88369c5f) (w 0x145c5cc86949c63 0x34f413f8e0c9733 0x19fc1bd835484ff 0x1a145b98afa9c67))) (q (q (w 0x14c02b8aae96e7 0x13540758ce29c6b 0x3c00987d299c7 0x38de3f480090fd2) (w 0x4c00780090ee1 0x240f44e399282 0x38346e74e3b8026 0x244244e3d865a)) (q (w 0x38fe47c8013001e 0x201a720c65d0e65 0x19ec5484e43822a 0x391633f83529523) (w 0x2471f8073002d 0x1ec2723c013001e 0x101c48d4d599ab2 0x19744a74e4991ea))))))))) (q (q (q (q (q (q (q (q (w 0x390e08e8e429c97 0x3912726c4071621 0x18245484e4586ee 0x393e33187329523) (w 0x2cea728cddf1a4d 0x393c41e4e538c1a 0x395e33187ea9cab 0x1d0a72cc0c509d1)) (q (w 0x3c00980091c82 0x1aac15985a505f2 0x19e43568b1b0c4a 0x347c19489ae8e87) (w 0x4c32a8946935f 0x26bc4d88329128f 0x214c29a884e935f 0x3c00980090ebe))) (q (q (w 0x4c00488529c83 0x6843d24e5b801e 0xcb44d841a5834a 0x19543f849af935e) (w 0x140058da68fe3 0x24d432a89369b4f 0x26be2d189ae926b 0x397608d811d0fed)) (q (w 0x24964928655124d 0x26ba72fc1170ff9 0x1d0e33c87430bfa 0xe9434ec69d0c49) (w 0x6543de43a58d5a 0x251c3e449af8322 0x19e46da806f0f7e 0x5a4a3c2b3057a)))) (q (q (q (w 0xf340398e61801e 0x3b435984911c7e 0x60c6e580e301d2 0x396a731c4390302) (w 0x15ac731492d925a 0x398e03987be9cb7 0x24b42438a3f13fe 0x1bac10389471cb6)) (q (w 0xea458d867b0652 0x189415982ad057a 0xe943a1869b0c46 0x2439943a58d5a) (w 0x1a6e49e800f0026 0xeb21d2c3a51361 0x1a761d286ad0d3a 0x2072375c385075d))) (q (q (w 0x20c23a1c7b100de 0xebc0e1894780de 0x28fe71c87c3070a 0x11542f084010b8d) (w 0x2a5c6db8d0b0c46 0x8d472e83470e2a 0xaf433d86ad147e 0xae41568b3b0566)) (q (w 0x73c3a183a50d3a 0xb141a583af0386 0x2cec15e867916ca 0xe9434e82b9055a) (w 0x251c3e147438cfe 0xebc1a58b64928f 0xe9433c867f0386 0xd2e34e82ad0572))))) (q (q (q (q (w 0x1eec1a5806f104d 0xaf433e8b3b0e86 0x26c449a869d055a 0x197c478434b8cf2) (w 0x3a407686b31202 0x8242008407062e 0x1c043a782790a32 0x1d0e11a87150e2e)) (q (w 0x13c413c8dd30e05 0x3640768209030e 0xd6c18a8313075e 0x1d0c1a38345058a) (w 0x204a381c2350ad6 0x14d43a1c8150caa 0x46c3a147038e06 0x256a381c9b10e06))) (q (q (w 0x19ec35687031c96 0xd2c59d82870cf2 0xe945a0869d055a 0x22b432a88ae8697) (w 0x249433f86790696 0x20d21a5c6790cfa 0x20da1d2c7c700de 0x19543e4870380de)) (q (w 0x2cec1a582bd074a 0xd2e33c869d055a 0x149a1d2c4811b49 0x1a762518b0d1572) (w 0x1d0e1f883fb12d5 0xfd61f683f512d5 0x30a23e3c61315ad 0x6fc1d84813822a)))) (q (q (q (w 0x22b61218dfc906b 0x23d2480c4c91379 0xa441d049259a26 0x59c035855e926b) (w 0x1eb4463495b82d6 0x1a646cf47ad954a 0x2d3c4df46998b0a 0x2a9611182c0947f)) (q (w 0xb0258dc5e30b89 0x2d060468089044a 0x2d3e3f58193105d 0xefc1de83c71705) (w 0xdcc1208dfc9b3f 0xdb429b8bc29b6f 0x392e16886389787 0x396e3bb85d504a5))) (q (q (w 0x2b424ecc1bd13b1 0x31a428c4ad18402 0x399e32c89069ccb 0x2f3a734c5390e5d) (w 0x12411c4bcf864a 0xa0411785c68473 0x8e611c82789cd7 0x39b629d85390e69)) (q (w 0x39a262ec63f18b9 0x1bfc13c4e698a76 0x9e400e81de8dff 0x18641f5857683bf) (w 0x19cc2b843eb88da 0x39be73486908ce7 0x14ec29c84630811 0x2a9c55883eb0a66)))))) (q (q (q (q (q (w 0x1c9c3cc8a5713c2 0x178c1d087210e4a 0x1ae437881de87d7 0x14e606281768813) (w 0x15d2378c419185d 0x19c46e94c2f8a66 0x39c634a8a690f3e 0x39c4335866917d5)) (q (w 0x39c630886ae97d7 0x39ce1cf874916fd 0x39d62f8840d0bb5 0x162273bc2870501) (w 0x154c6c24e7988fe 0x12aa73dc5890b0a 0x146273ec63d132e 0x2c1a2e0c6970b82))) (q (q (w 0x28ec5cc4b07845e 0x18343574b998f32 0x30be2378c2e9cff 0x24c00d83e90e59) (w 0x1a542168043097a 0x5440bb85730aea 0x1b0c4f0879702a6 0xd0c38b87110db2)) (q (w 0x10e1b481150a7a 0x10b608e853313d9 0x1cfa25ec26902cd 0x19e451544b7896e) (w 0x3a0623b85828e5b 0xd0a741c53518e9 0x6dc0c14e85822a 0x3a2626581709d0f)))) (q (q (q (w 0x3612745c46f0c39 0x3a362c285870a16 0xd02657c1bb195d 0x23c2183c279060e) (w 0x1c441834e8f80f6 0xc0c37f43079316 0xc1c38f89bf0602 0x10f41ea430186c6)) (q (w 0x232181c62714a6 0x1bc3dc4307887e 0xe9615e83a48dff 0x32b2529c5330d29) (w 0x131c1814cad83ae 0x14cc08e8b988607 0x3a4e0c38b8e9d23 0x245a443c1b1110d))) (q (q (w 0x3a4248ac9150caa 0xd12748c11d141a 0x101c5bf4e958b82 0x97c13585da9d2f) (w 0x11c1f585c69d33 0x1c7c3b582350bc6 0x11e1b182910742 0x1dcc1f5c2350681)) (q (w 0x12e43c481f105c2 0x1e6434b86950856 0x1c7c39083e90e22 0xd8c1d084bb183a) (w 0xb2c5b241f18a66 0xd0404d8c4a87d3 0x3144c0409b868a 0x10ae4d283428683))))) (q (q (q (q (w 0x12e617c82f50d49 0x2f823b9c9ab122d 0x1dd42f647898596 0x1dd6337861a8bdb) (w 0x312e17782f50625 0x2e6274dc6670c35 0x101c54e4e9d8a6e 0x3a7e10780a4953b)) (q (w 0x3a32750c5a70c35 0xcac6e24e8d83a6 0x11412e8cf49b8b 0x1a5c06380c9085e) (w 0x1e645938153068a 0x1d5c37386db0d8a 0x11608a83690ec2 0x97632c865f12cd))) (q (q (w 0x33d64b48533124d 0x2fca751c06f1675 0x19643e44bf3848e 0xd6413083969d4b) (w 0x13544ba4ea786aa 0x3aae32e89549d53 0x2ccc2b984db131d 0x135c26c8baa89b7)) (q (w 0x11bc4b244d989b6 0x17e62fc85da89b7 0x2cea4c7c07b11f9 0x1ec3fb4ead80f6) (w 0x17e612185f89d5f 0x3ac63d380711005 0x2a843db84630f89 0x2c2e08b8b0a9543)))) (q (q (q (w 0x1f22759c07b1205 0x11944794eb580de 0x3ade2b985770a66 0x96e389825b0fa9) (w 0x38ea561cac30f65 0x38a271dc207001e 0x1eca714c5a50b46 0x3c0a24eb980de)) (q (w 0x14d45854ebb8026 0x3af603d8e3e9617 0x1eba75fc0730f75 0x20da760c7c9063e) (w 0xa445b04ec380f6 0x3b160f3831296c3 0x240a763c561141d 0x1d746c64ec98cb2))) (q (q (w 0x14cc3dd475d96c2 0x10e42484b618f96 0x20e2765c3f70c4e 0x14b40b746f78dee) (w 0x20441b689649d9b 0x3b464f189a09d9f 0x47426c4ed39b1a 0x327e2328c9e89b3)) (q (w 0x227476ac07b1039 0x3b5676a8b3a9daf 0x200a700c38f1c01 0x1ef276cc8f30236) (w 0xc6c18b4edb80e2 0xe8413b83449dbb 0x205213bc7270e2e 0x1ee276fc7fb0cb6))))))) (q (q (q (q (q (q (w 0x1ac0444ea59d4a 0x3b8e0f68e7c9dc3 0x2452772ce0f16c9 0x1a40b6425d84ba) (w 0x140038144922b 0xe7c4d08ece9dcf 0x50409f88489d9f 0x240098e609dd3)) (q (w 0x14003814c9cc3 0x3bb601c80889dd7 0x136248ac38f1229 0x2f40b444d98a66) (w 0x41a778c5491ddf 0x1bc00b41078176 0x3bd611080a49de7 0x25a2762c1eb1d89))) (q (q (w 0x257226cc92709b2 0x3acc59d4ef79512 0x3bee00283e09df3 0x306277ec37f1159) (w 0x195c47d4c198662 0x1b3e36780d09dff 0x37ea780c53317d5 0x222195c32b0596)) (q (w 0x34c3984f0380ba 0x3c1e29989569e0b 0x3c2647e85e311fd 0x2414785c0730f95) (w 0x221418f89029e1b 0x3c466c689629e1f 0x1d7a789c0730f4d 0x3c5600780090026)))) (q (q (q (w 0x1aa20bdc12502f5 0x4c3a94f178a9e 0x200a78cc00f0012 0x14bc39a4f1b834e) (w 0x206610f88189e3b 0x3c7e4af85331241 0x3c861c9826d02d1 0x3c8e08f81210d75)) (q (w 0x3c9646186611171 0x2df2793c18f0ffd 0x14d43ff4b7d846a 0x22e632c88b89e53) (w 0x2dfa795c53515c5 0x18923b6c2350eda 0x4bc421462584de 0x3cbe0e88d0a9e5b))) (q (q (w 0x38ea798c5610d51 0x3af46964f3384be 0x3cde1c48c329e6b 0x20ba79cc07b1061) (w 0x1ec4134f3b80f6 0x3cfe36283469e7b 0x1f024fac9f50a35 0x3cf44794f4180e6)) (q (w 0xe241c28e0c9e87 0x325432d8dec9e8b 0x222264ac333066a 0x1e9a7a3c9270cb6) (w 0x37b27a4c18f0332 0x18da7a5c389070a 0x32ec4934f4d85fa 0x22bc4ae8969102a))))) (q (q (q (q (w 0x20dc08a87a29e9f 0x3d464578969102a 0x20604180810881 0x20e2041ced51139) (w 0x196c4b44dcd9b9a 0x2846fd4ed5912e 0x80416140a181c2 0x32f43d44f5383fa)) (q (w 0x63c5934cbd9e92 0x1c6638c86269eab 0x20e27abc65b0f91 0x3d6648287cb00e2) (w 0x21fc7adc65b115d 0xeec20e81f49ebb 0x3d863cb8aa69ebf 0x3d8e3f781ad118d))) (q (q (w 0x3d960cd81950fb1 0x3d9e0cd81ad0f9d 0x1e9272bce570fa9 0xadc6f74f6980de) (w 0x37be1d883af0562 0x4c0078009109d 0x249c58588149ed7 0x6540c787cc9edb)) (q (w 0x336066890e9edf 0x240a487c9451e31 0x1ec78cc7df09fa 0x3bfe77f89029ee3) (w 0x24747b54f7380f6 0x3dd627e88ae9ed7 0x11943e484fd0f49 0x3dde2b985751e32)))) (q (q (q (w 0x39127bcc1cb1a15 0x3dee7148e0f1c76 0x3a92764cec911e1 0x6ac3d34ea580e6) (w 0x25a20d2c1a50f9a 0x38c27bec7f509fa 0x3dd43eb4f7f80f6 0x3e0629e88149eeb)) (q (w 0x15dc2b985331ba9 0x241442380449f07 0x3df27c2c07b1006 0x243a7c3cf770a66) (w 0x25a27c4c2b1057a 0x3e1c7c14f819f02 0x399e73389269f07 0x22b47c3c2f11bfd))) (q (q (w 0x3e360e583b29f17 0x25fa7c7cd0b056e 0x15cc2ba8f1908c6 0x6ac3e74f918ad6) (w 0x6543d24f938332 0x27a27c9cf930f52 0x28cc4ae49e9865a 0x24427cac7c912c6)) (q (w 0x284473388051976 0x28767a78659143a 0x399e3f781a11021 0x3e5e4828f090d2d) (w 0x2c262998b091301 0x3e6615882b31541 0xe1c7cdcf790761 0x3e7e4a588449f3b)))))) (q (q (q (q (q (w 0x2bba7d0cad70ec5 0x2c244794fa38396 0x2f8c6854b09913a 0x37ca7d2c3ad072a) (w 0x3c7c4918df38526 0x3c7e346853316c2 0x23ea626c38b1899 0x17544314fa780f6)) (q (w 0x217c05182d5161e 0x2ca418a80f3001a 0x762431c2d10046 0xeb4158826b1e2e) (w 0x80479b4f17875e 0x3ea61b988ac9e6f 0x7642a78d750d51 0xeb46be82b705e6))) (q (q (w 0x20126bac1fb075e 0xacc02183ad070e 0x212c468890b113e 0x2c4a7d5c84d1232) (w 0xeb43298791079e 0x128c2d288450566 0xb141658fab1c32 0x1a0c5b482f116ca)) (q (w 0x3ebe26484e89f5b 0x25d470c84a3137a 0xbc47d68d350616 0x3e427d6c68316d2) (w 0x3ec60bb86dd0eaa 0x55c0a18ccd018a 0x14ac29181130a5a 0x7dc0778b849f67)))) (q (q (q (w 0x2bbc7d983bb083a 0x3a3c2518871108a 0x1a0c5b282cb05a6 0x3d40ca8ea91f5a) (w 0x9c6664b8584ea 0x3ec27d9c31709da 0x14ac29181130a5a 0x9d430a8c6a9f63)) (q (w 0x5dc03d8d189f6b 0x3ede64c8b829a33 0x3ee61e584c916bd 0x3aa47d68b851f69) (w 0x148a5c2c275032a 0x18e42e989bd099a 0x148a7ddc6831a6a 0x14446018c990ba6))) (q (q (w 0x13a4666814307ba 0x3eec185869d09da 0x128c4388c6b1b3e 0x31ac74786150d06) (w 0x3eb613a8fad0ad6 0x2c4a7dccfb91379 0x3eee4de83cf099a 0x65407a8fad1709)) (q (w 0xae47d24b859d52 0x3e9619681fb03fa 0x3ec27d6cea91d1d 0x31407780e71ebe) (w 0x3d7e25186831f66 0x3eb47da8fbd865a 0x65407a8b851f4a 0x25ac2278522970b))))) (q (q (q (q (w 0x128c3418c9911ca 0x1a0c63582f11706 0x7627d2cb4b0946 0xe541d783ad056e) (w 0x33227d6c1fb03fa 0x3e944ba4fb5948a 0x26047a14b85970a 0x1d843738fa59dae)) (q (w 0x9bc13583ac9f7f 0x7ac75e82450bba 0x5ba75ec27516ca 0x9a61c383ad04d2) (w 0xac4045826d0759 0x157c13481d89f83 0xf344228aef1f82 0x13ac28889870792))) (q (q (w 0x3bc18b8027003e 0x14cc5884fc19dd6 0x3f0e7b5886d1a46 0x3efe52c8fbf1f21) (w 0x3142af8fc304d2 0xc5c20a84011b42 0x3f0410a81eb1d7a 0x2d941658633017e)) (q (w 0x367c304856b04ea 0x9a624e84a70d5e 0x18c13983a902e1 0x15ac7df4415870e) (w 0x59c08989ec9d7b 0x9cc29683a91f32 0x3af41c38063082a 0x9d456d81ed018a)))) (q (q (q (w 0x27c461c8f42882b 0x296475e8f910eaa 0x72c4ad4c398ad6 0xe1c20a8eeb1a16) (w 0x34d471e85d50b96 0xca405f86090ad6 0x37b432b893c882b 0x3de40b8495b908a)) (q (w 0x157c21e8b769f33 0x15ac03182451f32 0x10842ee4245870e 0x1b6131806d04e2) (w 0x5340368f7902cd 0x18cc4ad8387048a 0xca405f8c39082a 0x125c253849d04d2))) (q (q (w 0x3a3c357860901ea 0x1b60ca8b851d52 0x3dd47be842d1aa9 0x2bbc7bc8ebc829b) (w 0x3ecc1658845018a 0x3b5a122c27516ca 0x3e44134c3b51f0a 0x22c0348a591872)) (q (w 0x123c685807f0562 0x8428883cf082b 0x333427684e907ba 0x18d431c8e0d0616) (w 0x21c412283291f72 0x15ac3048d9f00da 0x3aa45c28e8f01ea 0x3f0a036c6af032a)))))))) (q (q (q (q (q (q (q (w 0x3dac71f8e39080e 0x18ce2008b10848b 0x1ec76b805911e6 0x9b41308a59028e) (w 0x91415983ad070e 0x8540f58317018a 0x2d9416580bf1f82 0x1274253856b04ea)) (q (w 0x24a46aa8eb6848b 0x2dde7bb8f8316c2 0x3e7261cc55f02dd 0x2cf47a74eb78566) (w 0x1b7c36e89f70eaa 0x2cca59ec56b14b2 0x3dc476b8f43023a 0x65407a856b14b2))) (q (q (w 0x47427e8b329d7b 0x10cc02c4ed78a66 0x348c76b8dec9e87 0x3b5e0ca8f6b10da) (w 0x12f61c383a90979 0x256a7bcc1cb0119 0x91469a83291d6e 0x125c75e861505e2)) (q (w 0x1b46cf86af01ea 0x2e140ca8ea91d1e 0x32645af424584ea 0x9141788b830796) (w 0x3aa4747806d1b3e 0x241478c8b0880db 0x18941d6424580f6 0x912312c6ad0566)))) (q (q (q (w 0x3eca122c19501ea 0x2d943188245018a 0x3aa45c28e8f04ea 0x12f47cd4b0980da) (w 0x3af476b80bf070e 0x3bac55b8497093a 0x9d418c8adb000e 0x3147548e8f01ea)) (q (w 0x2e145848329048a 0x29641348ebc897b 0x1fc138826f02de 0x116c2488a4b0aee) (w 0x6542b587ab0566 0x132c2638845082a 0x3bac28883d3079e 0x333401083dd09de))) (q (q (w 0x12f431884ed09d2 0x2c241948245018a 0x15ac03686ad0d02 0x3aa45c28e8f01ea) (w 0x3e3c7d64021832a 0xadc7c68fac80db 0xcb42b5806c80ff 0x1cfa010c0f50042)) (q (w 0x15cc04e84f709f6 0x28ec3aa8b7d0a2e 0x1b7c36e842913ee 0x6544c08b11085a) (w 0x1ee2036c11d0a66 0x244c7d189e1185e 0x2df47d588050e2e 0xb1416588450086))))) (q (q (q (q (w 0x244403680c5062a 0x242c486889f1696 0x241c48c884b11a2 0x136a122c62d032a) (w 0x15dc2b98b611e3e 0x1ec45be87c284d3 0x1d84362806f0f76 0x3ad220ac26904e3)) (q (w 0x10560ca841509fa 0x348c214c59500d9 0x21147b58e3910da 0x3dd47aa8d528923) (w 0x12f432b8f6c897b 0x12f659e8177149e 0x1054265c4911f46 0x2b345b282c50596))) (q (q (w 0x3aa40ca80f504ea 0x845a58b850c5a 0x16562168d2289b7 0x11643dd86330f61) (w 0x6542b58a5900de 0x1eae13a8b648c67 0x105462d85bd0c49 0x1eac16282cb0922)) (q (w 0x3aa426d8b4b0c5a 0x12460628b850042 0x12443d582cb0995 0x18b40ca80f51696) (w 0x3147548b850042 0x264432b89628923 0x1f22265c5770aca 0x13f46aa897f185e)))) (q (q (q (w 0x136e07a856b1efa 0x85466f80bf1f81 0xc5416982cb062e 0x24364c384568f57) (w 0x9d412284910f55 0x2e1475480f50ad6 0x1b448842458042 0x241c48c890b113e)) (q (w 0x3b5c1018a8a8923 0x1eae1de8497093a 0x18ec27284c91701 0x242e2b584570f56) (w 0x165643685951ed5 0x33e4089814d1649 0x16540fb82b31496 0xf3c53b845b0892))) (q (q (w 0x138c31d85a5137a 0x316c2de890b0772 0x314194819501ea 0x34d435680e701de) (w 0x5361858b4b05e2 0x11266d084311871 0x1162485c4390abd 0xef40fb80630892)) (q (w 0x26f405f83870c76 0x18cc22d84950b2a 0x65407a856b08ae 0x1b2224cd350d5a) (w 0x3dac71c8d230e3a 0x12f22cac00f10da 0x5ba25ec19501ea 0x7dc56b838700c6)))))) (q (q (q (q (q (w 0x134426684950b2a 0x138c31d85a5137a 0x12442b584490772 0x34d4356862d018a) (w 0x11260e58b1680c7 0x38e469184290b29 0x18c224886d1ed6 0x39c178814d097a)) (q (w 0x314185849101de 0xca45c2862d1d52 0x18e0108b4b048a 0x1ee402284491009) (w 0x13c4299806f0ae6 0x212c468889f109a 0x3d42b589071232 0x1eac22b4045832a))) (q (q (w 0x182c56d8acf07be 0x116c1388576829b 0x13bc28883cf14ee 0x534162863109d2) (w 0x2b3462d8d57074a 0x3d42b582750c16 0x18c0108b4b032a 0x2e141228329008a)) (q (w 0x1ab4486414d9d52 0x1c2c1ef8cdf1b4e 0xd1a138c31915b6 0x9a20bac6c502ea) (w 0x8d40ba43a589b6 0x229c32b88ae82eb 0x9c416284148853 0x845c280f50ad6)))) (q (q (q (w 0x1442138c2f104ea 0x337c6d386ad1b82 0xc6456d870b000a 0x2a3c406441585e2) (w 0x229c4ab894f149e 0x1b147a7865712a2 0x112452c85730ec2 0x13bc28883d3108a)) (q (w 0x1abc51e863109d2 0x21c224acb4b0ad6 0x12f64228ed7092e 0xfc58e83fd09d5) (w 0x11d464d84ea89a3 0x1ab4513844d08f6 0x134402f808a8b2b 0xff4288405f9076))) (q (q (w 0xf7c66f84eb14ca 0x80c158859500be 0xc2424a86ad097a 0xbc4138841505a6) (w 0x2d2c0318045029a 0x65407a856b04ea 0xca40108b851d52 0x1b44274045848a)) (q (w 0x1c743b8883f13fa 0x1ec421687ca80c7 0x1e6c22d806f0f76 0x57c0aa80590c16) (w 0x2b3462d83b3075a 0x1fc7d681ff0572 0x2d2c128856b065a 0x1ec20a6c27503f6))))) (q (q (q (q (w 0x5dc03787bb023a 0xe943b086e702bf 0x3bc0738063029a 0x3aa40ca80c50922) (w 0x845a58b850c5a 0x3d4022832d00fe 0x182c21d40638ad6 0x88410d86ff04e2)) (q (w 0x2d2c03f8063062e 0x8475480f50ad6 0x86022832d03f6 0x380a022c3cf0a21) (w 0xca471e406383fa 0x2bac3738bbc829b 0x367c7c881e70ec2 0xeb4073837514b2))) (q (q (w 0x30dc70488631f7a 0x2ffc5b4856b1696 0x53418a80c50046 0x88616886851f52) (w 0xb443428f870629 0x9c66fc8e02848b 0x88616886850442 0xdd607380ef03d9)) (q (w 0x3d413a82210041 0xe0c6eb4021832a 0x195432b89528443 0x264432b87c8874b) (w 0x1b743aa85770996 0x25a40218814882b 0x22bc47588671292 0x22c411a895e8923)))) (q (q (q (w 0x3e046c48926892b 0x12f64b4852d0a66 0x18ce1d28eab12cd 0xb246fc40218042) (w 0x18ac4e38d868e17 0x2b6a159c5fd0566 0xaca38ec8450012 0x1e2433c871d0712)) (q (w 0x1fe46ab8a271ae2 0x205408a83448567 0x3dca3d5c8af1dee 0x3b9a425c7f90c16) (w 0x3842426c1570a3e 0x81e00782070012 0x212e010884b0c65 0x3ec429380551991))) (q (q (w 0x23cc585880290c7 0x390244fc9a308c6 0x2d92468c38b0712 0x3d7c2518a0b10c6) (w 0x3bc3fc8615018a 0x15dc296889f0cf2 0x346436e87550ae6 0x9d47478d0b189a)) (q (w 0xe2478b4863818a 0x1e445058fb4913f 0x21c444f88451aea 0x19e42518ccf1c32) (w 0x10540af489f9696 0x2034585891e920f 0x24667b68657121b 0x3bc44f8907189a))))))) (q (q (q (q (q (q (w 0x2d2c178878912ea 0x218e062856b10c6 0x128c66785d31f61 0x3d142e586a88ba7) (w 0x17d446886a88b97 0x137c27183ff07aa 0x172c31e8997077a 0xac296845b141e)) (q (w 0x1d5407e85730aee 0x3e9437086dd0da6 0x9d430a8e8f0ba6 0x19e40ca80f50ad6) (w 0x1cca015c5bb018a 0x3c6f680fd8cae 0x16ec22489188b77 0x25d40778ccf120e))) (q (q (w 0x18f431b885f0b4a 0xc2c0158b4b05e2 0x218c18d8329065a 0x65407a8275018a) (w 0x1fe433c884b1d52 0xe2461d402b8042 0x13b41f785108b77 0x128c5ee85cb89d2)) (q (w 0x2af22e9c2f112ea 0x261c1e48863884a 0x141ef8c770a22 0xf541ed845291a3) (w 0x1654045806100a2 0xe2c0ec4595944e 0x86c1d98595075a 0x13d410a81ff043e)))) (q (q (q (w 0x25d45138bdd11a2 0x3dcc5a582f10ba6 0x9d418a831705a6 0x1fe475480f50ad6) (w 0x305a0ecc02b0042 0x1c741f781430a8e 0x333427484ed0d3a 0x289c33c84a310e2)) (q (w 0x17dc2248f3083ff 0xf241e6871d0712 0x9c6858c770a22 0x15ac18c8adb000a) (w 0x18540ff8a270cf2 0x16ea0ffc2750ff2 0x12740ff895b05e6 0xca4015867901ea))) (q (q (w 0x1fe413a8615065a 0x212c0ec87730042 0x2bcc28841ff9d52 0x13b438e83ef0bee) (w 0x1dcc0ff887109d2 0x3d42b582750c2a 0x19e43fc884b1d52 0xcb4194802b0042)) (q (w 0x234456d41ff83b2 0x229a2ddca270632 0x5d421445d38cae 0x241c2b989470ec2) (w 0x35f435384490a5a 0x3b1a0bac1950716 0x339c1c4884507a2 0x16ec16282f302ea))))) (q (q (q (q (w 0x25d45ee85cb0946 0xcb40ff8b4b05e2 0x9d401581d90652 0x19e442580f50ad6) (w 0x86c1d6402b8042 0xb141ad831316ca 0x1b7c4fb8b7d068a 0x227c6aa811d1302)) (q (w 0x3dd477b895d01de 0x3142b5827509e2 0x5d65a582f10f12 0xdbc29886f50e35) (w 0xd14741851705be 0x1b7c4fb8a3b16fa 0x355424b811d1302 0x37b4667863d04ae))) (q (q (w 0x23ac4a48ef712ba 0xcb418584f11eea 0x2d2c178878902ea 0x15ac13a80c51ee2) (w 0x5d633c868d0732 0x86c03785950f91 0xf7c4e28763042a 0xb4c2758bdd07b6)) (q (w 0x252c18a831709e2 0x13bc3fc856b04ea 0x7667b88b4b05e2 0x16ec1ea82f31ab5) (w 0x13a45ee83db0946 0x23b47a58ded09d6 0x76419684f11296 0x3dc45a582f10f12)))) (q (q (q (w 0x13dc27d84fd02ea 0x9d433c802b09de 0x840ca80f50ad6 0x1c5a015c6331096) (w 0x130c2c841759ba6 0x8c0f441d99382 0x38ec1de885f065a 0x3ea42ea8789161e)) (q (w 0xd540298e290c2a 0xddc6fe867f05a2 0xb7e3fc827503ff 0x2e841d8884d03d1) (w 0x97c1de885f06df 0xbc41298b0f04ca 0xd5402982df1696 0x212c13a82d11bfa))) (q (q (w 0x8401583770cfe 0xc5c10d8e0e8043 0xddc7148d95062a 0xb7e196871c8057) (w 0x34b2010c0210c65 0x38c2261cb650596 0x2ac1b740218042 0x2c3c1aa825f04ca)) (q (w 0x19fc1688db71bfa 0x32cc730436f86ee 0x16560cc8f490f7e 0xeaa37ac26b0585) (w 0x32d471b43ab872a 0x1b7c4fb87a28e37 0x212e0108f688ee7 0x187a426cb4b1a15)))))) (q (q (q (q (q (w 0x227e2d6846f0526 0x13b418b83df0429 0x25da483c0e11f66 0x251e75a89198cae) (w 0xc5c24e821f0141 0x18ca050c0e109d2 0x26947aa421f909a 0x1f9c7b787cd0086)) (q (w 0x1c6a3e8c7db0fa2 0x1fe0e58fa300fe 0x1fcc38dc6570fd5 0x2d923f3c0210fb7) (w 0xecc15b895392b6 0x9d40e88fa31966 0xadc1f48394934b 0xfa61d783b315de))) (q (q (w 0x7f40fd82b70755 0x9d44d283e88757 0x283e10f87e703a2 0x2965b282d90149) (w 0xb660e88cb3167e 0xeac5b2802f0149 0x1f9c0e88a0f05b2 0x212a017c21f04ea)) (q (w 0x1fe010856b00fe 0x1f343e881150ee5 0x1f5c3fa87ed00fe 0x256a017c02f0042) (w 0x2d941658b1f070e 0x198437f407f84ea 0x86c4bb831701c2 0x1fc0e383b3014b)))) (q (q (q (w 0x2d94165895a80ff 0x269403f421f84ea 0x10c406407f805e 0x255c42c88df1276) (w 0x195c2484043914e 0x9d45b282c50086 0xeb2021c07f197a 0x7f40fd8395014a)) (q (w 0x10e03f802f0086 0xebc1d98267043d 0x10c0e883ab03a2 0x38c4319802f00fe) (w 0x10e2248f68805f 0x84017832f0fb5 0xcb40218e36805f 0x1bc3e740438652))) (q (q (w 0x2f140108c4d0f4a 0x1f3c021802f0716 0xbc010838b178a 0x1fe6778eb28087) (w 0x240c052c0710f91 0x1f241438b58843f 0x1c54380806f04f2 0xc5c1628209068e)) (q (w 0x3bdc4ba80e11bf6 0x205408a827500fe 0x1f9c021832f115e 0x128c48f42d9805e) (w 0x195c6778fa68757 0xa1c5ac87c08dff 0x1c54380827900de 0xc5c16283470412))))) (q (q (q (q (w 0x253c0708dfb046a 0x1bfc4d588a7149e 0xbc3f3832f0086 0x318a017c2d90cae) (w 0x260440340438526 0x86c7cf42d9964e 0xebc1d98aef070a 0xbe0178e308dff)) (q (w 0x347a3b9c0210fe5 0x345c1d7837106e6 0x252c03787c903a2 0x1f463b9832f005e) (w 0x1c6e3e880210e35 0x18c1d98ce91e5d 0x1a141688c371c12 0xbc38d832f04ea))) (q (q (w 0x202c78a471b8c66 0x1f9e7048d948fa3 0xddc7148c351dc9 0x34ac483825c92ef) (w 0x1bd412f8ba117da 0x9d43f389770586 0xbc38d884b1b2a 0x31846748d0a8587)) (q (w 0x2ffc0fe83770cfe 0x365416182b90436 0x258a161c71b005e 0x1f7a37ac7c91d16) (w 0xc4403d8145187e 0x39141aa870b049a 0xac415b8e231c6e 0xebc1618c4d03a2)))) (q (q (q (w 0x19fc01082751b2a 0x1c6c01783771c52 0x1f74178836e8587 0x38dc3f98d2f0fe2) (w 0xb0c194832f065a 0x38c401780210e36 0x287427881748043 0x172a017c56b14b2)) (q (w 0xb2c318884507a6 0x254a0bac0ed062a 0xebc1d983870572 0xb0e13a81b50ed2) (w 0xc464a786611221 0x854002814b19fd 0x3b47d983170946 0x25d41e9cb9f09aa))) (q (q (w 0xbc31281748e37 0x2b3462d8c6b0b7a 0x15ac13a871b0c16 0x845c482c3034a) (w 0x5d60fd8a84805f 0xb0c68182cb005e 0x1e9a017c02104ea 0x35b43d887cb0f6a)) (q (w 0xb0e3b086c500e6 0x18961dd84191d89 0x3602017c02f0c65 0x2ac467b471b8bc6) (w 0x244a3b4c23518de 0x2042279c7ef09e6 0x248a3f3c7a708de 0x3b44ba484b954e)))))))))) (q (q (q (q (q (q (w 0x2edc10d8317120f 0xbc01081b50766 0x1984489491184ea 0x1984402491392a2) (w 0x2a0c18b4805901a 0x340c16580ed07a6 0x845a5897507a7 0x1ee24a9c91104ea)) (q (w 0xc4448986611466 0x26443f3853d06d2 0x20142f18c068f73 0xc463dc83111226) (w 0x1ec44548df31155 0x15ac2788a110622 0x195c7ca4311834a 0x26443f3853d06d2))) (q (q (w 0x2044149876889e3 0x253a3b4c7a7101e 0x3e541f587b98cae 0x295c3b4853d06d2) (w 0x15dc3b0875b0d8a 0x195c4ab44f189e2 0x1c6a3b4c9690a7b 0x22a445588af0526)) (q (w 0x3a0a38dc7d70f62 0x125c2518d551776 0x13c42778d5309d2 0xc4407687690e36) (w 0x340c16281a5005e 0x254c01082751222 0x1f2c0218964805f 0xbe01786328087)))) (q (q (q (w 0x10e4b28de50085 0x6fc188ca2d12e9 0xbe010802f09e3 0x8401781bb171d) (w 0x1d8c32c8cfc805f 0x1c6c32c84f48e37 0x6d46f1871b8ec6 0x6d458047e78042)) (q (w 0x247c32b8926900b 0x20145d987e69223 0x823f3c021036a 0x301c4074805920e) (w 0x25d2489c8a912be 0x85418c82d31076 0x2014017832d04ea 0x26961698ada92a7))) (q (q (w 0x200a507c0550d65 0x2846403880f153a 0x257c4948a9d1209 0x1d543b58a1113ca) (w 0x3ee2508c7570f32 0x1a0c70c84a3159a 0x13aa50ecb8905e2 0x18ac10189cb130e)) (q (w 0x284424e85e112b6 0x355c0d28ccd16ee 0x3cfa4e5c56b14b2 0x15d44898761046a) (w 0x292c22d81130bc2 0x182c6d289bb1bbe 0xcbc0d283291396 0x355c0108b890752))))) (q (q (q (q (w 0x9d456d82c5065a 0x25d450e8a59100a 0x15ac01789530022 0x1a72489c4290fce) (w 0x1a0c251813b10e2 0x3bfc1618b769397 0xb0e16281a51696 0xd0c32b83691019)) (q (w 0x9a43b086c51e9e 0x195c4ae40438086 0x3df46a9897f151e 0x26ec089804312f6) (w 0x25d44e58a590586 0x85418c82c50852 0x9d440289531226 0x69419680210ad6))) (q (q (w 0x10e017832f0fce 0x32620d2c14b18f1 0x128c70d85cb1716 0x195c40642698d02) (w 0x9a40d242c3902a 0x1c002856b1692 0x2b3c7dd480581d2 0x244e34184a31c32)) (q (w 0xbc4489814b0309 0x1c0748975100a 0xcbc0108043000a 0x8418887e7005e) (w 0x10e319802109e2 0x240a188c3871481 0x2f52278c7c900e6 0x10cc6e547e78c12)))) (q (q (q (w 0x244e33c8c5a900b 0x392a4a9c6831c31 0x9d43d64a118d0a 0x287606d8ce28f5b) (w 0x37d2519c2b71f11 0x24f43034a418022 0x299626a8dbe8c0f 0x261253bc68515f5)) (q (w 0x183c73a49858c1e 0x17e634485f89507 0x36ca542c1b31601 0xb245b94abd8786) (w 0x9fe3bb827e8593 0x2b82525cddf1495 0x19fc0864ae18aa2 0x2bce3428dfe821b))) (q (q (w 0x30ca2ccc5990b6d 0x19fc32745b78402 0x166e2cd85ec8c9f 0x2902290c52106ad) (w 0xf3455e45ed802a 0x1a76341869c9483 0x28fa55ec64915c1 0x377c1814a3f86c6)) (q (w 0xbee30982fa8607 0x373a570c3cb1b15 0xd641b88b291ad6 0x1a1418a817906aa) (w 0x5e4122437185a2 0x5341d388ad06aa 0x97434282d106e2 0x7a2122c0210086)))))) (q (q (q (q (w 0x25421b8c0e901c6 0x2bee4b188ad8cae 0x30dc09c8aeb00c5 0xb443428d9f1d8a) (w 0xeca584cb9f0046 0x10c13a825d1c12 0x38946fe4b0b848a 0x1a14168814d06e6)) (q (w 0x10c1228b0b04ba 0x5341b98f8a848b 0x18cc34282d1062a 0x84021824501da) (w 0x1eec29a87a68087 0xdce1328e3a848b 0x318a585c11b192d 0x22bc3d882930b5a))) (q (q (w 0x1f5a2d6c8ab114e 0x375a58bc7b10356 0x39f258ec3851ea6 0xd5409e81351ad6) (w 0x19e41bb82d11bfa 0x18963128528963f 0x1baa484c2b71211 0x34ac55c46eb8652)) (q (w 0x193c353843d1376 0x38a458e80ed03b2 0x185259ec67f06ee 0x4f409a883b11a2) (w 0x37f41aa805313a2 0x1bcc59e82d115ce 0x17b407683770cfe 0x1bce0dd81bf09aa)))) (q (q (q (w 0x14d474189f31f21 0x9142b948d19aaa 0xd0c38b89e10996 0x339c1ad81850226) (w 0x128c2dd82c50c5e 0x16b430a8bdd0b96 0x6d40c380ed05e2 0x8437981bb037e)) (q (w 0x1fe433c82750ad6 0x91602189750c66 0x16ee3e486570f81 0x27c43aa857508de) (w 0x128c6aa8e830a6a 0x3dd44bf84e9092e 0x18cc12284ef1aa6 0x10c2b582750de6))) (w 0x6d40c3897501da 0x91601081bb037e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(16,869295344000442415),(17,1094477526137757831),(21,76471679376112044857458838),(22,3122293541407430269144091266337316039026720785),(23,76169447916704787935797295),(26,65289410570967669760229511),(29,7822338328240803946633),(30,941344690761965702),(33,1135013221251162159),(34,1008925627301560472),(35,20771479611373918284407259527203119136),(47,2397613254513429727807525127514030568251728006),(49,9298285046662824345769),(54,1393951761447932819056810514858050677622644758),(63,1139539906394447903),(64,71334740848004539675189385),(65,927843789497942074),(77,52174511276858908223245567086349860904),(79,66801121396443998319747208),(80,601704149019882718219608490137),(82,79172890910751),(86,1089987120784113843),(89,703177750965524787600633831443),(91,58654213782778251633642296189116481565),(102,963826397430882327),(107,87421443252359),(124,1013428126947156118),(126,80273610948729),(131,55617266144289887205113992),(134,76473192009122789901680778),(140,623997346519066714172260974762),(161,837756402579759239),(163,981886983952629915),(164,1076465869292830766),(166,623997346629544489140610285740),(175,708167595791243854139286085654),(178,121508719665298),(186,623994624701744423106663227548),(189,5866771764703841624203),(210,539806843754135039706569719943),(236,1103514964042612886),(239,747804643539490373091471999016),(241,282280554095039643588122443794),(242,194621209362531),(243,873790146729820294),(244,873792345753075846),(245,873796743799586950),(246,124804368777350),(247,1271288134118283426971757827006145081196797986),(248,11419319741546961422224856298497859665496098856992),(249,14905419600110310195234),(250,873791246241448070),(251,873793445264703622),(252,873797843311214726),(255,5132051341127332960464877859037358),(259,1026919682631073959),(262,118211795427475),(266,95668787273862),(271,113259362320415),(272,869295345544593565),(283,2150183021712667094620374800023562),(284,747805852612901954708832616486),(290,72544183122399590754295855),(292,1062978718233223343),(295,837765199746654346),(296,1053944579064430763),(297,1053937981860438154),(298,1053944578930204810),(301,100065759207481),(302,1982678),(308,4929217340058791354901595832893575),(312,5111786263590741124084920021827758),(315,129357461045743320324898842),(319,75566239389998634444882090),(326,13577348635934796931113),(345,42041764588987667476736490867946487958),(351,7084382987553988771984),(353,1277980),(355,11289920813158069854226),(356,8966135536155247419546),(362,1094477525197996179),(363,75566829861463123251609746),(364,86446239585456102966550550),(367,564558995411049376183747969174),(369,873792346357121158),(370,114859759342597481028821024),(371,517249969341432039186687935647780430217282),(373,128150416794022560659816468),(376,1917155),(377,134704335896755),(381,70730204191756075540758662),(384,37781330205429361757511722),(385,72846562277375322143342768),(387,8154397742013869195409),(392,1085473624679514269),(403,36269877760486248263516184),(405,1094492919233421465),(416,10552217703737335218207),(421,1139548710609158337),(437,117269494144196338226946082),(439,5132051336894432326296947928703134),(440,7158160953350030549130),(441,1067478468093370536),(442,1022435325195247754),(454,9335178535359059763357),(466,1982585),(469,1094492921111822426),(475,125903880405126),(480,14499591248083033849922),(489,343045005517906092409549589216821899419804),(496,113263121064070),(497,68010231737543660301172875),(500,41875610970659614356377881473753251985),(501,11585037196439035723823),(506,1094495120404390089),(507,1085498367919333552),(516,411078048925814595148352666896638757109794),(520,1058469622188753101),(522,10589512041391199027232),(527,1053962173398221003),(528,981897982156300426),(529,75566497788544600430035082),(530,1053962173263995018),(532,1523770),(533,94907466065759236446699543),(534,309514329630138465305336471574),(541,76171219038350535755694252),(547,4847971317141697102244052499382289),(548,106114483200145),(552,1085491219147604166),(571,8412728724089973891266),(577,8892357587952331268290),(584,623978000606368375088116662303),(586,9298212957725321977899),(588,12470512451469814947858),(597,981902380739747986),(598,1089990970819895442),(603,282280555275770889639756472338),(604,1139548160517415093),(605,309514329630138468605683433504),(606,76171551066180829326352477),(609,601694476432689138425144786974),(613,106394327211814426520059921),(616,64986588856281901023961222),(617,9335146994218279608473),(620,623987670684656130526042914847),(621,7140032174808780426753548086411289),(632,113259362320431),(633,8855401009271242760281),(634,6752183951195412414550),(656,619036820284448719183235235996),(658,8302021236950171861131),(668,1288112508703596570),(670,16912449657),(675,9335079443522806939842),(685,8818512056613516525702),(689,1135030266232520860),(690,12987016787981636993041),(700,2535581007247682056356713288040480),(711,8818327372738400362545),(712,134706416484532),(713,1982691),(714,477896845173195353846318374943),(716,297137347494716228791800496162),(717,307042983687456028022492430370),(726,594267439220693802982813589536),(731,9335178534260957479085),(733,1179664),(734,15638003880),(736,7708172341677700124820318760296474),(737,13356005721448725102666),(738,13355929156955920621615),(741,8265109735504090431638),(745,12483239994),(747,619041959399958371103059591372),(751,9224430507025579237546),(755,4237577169922119083631047376055497164277121058),(757,13429734148749316948012),(758,107214665932886),(764,8781708637711678005421),(769,1080994218401956012),(770,1135037413930541228),(771,869293696008708198),(786,5071147160726529578018178591768710),(793,242),(802,2434178864865468816020628893401122),(803,13724936101522781667380),(806,8966135550450710519986),(807,9335142502161846853812),(808,15637995687),(809,138554908508340),(825,7708187196958688130282974519984208),(826,1020099166546597742856454406176),(844,75869135098843875815719068),(845,98967590600806),(846,8966144560948835467414),(856,14351864145614343323654),(857,1071974372951539846),(858,14499438098204019736582),(859,14647012050793696149510),(860,14315123789751604543522),(861,14942159955973048975366),(862,15089733908562725388294),(863,15089887040847405711394),(864,3023169),(865,3514655),(866,3547451),(867,309519165923766794971811274812),(869,3186959),(870,76472970819351584162988192),(871,118477903405421912725274630),(873,3449113),(874,3547417),(875,3416349),(876,3514653),(877,3547421),(878,3383583),(882,1008906378532102201),(883,3547423),(884,972895730502123655),(885,1139516820879220896),(886,14794739135668052885538),(887,3187043),(888,619041959141658907627880661131),(889,344405636910501781880097036272086786777247),(890,111230030490285588945313840),(891,9298140884736309698590),(892,3350823),(894,1445681871819456550),(895,76471679362598496122437752),(896,3481903),(897,86869472043025),(898,3547439),(899,8855450584058294812829),(901,75566497671438364191400110),(902,3285357),(903,102815075917963),(904,3383611),(905,83567246254135),(908,1032514839326225955247297888316),(909,824246152782233734),(910,68915524037108442636550294),(916,3547457),(917,282276323961615250046836957202),(918,139104530063535),(919,14942313105852063088706),(920,711649014735487006),(921,80273610948710),(922,15052993570294320398402),(923,1085491220020134095),(924,3383631),(925,2842959),(926,3481935),(927,282280555275775397087943393298),(929,1094502817254269129),(932,2842945),(933,2842911),(935,3514715),(937,1080944184179867760),(942,279807093454708262015361998880),(943,702641815480746012),(945,80273610948728),(948,2064508),(949,3383659),(950,264948790484262715057731133471),(952,1053922586415644778),(953,58337423016389147437572143),(954,13577348635934797013040),(955,16040878255),(957,37783101309053563100954672),(959,1139544862318485724),(960,1126034609567867050),(964,1139544311555612853),(965,1094493471136735379),(966,16443400371),(967,3449209),(968,16443482301),(969,132506252337354),(970,1058466873409683663),(972,3416445),(973,623994626362167586713771794632),(977,94905289007684416478355482),(981,777497073694638775968446513183),(982,1080969473349263407),(986,11585118278274758623261),(988,15704465514),(995,936862533691859083),(1000,810742502202245148),(1001,684627416971264024),(1005,1245208),(1011,16175161531),(1016,133051108499480),(1020,16980533486),(1026,128657693171867),(1033,10551803352778528759833),(1036,11678310537),(1050,869298093987979409),(1053,7932924192900087103622),(1054,819735405792378934),(1055,837749804301860922),(1057,864771402066083904),(1058,1026919683100868776),(1060,927821796849270862),(1061,940906973449409311594649436220),(1062,1094503912671674415),(1063,981864992377716826),(1065,1008886590141939808),(1066,11806208973589243494429),(1067,8892402621749313249456),(1069,1053937981860438171),(1071,116010759078035),(1073,579421832517504857890245132423),(1074,109411771653769707727052827),(1076,132505111486662),(1078,1135006073687965820),(1079,113813011087535),(1080,137455262802130),(1081,100616656593031),(1082,29319845722916825340444701),(1084,1080959577744744497),(1086,9298028305192797995054),(1088,12886392896),(1091,5866771765253798281270),(1103,111225640025575111036100625),(1110,16107118704),(1116,117660630065216),(1127,972895731307430035),(1128,39881261948918311197057877226694115357),(1133,10738720795),(1134,12765867562364738166858),(1138,1126033512673812693),(1152,138554908549305),(1155,12282224791),(1156,869295344739156113),(1157,9298167940976811344081),(1158,539789008998963458975094530070),(1159,1080962878159519856),(1160,1785946),(1161,1130537113307701449),(1162,76472675437228434505547921),(1164,79172957757471),(1170,1008919576832639023),(1174,1008905284121591904),(1178,11806425149670160719904),(1187,9664061471),(1193,1099011914909573335),(1197,98968060395688),(1205,1094495120471548102),(1206,12322934001327489499206),(1207,100954161383896490955063366),(1208,1026942225639678146),(1209,130855776895177),(1210,214),(1211,626470504780319687256290214056),(1212,2629919),(1213,123155503693913),(1214,8892393622247982104776),(1215,1080987066072694873),(1216,10551947470165694996502),(1217,708167595791306944670606041110),(1218,129206509478033),(1219,1008925627771396248),(1220,8412692696941886718105),(1221,3383599),(1222,12986944725439260139551),(1223,1053955569616281631),(1224,1080943082252017745),(1225,2028448957264014187371642338213922),(1226,6752310067380087865478),(1227,1126033512673747122),(1228,100615380738099),(1229,619038936716429399463579328666),(1230,8781677119112228790479),(1231,8412670175645416308881),(1232,11806425149669892284448),(1233,8855419025868775497821),(1234,8965941874222230036614),(1235,4361178634399294756335854894129287),(1236,8412683683694915035271),(1237,1753209),(1238,1491065),(1239,1008885483583037465),(1240,182),(1241,1008911880251637793),(1242,8965991420966902775942),(1243,123705729663121),(1244,14630723674),(1245,118209782210714),(1246,138554908508345),(1247,11806479192865622130736),(1248,134706416525492),(1249,14020088512500382261301),(1250,109962371203209),(1251,118211527385238),(1252,109413085282471),(1253,8966104026349407748235),(1254,132502896615594),(1255,132506923163821),(1257,1445688469694529562),(1258,8154325639884241059904),(1259,76473450479740094625972418),(1260,1013424278857834649),(1261,3121505),(1262,118208238706841),(1263,963850593868234838),(1264,3514721),(1265,2892097),(1266,14020088505352482938909),(1267,29319845686888028321480733),(1268,1085473625350676640),(1269,1085491219751575712),(1270,29319845686869884500394006),(1271,3121473),(1272,3383643),(1273,2892123),(1274,1418683915904303130),(1275,3416379),(1276,1292566082363932698),(1277,3121499),(1278,1134987379708313724),(1279,9335079445721964413122),(1280,1139531116141191322),(1281,29319845722916825407553568),(1282,9335178527110843547804),(1283,878304192523108507),(1284,64080595611984007657504902),(1285,137453719216323),(1286,1414228693312036890),(1287,8781614063215860342918),(1288,1099011913835569335),(1289,13825917006),(1290,1139516820342284448),(1291,76472970792326687528386754),(1292,14315123807345938333762),(1293,139105000005820),(1294,968361341193633816),(1295,12215107614),(1296,1126033512875180210),(1297,986407080079573139),(1298,1094498968963555482),(1299,14430003350),(1300,15033876576),(1301,16778911919),(1302,118209782218911),(1303,1013428126611857567),(1304,1085473625686343855),(1305,869293696008462448),(1306,16980492507),(1307,986406526632845459),(1308,29319698112943136233275424),(1309,3416411),(1310,1071974922707345558),(1311,37782916774043986778587184),(1312,1085491218744606873),(1313,1139543209829310624),(1314,9224362949183415115915),(1315,1134992872366907451),(1316,837755299443515453),(1317,1085498367919128744),(1318,626469599377254082491616452780),(1319,837756402579324955),(1320,9224241334399477915818),(1321,14020088509750865256508),(1322,72544330835982463664701584),(1323,3481969),(1324,1135030266030686301),(1325,11806208971939372072977),(1326,6494024117452704669832),(1327,623994626362167563072124059817),(1328,1071974922774503559),(1329,968361341596418201),(1330,968376736504078470),(1331,118761685803158),(1332,37783211921949166198521888),(1333,720663362091008147),(1334,65289669010057027776749704),(1335,9298010295746184970396),(1336,623994626362181100809041051816),(1337,1126002723596443802),(1338,19647258443769736931311642),(1339,1099011914909311159),(1340,1711502556964683836),(1341,8265127720761850642528),(1342,1418669620776534048),(1343,1053944579265749130),(1344,1418669620776599584),(1345,9224457533571481575594),(1346,87421711687819),(1347,76171218835662161023672476),(1348,837765196256469035),(1349,8892357580805304344770),(1350,8043483046404751335483),(1351,309519165923766777377276010522),(1352,1139543212648317098),(1353,76473782561672416254984396),(1354,1008893187614048303),(1355,3481963),(1356,130854568714413),(1357,113811198918825),(1358,109411771653779054783848495),(1359,1085473625686335657),(1360,1080977169931051089),(1361,137453651910810),(1362,8855301948225745174700),(1363,14020088508102268911676),(1364,68917073721256414755258518),(1365,972895730905194646),(1366,1013428127551529110),(1367,1094495120404332698),(1368,13577366650333239574576),(1369,68917073748282960992985282),(1370,7084252354570109820987),(1371,118211594215559),(1372,8412710711340798935190),(1373,114363102478511),(1374,76473524289237686672859340),(1375,1071953480082743435),(1376,120407194779795),(1377,927847086018789423),(1378,8892402629996992659656),(1379,9039931536143424225474),(1380,8412728726839155589314),(1381,7084401006900703273116),(1382,16779190479),(1383,968389382498336903),(1384,105565532823704),(1385,1026942225236975816),(1386,8412728729038447247554),(1387,1071971074416271499),(1388,101716503879814),(1389,824256600021844102),(1390,106115020226720),(1391,8855306449626147848336),(1392,1008923428546789520),(1393,104576031414278396255133725),(1394,120407261962379),(1395,1094477526070509718),(1396,123709555318944),(1397,8966176068551893532811),(1398,1094477526070542490),(1399,106115221528736),(1400,123709823721632),(1401,9298253512116429856951),(1402,1950091627960090650),(1403,123705729695889),(1404,9039899997201130422428),(1405,1966192),(1406,1094495120471548054),(1407,4612172457219889520669),(1408,87971601817739),(1409,118211594494102),(1410,995408229403074696),(1411,1071962825931497515),(1412,76171292595615758518960287),(1413,29319808829438023770046493),(1414,1126020317460406426),(1415,1094498968359362743),(1416,27808651491856696322809878),(1417,75566497793053148128592076),(1418,1022417731398590602),(1419,6862873421734660751393),(1420,9224358428539813773471),(1421,109412398870107956040917039),(1422,76473413397076021429518480),(1423,626471110940451551490166153375),(1424,8412728726838417309849),(1425,623994626362167588914137374928),(1426,29319698112917294823981078),(1427,10551803340134145040406),(1428,16309403835),(1429,5756068777307792465944),(1430,104576695564619044209549341),(1431,130855775903819),(1432,1562802403186245664),(1433,29319845736440270149648410),(1434,87421443293329),(1435,13577312604388663763017),(1436,102815075917981),(1437,1425454),(1439,869295894494970001),(1440,594274090083935937877033230476),(1441,1873550777474809888),(1442,6752310067379282534534),(1443,119861331779735),(1444,16309403883),(1445,16309379279),(1446,16779141327),(1447,711652310853885985),(1448,1585381974309830688),(1449,124528141002842070791716896),(1450,1126033504149856307),(1451,1013428677374058641),(1453,118761685926023),(1454,123708816728209),(1455,7969961829224957935810),(1457,9298262511618834710702),(1458,828762948696916136),(1459,1562802403186180128),(1460,16779190507),(1461,130307229155533),(1462,869295345343209638),(1463,37783212016548400826384464),(1464,37783396483989137116569680),(1466,129206576603275),(1467,871585958027251676400140951584),(1468,12765561280203929632787),(1469,1855536378965262368),(1470,94904624852840169098043423),(1471,12765561280205473407007),(1472,67707778953249512037597367),(1473,9298285046662287753426),(1475,1013428677173059743),(1476,16309428459),(1478,68010010412656769361313986),(1479,100616052662425),(1480,123709354016928),(1481,11806208971389683367961),(1482,118208238706823),(1483,1441249191900184608),(1484,8458383848191200402402953375744026),(1485,1126034063569346611),(1486,981886983818403975),(1489,828762948696940713),(1490,106114684551229),(1491,106113609998385),(1492,1932094823784398874),(1493,27808651527870649867649046),(1494,940907276419107786865001332785),(1495,1860037229746470938),(1496,19647258430245742634549270),(1497,100616052662407),(1498,123709487833241),(1500,111225787599529900205940815),(1503,118761685434451),(1504,34155991687204313848217632),(1505,37783211917454912755327005),(1507,12766097217358431739983),(1508,1932097572630626384),(1509,972895731106177177),(1510,9335079443521531822237),(1511,11806461196059701379097),(1512,104580053358429769665429575),(1513,1558361475721682970),(1514,15973834939),(1515,1085473625686147217),(1516,1085498367919333575),(1517,68916704736828746720600217),(1518,1139544311555875029),(1519,972895730301067417),(1520,1139544311555596466),(1521,1085473625417687185),(1522,7674768884197953249416),(1523,15973834971),(1524,37783211944482009621430304),(1525,37783396411922745173442592),(1527,138554908508349),(1528,9335137998014275797193),(1529,9224218816400803995787),(1530,1058449279075721355),(1531,601703845423247139973876596883),(1532,828762947488833683),(1533,72846193360509895997669536),(1534,72846193360509896198996128),(1535,1094477526137757862),(1536,7139962835959599199243041569120286),(1537,8412710713539151020189),(1538,1589839395187032124),(1539,37782916796570231252451357),(1540,73146875099734884410867846),(1541,11806479192865622130720),(1542,1094495670428213395),(1543,11806479192865622065184),(1544,1139539913106481325),(1545,842273746773524627),(1546,10671538209),(1548,65288746528717261354746001),(1549,1418684466264162330),(1550,309514329630174497402702397472),(1551,16980517099),(1552,936828446482432033),(1553,240188176272918691969226989599),(1554,1445708812606111776),(1555,9335178535360200933549),(1556,10551785325185745502233),(1557,1126030213669077197),(1558,8597155634079757615298),(1559,106390084321065885076029457),(1560,9224466514930870706330),(1566,1103511116020621519),(1568,9224218816399394660499),(1569,34156139337730741036646417),(1570,8265136760399987286172),(1571,123616834470152191827386402),(1572,8296297843674519892463142905856032),(1573,103916131229862),(1575,1026942225639629000),(1576,8965959893570152480902),(1577,76171219038350535755956427),(1578,1094493471136465043),(1579,139104530342095),(1580,1135039612953682121),(1582,1126033512672960563),(1583,1661881594719895584),(1585,34155991763778151360233489),(1586,619043469044415206315850285190),(1587,824246703410593939),(1588,1562782060006162458),(1589,16309403867),(1590,8966104026902922125513),(1591,1072111691360620170398830813226),(1592,227808473021290068920909422617),(1593,37782916796576830268604448),(1594,12765561280206010277917),(1595,7969961822627082592394),(1596,118208171556999),(1597,972895730904776839),(1598,940931148534689183821508083744),(1599,94909458282657221672656922),(1600,8781677118012179792007),(1601,309517654212968340240143351840),(1602,9224430485583491711115),(1603,309519165923712737481087778833),(1604,4464548965583463874585),(1605,37781330205425513064038426),(1606,8412728729037172129949),(1607,68917073725758914401157277),(1608,29319808829428677921341469),(1609,11806208973589042167833),(1610,106115288629401),(1614,132502896590993),(1615,309514329630133965006056054801),(1616,8781704123664878059658),(1617,1139540462862303419),(1618,123705729720474),(1619,7084252339176946802713),(1620,29319845736440270149992480),(1621,6899902026121131114550),(1622,1013430876330533009),(1623,869291496448450713),(1624,869287647553724561),(1625,106115020071065),(1626,869295895300276381),(1627,927841588460568623),(1628,1126003273486385299),(1629,94905289007702009469853725),(1631,968388282987135111),(1632,1094498968963530930),(1633,1071987015254663341),(1634,132506990272685),(1635,19647258443765338347929626),(1636,873796744135131270),(1637,8781704123664878059675),(1638,968389382431228038),(1639,1094498968963571890),(1640,1094498968963571893),(1641,8781523973630522900614),(1642,13893132463),(1643,8043748778028850823258),(1644,720663362091008139),(1645,8043465016613079097377),(1646,118208238706835),(1647,968391031765778567),(1648,968376734960574611),(1650,1914088672081821738),(1651,626473226745148367570164220060),(1652,15772278971),(1653,129206508937297),(1654,1950085030084952102),(1655,16980467919),(1656,9335178530958865768627),(1657,128107534688406),(1658,1135026960918650973),(1661,995413729444282515),(1662,824246153117778006),(1664,58639691477383589835980938),(1666,564568668145920500156685615261),(1667,9335178522163913654445),(1668,119311374540934),(1669,113260302041135),(1670,927828394321231919),(1671,13825065015),(1672,16107618416),(1673,1008893184392683567),(1674,8264843975289668640829),(1677,12987070831177165439005),(1678,113261375897744),(1680,564559297937638673671957897362),(1681,837768498281513018),(1682,986391134678106271),(1683,71939498793112749145948328),(1684,9224218816400468467851),(1687,9335110953324888121517),(1688,864790096045736000),(1689,824256600088977543),(1690,9298285046662287532210),(1691,977382834636529814),(1692,9003105614084372316335),(1693,7084391984856363483200),(1694,1126002723596443818),(1695,995415378779332754),(1696,824250002012627091),(1697,139104395583661),(1698,990912328102273178),(1699,101716571013289),(1700,1135026963334570077),(1701,8264857502583775559738),(1702,123705729687702),(1703,532370741000900062143799582873),(1704,113811266068650),(1705,702645111263797276),(1706,981868288160776281),(1707,128107534418070),(1708,927843787483856943),(1710,282281160255261575416230772770),(1711,12322906976431257542726),(1712,968361891486474387),(1713,8966086007002491936902),(1714,7932924197847889428614),(1715,968374537145409671),(1716,68916704768357243050016915),(1718,981897978128842799),(1719,79172890910767),(1720,16175194339),(1721,76170628652458287555674268),(1723,9335178504020361101482),(1724,1135028616763613340),(1725,9298172442926029996188),(1726,76473782561672416254722220),(1727,123705796304985),(1728,36574175493945280184918033),(1729,65289927304997658451706002),(1730,8412728724089973784721),(1734,12987016787981905813536),(1735,13577348635934797389872),(1736,8892141388778314014750),(1737,65289410570967669760229521),(1739,7490215850328657715346),(1740,8892393607402695819432),(1741,72846193360509896266252482),(1742,12765628834750780792858),(1743,138555244306627),(1745,1013423729169260689),(1747,118761685573767),(1748,8892402604154979459240),(1749,869295345141883040),(1750,1139516820946280621),(1751,626471413208890032881357258924),(1752,16980467887),(1754,8892199937224012447774),(1756,10604191774),(1757,1071984816231407785),(1758,130857521504425),(1761,68917073721255315042222240),(1762,65288746582760457151651976),(1763,12987016787981637378080),(1764,5132068671078256096845052765372572),(1766,9298167906338033598497),(1767,9298285046662287491250),(1768,8043618173089700036743),(1770,9298086833846011830353),(1771,869298094457921712),(1772,68613661539609205741576364),(1773,37782916841612276182507549),(1774,71939498806625747118448812),(1775,132507124932784),(1776,7969961827025531617414),(1777,824246703410618515),(1779,824246703410593945),(1780,71938244428025984948822154),(1781,8265069165717538734161),(1782,98967590600824),(1783,7121289989797885124728),(1784,7121276479000144109688),(1787,12765628834200420999194),(1789,968375087236792473),(1790,1094478076094898346),(1792,9335178533709792256157),(1794,9335178530961349107900),(1795,68917073748281861346967709),(1796,8965959894120512495790),(1797,56826413437437686773571754),(1798,124806650757288),(1799,8412557571359201657000),(1801,8412526040113757872262),(1802,981870489063325789),(1803,1071957328440713385),(1805,1094495120471548039),(1806,1012654900665982928595003260938),(1807,136126905203972540193729921790144319471626),(1808,9224462037722743783594),(1811,18777373889419200718953653516160606242),(1812,139103590383803),(1813,9224466535821457399986),(1814,8154424767462272884882),(1815,968375087236792467),(1816,1294366),(1817,1139513522210095258),(1818,1094495120404078731),(1820,1053941280395296874),(1821,1026919682631098536),(1823,927840490828922958),(1825,981870484633411611),(1827,68916372587334733495664687),(1828,8265123242997524987979),(1830,264946977058585753522872246294),(1831,80273610948663),(1832,72846562092705195218010280),(1833,16175194158),(1834,100065357152390),(1835,12215058456),(1836,118761685925911),(1837,1076485117055426698),(1838,711654509138894875),(1839,6862891406993494630427),(1841,125903745703983),(1842,27808651491857247890653210),(1843,8855139800492855271457),(1844,122408351372412926619615298),(1845,109416568118032774990749770),(1846,123315045737123898500644930),(1847,8215316761691995404733564278341698),(1848,16779141295),(1849,1866207010990629628061817726304287),(1851,130853629149233),(1852,1013428677307007121),(1853,68917073725751215135105169),(1854,75566829861467523177136274),(1855,16779190447),(1856,68917073743777711762563266),(1857,12765583798204147130397),(1858,11584825526706189361181),(1859,123705729720470),(1860,66498926925102680015872140),(1862,8412728728487013326993),(1864,69292378575947752997978706248991203359),(1865,100615985504289),(1866,63145348290970494991996903881989120026),(1867,104576031414278396255363103),(1868,9224444022772263690413),(1869,13577348638134156230704),(1870,8458383848191200402402401539301402),(1871,73146875104243433854066857),(1872,13577312604388663779376),(1873,11677196305),(1874,117657408495663),(1875,623997344747949569275357003930),(1878,11677589535),(1879,711654508333490204),(1880,927827294809219100),(1881,113257751109663),(1882,79172890648607),(1884,864770297587687455),(1885,564566551012904980684949651611),(1887,981863889644412975),(1888,819734301381173264),(1889,86869472305199),(1890,7158165463545855164550),(1892,14362984526),(1893,596759038729692493554572984464),(1894,6936682921528617173085),(1895,792357796324418850233786949664),(1896,13023910258534722691104),(1897,279803768724178326555694850080),(1898,16912924796),(1900,8043708243427744768027),(1901,1008885487811289119),(1902,100616455241785),(1903,12215091228),(1904,7674768860558251925640),(1905,619043469929976010495881199750),(1907,981871590655615111),(1908,8080601748622762098766),(1910,7674750846159474008204),(1911,66498779112442267255906444),(1912,66196547657538609962229900),(1913,5387097863744825712671),(1914,73148609107194111763841193),(1915,1053944579064004651),(1916,113261375586335),(1917,113263121064075),(1918,9335147005211651268781),(1919,1687630),(1920,37783396411922195417628704),(1921,7674566196924947456136),(1922,55314186107630342338822174),(1923,1134963187700703323),(1924,8855491110951476633678),(1925,1134986279256711215),(1926,1135020365459718191),(1927,927841584031473721),(1928,106394327103728035731988512),(1929,702640712008982556),(1933,7600761173241754034209),(1934,1010189298781447905144931418178),(1936,41875144472763757057525538908229812372),(1937,122407096840672632358789126),(1938,14362869824),(1939,7084252339176946802719),(1940,7084252339178893434944),(1941,104576031436796394391986205),(1942,58035339130936131205513280),(1945,1026919682966642856),(1946,7600869300870537527343),(1947,9335178534260957520045),(1948,1053929181337477167),(1949,86868264345647),(1950,981871586225807407),(1952,79171682951215),(1953,8154384211972057038987),(1955,14631223386),(1957,1139516821281767544),(1958,9224466535821725835442),(1960,777502513860754984205695148079),(1963,9664126992),(1964,1135020366399406204),(1965,12482723895),(1966,12483739706),(1968,15200680128819680215100),(1969,8855301930079440609313),(1970,864774697848676383),(1971,711652310518341665),(1973,981883686357368922),(1977,13824811039),(1978,837753100084912186),(1979,106393072869272050417238048),(1980,7674714826158816501900),(1981,626455997486016870419141066920),(1983,10603847727),(1984,1134992876058189917),(1992,106394327491067840591265824),(1993,711652313672720417),(1995,940910601039015841510602686524),(2000,71938761044935443884327032),(2003,113256543150111),(2004,8966176071850697089197),(2007,1103500120501665942),(2009,7933045820878902190230),(2011,9298285046662287794386),(2012,76171366508707138118369465),(2013,623997346703516131713680523449)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576109,get4 s2576109 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576109 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x34bc015c2df0055 0x248a16fc3771c52 0x247c3dd8927113e 0x128c1348ccc913f) (w 0x27466e88ccc84d3 0x295c1618e83113d 0x15dc3aa875b13e2 0x3dd22d6caa10b5a)) (q (w 0x125c2d68d5311a2 0xb7c319826913a2 0x91433d8cef0d5e 0x10c2b58275163a) (w 0x6d40c3897501da 0x91601081bb037e 0xae1bb8e290055 0xac0fd82b30b6d))) (q (q (w 0xddc714867f0e16 0xcb477a402b983e 0x3eca134cd5703fa 0x1a92056c315015a) (w 0xcb41d3871d0b46 0x33c2056c1d9015a 0xe146eb83150c42 0x2b3479b80ad0652)) (q (w 0xac134834b0d5e 0x35b458582c2815b 0x2bd43a841d99ab2 0x3dd46aa8e830236) (w 0x339c1ad81d91aa6 0x15ac18a82c50c5e 0x125c1788bdd0cf2 0x169467341d98946)))) (q (q (q (w 0x76419683a70566 0x2f7456685cb0946 0x15ac17880ad0cf2 0x6ec0df81b5030e) (w 0x3b4122802b183e 0x9d402189750042 0x860108975145a 0x149c29182d31b2d)) (q (w 0xef431a40ad8c7a 0x9160898bae83b3 0x143a134ca8510a5 0x1082159c5891722) (w 0xb7e71085d90c1e 0x16121a5c11b102d 0x1e9a1c2c5531d12 0x2cac3e743a78322))) (q (q (w 0x20e40c488168843 0x20cc0c488108b5b 0x18860c48b268bb3 0x162233dc3831bd9) (w 0x14fc2a08d851642 0x6241d3453f9d1a 0x142c5fd43a78842 0x178c6c7450b8b0a)) (q (w 0x270c2cb8d5c8a83 0x165e2f18b1b051a 0x37f41d8825f1ef5 0x247a352c6eb06ee) (w 0x1f2a385c80d0236 0x1c447d471d80e2 0x1504303489f8f82 0x234632b869a8a83))))) (q (q (q (q (w 0x31ca538ca711495 0x2b3649b89691f02 0x39422e8c5d10501 0x2cec156860d15ba) (w 0x18445a44af593d2 0x7540dd8c00963b 0x2cae1558ba49643 0xa7c1c185411c71)) (q (w 0xecc1d78287054a 0xa9414f867a8a83 0x2d9233dc3b3075e 0x1a14579860d00c6) (w 0x2e241788b2905a2 0x2a1c6d48a7080c7 0x2a1e30682ad1462 0x183421d8dbb14e1))) (q (q (w 0x2cf46618cc4967b 0x2cf25acc2ad0c1a 0xab45188a87070e 0x2a1e5c480631676) (w 0x1fd22ecc5d90fdd 0x75c6854b618b5a 0x2dcc010892496e7 0x1a141688270924b)) (q (w 0x24bc32b893684e3 0x254414987c0970b 0xecc4928b3a8527 0x3ea40a68e091612) (w 0xb44342827119d2 0xf1c5c0414d8c66 0x1c43e042718772 0x2e2e03887c29613)))) (q (q (q (w 0x373a5c8c61117a9 0x1a145ff827b14a2 0x18cc5798b2905a2 0x5360a68b9105e2) (w 0x264a528c2d10c65 0x264a2d7c5b10b5e 0x454215420b8416 0x73c49749938c42)) (q (w 0xebc0f9880d1cd2 0x1a441ad836706d2 0x199c2da85b30d26 0x195c49d88df10b2) (w 0x18fc4a94b919386 0x14dc349891f173f 0x24ba5d0c36913ca 0x73c3f587c11b02))) (q (q (w 0x31ba5d2c1c70396 0x2ede59d8baf846a 0xebc1ad83830c0e 0x1e145d0880d174a) (w 0x195c4538b910c36 0xb25c8c2870bc6 0x1fac2358733018a 0x1f046b383151c5e)) (q (w 0x181c15582cb0656 0x21641b48baf1676 0x1b54143893b11be 0x15041ad8bb6805b) (w 0xb44068ba5075e 0x186c558866d0cde 0x2e443d0879d14ae 0x178c45382f1050e)))))) (q (q (q (q (q (w 0x247a016c657129e 0x73c4a9892f0a66 0x2a9c349880d0c7e 0x1882235c5e31742) (w 0x1fac4178a4f0856 0x203445381d50386 0x26440e8897a8857 0x10ac4978c071a36)) (q (w 0x10ae0c388a7101a 0x25ec3e08565125d 0x10ac0e381cb039e 0x1e7c37386c513c2) (w 0x61c1ad846b0f42 0x178c01683b3075a 0x195c4ab88a7129e 0x18cc0a682f112ea))) (q (q (w 0xb14667402d915a 0x1b1465d83eb123e 0x10ae1b48ba10f42 0x247c7918b79068d) (w 0x216431f868f12a6 0x35fc33b446b91be 0x1d9435d846b0d22 0x17142e381e50096)) (q (w 0x1df44f8876b0f1e 0x102414685b50ef2 0x1c143628279003a 0x24ec46f88590c5a) (w 0xd9c2f189c3046a 0x1dbc3c28596803b 0x21643168367003a 0xd1428985c6803b)))) (q (q (q (w 0x1e143bc86c50ed6 0x199c4a9861b123e 0x7455386930c7e 0x7611a85e30cae) (w 0x7940ef86f90ecd 0x1dac52b85c5051a 0x1e843cb879d0e0a 0x8411a892f003a)) (q (w 0x253c30385e31676 0xea432b8957114e 0xbc44ba82ff050e 0xc6c319862d029a) (w 0x346a00ec02d0652 0x7ca0efcba113b6 0x270c33385b31cde 0x1d5c52b87990c32))) (q (q (w 0x132c14b829b0eb6 0x2e940e587c11322 0x24bc4bd81df101a 0x195c49d88df10b2) (w 0x8bc6a8428d830e 0x1b14038834511f6 0x2e8421587a110ee 0x20bc52787c106d2)) (q (w 0x73c0e181d7101a 0x178c32b88a7051a 0x25ec0d081de851b 0x3eea0efc7eb125e) (w 0x31ac25186830c26 0x132434c429792a6 0x125c515863b137a 0x31d447d8367858a))))) (q (q (q (q (w 0x1c2c29b8d9d0f6a 0x27c40ef8297123e 0x1e843cb88770d8a 0xe1c4068ba10856) (w 0x178c14683b10d36 0x195c4ab88a7129e 0x5341788975003a 0xcb419783290c66)) (q (w 0x385200ec8ad005a 0xda44f28693173e 0xa5c493402d902a 0x24dc3b98c2f10f6) (w 0x25d40c381cf036a 0x11243e4832f12d2 0x77e194832d1bda 0x6fc4938e5d18fd))) (q (q (w 0x184c3e48c6b0556 0x301c43d8f9108de 0xda44b1802f1f02 0x61c4578969102a) (w 0x70c4c98836805f 0xda43f9802f126e 0xbe4578969102a 0xb140dfc491126d)) (q (w 0xbc6fd81d51642 0x258c4b48975030e 0x1fcc0ce80b2805f 0x1f240f18e15124e) (w 0xb6c668832b0466 0xd141a182ab0b62 0x4543d5861b072a 0xecc41b828704ce)))) (q (q (q (w 0xbfc0178a2d075e 0x20541b489490c5a 0x1e8436286db0dce 0x1e7c4f0879d14ae) (w 0x258c4ae85e3005a 0xbe4ba8969115e 0x2984141830d00bd 0x116c3e4878b0c26)) (q (w 0x11bc277887b1f22 0x2b340108f81180e 0x20541b48963126e 0xcb46f6832f12d2) (w 0x17e1d481870652 0x1c41178d511205 0x1f2408a87ab068a 0x17c0e181d7106e))) (q (q (w 0x258c4ae85e30752 0x22bc4b4881506d2 0x184c54c8dee80bf 0x11bc43d8f910f92) (w 0x847c081a1180e 0x1fcc40a896312d2 0x44c076817e851b 0x22bc4b487a31ea2)) (q (w 0xd9c48143a9902a 0x46c6ce87b518ea 0x21ec14b8e15124e 0x17c14689370752) (w 0xca4197832d1bda 0x1b144f889e1005e 0xb43d087970f3e 0x178c4578975102a))))))) (q (q (q (q (q (q (w 0xb64b4896312ba 0x1e0c66889e109b5 0xa945588c431bda 0x25a42f18287053e) (w 0xbe4b187c908de 0x14cc31f8953124d 0x17e2f18aa70d26 0x136c35684a30a4d)) (q (w 0x1e7c4f082830aca 0x5546f6820f00be 0xd6c0b083870706 0x1fcc43d802f075a) (w 0x71c49b87c90ee6 0x61c0e781cb036a 0xbe4b1896912ea 0x1dbc3c28ea11635))) (q (q (w 0xd6c1438b3b175e 0xbc1d783b30cf6 0x25a44b185e3115e 0x145c25a872e805f) (w 0x14cc08e84050d22 0xd9449385c303e6 0x17c14b829b0b4e 0x21ec37a8b370c32)) (q (w 0x27c43b58a570f32 0x1d6c3ab802108de 0x77c49b88370eaa 0x219c4ba81cf036a) (w 0x25742f1894911d6 0x1f2412b896912c6 0xca41968ded0892 0x1bc517883680bf)))) (q (q (q (w 0x2cec010893703bf 0x1f2402f83b11be2 0xcb46f683870892 0x2574016802f0652) (w 0x18cc00e8955115e 0x760a6897505e2 0xe52016c61108a9 0xebc1f48aef15be)) (q (w 0x2cec1e98925163a 0x25d43198b1d1696 0x2dca017c01d029a 0x17e32b892f0386) (w 0x31d20f9c657125d 0x1c444f883431736 0x2b241588306851b 0x119c2c485870f82))) (q (q (w 0x2d7a14bc93d08b6 0x12146c28ac9093a 0xa4c1d8826d011a 0x24f414b861f050e) (w 0xfd42c4429391f6 0x3ee214bc5051af6 0x27c41468c75092e 0x247c29b86950f2e)) (q (w 0x20341b48d9f0e16 0x10445648b5e8537 0x1de4149429f8946 0x14dc31f8667051a) (w 0xa7c385891f0536 0x203434d8369052e 0x174c0f98657127a 0x2d2c196832900be))))) (q (q (q (q (w 0x25d43408d9f005e 0x18cc58e8b3b0042 0x14f4456814d003a 0x17e0fe8e9e805f) (w 0x73c0e581b51529 0x3cec47d42938042 0xa6e5168b3b0cae 0x854496802701f1)) (q (w 0xa9607083170436 0xbc59d82930535 0x18cc58e89751696 0x29441b402f803a) (w 0xa6e0e181d70527 0x240a183c61117cd 0x28b4761429b8536 0x25d45a589030536))) (q (q (w 0x2c7459d8021126e 0x76017801d0c66 0x148a017c071106d 0x3a1214dc4a30d06) (w 0x77c3e4436786d2 0x20da0efc93703ae 0x125c5af43959d66 0xf4e1948cb48753)) (q (w 0x7ca1a0c6e70681 0x5d21f4cb3b0042 0x36e20bac1fd065a 0x75c0e184059232) (w 0x2b44728b828813 0xfa2215c4a30d06 0x25d40ef8b3b0812 0x29ba0efcb3b0042)))) (q (q (q (w 0x12341d98d9904de 0x1014137cbd7057a 0x28b459d83e9052e 0x7403181df13d2) (w 0x3ad21f4c9750c66 0x24dc41b829704de 0x844ba8a2d07d2 0x27a431980631676)) (q (w 0x37b2031c01d03be 0xc441e9826f91a2 0x740ef89e900c6 0x17ac386870880c7) (w 0x8c421782e9058e 0x54405986970d2a 0xd9c29b834502a6 0x257c40787ed06d2))) (q (q (w 0x292c6618b3c82a7 0x1744156860d02ea 0x18340ba8a4b0d5e 0x74031814d055a) (w 0x17e196805e82eb 0x2d642f982211a4d 0x17c5258ddf02ea 0x18c156860d029a)) (q (w 0x3ebc31d405f803a 0x18a44e383d5093a 0xc341848a271aae 0xcb466285ff0506) (w 0x2c7454382f1167a 0x377c13a897500be 0x74031860d055a 0x70c3798b1e803b)))))) (q (q (q (q (q (w 0x7ec1de86a506de 0x2d2c1788253161e 0x37f40ff835500a6 0xddc3198b2905a2) (w 0x25da02fc01d0cfe 0x19fc2db8f7b0652 0x2c7a031c377153e 0x7a41b780e90056)) (q (w 0x14c12983bd10be 0x37f417883550c7a 0x18c5c48b2905a2 0x7433f837700be) (w 0x8ec5b68f7a8057 0x37f41788be104f6 0x18cc58e8b2905a2 0xae00e83770056))) (q (q (w 0x17e1dc83bb08b1 0x2d92031c5430159 0xb145be414d9746 0x80c55689fe82eb) (w 0x35f435383bd0616 0x7fe33c86350c6e 0x18e33c84a300c5 0x113c30080670881)) (q (w 0x2aa423b89ff1076 0x289c5568acf09da 0xc2c169862f108a 0x234437f40678b4a) (w 0x18d210dcaef0436 0x32b473c86a109be 0xc5c06282d9074e 0xd0c38b86c30436)))) (q (q (q (w 0x18c71884291c86 0x5341528b85058a 0xecc577835b0716 0x25d40108a2d075e) (w 0x1bac33c802b1676 0x161a031c2f1003a 0x1b3423b850513fe 0x1694033863d077a)) (q (w 0x19e5ee86790ff2 0x7fc1c488d11e95 0x18c1968b8500ce 0x25d401082f10c2a) (w 0x1bac31987f91676 0x130a031c01d03be 0x213415b8e3f00f6 0x2d2c51683b315de))) (q (q (w 0x77c375863300c6 0x19e59d8975003a 0x10843fb819d0f51 0xac4468414d874e) (w 0x1bac1d88d0b1bde 0xcb451680631696 0x25d431981df00ce 0x3cd20ffc01d1676)) (q (w 0xcb451681ff0712 0x1bac0318b4b00ce 0x2cec4ba863303be 0x2c2c48f4063803a) (w 0x3b4527834280cf 0xc5c162835b0716 0xcb41078b6d075a 0x125c251806683ff))))) (q (q (q (q (w 0x3b40da85cb101a 0x128c2e54067830e 0x3cac593891f018a 0x20340e58b088437) (w 0xcbc0338e310436 0x27c40ff869b1b5a 0x1d843aa86e70d8a 0x23ec30384630aee)) (q (w 0xbc45ee8789129e 0x61c31987f90c26 0x744ba80631b62 0x249a033c02b0852) (w 0x205424b84a31616 0x3b40da81bb0b96 0x7442e541bb830e 0x249c06287c90946))) (q (q (w 0x61c7958b2700e2 0x20540e580a483a3 0x27c40dd883703a2 0x15dc3b087550dce) (w 0x195c4ae890308c6 0x184c1788bdd00ce 0x36c40c386330ff2 0x10a400e897500c6)) (q (w 0x19e57d8b850056 0x1bac50a8dab04dd 0x7403180670377 0x2846d6884480cf) (w 0x25ec19781c71bf6 0x2112050c4ef127a 0x1d0c1f98d21045a 0xc3c1f083b91b5a)))) (q (q (q (w 0x25ac43884e90616 0x19e42518ccf1c36 0xa4a0e8c78b0f12 0x7fe40a81cb036a) (w 0x14d46c689f31b39 0x249c0ff821b8236 0x195c4ae89371206 0x184c05081d10852)) (q (w 0xac31987f90f12 0x18c4ba8db105e2 0x61c03384ef003a 0x243c3c489608057) (w 0x36b418b820f0cba 0x25444bf80e1065e 0xac0dd40a185e2 0x25d46d880670142))) (q (q (w 0x20ba015c01d00c6 0x87c41b4067913e 0x1fe430980670cae 0x70c00e80630c66) (w 0x3672015c02b03ae 0xac0dd40678236 0x9ba015c01d00c6 0x77c4f486eb1486)) (q (w 0x2932031c02b003a 0xab43068d431bbe 0xae00e802b00c6 0x38ba031cb8b1061) (w 0xef413840a1859e 0xb4c71741bb8786 0x74671a82808387 0x172a08cc1e90231)))))))) (q (q (q (q (q (q (q (w 0xb4c07386390992 0x207a0efc4a70f16 0x1eca0ffcf651ece 0x4d4633421f8356) (w 0x34ec0d687d28443 0x7fc0c381810272 0x8860c381ff0442 0x8b644c81ad0fad)) (q (w 0x373c5ff827b0f01 0xb443bb8d3915e6 0x373a118c6851b3e 0x1a1457582f10592) (w 0x2b646a0426f85a2 0x39c56d427197f2 0x5dc7184293859e 0x15cc3b082978dce))) (q (q (w 0x5040978d49054b 0xb2607e826f0226 0xb24174c65712f5 0x77c56d80c501da) (w 0x1a1416882210462 0xac2b586331652 0x27846e3422192ea 0x2f3c5a5872711f6)) (q (w 0x1fac0238363129e 0x24ec4ab88c312a2 0xac214865711be 0xb261108b3b0c66) (w 0xb240c38a2d03fd 0x254a164c9750056 0x1c8448f879914f2 0xd8c6448bcf0a66)))) (q (q (q (w 0x25443f5894f0bc6 0x10a432b89571186 0xac1648b1d05e2 0xba411089750c66) (w 0x15c22a42218ad6 0xc2607084f48593 0x367c0f68af31d89 0x3844ba430d8d0a)) (q (w 0x2ca41188c510653 0x230a196c2210c66 0x1e54666432f8cae 0x2fac48f852d0946) (w 0x11c1b18c1d129e 0x38446f893b12ae 0xa444d584290cae 0x1cca1b3c02b065e))) (q (q (w 0x1f044178271150a 0x6bc0cd8657101a 0xd9c138c187034e 0x18cc59d802b065e) (w 0x156a1b3c221065a 0x14cc48f8c6b0946 0x26ac32b8beb01c2 0x2cd21b7c42906c6)) (q (w 0xdde3e0882f01b2 0xe260d7819b0cae 0xcbc1c4836f0a79 0x884196863306ce) (w 0x2a143a943678056 0xd9e1b388ac86df 0xd8c48f853314d1 0x10a432b86710cd2))))) (q (q (q (q (w 0x128c19782710a7a 0x13bc4ba80e109d2 0x884196863306ce 0x15bc5b742718056) (w 0x253c29985e317d6 0x19a43368363123e 0x357a1c4c4290cae 0xe2429e438b88c6)) (q (w 0x128c1388b1d065e 0x13bc4ba80e109d2 0x884196863306ce 0x304a110c8ad0056) (w 0x1a842944271932a 0xbc402b8a771cfa 0xcb6575835506b2 0xd9e3098cd519a5))) (q (q (w 0x3aec1078d4717fd 0xd641bd837f0282 0xb4433f82471bfa 0xcb6168832c8713) (w 0x138c2a3847b08a5 0xe9e20c852b0a52 0x63c3ff812b1e59 0xcba0c7cd3b103e)) (q (w 0x19fc19643ad8056 0x241c0c2432d801a 0xe9e00883a687d3 0x174058c0b11d99) (w 0x243407d85730702 0x1c9c1d386d313c2 0x1ec4d088fb0e46 0x24f43f5882f064a)))) (q (q (q (w 0x31407984050cae 0x18ca1f9c00d0cfe 0xfa41f9840998a2 0xfce1d682211676) (w 0x3f4210c29312e9 0x243441743f387e6 0x31441d2442f8cae 0x4bc0a0842f018a)) (q (w 0x334417444f8272 0x314421787f10cae 0x28c09f812b026a 0xfcc22780fd0526) (w 0xf6c50083d4819b 0x15ac17480cc87e7 0x7fc59c87cc819b 0x3340c381a7035a))) (q (q (w 0x102419483ad0056 0x82476e89a0819b 0x113e06c8f04885f 0x11ae09a81270ebd) (w 0x22b2237c6fd0741 0x25e44d040cd819a 0x1fac48f83251302 0x124621486571c62)) (q (w 0x24f441783a71f4d 0x124433e84050cae 0xac48380f3065e 0x340668b3b0442) (w 0x2682194c329018a 0xc9476843a78e52 0x1af42368f1c880b 0x13f406385770ae6)))))) (q (q (q (q (q (w 0x27844c684690987 0xc9406489a10e4e 0x25ec3f5882f123e 0x195c42c88df1276) (w 0x10459d856b0922 0x132e33c8c088923 0x245226dcc5f0c3d 0x2245a08039179a)) (q (w 0x26440e2805d0a27 0x150649e801108b6 0x136c3b0866f074d 0x15041d3c2910aee) (w 0x2cec1488c91101a 0x15be3a7827689b7 0x15b42a085171492 0x1b044d04541914e))) (q (q (w 0xa4433686710c3e 0x13a424b85410b2f 0x47426d84ef12ea 0x195c453882f123e) (w 0x2cec015832f0922 0x8840668329030a 0x153c5248a0289b7 0x10647d345418a5a)) (q (w 0x169e14885410a52 0xfcc47d84630b2d 0x25d427484eb0936 0x24f441785a709de) (w 0x132c26d832f0cae 0x8840158329030a 0x3400880cd1676 0x2f3477783d48653)))) (q (q (q (w 0x44289847b08ea 0x6046dc43f380ba 0x11d60c3832f0336 0xca210fc21f0fb1) (w 0x288a194c02b08ea 0xb4c5fb449b81c2 0xe94073867903be 0x1e2a265c56b1356)) (q (w 0x32444d583a509de 0xa4448f84cb101a 0x12a431944cb914e 0x19f414885410a4e) (w 0x25ec24d897489b7 0x15ac26584db09de 0x33411086570e66 0x126e59d83ad0652))) (q (q (w 0x1f4c398844f02fd 0x132c6338db88997 0x126c0c3819b035a 0x1f62194c329075a) (w 0x60c3ff80d90342 0x207a0d0c187024a 0x9ac04043ad9e4e 0x2245a08bcd07aa)) (q (w 0x71422983db011a 0x116c231899111f6 0x26ac1d283a709a6 0x324440681250922) (w 0x1540088291123e 0x195c453893d009a 0x2cec0158329065e 0xe92040c0cd0442))))) (q (q (q (q (w 0x150429189ab0946 0x15414880810cfa 0x334194832f0cae 0x2061108b3b0056) (w 0x254c1a38c1b123d 0x302411a82c50f1a 0x2dd4178894f15b6 0x15b427488fb092e)) (q (w 0x25d4070845b08c6 0x204277897b0b2e 0x2cec2b58657114e 0x334194832f0226) (w 0x25d2040c00d0056 0x2d12066c4ef09d2 0x195c39984918152 0x20ea040c0810652))) (q (q (w 0x1f3224dc13719fa 0x132e6dc812501b2 0x61c26581831c61 0x2040d6819b034e) (w 0x132e194802b065e 0x113e051844f0fa5 0x38c40cd81ad182a 0xcbc040819b0996)) (q (w 0xfca040c02b0652 0x2044564329838a 0x91c52883588103 0x1b2c50c43f38cfe) (w 0x15cc1ad80b08997 0x1d5402e839f01f6 0x105419286d30e3e 0x5dc3f586e10dba)))) (q (q (q (w 0x2c606280e1121a 0x34425780f50b95 0xc3a286d10932 0x260400d80990d7a) (w 0x2ccc3b084970dce 0x3ee08e856b0ae6 0x1c7c39a8c931891 0x5dc59286dd08da)) (q (w 0x324c3238676895f 0x2864394878f0b66 0x1ac43b087590f0e 0x12bc06380c90986) (w 0x3a064c11d064a 0x245404484af806e 0x105422d805d038a 0x245220ac177164a))) (q (q (w 0x83c3e0869b038a 0xc6c337831718c6 0xe9419586570746 0x12bc04344c39356) (w 0x1f0402e81c5122a 0x12be49e8287053a 0x118c23684cb00f9 0x1c9c4f085770aca)) (q (w 0x9d400d84af0986 0x195c49d88df0082 0x10544d583a50656 0x203406487eb0656) (w 0x14b429885350a5e 0x247c08e80b101f6 0x26ac020868d05fe 0x216432c8655074a))))))) (q (q (q (q (q (q (w 0x195c49e893b11be 0x1fac5248c888163 0x149c070852d0a9e 0x24f433c84a30d3a) (w 0x1f436586b88193 0xa6414a835d0036 0xe7c4c08d8d053a 0x1ca437387550746)) (q (w 0x47428b875113e2 0x20342578bc080fb 0x1f4296856d0a6a 0x38419580cd092e) (w 0x2c4336867112f6 0x216449d80c9123e 0xe9421486571c62 0x15ac015832f1356))) (q (q (w 0xfa41f9804104ea 0x1faa03ec0810442 0x14d414e8c8906ee 0x2034524891f1922) (w 0xac19784290cae 0x264405b85748163 0x203448f81b90a6a 0x216449d88a712f6)) (q (w 0x3b40c1832f0cae 0x49409d80b112ea 0x15ac01581730272 0x118c3e388fa8163) (w 0xe2431940b788b6 0x4bc32b893d0373 0x111443788fa86ef 0xf5c27684970a36)))) (q (q (q (w 0xe8c337861e87e7 0xeac1f9838a882b 0x18442ad88fb129e 0x105414382810c26) (w 0x1ca439c89f114ae 0x1d843aa875b018a 0x15dc59289ab074a 0x271c046438b8226)) (q (w 0x1f0430981c507c2 0x51c143829d0502 0x19b433884a31782 0x38427484eb074a) (w 0xe2c277897b12ea 0xcbc32b882f016e 0x15ac01580b106ee 0x13402a80810442))) (q (q (w 0x18e203ec07d00a6 0xc243e940b1893a 0x77c08180ae816f 0xb4c253878b0386) (w 0x25d407383a50cf2 0x88432b87330ad6 0x3d419d430980fa 0x2dc76281f503f2)) (q (w 0xcbe26a81bb016f 0xe921bbcf291175 0x2ac4ba855b0ff2 0x20411080fd0146) (w 0x1fda03ec30900fa 0x2061d681a70336 0x3f645b819b1049 0x20ba110c54f0a4d))))) (q (q (q (q (w 0x195c184c8c30336 0xe9601584748717 0x6b43e643ab80fa 0x3a4c0d08125034e) (w 0x60a1d6c38b0343 0x378c40643f38146 0x195c4618733034e 0x1f41d583ad030e)) (q (w 0x66c39843ab8056 0x2040c7812b075b 0xeb61d68842882b 0x1f401583ab0715) (w 0x9bc31943ab915a 0x114c29a8b50888b 0x2abc40a89271d66 0x138c1d0872713c2))) (q (q (w 0x2c3c02b835b0702 0xbc41ac8355106e 0x314457582d101da 0x111433f89750c66) (w 0x11164b1887b0522 0x108622284210ec5 0x36342ba8ceb1205 0x257434089e1097a)) (q (w 0x303c02386330e4e 0xa444a488eb12d2 0x2dd477b8344808f 0x118c38f89030e22) (w 0x46c4f383a108b6 0x21ec14883610a6a 0x33b43a84445915e 0x10043b685190b56)))) (q (q (q (w 0x2f341ed847b08a6 0xca405f816f0a5a 0x1e2403787c900ba 0xbc44ae8ef717ba) (w 0xa444aa88ed1296 0x34464896310f6 0x22bc08e863312ea 0x20544dd883719de)) (q (w 0x22bc0238975088a 0x258c43d802b1192 0x3141628ada817f 0x1b7438889830686) (w 0x2fc1ad83a10e3e 0x20dc08e807b1206 0x22bc4ba82911376 0x2324210892710f6))) (q (q (w 0x2fe1d589630056 0x1a7420c80ed0729 0x25d431980bf155e 0x2fe1d5887b1296) (w 0x25d431980e71349 0xeac05f876302df 0xca65768632817f 0x4a1cac0bf048e)) (q (w 0x2b9c539823b041e 0x39c050868505aa 0xe543b189750c66 0x28605f83ab1296) (w 0x3143b086e71305 0x23ac43380fb0ae6 0xb5641b8927115e 0xf544f8840f16a5)))))) (q (q (q (q (q (w 0x125c24e83db0a2e 0x27b21cac4e909d6 0xe540628b11165e 0x23b44a582d509de) (w 0x22bc41b811d0082 0xd742d74395924e 0x295c1d0861f06be 0x1d843ad87290843)) (q (w 0x1fe44b444758aee 0x184c4dd83950a66 0x2fc01588c905fe 0x198431989750142) (w 0xeac49389550cba 0x27c45e98ccc88f7 0x36344f68755018a 0x92c4ae44af88c6))) (q (q (w 0x146c200840700b2 0x27c4666805d092e 0x1c43aa80c50f92 0x12f64818577164a) (w 0x1b7438f84210dc5 0x13ec6498e268843 0x2341f683e08987 0x1fcc07081c509d6)) (q (w 0xa743e4805d0986 0x1b7438f8421050e 0x25544a488eb10ce 0x130e277890308c6) (w 0x1d1c35e80c709fd 0xf841f283c10e6a 0x260c062807909d6 0x219c25e84ef0986)))) (q (q (q (w 0xac464894911d6 0x118c4aa86610082 0x14d440a852f0a62 0x11ec481811d095e) (w 0x25d405f89bb106e 0x249c4b180a1115e 0x153c40a43c18756 0x28944f68653022a)) (q (w 0xbc42318cd112a6 0x106420e852d1206 0x1a745578527018a 0x20dc1e084a30d06) (w 0x252c4ba86331376 0xeac05088af12c6 0xb4c2548cc08143 0xbdc081833a8783))) (q (q (w 0x1e2c18c80af041e 0x39c16984a70386 0x1d8c4ba86330207 0xeac01580bf0142) (w 0x21ec39489348143 0x373c28b83890ea2 0x29dc5878781092e 0xd6c16886851296)) (q (w 0x12bc48140bf9bfa 0x2fc1788ce90387 0x249c29a89750c66 0x4bc0a08837102a) (w 0x258c01588c90272 0x28402981130756 0xa0414389e6817f 0x240c55d861308b6))))) (q (q (q (q (w 0x49440a84450436 0x14c02a802b1192 0x2de45be421b915e 0x260c36f89f71476) (w 0x13dc39a86bd018e 0x18045a081c50fe6 0xf6c5e683d50882 0x116c234846d08a6)) (q (w 0x252c4a488eb10ce 0x22bc464896311da 0x11a643d8837124e 0x1d8456d86c502e9) (w 0x11a44f68575018a 0x2f7403b87c91206 0x21ec023806f00f6 0xbc4319804d00aa))) (q (q (w 0x86c16a8147106e 0x22bc493865d12ba 0x25d426a89550226 0x2fc02089630142) (w 0xbfc1d5802b1192 0x1354309839480ef 0x86c41b80770386 0x249c32e863312ba)) (q (w 0xbfc01588c912ea 0x258c0508113017e 0x111203bc3ab12aa 0x258c0928815163a) (w 0xe5210dc02b1192 0x20dc0e184d50c1e 0x18cc32e80770436 0x2fc4ba811312aa)))) (q (q (q (w 0x258c01588c90142 0x1de1d5892705fe 0x9e41af835d0415 0x1084380827708da) (w 0x70e14886e30d86 0x1c0438f842f04f1 0xb145be87150e22 0x260c062829115b6)) (q (w 0x219c43d8ef70386 0x44c4aa894911d6 0x20dc298852f115e 0x257429a8815024a) (w 0x28405f892700ee 0xeac4b1802b1192 0x82e39d8d5e8387 0x13ac24b83d70a36))) (q (q (w 0x260c27780c509d2 0x23ac433842108ea 0x101c23188af1292 0x130c592421b924e) (w 0x118c41b88af1306 0x71426842779206 0x1e34046808b062a 0x9dc0628ccd138e)) (q (w 0x9cc353860107aa 0x9f41078ded071e 0x1c43e4821b050e 0x2f740e1872d1206) (w 0x252c178895d0f12 0x134089895511da 0x232405f897500a6 0x14bc29689630056))))))))) (q (q (q (q (q (q (q (q (w 0x205409288370a62 0x18cc33c80a10a6a 0x249c03b853312d2 0x13bc72c41c38756) (w 0x108423a849d1306 0x25cc2fa845b07aa 0x219c30785db15ae 0x23b44a5894911d6)) (q (w 0x19e4457805300aa 0x20dc1488eb30437 0x13ec0638e1e85ab 0xcac23187f308ea) (w 0x86c706890304ee 0xa141438e99041e 0x21ec30885df0502 0x18cc33c81c305aa))) (q (q (w 0x20544b48125106e 0x14bc29a85310a66 0x23ac433892700ee 0x10408989551292) (w 0x25d4457805300aa 0xac46480a1017e 0x29f203bc3ab12c6 0x21ec3d581c38522)) (q (w 0x86e457881506c2 0x184c07089e11f21 0xd0c3578ab90e2e 0x2b4162852d0a96) (w 0x128c3418ccf0856 0x252c178821b0c66 0x20541b0883712c6 0x2b601588c9115e)))) (q (q (q (w 0x11e4b1807f008d 0x1a1c0238e7110f5 0x4ec0988837015a 0x2fc457897500ee) (w 0x44c01583ab1192 0x12443b140478142 0x1de05083ab008e 0x18f431d86791201)) (q (w 0x1fc58e82f080ff 0x13a403b8e2f0c66 0x2ac05180a912ea 0xeac05080470ec6) (w 0x378c5428762808f 0x66c40a87c9106e 0x11c0c381a7035e 0x11e01583ab1192))) (q (q (w 0x38c203bc1b11bcd 0x2432050c9751376 0x314070865712f6 0xd641c0824718a2) (w 0x1a14168826f06aa 0x25d4050856b0c66 0x2b616782708143 0x2ca205fc293065d)) (q (w 0x1f9c129421b8c1a 0xd541ac82610436 0x11c319868505a2 0x182c22c40a18142) (w 0x23ec62b895684e3 0x38c43f5807b00da 0x18b406280ed01c2 0x2faa036c93b09aa))))) (q (q (q (q (w 0xa4e299827786c6 0x23ec03d89bb105d 0x255c02387f90c16 0x10a432b88c30526) (w 0x2840158b3b12ea 0xa4c4ab42d58c66 0xe3e21486571186 0xac16a860d0ff2)) (q (w 0x28631980a1008e 0x15cc07d83410ec1 0xaa61548e1681f7 0x7e40f58a911b9d) (w 0xb5634081ed03d2 0xaa21a0c103065d 0x2844dc43ab8c1a 0x10863068a348143))) (q (q (w 0x25d2137c26f0619 0x18cc34185270946 0x2842222c0a1085f 0x9bc1aa84a90f22) (w 0x255a22cc68305a2 0x11a632b88c304ee 0x18cc22c84758852 0xac222852d0142)) (q (w 0x43471a832c888b 0x4361688aed0fce 0x26ac32b80c91185 0x18cc2228047021a) (w 0x1114210802b0142 0xffa050c0a1008e 0x277a01dc5b90076 0x182c56b40c9865e)))) (q (q (q (w 0xffe3068ada821b 0x111626a813b0935 0xec31582bf1c11 0xee22083d50b72) (w 0x116c1748b251c61 0x3845a384e30076 0x1a7c1ff8ebb018a 0x373c3fc838906fe)) (q (w 0x4bc6fe87810f22 0x15402680530272 0x2ac2d284ab065e 0x2c3c53b8997077a) (w 0x15ac01582d10d0a 0x18cc0508113008e 0x125c4fa403b85e2 0x23ec6668347080e))) (q (q (w 0x1fe456d860b058a 0x195c4a7806d046a 0x44c023838f0852 0x2cec01589750142) (w 0x1b601d86331372 0x195c23a8f07123d 0x1b430687f9057f 0xac01d80470c66)) (q (w 0x1b603f8e2e8077 0xd1e05480ab0c79 0x31407082e90549 0x10ac296854b1572) (w 0x7ac02a81310a46 0x333c2228b0f10e2 0x15ac4ba81bb0946 0xec34183470226)))))) (q (q (q (q (q (w 0xee050863305e2 0x11a050c1b31459 0xee319803b1712 0x6ee0d781ad0f49) (w 0xa964188d9d1049 0x26cc6c8819b1a61 0x69c23542e98ad6 0x60a0c7c18f0272)) (q (w 0x61c42181ad089e 0x61c1f981a102e6 0x20409784148343 0xfce2408b74871f) (w 0x1d7a1d2c3a50075 0x19f411043ff834e 0xe940d0838a8443 0x3aca01dc03b0056))) (q (q (w 0x68613787f90c16 0x14cc1ea8bdd12d1 0xe54178840f07b6 0x12041f9845508ae) (w 0x252c30587030f92 0x18b441b819b11da 0xd8c74843a5924e 0xe94759441593ee)) (q (w 0xbfc4ba86610342 0xfa441b8955008e 0x21ec3b1802b1192 0x1bc20d0c6330076) (w 0x3acc476894b0c16 0x18cc0d0868310f6 0x1d8c1f48837008e 0x66c1ca41a18076)))) (q (q (q (w 0x1f221cac62d106e 0x39941178071193a 0x2dda1d2c11d080e 0x32746f687570656) (w 0x1a0412589cf082a 0xe5448183a512ba 0x249c29984d912ea 0xaa441b819b05fe)) (q (w 0x18343fc896906c6 0xec01588c9115e 0x33446f6424b808e 0x74420e82a305e2) (w 0x86c1258975155e 0x68430682a90c66 0xfa401d80470ec6 0x1a720b7c16f0343))) (q (q (w 0x26641a141d181ce 0x92e3938717073e 0x1fe445784d9122d 0x15ac319821b0682) (w 0x23241f488370336 0x684006802b0076 0x5be023816f0c1a 0x32820d0caf30045)) (q (w 0x13aa10dc2130c26 0x4ec0c24341804e 0x2c632480b0872b 0xe962808b471705) (w 0x2aa21f4c2cb0c99 0x10ae2388477093a 0x110616984a70c79 0x229c524832503dd))))) (q (q (q (q (w 0x216446f87eb129e 0x546b48aa883df 0x104c2914445955a 0xef41dc84e4889f) (w 0x11d6097805888b3 0x3b1418c80d90675 0x7e40fa81e703d6 0x1e6c2d08c5288f7)) (q (w 0x16842d186228923 0x12be30286268937 0x2b22227c44f1625 0x2b22205c3bb0816) (w 0x2b2225ec3bb081a 0x114456283b90be2 0x183c39b8505097a 0x12f63b58e6a88a3))) (q (q (w 0x11f42388abd08ed 0x252c47683d488e3 0x31b41ea44c38a0a 0x1a0c25188711592) (w 0x13461ed89fe8997 0x21fc233c467190d 0x225c44288910f5e 0x68c3d244d39126)) (q (w 0x136e06d8b3489b3 0x13fe0cf81a90f4d 0x1f32289c0e518a9 0x6a43f744d989b2) (w 0x7dc08c45358f8a 0x150614e877a8233 0x462273c3dd09cd 0xdb4553411983da)))) (q (q (q (w 0x1ff445488ab1162 0x1304266863a8a97 0x15b61f684e48acb 0xf522d0cba71561) (w 0xb5a2d1c94511ce 0x169e1df83bd002a 0x52a2d5c4c116bd 0x13ac25385af9df6)) (q (w 0x6dc0bc8d7909d2 0x5e634286790b12 0x35cc0a580e519f5 0x21e43bd890e8b63) (w 0x27f4243848906c6 0x334c0fc81f70ee2 0x3ac504883f03ea 0x154c091818308b6))) (q (q (w 0x10e42bf852d0b62 0x8d41b18e64890f 0x1eec3e587b1080e 0x2cec14787b70f86) (w 0x13622d9c2870502 0x196c44844d989fe 0x2cec1488d1089ff 0x1ff22dac2870502)) (q (w 0x35ca2dcc7d7033e 0x4946bc85c58b56 0x1a0433c86ad090e 0x121e0bc857f0d0a) (w 0x7e44218339075d 0x2ed407680eb03ea 0x16c4091815d0306 0xab444043398afe))))))) (q (q (q (q (q (q (w 0x32da2d8c0530502 0x3b522e8c4f10cb6 0x17422e9cedf06d2 0x82c6ce45df891a) (w 0x228444e88a90417 0x16c42ef8b3a8bd7 0x231c1b4877a8b63 0xaac3ff88c51196)) (q (w 0x20522efc281050e 0x25744b48963151e 0x1fec54788928beb 0x24a22ffc8971122) (w 0x18064af89051b3a 0x17d62fa865b0bfd 0x16c424985df1676 0x3b427283d70bd6))) (q (q (w 0x35e46b981830982 0x121c19c812500a6 0x1a0433c86ad0a5a 0x15fc22d81130d0a) (w 0x15920bcc1790872 0x26c219cccc903da 0x5e60bc84879376 0x2c8c6bc8dbd0b79)) (q (w 0x15fc34086ad0936 0xd2c49445b18cf2 0x177e54083448697 0x145c2f5c84b1241) (w 0x1e6451d86010bff 0x159c5b58ac48c0f 0x35e427286198982 0x188e356849b0cf2)))) (q (q (q (w 0x188c6bc802507c1 0x13a2311c57f0cf2 0x126c33c8d790c32 0x18662bf86230d5a) (w 0x328463b8da707c1 0x19e46bc86810d5a 0x390c2fa46238d0a 0x14b43118b3b143e)) (q (w 0x18640bc86810cf2 0x1d0410b86ec8beb 0x303c17282590b3a 0xe7c34a84b50932) (w 0x1a142fa8f5c8c33 0x322c11a898e8beb 0x18a62f18dda8c47 0x22ec46288b71196))) (q (q (w 0x203a315c8c70ffe 0xda440188071b3a 0x1b7c4fb8a3b068a 0x20ca317ce4305b2) (w 0x209441887f70c52 0x27430c4647904e 0xd14303834303c2 0x1c7c3cc89f7148e)) (q (w 0x1f5a324c6df0dba 0x1d440e986e71852 0x8bc2d9464d8f62 0x27dc38f8345181e) (w 0x3b022d9c6df0dba 0x2cea32acf0f00e2 0x159a2d8cd0b0b62 0x130432cc22f07c6))))) (q (q (q (q (w 0x74c12d8d830bbe 0x291c50f8e430b62 0x3434281870cf2 0x97c15682508b63) (w 0x159c5b583e30c4e 0x15fc0ea8d830982 0x16c44404251801a 0x1a0433c86ad04a2)) (q (w 0x1a140bc8f5d0d0a 0x19541cf42518bea 0x13a424b86070e42 0x390c2d982d9018a) (w 0x181c390425f948e 0x96c6c1839f092e 0x1ab4523825f03a6 0x390c34281870cf2))) (q (q (w 0x2a320e9c6810c8e 0x97e51d86070a2e 0x1c443a787970bfd 0x3ac22d8c3450e2e) (w 0xf8c11785b106d2 0x360c24b84c10ace 0x74c44081d503ae 0x3434286790a5a)) (q (w 0x3b5434086471c86 0x19642d841d38cf2 0x19320eac4970982 0x1ff40388b2d022e) (w 0x228444e88a91162 0x9440e9881d10fe 0x1a1434086790bea 0x194418c41d382f2)))) (q (q (q (w 0x75e27484eb0c62 0x1dc44248e4d109d 0x94606280ef0e62 0x13d43188da70631) (w 0x1a0426a825109d2 0x31f440f44f58f16 0x27c401587290f2e 0x39746ce83690ea2)) (q (w 0x209441887f7106e 0x24822d8c681104e 0x390c59d823502a6 0x54c15485bc82a7) (w 0x1b7c36b89f70f32 0x3842d882d90c5e 0x1ab431681d7018a 0x61c17f86810cf2))) (q (q (w 0x393449441538c2e 0x31441c895f120a 0x126c59181d702a6 0x19e46bc86810d5a) (w 0x5e40c381d30afe 0x75427441538a5a 0x291c32482d9018a 0x19e4316852d09aa)) (q (w 0x1a043238e430d0a 0x754015862a83ab 0x61c27a86810cf2 0x3146f041d58a5a) (w 0x241449484071622 0x54c0ea883912be 0x1a0429684f5000a 0x61c33c8d7902f2)))))) (q (q (q (q (q (w 0x14e40eb415383a6 0x1ab45918685103a 0x15fc0c386810cf2 0x22620eac685114a) (w 0x1e5c0ea854b0056 0x2b8c3a889f10dce 0x227445487fd022e 0x74c0a9881d1142)) (q (w 0x5e434286810a5a 0x6343d341538cf2 0x18a43f141d3832e 0x6242ec87ed0fbe) (w 0x54c2e241d58c8e 0x207a0a9c6791af2 0x20c441987a908ce 0x39344a042a9904a))) (q (q (w 0x1eea27ac91d11f2 0x196c4ae453980e2 0x223406587e88b63 0x134c389839e8b67) (w 0x47428b44d386c6 0x17660e6871c8b8b 0x17642c48d850e39 0x17664a68839120a)) (q (w 0x17d64c0874b0b89 0x31424b8e311222 0x32341f88cf309ca 0x61c2bf849b1646) (w 0x1c43df43f18a5a 0x120c24688f9105a 0x120c1f885888907 0x119c46043f18aa6)))) (q (q (q (w 0x168c47c89410f7e 0xc9451f4483991e 0x240c45b87df053a 0x17fe78488ff0f6e) (w 0x25744ac83630bcd 0x1c7c42e893f118a 0x1b741da84070f32 0x26042fa8b110dbe)) (q (w 0x1ecc1b18aa68c53 0x1e5c03887c30f8a 0x13a424b85c513e2 0x22ea314c629018a) (w 0x24843dd892308ce 0x120c1f285ff0c52 0x73c0e481cd0552 0x154c29681870afe))) (q (q (w 0x5e40a983f10aae 0x73e35686790d02 0xaa440f81a90f9d 0x271c3d4802b01c2) (w 0x1a044168c8d1b0a 0x1c42dd42a98aa6 0x271c070802b0bfe 0x3d82241c6810926)) (q (w 0x367446089f106c6 0x25044a2811d0056 0x120c6c2891d11f2 0x14b40e785890552) (w 0xfc44d885570aa6 0x19e4340817902a6 0x5e433c85d90d5a 0x1a1421481530aa6))))) (q (q (q (q (w 0xd8c644890282a7 0x14b447a88b70fbe 0x2ddc514417982a6 0x73e607872713c2) (w 0xe7c14387190e41 0x22041b1825b039e 0xaa61b18c88839f 0x24c4462895d0fda)) (q (w 0x120e07681d687e3 0x73e33c86ad039e 0x1d443948c0f1101 0x12ea249c4070a2a) (w 0x24c446287c308ca 0x3d1c249c4930977 0x126c0e78b228aff 0x6cc34086ad0a5a))) (q (q (w 0x54c2b181b50362 0x242a0e7c1870cf2 0x6cc0e785d995c2 0x73e33c81530ac6) (w 0x1c7c0bf84970489 0x5e41cf80db1796 0x22dc0d783631e1e 0x14b447a88f30f6e)) (q (w 0x2372122c153039e 0x2eb44df45ff93e2 0xd8c356871f0f2e 0x101c12d85ff0c53) (w 0x27741f888811e8e 0x14b424182450c5f 0x1ab424d8b23039e 0x9160a986790d02)))) (q (q (q (w 0xc640928da703cd 0x2242326c0ed1376 0x120c2e845b18b62 0x181431382ad1676) (w 0x54c2b182450622 0x1ab424d8b23039e 0x1f7a122c6810cf2 0xd8c6448a1d166a)) (q (w 0x195647a88b71206 0x18be54286810c5e 0x12be18882bd095d 0xc02241c4830c5d) (w 0x23f445b8885046a 0x91425784828c5f 0x1ab4296849b1646 0x19e40a985630d02))) (q (q (w 0x39419c4245839e 0x2b842608a8509d2 0x2e5412284390abe 0x19e40a98563039e) (w 0x27c45e88d5e839f 0x15d2122c4070e72 0x6bc2ba4339830e 0x21f2241c9391196)) (q (w 0xc443028ecb1e1a 0x9143aa83390906 0x1ab429687cb1baa 0x257c49c86170ac6) (w 0x27f219cc929120a 0x120e5428b950a26 0x1a040e783390366 0x73e33c81530ac6)))))))) (q (q (q (q (q (w 0x29219cc0e103ad 0x28a44408a1f0526 0x2c8c19c8a131e8e 0x61c34086ad0936) (w 0x54c0e781db0cf2 0x196624b8c2c83b7 0x1976479852d0bea 0x1974065802b1109)) (q (w 0x2c8c0e788250fbe 0x1a0433c86ad0936 0x392463888288cbb 0x198644589310fca) (w 0x18c2038b7f143d 0x19847bb875513e2 0x18c29c882680c7 0x76c0e3865d0056))) (q (q (w 0x73c2b1852d030e 0x1a0433c81530bb2 0x189c143857e80c7 0x125c260855f087a) (w 0x2c8c2968a13185a 0x26cc35685d90936 0x20dc15487ce83b7 0x22ea2bfc829103e)) (q (w 0x393448d892704ee 0xfc40eb80c50afe 0x5e419c89b30d02 0x73c29681db0672) (w 0x54c2ec849b1646 0x76e34086790d5a 0x3e4c3f289af1051 0x36d42ca892c84ef)))) (q (q (q (w 0x9de15c82771966 0x189c2cac2ad1a39 0x18c0ed83110c0a 0x54c2ec81cf0ac6) (w 0x3d6434086790d5a 0x2252031c1cf0cf2 0x22041498629060a 0x39346ce8a2913e2)) (q (w 0x287c7a385b1023a 0x73c2968a130d02 0x16ac2af41db82a6 0x76c245c4390916) (w 0x76e0a9867900c6 0x220207ec0fd11e9 0x231232eca290336 0x22ea330c9310336))) (q (q (w 0x197450f46778336 0x2cec03d8a1e8cbb 0x157c21e8627055e 0x126c5918c2d0982) (w 0x19e403186810d5a 0x54c0e781db01fa 0x82e08e820a83b7 0x54c33c848b03b5)) (q (w 0x14b42bf41db80c6 0x1ab424d8b230672 0x1f8a2bfc6810cf2 0x246c49388bb0552) (w 0x75c1f880c51c9a 0x14b40bc83390d02 0x1ab424d8b230672 0x76c2bf86810cf2))))) (q (w 0x1f920bcc153039e 0x5e40ff88bd0326 0x126c59183390afe 0x54c34086790d5a) (w 0x19e424581db039e 0xbcc06302a6 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(14,16913014967),(16,106115153797167),(17,1094477526137757831),(21,1581239),(22,1058460275534545071),(23,86869472305169),(26,65289410570967669760229511),(29,100614307520609),(30,941344690761965702),(33,1135013221251162159),(34,1008925627301560472),(35,131953677353057),(47,15973605571),(49,341683876577602134008711400078059423006779),(51,104576031414278396255363101),(54,601707171408358357520178626707),(59,824246153520562329),(62,72542301288757606283485216),(63,8966135552649733808306),(64,864778000343506977),(65,927843789497942074),(77,52174511276858908223245567086349860904),(79,66801121396443998319747208),(80,968374535870193809),(82,79172890910751),(86,6899906537966760255622),(88,9335178534808968667314),(89,703177750965524787600633831443),(91,532372856879338791031484235862),(95,554662124447046647524726227078),(100,67706930272382543671115862),(102,14094090329),(107,87421443252359),(124,1013428126947156118),(125,160892514518263157080669472403054007745395630876647434),(126,8265069192108837552161),(129,73450176506332162984984723),(131,55617266144289887205113992),(134,1085481873298382987),(140,5111786262684194522481567974113414),(161,837756402579759239),(163,981886983952629915),(164,1076465869292830766),(166,711654513233231905),(169,5091486517385893767331312198860994),(175,708167595791243854139286085654),(178,121508719665298),(183,981885334416572513),(186,94907281256061970101428255),(188,2799074316923716681799363789439462796493299771),(189,5866771764703841624203),(199,58035339139943329654644769),(208,9298253512116429840519),(210,539806843754135039706569719943),(220,626466575550026991478968123531),(221,684626314707607585),(223,623989486508621500718818525215),(225,11621957708933065203744),(231,341683876577602134008711400078059423129659),(232,73450656243292862095245459),(233,702640711069343775),(234,326709956585053006364697732129486480351261),(236,1126034063570518211),(239,75566829852458672574365843),(241,282280554095039643588122443794),(242,194621209362531),(243,873790146729820294),(244,873792345753075846),(245,873796743799586950),(246,124804368777350),(247,318535203153332669611579348203865154912303),(248,11419319741546961422224856298497859665496098856992),(249,15033376864),(250,873791246241448070),(251,873793445264703622),(252,873797843311214726),(255,864778000075071521),(259,1026919682631073959),(261,264946977058590268120166260767),(262,118211795427475),(266,95668787273862),(269,70729798237272470224715911),(271,7084234350619175419937),(272,1139531116342124698),(278,7084387477404552478753),(280,9298253519263255421103),(283,2150183021712667094620374800023562),(284,747805852612901954708832616486),(290,1022603762376565184480989020239),(292,1062978718233223343),(293,1059731987518848873676346228762),(295,837765199746654346),(296,2609483950179218982131597948852956820717133856),(297,1053937981860438154),(298,1053944578930204810),(301,100065759207481),(302,1982678),(303,4650048418401077728180221583527994853920563226),(308,67705712670180088998838368),(311,76171292595615206816759942),(312,132505044336838),(315,4888615369954854141048401092018209),(319,75566239389998634444882090),(326,68626466488985379665682959290887020570),(329,37783396411922195417620512),(331,1950145502217715734),(333,1094495670428688586),(335,4929207434422893781021946627555522),(338,856725236946700783730016108570),(345,8301998717852187885720),(351,76170370280931166528479264),(353,1277980),(355,11289920813158069854226),(356,1071971074416402571),(362,73451135930684825226264710),(363,75566829861463123251609746),(364,86446239585456102966550550),(367,5071201635227226074951005039313034),(369,873792346357121158),(370,114859759342597481028821024),(371,517249969341432039186687935647780430217282),(372,4888536137863330962968760355135521),(373,128150416794022560659816468),(376,1917155),(377,134704335896755),(381,70730204191756075540758662),(384,37781330205429361757511722),(385,72846562277375322143342768),(387,15772377263),(388,864777996719628321),(390,76171292595615206279823494),(392,1085473624679514269),(403,36269877760486248263516184),(404,102816619511962),(405,1094492919233421465),(406,76473524172118255018918027),(407,67707778863162672458842246),(416,972895728220422279),(419,1126033512673271955),(421,9298140883638609731611),(435,932341339932147846),(437,117269494144196338226946082),(439,72541415948638605697663088),(440,7158160953350030549130),(441,1067478468093370536),(442,1022435325195247754),(443,8043645193034236928064),(450,8301994203254759858316),(452,5132051337498636936644635561001099),(453,864777997994696737),(454,9335178535359059763357),(455,58035339135439730027274273),(458,120407194779787),(466,5111786263590446120311973457092759),(467,299615645240530850851462701088),(468,7969961827025531977811),(469,132503433502889),(470,58034269170230913495998497),(475,125903880405126),(480,1094498968963309715),(489,869295345544462493),(496,113263121064070),(497,68010231737543660301172875),(500,8966135550450710536373),(501,11585037196439035723823),(505,1085496716705276043),(506,1094495120404390089),(507,1085498367919333552),(511,47153494035810483368894497),(514,106692168201999357554458649),(516,842273747310395526),(517,68917073739274662092333259),(520,1058469622188753101),(522,8458383848189244921429799096246303),(527,1053962173398221003),(528,139104395944111),(529,75566497788544600430035082),(530,1053962173263995018),(532,1523770),(533,601707776166416069465973735574),(534,309514329630138465305336471574),(535,14765744282),(541,76171219038350535755694252),(544,9224466535823470682259),(546,68917073721254765286047891),(547,4847971317141697102244052499382289),(548,106114483200145),(551,75566497793053148128592011),(552,596758131740184380453814927567),(556,14497276099),(563,309519165923708233881460408337),(564,76169410730434829874585632),(565,6899798441129537486876),(567,19647258394225192691089440),(568,626471110756047178741516460226),(570,7453326872378002735243),(571,8412728724089973891266),(573,58639986625279972223303814),(577,5111768924269240721453340930744444),(579,14429708442),(584,76171219038350534145302728),(585,21376959390793791261682085199215849910795283857440),(586,9298212957725321977899),(588,12470512451469814947858),(589,132507124932816),(597,981902380739747986),(598,1089990970819895442),(599,41875570517269519063728295760819888273),(603,282280555275770889639756472338),(604,1139548160517415093),(605,318541517716459587861437832642654984601632),(606,124830372318119296968253514),(609,8302012232500166361208),(613,601706869250690431258845610178),(616,626466576952150699860255367362),(617,29232842967223029564204110927541593624180660068384),(620,702645114417717281),(621,118208171548817),(627,7969961829224621981831),(632,113259362320431),(633,8855401009271242760281),(634,4746650889686541225288822415417366),(639,128655075254378),(645,72846193360509894789431449),(649,1094493471136538771),(656,619036820284448719183235235996),(658,8302021236950171861131),(666,8855121781696299016225),(668,981863889644412959),(670,16912449657),(671,68917073739262014017183889),(672,309519165923766788923356315665),(675,9335079443522806939842),(677,7707939643711617683618049972248634),(685,8818512056613516525702),(689,1135030266232520860),(690,1094498969097773234),(694,972895731106586825),(695,104876713198547079537098778),(700,2535581007247682056356713288040480),(711,8818327372738400362545),(712,134706416484532),(713,1982691),(714,8892258491165993844880),(715,36574175408367542557073440),(716,297137347494716228791800496162),(717,307042983687456028022492430370),(720,911182205488357403853501104189),(721,1080980472493310064),(723,1126033510593151158),(725,66801121495539136127893698),(726,9297870667660967288857),(727,539804124187729901333234540690),(728,15704965226),(729,1031424380426772503),(730,8855509112158866120753),(731,9335178534260957479085),(732,6862891440529069260833),(733,1179664),(734,15638003880),(736,7708172341677700124820318760296474),(737,13356005721448725102666),(738,12765561280206010277919),(741,8265109735504090431638),(744,113261912653871),(745,1135007172124975163),(747,619041959399958371103059591372),(748,76170591772482038329360528),(751,19647258443769736394440730),(755,4237577169922119083631047376055497164277121058),(757,940906974040123966614305194044),(758,107214665932886),(762,27808651527885493341773846),(764,8781708637711678005421),(767,15237731268241818083402),(768,856730678146176996341057290266),(769,1080994218401956012),(770,1135037413930541228),(771,69291121041790809157195973726378098714),(780,284378989985798848779419333305396402693291713761640466),(784,10551803339584254976022),(785,38884097362591798569389495416346894362),(786,5071147160726529578018178591768710),(788,8356974275449664515880873158467640),(789,5111761502069282085085689812615227),(791,4746593936585830975214784237404207),(793,242),(802,2434178864865468816020628893401122),(803,4868357726708844398926162876129310),(804,1759493471626429435725727295678462859329094941042547097626),(806,534855083892249522272883417234),(807,9335142502161846853812),(808,15637995687),(809,138554908508340),(810,304928727942199378264749138460664073404475),(812,8597155634079489081427),(814,1008911881862365217),(816,8634085138372831223839),(825,7708187196958688130282974519984208),(826,1020099166546597742856454406176),(827,8043645160598173655071),(846,8966144560948835467414),(856,14351864145614343323654),(857,1071974372951539846),(858,14499438098204019736582),(859,14647012050793696149510),(863,15089887040847405711394),(865,3514655),(866,3547451),(867,309519165923766794971811274812),(871,118477903405421912725274630),(875,3416349),(876,3514653),(877,3547421),(878,3383583),(882,1008906378532102201),(883,3547423),(884,972895730502123655),(887,3187043),(891,9298140884736309698590),(899,8855450584058294812829),(901,981870487519322139),(903,102815075917963),(904,3383611),(909,824246152782233734),(916,3547457),(917,282276323961615250046836957202),(920,711649014735487006),(921,80273610948710),(922,15052993570294320398402),(923,1085491220020134095),(924,3383631),(926,3481935),(927,282280555275775397087943393298),(932,2842945),(933,2842911),(935,3514715),(937,1080944184179867760),(942,279807093454708262015361998880),(943,702641815480746012),(945,80273610948728),(948,2064508),(949,3383659),(950,264948790484262715057731133471),(952,1053922586415644778),(954,13577348635934797013040),(955,16040878255),(957,37783101309053563100954672),(959,1139544862318485724),(964,1139544311555612853),(965,1094493471136735379),(966,16443400371),(968,16443482301),(969,132506252337354),(970,1058466873409683663),(972,3416445),(977,94905289007684416478355482),(982,1080969473349263407),(988,15704465514),(1000,810742502202245148),(1001,684627416971264024),(1005,1245208),(1020,16980533486),(1026,128657693171867),(1033,10551803352778528759833),(1036,11678310537),(1050,869298093987979409),(1053,7932924192900087103622),(1054,819735405792378934),(1055,837749804301860922),(1057,864771402066083904),(1058,1026919683100868776),(1060,927821796849270862),(1063,981864992377716826),(1065,1008886590141939808),(1066,11806208973589243494429),(1067,8892402621749313249456),(1069,1053937981860438171),(1071,116010759078035),(1073,579421832517504857890245132423),(1074,109411771653769707727052827),(1076,132505111486662),(1078,1135006073687965820),(1079,113813011087535),(1081,100616656593031),(1082,29319845722916825340444701),(1088,12886392896),(1091,5866771765253798281270),(1116,117660630065216),(1127,972895731307430035),(1133,10738720795),(1138,1126033512673812693),(1155,12282224791),(1156,869295344739156113),(1159,1080962878159519856),(1160,1785946),(1161,1130537113307701449),(1174,1008905284121591904),(1178,11806425149670160719904),(1187,9664061471),(1193,1099011914909573335),(1197,98968060395688),(1206,12322934001327489499206),(1207,100954161383896490955063366),(1208,1026942225639678146),(1209,130855776895177),(1210,214),(1212,2629919),(1214,8892393622247982104776),(1216,10551947470165694996502),(1218,129206509478033),(1219,1008925627771396248),(1220,8412692696941886718105),(1221,3383599),(1227,1126033512673747122),(1229,619038936716429399463579328666),(1230,8781677119112228790479),(1231,8412670175645416308881),(1232,11806425149669892284448),(1233,8855419025868775497821),(1235,4361178634399294756335854894129287),(1236,8412683683694915035271),(1237,1753209),(1238,1491065),(1240,182),(1241,1008911880251637793),(1242,8965991420966902775942),(1243,123705729663121),(1244,14630723674),(1245,118209782210714),(1248,134706416525492),(1250,109962371203209),(1251,118211527385238),(1252,109413085282471),(1253,8966104026349407748235),(1254,132502896615594),(1255,132506923163821),(1256,539806844639790440920661590166),(1257,1445688469694529562),(1258,8154325639884241059904),(1259,76473450479740094625972418),(1260,1013424278857834649),(1262,118208238706841),(1264,3514721),(1265,2892097),(1266,14020088505352482938909),(1267,29319845686888028321480733),(1269,1085491219751575712),(1270,29319845686869884500394006),(1271,3121473),(1272,3383643),(1275,3416379),(1276,1292566082363932698),(1277,3121499),(1278,1134987379708313724),(1279,9335079445721964413122),(1281,29319845722916825407553568),(1282,9335178527110843547804),(1283,878304192523108507),(1284,64080595611984007657504902),(1285,137453719216323),(1286,1414228693312036890),(1287,8781614063215860342918),(1288,1099011913835569335),(1289,13825917006),(1291,76472970792326687528386754),(1292,14315123807345938333762),(1293,139105000005820),(1294,968361341193633816),(1295,12215107614),(1296,1126033512875180210),(1298,1094498968963555482),(1299,14430003350),(1300,15033876576),(1301,16778911919),(1302,118209782218911),(1304,1085473625686343855),(1305,869293696008462448),(1307,986406526632845459),(1308,29319698112943136233275424),(1309,3416411),(1310,1071974922707345558),(1312,1085491218744606873),(1314,9224362949183415115915),(1315,1134992872366907451),(1316,837755299443515453),(1319,837756402579324955),(1320,12550856883),(1321,14020088509750865256508),(1322,72544330835982463664701584),(1323,3481969),(1324,1135030266030686301),(1325,11806208971939372072977),(1326,6494024117452704669832),(1327,623994626362167563072124059817),(1328,1071974922774503559),(1329,968361341596418201),(1330,968376736504078470),(1331,118761685803158),(1332,37783211921949166198521888),(1333,720663362091008147),(1334,65289669010057027776749704),(1336,76171219038350531997565096),(1337,1126002723596443802),(1338,19647258443769736931311642),(1339,1099011914909311159),(1341,8265127720761850642528),(1343,1053944579265749130),(1345,9224457533571481575594),(1346,87421711687819),(1348,837765196256469035),(1349,8892357580805304344770),(1353,76473782561672416254984396),(1354,1008893187614048303),(1355,3481963),(1357,113811198918825),(1358,109411771653779054783848495),(1360,1080977169931051089),(1361,137453651910810),(1362,8855301948225745174700),(1363,14020088508102268911676),(1365,972895730905194646),(1366,1013428127551529110),(1367,1094495120404332698),(1368,13577366650333239574576),(1369,68917073748282960992985282),(1370,7084252354570109820987),(1371,118211594215559),(1372,8412710711340798935190),(1374,76473524289237686672859340),(1375,1071953480082743435),(1376,120407194779795),(1377,927847086018789423),(1378,8892402629996992659656),(1379,9039931536143424225474),(1380,8412728726839155589314),(1381,7084401006900703273116),(1383,968389382498336903),(1384,105565532823704),(1385,1026942225236975816),(1386,8412728729038447247554),(1387,1071971074416271499),(1388,101716503879814),(1389,824256600021844102),(1390,106115020226720),(1394,120407261962379),(1395,1094477526070509718),(1396,123709555318944),(1397,8966176068551893532811),(1398,1094477526070542490),(1400,123709823721632),(1401,9298253512116429856951),(1402,8892199938872944361518),(1403,123705729695889),(1404,9039899997201130422428),(1405,1966192),(1406,1094495120471548054),(1407,4612172457219889520669),(1408,87971601817739),(1409,118211594494102),(1410,995408229403074696),(1411,1071962825931497515),(1412,79171682951199),(1414,1126020317460406426),(1415,1094498968359362743),(1416,27808651491856696322809878),(1418,1022417731398590602),(1419,6862873421734660751393),(1420,9224358428539813773471),(1422,16309379247),(1425,623994626362167588914137374928),(1426,29319698112917294823981078),(1428,16309403835),(1429,869290946088542269),(1430,104576695564619044209549341),(1432,1562802403186245664),(1433,29319845736440270149648410),(1434,87421443293329),(1436,102815075917981),(1437,1425454),(1439,869295894494970001),(1441,1873550777474809888),(1443,119861331779735),(1444,16309403883),(1445,16309379279),(1446,16779141327),(1447,711652310853885985),(1450,1126033504149856307),(1451,1013428677374058641),(1453,118761685926023),(1454,123708816728209),(1455,7969961829224957935810),(1456,9297870667662847082529),(1457,9298262511618834710702),(1458,828762948696916136),(1459,1562802403186180128),(1460,16779190507),(1461,130307229155533),(1464,37783396483989137116569680),(1466,129206576603275),(1469,1855536378965262368),(1471,12765561280205473407007),(1472,67707778953249512037597367),(1473,9298285046662287753426),(1474,1835104),(1475,1013428677173059743),(1476,16309428459),(1478,68010010412656769361313986),(1479,100616052662425),(1481,11806208971389683367961),(1482,118208238706823),(1483,1441249191900184608),(1484,8458383848191200402402953375744026),(1486,981886983818403975),(1491,106113609998385),(1492,1932094823784398874),(1493,27808651527870649867649046),(1496,19647258430245742634549270),(1497,100616052662407),(1498,123709487833241),(1500,111225787599529900205940815),(1503,118761685434451),(1504,34155991687204313848217632),(1505,37783211917454912755327005),(1507,12766097217358431739983),(1508,1932097572630626384),(1509,972895731106177177),(1510,9335079443521531822237),(1514,15973834939),(1516,1085498367919333575),(1517,68916704736828746720600217),(1518,1139544311555875029),(1519,972895730301067417),(1520,1139544311555596466),(1521,1085473625417687185),(1522,7674768884197953249416),(1524,37783211944482009621430304),(1525,37783396411922745173442592),(1527,138554908508349),(1528,9335137998014275797193),(1529,9224218816400803995787),(1530,1058449279075721355),(1534,72846193360509896198996128),(1537,8412710713539151020189),(1538,1589839395187032124),(1541,11806479192865622130720),(1542,1094495670428213395),(1543,11806479192865622065184),(1544,1139539913106481325),(1546,10671538209),(1548,65288746528717261354746001),(1550,309514329630174497402702397472),(1551,16980517099),(1552,936828446482432033),(1553,240188176272918691969226989599),(1554,1445708812606111776),(1555,9335178535360200933549),(1557,1126030213669077197),(1558,8597155634079757615298),(1559,106390084321065885076029457),(1560,9224466514930870706330),(1566,1103511116020621519),(1568,9224218816399394660499),(1570,8265136760399987286172),(1571,123616834470152191827386402),(1573,103916131229862),(1575,1026942225639629000),(1576,8965959893570152480902),(1580,1135039612953682121),(1582,1126033512672960563),(1586,619043469044415206315850285190),(1588,1562782060006162458),(1594,12765561280206010277917),(1595,7969961822627082592394),(1596,118208171556999),(1597,972895730904776839),(1600,8781677118012179792007),(1601,309517654212968340240143351840),(1602,9224430485583491711115),(1603,309519165923712737481087778833),(1604,4464548965583463874585),(1605,37781330205425513064038426),(1606,8412728729037172129949),(1609,11806208973589042167833),(1610,106115288629401),(1615,309514329630133965006056054801),(1616,8781704123664878059658),(1617,1139540462862303419),(1618,123705729720474),(1619,7084252339176946802713),(1620,29319845736440270149992480),(1621,6899902026121131114550),(1623,869291496448450713),(1624,869287647553724561),(1625,106115020071065),(1628,1126003273486385299),(1629,94905289007702009469853725),(1631,968388282987135111),(1635,19647258443765338347929626),(1636,873796744135131270),(1637,8781704123664878059675),(1638,968389382431228038),(1639,1094498968963571890),(1640,1094498968963571893),(1641,8781523973630522900614),(1642,13893132463),(1643,8043748778028850823258),(1644,720663362091008139),(1645,8043465016613079097377),(1646,118208238706835),(1647,968391031765778567),(1648,968376734960574611),(1650,1914088672081821738),(1652,15772278971),(1658,1135026960918650973),(1664,58639691477383589835980938),(1666,564568668145920500156685615261),(1667,9335178522163913654445),(1668,119311374540934),(1669,113260302041135),(1670,927828394321231919),(1671,13825065015),(1672,16107618416),(1673,1008893184392683567),(1674,8264843975289668640829),(1681,837768498281513018),(1682,986391134678106271),(1684,9224218816400468467851),(1689,824256600088977543),(1690,9298285046662287532210),(1691,977382834636529814),(1692,9003105614084372316335),(1693,7084391984856363483200),(1694,1126002723596443818),(1695,995415378779332754),(1698,990912328102273178),(1699,101716571013289),(1701,8264857502583775559738),(1702,123705729687702),(1703,532370741000900062143799582873),(1704,113811266068650),(1711,12322906976431257542726),(1712,968361891486474387),(1713,8966086007002491936902),(1714,7932924197847889428614),(1715,968374537145409671),(1719,79172890910767),(1720,16175194339),(1721,76170628652458287555674268),(1723,9335178504020361101482),(1724,1135028616763613340),(1730,8412728724089973784721),(1734,12987016787981905813536),(1737,65289410570967669760229521),(1739,7490215850328657715346),(1740,8892393607402695819432),(1741,72846193360509896266252482),(1742,12765628834750780792858),(1743,138555244306627),(1745,1013423729169260689),(1747,118761685573767),(1751,626471413208890032881357258924),(1752,16980467887),(1756,10604191774),(1761,68917073721255315042222240),(1762,65288746582760457151651976),(1763,12987016787981637378080),(1764,5132068671078256096845052765372572),(1766,9298167906338033598497),(1767,9298285046662287491250),(1772,68613661539609205741576364),(1774,71939498806625747118448812),(1775,132507124932784),(1777,824246703410618515),(1780,71938244428025984948822154),(1781,8265069165717538734161),(1782,98967590600824),(1787,12765628834200420999194),(1789,968375087236792473),(1790,1094478076094898346),(1792,9335178533709792256157),(1794,9335178530961349107900),(1795,68917073748281861346967709),(1797,56826413437437686773571754),(1798,124806650757288),(1799,8412557571359201657000),(1801,8412526040113757872262),(1802,981870489063325789),(1806,1012654900665982928595003260938),(1808,9224462037722743783594),(1813,9224466535821457399986),(1814,8154424767462272884882),(1816,1294366),(1817,1139513522210095258),(1820,1053941280395296874),(1821,1026919682631098536),(1823,927840490828922958),(1825,981870484633411611),(1827,68916372587334733495664687),(1828,8265123242997524987979),(1830,264946977058585753522872246294),(1831,80273610948663),(1833,16175194158),(1834,100065357152390),(1835,12215058456),(1837,1076485117055426698),(1838,711654509138894875),(1839,6862891406993494630427),(1841,125903745703983),(1842,27808651491857247890653210),(1843,8855139800492855271457),(1846,123315045737123898500644930),(1849,1866207010990629628061817726304287),(1851,130853629149233),(1852,1013428677307007121),(1853,68917073725751215135105169),(1854,75566829861467523177136274),(1855,16779190447),(1856,68917073743777711762563266),(1857,12765583798204147130397),(1858,11584825526706189361181),(1859,123705729720470),(1862,8412728728487013326993),(1864,69292378575947752997978706248991203359),(1866,63145348290970494991996903881989120026),(1867,104576031414278396255363103),(1868,9224444022772263690413),(1869,13577348638134156230704),(1870,8458383848191200402402401539301402),(1873,11677196305),(1874,117657408495663),(1875,623997344747949569275357003930),(1878,11677589535),(1879,711654508333490204),(1881,113257751109663),(1884,864770297587687455),(1887,981863889644412975),(1890,7158165463545855164550),(1892,14362984526),(1895,792357796324418850233786949664),(1897,279803768724178326555694850080),(1898,16912924796),(1900,8043708243427744768027),(1901,1008885487811289119),(1903,12215091228),(1904,7674768860558251925640),(1905,619043469929976010495881199750),(1907,981871590655615111),(1908,8080601748622762098766),(1910,7674750846159474008204),(1912,66196547657538609962229900),(1913,5387097863744825712671),(1915,1053944579064004651),(1916,113261375586335),(1917,113263121064075),(1918,9335147005211651268781),(1919,1687630),(1920,37783396411922195417628704),(1921,7674566196924947456136),(1924,8855491110951476633678),(1925,1134986279256711215),(1926,1135020365459718191),(1928,106394327103728035731988512),(1929,702640712008982556),(1933,7600761173241754034209),(1936,41875144472763757057525538908229812372),(1938,14362869824),(1945,1026919682966642856),(1948,1053929181337477167),(1950,981871586225807407),(1952,79171682951215),(1953,8154384211972057038987),(1955,14631223386),(1958,9224466535821725835442),(1963,9664126992),(1965,12482723895),(1968,15200680128819680215100),(1969,8855301930079440609313),(1970,864774697848676383),(1971,711652310518341665),(1973,981883686357368922),(1977,13824811039),(1978,837753100084912186),(1980,7674714826158816501900),(1983,10603847727),(1992,106394327491067840591265824),(1995,940910601039015841510602686524),(2000,71938761044935443884327032),(2009,7933045820878902190230),(2011,9298285046662287794386)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576109 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x211421c85651411 0x24706800f07ee 0x10ec11584af0026 0x72c6ef8add0c0a) (w 0x1ab415e844917c6 0x215a0ebc6810cf2 0x2cec22d855f055e 0x13a403d85750982)) (q (w 0x2c444f880c50eaa 0x232c203819b16fe 0x20e44af89051252 0x18c0eb81791272) (w 0x1a04356852d039e 0x18e33c81530ac6 0xc743db84db0fbd 0x1ca44f0839f185e))) (q (q (w 0xd8c7cb87a10f3e 0x23fc47988b7110a 0x37ac643417991ea 0x73e45e89330f7a) (w 0x2a840edc24516f5 0xa7425d422b839e 0x8ac46289590f86 0x22ec5508c868457)) (q (w 0x246c49087bb1246 0x9143aa422b8456 0x214c3b884631b1a 0x2a145ca884f0ea6) (w 0x5e60bc822b0366 0x23d445b81af0f6d 0xd8c6f585408457 0x22f449989310f7a)))) (q (q (q (w 0x6bc55387c48553 0x2c04421431d86c6 0xc760c38797063a 0xce63dd81af1175) (w 0x61c5ca82450639 0xfc60d787c2863b 0x2a8419c831d118a 0x3d82154c22b0552)) (q (w 0x118c1b1831d848a 0x1d4c42188530ee2 0xaa45428849109e 0x1932154c187172a) (w 0x5e407684e90c62 0x1a0429685130552 0x54c33c80630ac6 0xaa604b81e282f3))) (q (q (w 0x85c14a82dd060a 0x303c1cf89810686 0x1e8439486e70d8a 0x22dc08e83631f2e) (w 0x209447b88ff11e6 0x2dfc4fd8aa687ef 0x24c4724882906c6 0x10ee45e89331236)) (q (w 0xc143948c0b118d 0x224c7268b7f0ea2 0x101c0ed84631066 0x1d3c12543059e8e) (w 0x2dfc1b180c50917 0x20cc463811d1c9a 0x12ee20381db08c6 0x36342f183631809))))) (q (q (q (q (w 0xc1425d89231176 0x3145df8606860b 0x118c6c689ed0eae 0x23144ac811d06c6) (w 0xfdc18288311242 0x1a0421d86790c5a 0xc76231831c860b 0x12ee1b1819b1066)) (q (w 0xf9c1b285a90b31 0x19cc55382590432 0x1e5c5588bb90b8e 0x82c52b8a970eaa) (w 0x118c2f1874d13e2 0x207c463884116fe 0x209a105c4070976 0x198441842198cee))) (q (q (w 0x3f410c820b06cb 0x14b40bc843b060a 0x5e60a980630d02 0x66c3e584831071) (w 0x118c0ed8187035e 0x241449489651196 0x14b40bc893912be 0x19e40a985630d02)) (q (w 0x2c04424417980c6 0xc1658088528417 0xdbe231836f1541 0xf9e0ed802b1e8d) (w 0xdbc1f38b010ee1 0x6d45ca820b060a 0x1712241c6810a26 0x1d5427489f1092e)))) (q (q (q (w 0x10b62168575018a 0x22141e989091c7d 0x2a8422481cb1a1e 0x23d441288f3085a) (w 0x171c5838b3a87a7 0x1c454b87bd00f6 0x20a42f18b7f0e9a 0x24cc48d89311c92)) (q (w 0x10fc155808c8977 0x130403d855f1676 0x72c72680c509d2 0x116c2318aa11066) (w 0x136e2b1852d03b6 0x136c491846307cd 0x118c21643e78a5a 0xf9c418892112b2))) (q (q (w 0x14b424183d30976 0x19e42b186810d5a 0x144c5ca820a87a7 0xdc19a809e87cf) (w 0x32cc2248e3f013f 0x6540cc87df0f6e 0x61c47a83e7104a 0x36c0d587ee87cf)) (q (w 0x494542817f0f8a 0x2a9a216c1870ea6 0x1e5c30e8483974e 0x213a26dc5e30ef2) (w 0x2e5426d82451602 0x36c0d587ec8a83 0x494542817f0f86 0xdbc21685410ee2)))))) (q (q (q (q (q (w 0x61c2898b95060a 0x2cac59d41ab8d02 0x136c54e8aa71bd6 0x1d344f88a970f2e) (w 0x392441485e316fe 0xdbe499891b1262 0x11245198c950765 0x6643f787c51966)) (q (w 0xece0c38833032a 0xecc231824509b5 0x325459f442d830e 0x32cc2248f6b0a83) (w 0x6540cc87e30f76 0x10b60c3842d104e 0x32cc224809f1c71 0x6540cc87ed0f86))) (q (q (w 0x6ac1b7842d1062 0x14b41e9818707ce 0x27e33c85630d02 0x144c5ca8b0113f9) (w 0x150443641ab8cf2 0x1fd43e58cb30892 0x6ac41c81950332 0x259423181db030e)) (q (w 0x24e44af89051252 0x14b40318179013e 0x19e40a985630d02 0x2a145ca883e80c7) (w 0x6bc0ed409f8366 0x144c04f417988ca 0x196428a409f8d0a 0x76c22d8b23080e)))) (q (q (q (w 0x1ec404f881d0336 0x2274454856302f2 0x14b40a988a31142 0x1a0433c86ad114a) (w 0x15ca0d5c68500c6 0x6ac4f887551eea 0x71404f881d0336 0x1a0445481790f62)) (q (w 0x14b445188a1113a 0x54c2b180630d0a 0x328404141ab8cf2 0x1a0435680051b4e) (w 0x129c61640838d0a 0x1ab434288a51646 0x22621e9c6810cf2 0x6ae03186850356))) (q (q (w 0x2341f3c2af1d59 0x20740cd81db08b6 0x1ec402e81ab013e 0x1a04454889902f2) (w 0x14b445188a1113a 0x54c2b180630d0a 0xf4c041883f0cf2 0x20740cd81db08b6)) (q (w 0x22640bc87b1013e 0x227445085630a5a 0x54c45186811152 0x20e342867900c6) (w 0x181469182b90c4d 0x61c58b83111966 0x1ec42ec846503b6 0x1ab4296808303ae))))) (q (q (q (q (w 0x22a444e88a10ac6 0x18c0a988a30d02 0x2262041c6850cf2 0x136c5588aa70736) (w 0x9140c387790f2e 0x20c455846303b6 0x228444e88a91162 0x14b40a980631146)) (q (w 0x18e34286810cf2 0x1c844f887990b81 0x3b642ef8c0b0e3e 0x240c3ef8c8d064a) (w 0x22dc283850506c6 0x23f448288f911e6 0x3672041c52d11ea 0x54e4f8809f91b6))) (q (q (w 0x1c7c08d89f11b39 0x3b540bccc0f1dbe 0x32341438a2d1102 0x14142be849b0606) (w 0x19e4356852d0af6 0x6cc3de41ab80c6 0xf646af85ff08c2 0x126439f87410006)) (q (w 0x1a54090811f096a 0x27c43cc8d9d0a2a 0x303c38f87210e72 0x10e41b18303050e) (w 0x235c42888bd084e 0x158c2af89391256 0x14b426a84070356 0x20c26386ad0c5a)))) (q (q (q (w 0x47e33c868100c6 0x249c32d8a2d1111 0x18c08f891b0afa 0x196c5168890823f) (w 0x1a04498857d12ba 0x1eca08fc063023e 0x32ec0388b3b055e 0xa1c60787ff103e)) (q (w 0x232c1b083a08243 0x1ca43628121102e 0xa1c72e8d9d0ea2 0x2cec15787ba8243) (w 0x22ec721862300e2 0x6ae14388271252 0x1c459d82af0f85 0x20c44af88c50c46))) (q (q (w 0xa1c0d58e5d0242 0x141424d8303191a 0x303a090c52d0af6 0xc0c3a882870e52) (w 0x3924414843916fe 0x24e448d8931117a 0x14b408f81210abe 0x18c04184c70d5a)) (q (w 0x367208fc6790d02 0x3b44f8817f0226 0x48660781790e3e 0x1ca426980ed0495) (w 0x236c6ce87510e9e 0x484143808d06c6 0x14b42b3862b087e 0x6ae4f78c0a8243))))))) (q (q (q (q (q (q (w 0x178c19283630d2e 0x168c26188c10fd2 0x14b40908557191a 0x1414283857b098e) (w 0x1d246ce41218afa 0x291c192834b073e 0x232c4b487f5191a 0x141c2968121129a)) (q (w 0x6ac4f241218a0a 0x32342f18325100e 0x248c45d89270fc6 0x4840d5c91d1252) (w 0x48628285070a5a 0xd0c32d80b30e55 0x1c8438886d704be 0x46c32186410e3e))) (q (q (w 0xc944078a691816 0x25743f68c8d06c6 0x25044af8921118a 0x135428385050242) (w 0x1a1433c862d0a5a 0x1b92090c68100c6 0x1e843948c0b145a 0x24cc0d98363154e)) (q (w 0x24e449881cf117a 0x20c29681210ac6 0x47c33c868100c6 0x92c2da81788243) (w 0x3994062874f045e 0x39741b18e4d16fe 0x5e6203862b0c8e 0x3142d983630915)))) (q (q (q (w 0x13d4460811d16fe 0x14b40bc8c8d105a 0xc947394179880e 0x1fd441c8c8d148e) (w 0x5e44a688cb12d2 0x14b40d5852d080e 0x40c00f883a82f3 0x2244142808907c6)) (q (w 0x2cec3e1822f018a 0x1c42ef82d91026 0x51c407864900f6 0x390c1b18325087e) (w 0x25743f68ac9191a 0x2504418895f118a 0x141c282857d02f2 0x18b429684d50af6))) (q (q (w 0x1a1434086790d5a 0x10ec49c410380c6 0x47c090810302f3 0x1a0433c852d0106) (w 0x67c401408380c6 0x141c2828c8d0fbe 0x40e47a88f9116e 0x27c47a380671dbd)) (q (w 0x203a08fced50c52 0x47c3f68121833e 0x3234516888104b6 0x15ec28385050936) (w 0x1a0433c86ad0a5a 0x222a08fc18700c6 0x47c4978a2d0cc6 0x18c0418103030e))))) (q (q (q (q (w 0x1e5c5538d10823f 0x26dc29a41ab93e2 0x6ac3cb80ed154e 0x61c46d8d9d13e2) (w 0x67c40341cf86c6 0x22320e7c1cf0fc6 0x130c51681db8cb6 0x14b40e78557191a)) (q (w 0x14142838187098e 0x32340cf8816839f 0x141c0e7894d0fea 0x230464641cf8a0a) (w 0x323409042458c56 0x9140e789410fda 0x1e5a090c5070a0a 0x24cc1b18aa702a6))) (q (q (w 0x24e448d8931117a 0x19e4296811f0242 0x20c08181870d02 0x3974732411f80c6) (w 0x6344034121880e 0x73e5238121104e 0x1ffc3ec8189103d 0x73e11a81ce8313)) (q (w 0x73c418818d101d 0x5341578b3b0312 0x141424d8303191a 0x73e296857b0a0e) (w 0x399415782351675 0x10e41b1811d0606 0x22f472488291366 0x157c49c891b1262)))) (q (q (q (w 0x40c263852d039e 0x73e0c987cc8207 0x2d8412dc1d50c8e 0x20b40c987e884bf) (w 0x1414122825f191a 0x47c08181790a0e 0x19e4356852d0106 0x3992041c0630d02)) (q (w 0x101c081c11b06d2 0x8d47858edf1e8e 0x2cec5168a130b62 0xc0c64682bd055a) (w 0x15ec282857d0936 0x1a0433c86ad0a5a 0x32cc288411f80c6 0xc0c15c892d02f3))) (q (q (w 0x6d418883c90872 0x1ab408f85630abe 0x20c03184c70cf2 0x9160158a12823f) (w 0x3d1a0d5c5d30355 0x27e01581ab013e 0x27e04f802b1da9 0x97e4ae802b09fd)) (q (w 0x76a04fc245013e 0x155c64684c30056 0x14142be809f03b7 0x20d204fc4c70a5a) (w 0x37ac59d835b0556 0x1e5c26d8a9d154e 0x23d43a689f1152e 0x3ac182439b8bc6)))))) (q (q (q (q (q (w 0x3674089817f01ca 0x24c449981b50736 0x158c49c891b11ea 0x19e4296811f013e) (w 0x27e04180630d02 0x2c8c18182b90b79 0x1ab42bd85050936 0x20c03186810cf2)) (q (w 0x20a40eb8eda823f 0x19e408f856311ea 0x3d1a08fc09f0106 0xac72181ab1b3a) (w 0xac44b41ab8c8e 0x1fd441c8e4d0196 0x91412f81ab1252 0x13d401585b28197))) (q (q (w 0x14140658c8d105a 0x23d2065c52d0a0e 0x47c06589390976 0x1a0433c86ad0a5a) (w 0x32e04f808300c6 0xc0c64682bd0299 0x15ec28385050936 0x9dc181411f8d5a)) (q (w 0x157c0eb83110872 0x19e4356811f0ac6 0x203a08fc187098e 0x9145b081ab03aa) (w 0x14b4283850503b6 0xdbc47a41ab898e 0x61c08f81ab1272 0x14b4041809f0196)))) (q (q (q (w 0x20e03186810cf2 0x30741158a850ca9 0x13bc48288f3116e 0x27e14386790ad6) (w 0x1de28880771101 0x22ec4628d9d0226 0x1d5439489f1181e 0x13bc29685730ec2)) (q (w 0x15ac2af83c90ac6 0x61c4ee40cb898e 0x395c0d68880823f 0x75666d88ba8357) (w 0x61c08f8a2d0355 0xc8c4b440cb8196 0x180419f85c70b36 0x1ca44f8876b0746))) (q (q (w 0x1d843aa835f06ba 0x257c27785731406 0x29ac4fe41ab90d6 0x1fd454280d701b6) (w 0x61c0d781ad0f96 0x24a446584070356 0xa1c04f80cb12be 0x1ab429686170606)) (q (w 0x10e421385630d02 0x18c263856b0abe 0x82a04fc6790106 0x287406b817f0246) (w 0x8ac0d68a850fbe 0x1e7c4f08573030e 0x241445b83631f2e 0x118c2bc40cb8ad6))))) (q (q (q (q (w 0x19120edcc1d118e 0x21844a184b50bca 0x2a9c5298697042e 0x82e1b182e51816) (w 0x231c55385e310c9 0x101c28a81db0416 0x27c43b087291b3a 0x1d5c3cc87550ed6)) (q (w 0xd8c2f541db8ae6 0xa4c03b420b9176 0x15ac6ce81db0226 0x13bc2b9875513e2) (w 0x1f0c0d9808c80ef 0x256460e829d050e 0x1e641058077118a 0x1de27785730eae))) (q (q (w 0x118c2b881530ea9 0x47e0c3811f1ec6 0x118c115cbc90f3d 0x1dc213bc9230416) (w 0x2a1406b80db14d6 0x6bc0d687c30fda 0x61c13b811f118a 0x2e4a03bc4ef00ee)) (q (w 0x1fd43e58897053a 0x55c0d881b31376 0x1d543948153030e 0x232c23185710ec2) (w 0x1dc4af892912ca 0x18b4296809f0196 0xf242b184ef0d02 0x15ac2af843f0872)))) (q (q (q (w 0x19e40418063098e 0x22dc07e8c1c80ef 0x27e2b5890511e6 0x22ec4628e97103d) (w 0x1d5439489f1181e 0x1972065c5730ec2 0x7fc15a82e90656 0x15ac34080cb1366)) (q (w 0x13bc143809f044e 0x66c0d540cb8cf2 0x24a44658839080e 0xa1c04f80cb12be) (w 0x14b430b8b230606 0xf4427786810d5a 0x15ac2af8439084e 0x19e40418063098e))) (q (q (w 0x3f41fb409f80ee 0xa4c40f40cb920a 0x27c420381db16fe 0x186208fc5730eaa) (w 0x17141b183450132 0x2174462811d1302 0x27c43cc811f1062 0x1d5c39486e70d8a)) (q (w 0x2662b987610eaa 0x20cc231822b154d 0x308a08fc3630336 0x231c40f81ab88c6) (w 0x2641b28407023e 0x6aa04cc56b04ee 0x24a44b28839080e 0x32c04c811f92be)))))))) (q (q (q (q (q (q (q (w 0x14b426a8077013e 0x13bc34086790c5a 0x1de041856b00c6 0xab459d81791c8d) (w 0x2c8c1818311044e 0xf2434086ad03ae 0x131c2af843907a2 0x19e42b58563036a)) (q (w 0x186c3338902813f 0x1a441ad83b1050e 0x1d5c52b87991f2e 0x241478485730eb6) (w 0x32bc487417991fe 0x14442248cb31466 0x6ae2b584631542 0x54c49185a10bd5))) (q (q (w 0x295c3aa825f036a 0x15c43ab87990eb6 0x24a20edc4ef0356 0x1d540ed895f02a6) (w 0x27c12281ab0ae2 0x13bc340852d036a 0x15ac2af83c90ac6 0x18c26386790106)) (q (w 0x1654181409f80ee 0x10e42b186ad03ae 0x19e4041856b0abe 0x27c03b8063098e) (w 0x5e40e3851082a7 0xf242b184ef0a5a 0x5e6263856b0abe 0x38fc01b82b70121)))) (q (q (q (w 0x1edc3ef84491966 0x5e40c38199032a 0x10fc21c8563104a 0x246263856b0abe) (w 0x5e64918e971065 0x27c420388651b39 0x72c29c41ab8ed6 0x71c23185a0838f)) (q (w 0x178c55381ab104e 0x295c3aa89f102f2 0x15cc3ab87990eb6 0x3de20bcc52d09de) (w 0x1c459d87c30556 0x5e60bc883100f6 0x295c3cc84831561 0x118c2b8875b0eae))) (q (q (w 0x5e412f81870766 0x24408f84ef0a5a 0x10fc03b809f02a6 0x15ac2b1855f0872) (w 0x1a0433c852d0106 0x1de03184c709de 0x28b4041c65b10fd 0x24634288af0afa)) (q (w 0x22bc288865b110d 0x1d544f885190226 0x13bc29684d50ae6 0x2444518407098e) (w 0x27e34286811152 0x5ec06b8123107d 0x6bc06d87b102fe 0x27c44c8187045a))))) (q (q (q (q (w 0x158c2af88a30792 0x228403184c70122 0x1a1433c8077113a 0x2cb43a483a28123) (w 0x1f5c2dc87fd064a 0x22942838c8d115e 0x3843288316813f 0x47e1fd85111702)) (q (w 0x47a091c2a31675 0x1ca443f83a30636 0x32a43b084971eb6 0x27c451819b0ae6) (w 0x2c8c18183fb050e 0x131c27786ad0a5a 0x101c03188a512e2 0x227434088a91142))) (q (q (w 0x207433c88b11132 0x27e342809100ee 0x1ff42a589fb1659 0x12f208fc8b11152) (w 0x15e459d8755050e 0x66c231875d1b1a 0x178c08f8e071146 0x24440e809f1156)) (q (w 0x13bc356852d1132 0x19e445888a500c6 0x1a0445488a1080e 0x18e3428077113a) (w 0x18c457802b0105 0x22d2031c68500ee 0x208c12880778326 0x5400880ed0056)))) (q (q (q (w 0x24632d883c8107 0x130c28387dd0106 0x1164513889b0abe 0xf1c0088015078a) (w 0x1a0434280630016 0x27aa031c52d0cf2 0x159a041cc8d036e 0x27e6bc8b870b56)) (q (w 0x101c11a81031e25 0x54e3dc895c823f 0x2cec6b981c1023e 0x1abc6b8860d11ca) (w 0x70475f411f8a5a 0x18344728b3b1ae6 0x47e08f86af1ae2 0x3bfa0bcce530d5d))) (q (q (w 0x399208fc063023e 0xd2c24a8407148e 0x47c4af89291196 0x39fc59d8eff0a5a) (w 0x398a08fc33d00c6 0x6dc0418589091a 0x39fc59d8eff023e 0x195c4a5411f80c6)) (q (w 0x27c041817b927a 0x20e0318b69023e 0x29a438f863f0519 0x31d204fc3691816) (w 0x1e8c38b874f0752 0x3b6447e8e7f1676 0x47e48288f31006 0x3ce4090c2350241)))))) (q (q (q (q (q (w 0x47c0bc81ab86c6 0x20c29680631af2 0xda40908178838f 0x47c0e388c50ffe) (w 0x14b403180831af2 0x71e03d81788243 0x35e408f8121104e 0x48629680630106)) (q (w 0x101c11a81031d5d 0x35e408f825f0207 0x48473f8b3b0a5a 0x2cec79e808300c6) (w 0x20c6bc811f1cfe 0x20e2090c52d00c6 0x14b408f8121038e 0x2da46bc808300c6))) (q (q (w 0x343459d411f80c6 0x27ac0e68e7f0243 0x175a0ebc8f9191a 0x1c43d941db8b3e) (w 0x8ae0318e7e844f 0x2cea116ca0d1731 0x20c0eb822b1efe 0x7c2041c11f00c6)) (q (w 0x1f7c3db8c89051e 0x233447b81b10366 0x18c357411f86c6 0x7c614981f083af) (w 0x10e421f808d0b1d 0x18c6b888e50abe 0xf2c2af4245850e 0x9140eb42518792)))) (q (q (q (w 0x18b4296811f03e2 0x20c47a85630c2e 0x2cec47988cd11ee 0x18ba08fc0631cfe) (w 0x61c51686af048a 0x18c73f8b3b023e 0x277208fc8b70106 0x3d5c3d742458362)) (q (w 0x3afc12fc493051e 0x6cc5af89bb092e 0x9442b1852d02ae 0x39fc59d811f0106) (w 0x2d5428a428d80c6 0x101c11a83eb0b92 0xa8e3b589f10e22 0xa8c49888e303e1))) (q (q (w 0x1c843cc86950b3a 0xd8c3168c0f0e3e 0x2cec516825e8557 0x185c1558287011a) (w 0x335a12fce7f1676 0x97c03987bb150a 0x157c24b8439087e 0x75c6b888e516be)) (q (w 0x9442b1852d051a 0x39fc59d811f0106 0xfc4498425f80c6 0x39940898486851b) (w 0x1dc2155c407046a 0x6b454287ed01ae 0x14b41558931051a 0x47c04185130ac6))))) (q (q (q (q (w 0xd8c0318e7f1676 0xa1c18040d784be 0x157c21c843f011a 0x2f2c51684c11112) (w 0x24840ea8339046a 0x97c0c380d71236 0x18c73f8b3b0106 0x6cc516888081af)) (q (w 0x2cec2b180730f66 0x20c03180d71cfe 0x6a43de40d7823e 0x214a08fc1bb0fca) (w 0xcf415f41bb835a 0x75a0eac8c9117a 0x174206bc0d70c12 0x97e73f8b3b0056))) (q (q (w 0x10fc12f82bd0119 0xbc4472855f0872 0x18c06b81b51712 0x3b5206bc0830ac6) (w 0x158c78681b3145a 0x18c73f8b3b0106 0x8ac59d40d781ae 0x240a0dac0d71a16)) (q (w 0x2b12115c8f517d6 0x157c1e88439087a 0x94403182f111ca 0x15bc2e2425f8106) (w 0x1b1404d428d823a 0x145438f87511816 0xa8c331828b0512 0x20bc0f88407046a)))) (q (q (q (w 0x20ac41088251062 0x2cec24b828d1052 0x14b412f860d16be 0x94430b80630c5a) (w 0x26e1b1808301ae 0x189c0f8c60d1d59 0x157c21c843d07ce 0x209c47982f111ca)) (q (w 0x20c06b80630136 0x19a4173409b836a 0xabc31385e10d22 0x116c22e845f0c1a) (w 0x1ec2ba85731676 0x36744f887550f2e 0x22f440f88c5023a 0x22fc45d88b71166))) (q (q (w 0x35c316852d0136 0x399204dc1b50106 0x198408e8407046a 0x75c3068b3b1c62) (w 0x26c07e852d06c6 0x23220dac08301ae 0x6d40ebc8c30cae 0x6d410c891a836b)) (q (w 0x26e06b80830136 0x1c7c39087110459 0x18c5b4809a836b 0x86621c88568137) (w 0x8b608e8c690b89 0x26c212fc0d71c61 0x72c25742898056 0x1c459d87bd0c1a))))))) (q (q (q (q (q (q (w 0x4820e5c8f500f6 0x2212090c2bd055a 0x183459d86630042 0x8647d81210432) (w 0x862090c2ad1d59 0x72c010812103e2 0x23942af84390ac6 0x20c031825f05e2)) (q (w 0x25f2010c09b01ae 0x28c2090c439087a 0x157c0b088e51bb2 0xab44e7821915ea) (w 0x18242b180431676 0x8404d8b851362 0x71a010c0630106 0x35c41c890500c6))) (q (q (w 0x16bc4dd40218042 0x3a1c07684eb1af2 0x317434a404381da 0xd8c0eb40838686) (w 0x27c436287970106 0x38c408e85c50ea2 0x125c25389b10086 0x14b417888e51706)) (q (w 0x302a041c33d00c6 0x20c488409b864a 0x61c51688848107 0x32c481822b0cb6) (w 0x16c2065c3630c5a 0x35e5148d11063a 0x3b44dd81570305 0xd8c29680d70397)))) (q (q (q (w 0x178c2318b7081af 0x7c64188833106e 0x66c5f587571e21 0x10ec04c81f1082a) (w 0x13541b180cb01ae 0x14b403185630c5a 0x28b40c381d48197 0x35c5b8809881af)) (q (w 0x231444084630bc6 0x22dc45e88c71192 0x18b429684d50196 0x295c3368bb88133) (w 0x249c49082770f3a 0x246c47989230416 0x8429680830132 0x12242c440838512))) (q (q (w 0x2f0c3358c0a8133 0x1d446dc8729031a 0x125c2538c750086 0x2d7c4d8880d1186) (w 0x195c19e852d1af2 0x3845a789808197 0x145c24b84e9018a 0x1e843cb86e713e2)) (q (w 0x216446f893b0bce 0x4740da88c3023a 0x323402183e51b72 0x14b44d8893d0f16) (w 0x195c0658951067a 0x230a065c02100c6 0x32e32b80cb06c6 0x17a410b80f7064d))))) (q (q (q (q (w 0x302c0a88c0f05ca 0x1e5c0c689e505b2 0x27c441b86e70db6 0x6d463a80430ea2) (w 0x46c24b84a705fe 0x35e440a8b5f1362 0x258c031833d0a5a 0x32c46483630042)) (q (w 0x1c5c361898081af 0xb143f983430326 0x13a431c80c501c2 0x85c15440f7823a) (w 0x7566058c0f1302 0x5940b182a104e5 0x37141ee8ded15b6 0xe407c8c190212))) (q (q (w 0x64c3e487f301c2 0xb840ea8187032e 0x1b9c3628343058a 0x17141168751045e) (w 0x18b431f80f7092e 0xbfc4a58c8d1292 0xd8c08e81b50f16 0x18445b140f78a5a)) (q (w 0x100424b85db0c72 0x146428b822f058a 0x1b144f883450686 0x3dc34a87a10f2e) (w 0xd8c29685e10bd2 0x1fca07bc11d0aa6 0x31407089810326 0x27c428b849709d2)))) (q (q (q (w 0x1a5c3d087970dce 0x10c41b811d01ee 0xd8c06b89b10f16 0x14b406589631192) (w 0x20c010833d00c6 0x61c51683088087 0x26c432b892f057e 0x1d5c6c64083867a)) (q (w 0x72c41b84150336 0x240c4b188c91362 0x10c2b18083126e 0x8601080630a5a) (w 0x10e102859f1b9d 0x3e42010c2890041 0x23d441287df032a 0x8601089108107))) (q (q (w 0x32e55389fb1b39 0x18da06bc9f71d21 0x1d442c686c502ea 0x4742038d9d0eda) (w 0x66c5b38b7e81ef 0x5966b38b3a81f3 0x2312010c0210ed1 0x2cec0c181ab0206)) (q (w 0x2b14178860d074a 0x27a081c50512fa 0x2044192819f0236 0x27e46389630fde) (w 0x27440bac0ed1361 0x2d1c0c141ab867a 0x26c3f641ab8356 0x73a04dc25b12ba)))))) (q (q (q (q (q (w 0x2c7459d41cf831a 0x26c0e78c0f0522 0x397406581b51c62 0x27c0eb83630356) (w 0x3bfc48885070206 0x14b42b383d1087a 0x15f42bd84c700c6 0x5ec703409b8042)) (q (w 0xa24010809b013f 0x10540cd8b428137 0x32e4648937106e 0x1442081c24f0bb5) (w 0x11a20d5c4c7048a 0x6ac06581f30716 0x18c48884ef0a5a 0x26c01082510ac6))) (q (q (w 0x101c2e140218512 0x8601087688137 0x32e0cd8b3116fd 0x144c27480ed05ad) (w 0x1f0414781ee8357 0x195c6b741b592aa 0xcf459d81b503ab 0x6d60eb89b105fe)) (q (w 0xd840f7c6571029 0xcf412581f19492 0x111c3d942059362 0x244428b874f040a) (w 0x1fe41eb81850226 0x26c40da80ed09d6 0x3bfc17881ab092e 0xcf431681870382)))) (q (q (q (w 0x16240ba89c68357 0x2f6a0d5c1ab02eb 0x14b40d589d907da 0x156450289ff0aaa) (w 0x6ae0108063067a 0x6d672e8d9d1e71 0x71e77f81c71c61 0x812105c3611269)) (q (w 0x17d410cc74f018a 0x864726422b8a2e 0x75c0a989111b3a 0x86677f8e311c86) (w 0x8640c380990299 0x8b62448b568133 0x22dc41281970f6d 0x96e07089b0848b))) (q (q (w 0x8640c38589138e 0x27fc29681ab0132 0x18c19e8559140a 0xf744d440998042) (w 0x3b7c03385b08357 0x3b7a033c9f11e8e 0x8665148881034e 0x3b40a58efb09d5)) (q (w 0xf2412fc9b11376 0x144c1788bdd0ac2 0x72c4d84273867a 0x264010827304ef) (w 0x46c1b08e6484e7 0x24c44048e49046a 0xa362cb83a68517 0x22f4404818d1051))))) (q (q (q (q (w 0x9cc0e3428f8102 0x25b44a841c780c6 0xf5c4b78657125e 0x3143a684eb0e7a) (w 0x4742038e4d1b3a 0x14b477f8e3102a6 0x75c0cd8b848547 0x26415182a99c62)) (q (w 0x26648881c704e6 0x1d3c3e780e10495 0x287c1b08d9d1912 0x1fdc40f88371062) (w 0x35408441c79cba 0x66c0eb42738172 0x3142fa42a39c62 0x812155c49709d6))) (q (q (w 0x7bc38542059752 0x13a424b82050236 0x14b44d881d701da 0x2cc20184b683df) (w 0x1b5c28b851902a2 0xe7c38f872113e2 0x203452487eb064a 0x81619e86571276)) (q (w 0x1b5c0a880b3096d 0xb6458886df0806 0x8ac24b84e9018a 0x25243f9881506c2) (w 0x2ce31684d5040a 0x2ca0f8c33d03e1 0x13a45af80e107ca 0x75c77f822b092e)))) (q (q (q (w 0x7bc72e89b11c62 0x15645c240b38a5a 0x2444059802103df 0x8161e48c448167) (w 0xcf412fc51304bd 0xab6059856b040a 0x39740eb822b1c61 0x2d7c24b82ad1222)) (q (w 0x2cc2b5852d040a 0xaaa156c2770457 0x17bc3048bf117b2 0xabe07786e88557) (w 0x11c01d82ab124d 0x38c40bd8bcd055e 0x14b411582ad1362 0x26605980990042))) (q (q (w 0xcf45c28a0513fd 0x5d60c381748167 0x271c0ba825b0299 0xf3410285891b0a) (w 0x8403180b30796 0x840f78099030e 0x204102825e8167 0x2cc2b5833d0132)) (q (w 0x26405982a304ee 0x47c10f88bc8103 0x2ce6d88b3a8133 0x2064d8802b0101) (w 0x22f20a6c50513fd 0x3c6c45b41758516 0x15cc0338754843f 0x32a2033c2191426))))))))) (q (q (q (q (q (q (q (q (w 0x101c24b8183030e 0x8660a989d11dfe 0x1464423804b01f5 0xed44f881b5054a) (w 0x39742b98b330eaa 0xbfc0708219051e 0x18b4296817500ce 0x131c102851109de)) (q (w 0x28140a68e7f1676 0x135403180210102 0x8140904175867a 0x4840ba89108243) (w 0x18c502814d0ac2 0x8404084c7067a 0x5d601081ef0243 0x209407d804b0195))) (q (q (w 0x13544668847116e 0x26240ff8f7f0c5a 0x2cec2ae84ef0a5a 0x39fc4d881cb05fe) (w 0x250407b882c8097 0x72c02585a511f2 0x5d473f8b3b1362 0x20401080630a5a)) (q (w 0x76c4eb404b8242 0x12c48840cb8c12 0x18c090855d0196 0x532025c0810042) (w 0x2045c280cb940a 0x3de031833d0042 0xd842b989e10495 0x22dc76c8803043e)))) (q (q (q (w 0x54c5e389d08243 0x2a842b8875513e2 0x5d607084ef166a 0x367403a885d01f5) (w 0x71c3aa83b513e2 0xa3c72e85731666 0xcf431684d502ea 0x19c070812105fe)) (q (w 0x12c29680f709de 0x32c26382050a22 0x204031833d0042 0x176c11f884480cf) (w 0x1844699832b10e6 0x187c337881481ef 0x2cec14889e7073a 0x1d6c3948a5701ee))) (q (q (w 0x11c23185710ec2 0x75c57d8eff03e2 0x14b40338b851362 0x814288804b09de) (w 0x1584219843d07a2 0x18c19e80210196 0x1f2033c081098e 0x222407083170426)) (q (w 0x1ca41cf831b063e 0x15cc14887611676 0x248c0d3836110ea 0x249c45d891b100e) (w 0x32c102851100ce 0x8419e80630a5a 0x12c04084c709de 0x1f601081ef00cf))))) (q (q (q (q (w 0x38c2065c17b1311 0x125c4f885c50396 0x3bc2b88ab90eaa 0x2bec77f804708c6) (w 0x14b428883cd1362 0x1f406584c709de 0x15742ac804b0102 0xa24488802100ce)) (q (w 0x27dc1b083428043 0x18841d786df116a 0x15f4062830b0fba 0x1a8422c8a270a0e) (w 0xf1c2b385610ebe 0x540058011078a 0x17b4411811d058a 0x2e02025c8d509aa))) (q (q (w 0x18d40258d9f0ab2 0xee41e385a70c7a 0x841df83c3077a 0x2d8a010c063067a) (w 0x26c4025ca7705a2 0xbc4562860d00cf 0x10f421c83d100fb 0x846bc85670852)) (q (w 0x10a2040cd790b56 0x159c1e8843d00fa 0x8404084c70af6 0x26a03ec5631af2) (w 0x125c3b58b830b1a 0xdb42a586c70f2e 0x22c43fe88991156 0x1fda040c89d1152)))) (q (q (q (w 0x6240e787cf033e 0x2ca4118804a8137 0x1f404082f11362 0x1f629680630042) (w 0x1f4040c4c11719 0x10a203ec5631af2 0xd0462840f78042 0x26c407680fb95ce)) (q (w 0x1d4406282968243 0x44c773851718a2 0x2ca402585d515da 0x92429681211362) (w 0x61c2b3843d0866 0x2d7c24b85630afa 0x1f404080f70afa 0x26c2090cd790ac6))) (q (q (w 0x4846b94175945a 0x6266bc85630102 0x2bb45a38ee715b5 0x12c5b185d50c72) (w 0x6244d88b2905a2 0x10cc07b824902ea 0x18c0408567087a 0x4846bc856300fa)) (q (w 0x744d8407d9222 0x1ec509401d80fa 0x27bc49a407d943e 0x4865f98c648103) (w 0x30c4029812b03d1 0x49c53141759bfa 0x6d628385888313 0x1f4a0e3c12b03d9)))))) (q (q (q (q (q (w 0x7a41a941cb950a 0x2fcc09089b50256 0x71e09781c68243 0x73e465893512c9) (w 0x76e097812b1091 0x26c2040c081154d 0x18c21481210342 0x486010801d05e2)) (q (w 0xbc43c88a771361 0x7bc090806683df 0x8417888e50852 0x49c63c406780c6) (w 0x7be12381e88243 0x92210ccb1d00cd 0x9ba10fc43d0866 0x32343c582af038e))) (q (q (w 0xb44021804b1c0e 0x7403185531362 0x2d7a021c21901ee 0x373a0e3c4c1098e) (w 0xd541ac83790baa 0x8441958e0c8457 0xdd407d8ae70a22 0x17e42ed824d017e)) (q (w 0x17540ae8dfc817f 0x10f421980bf0456 0x740e3855f0096 0xb44031806704a2) (w 0x13042668a10803b 0x26c4015801c8097 0x7607b82190086 0x10e24481c10b11)))) (q (q (q (w 0x19e3fb81a30f51 0x2fe40881a71265 0x30c46fe82af05c5 0x16943c889ff029a) (w 0xbc40aec44114ee 0x3dc4d8801d00c6 0x8c6a78ad0838f 0x14c1978253028a)) (q (w 0x29dc3c88c311bfa 0x2ca473f8d710882 0x1f7c20280828433 0x20e45b890311fe) (w 0x8ae61880531bf9 0x29dc6b387910192 0xb4426a82f10c2a 0x3dc0e382191652))) (q (q (w 0x3332064c0631362 0x1c0ef84a701a6 0x26c403181c70192 0x94c0d58ad08193) (w 0x8ac6b3802307aa 0xe040ba8dfd1436 0xb4402580c90aba 0x26c400e806301ee)) (q (w 0x5dc4bc89348193 0x22dc41288ff01a7 0x2cec04d8f7f038f 0x44c53280c501c2) (w 0x2bb415780fb06b6 0x17544ff814d1bfa 0x5745ea8b1d0b3e 0x32400e8c1f00c6))))) (q (q (q (q (w 0x14420a6c9b101ee 0x3b407d83151a6e 0x11c689415d85a2 0x144404180fb01de) (w 0x3142041c15d1676 0xcac6fd83310012 0x574147808301c2 0x8142b083d1043e)) (q (w 0x12c168852d029a 0x32400e8c1f1dfa 0x342a025c9b101ee 0x2b9c552801f010e) (w 0x56c07780231676 0x30c40ba812702ae 0x307c02583811b62 0x32407b8efd00c6))) (q (q (w 0x76144801d1362 0x4400a8b0f0121 0x23b41df83bd0016 0x76010801d1136) (w 0x7a200fc1d300cd 0x8618c8d6701ce 0x29d2025c1bf106d 0x18e18c831b058a)) (q (w 0x189a033c3bf03b1 0x1eca041c5f31d32 0x281c55140918322 0x5dc4c08e5e8193) (w 0x3ee02e816881ef 0x53627b84fb0e69 0x233a0abc1c11459 0x135c39f415b81ce)))) (q (q (q (w 0x3bc63d415d8962 0x1174298857482eb 0x1c42f8ccc837f 0x7666128a5a83a7) (w 0x4460b489710221 0x5a609c86891909 0x10e2c280431919 0x38820efca1d1669)) (q (w 0x4f46a242058a42 0xb3c05183588433 0xe5c0b08528843f 0xb44178832d1cfa) (w 0x2b0a118c6851862 0x183c402423f8382 0x210a124c45708a6 0x146a128c0eb01ca))) (q (q (w 0xb2402c425b8e96 0x161a02cc41915ae 0x161212fc1c11b0a 0x234a137c559039a) (w 0x3dc450427788b2 0xdfc68340f785b2 0xe7c0c688028517 0x23a214bc35b06fa)) (q (w 0x30c2151c8d30cbe 0xc461042a58d0a 0xab629985728557 0x8b2060c4cf0181) (w 0x3a344ff822d8a1a 0xd5442d8352855f 0x18f41a38e2c856b 0x12aa15cc68506aa))))))) (q (q (q (q (q (q (w 0xaf6260851f0156 0x18246b88f4d0569 0xafe16682010d0a 0x1cda166cad50b09) (w 0xfbc62742cf9592 0x149a16bc45508ae 0x53a16cc5231b2e 0x215205ac0b50966)) (q (w 0x3bc3a9414f831a 0x7d416042e181ce 0x3d9445e42c183ee 0x9e6148827885c7) (w 0x1dfa172c35d188d 0x11e45458547187a 0xba62188be485cf 0x364a180c0a31881))) (q (q (w 0x1c1c2474303838a 0xc261268d28860b 0xb8a019c0330111 0x7fc3f288290326) (w 0x155433f828a83ff 0xb8e27989328517 0x20a2102c24d0409 0x345445e424d8dee)) (q (w 0x140a086248623 0x8745398e3a863b 0x15c1188180863f 0xc8e0028a0e8463) (w 0x184c55f808515ad 0xcb62708d08810b 0xcbe594860b1dfd 0x9e013802515cd)))) (q (q (q (w 0xce610f82610601 0x98418f8e0d1441 0x874168868515da 0xef458742f585ea) (w 0xc0418fc1e903da 0x2c3a180c6851bfa 0x87c05383391cb6 0xa9210fc00d0d0a)) (q (w 0xb4418a831905ea 0xd1c3bb8c5085eb 0x1a14003821f05ea 0x23c40828c76843f) (w 0x21c06380cf0fbe 0x2094685818d02ee 0x12437d813d0d6e 0x3a7413c823911e6))) (q (q (w 0x241440186dd1316 0x9b4133871f0e42 0xe7412b8efd06fa 0x34f4148835b1c1a) (w 0x211c47f88b71bfa 0x16fc67485d5119a 0x20644e480050032 0x1ddc59d8ad905e2)) (q (w 0x1a1419e802b077e 0xc6c1048b29065e 0xb4418c8315043a 0x68200cc2f50226) (w 0xbe42d2800906fe 0xc5410e86850c6e 0x682024c2d10632 0x33e58782bd1946))))) (q (q (q (q (w 0x353c651855d1dcd 0x128c19d8dcf1352 0x1246fe8373019e 0xc6410e82f5004e) (w 0x18dc17c85a5161e 0x12616883150d0a 0x3142067cbc31049 0x12600c802b0092)) (q (w 0x4e447980cf1209 0x76c774880306fe 0x5246fe81e71c26 0x9d413d82130c26) (w 0x18fc2d282f90092 0x2c3c31b83bd092e 0xc5417a821d0032 0xb44342802b0632))) (q (q (w 0x8a00ccb29043e 0x23cc14b8ee90636 0x1b7c36e8e9d0e3e 0x2414412818d02ee) (w 0x44c1ad88b71006 0xdfc168837d1d4e 0x126342802b0402 0x183c1788af316c9)) (q (w 0x7ec06280490c26 0x3b8a024c37f05a2 0x4e409e80e901da 0xdfc1be8ea70092) (w 0xb44342802b0402 0x34e410a4049843e 0x7f417e8c4b00ce 0xb440b4823080cf)))) (q (q (q (w 0x33e576831f15da 0x33c09c813d1dc5 0xac07480ed00ce 0x12410f82d10d0a) (w 0x23a067cb290032 0x3fc0808017133e 0x2cec1608ec500de 0x2c3c4cb8613077a)) (q (w 0xedc39881ed1092 0x3cc16886850056 0xabc47a408f843e 0x209403780470f6e) (w 0x1ddc1788b3b19d2 0x5041cb8e7d0b3e 0x3cc0478011025e 0x64024821f0056))) (q (q (w 0x2ca403380cf065e 0x71a047c68505a2 0x1ddc1788b3b19d2 0x267c23b8a9481ff) (w 0x177459d861508a6 0x169434f80470712 0x3fc587863709c6 0x1541cb809b0162)) (q (w 0x3140158011025e 0x33c197804906b6 0x1a141688b2900ce 0x23c070834d0226) (w 0x34c59d40ff8032 0x21243e986130326 0x3fc42187530e62 0xac089808f01c2)))))) (q (q (q (q (q (w 0x314594821f065e 0x23e067835b0032 0x267c23b80471529 0x34e07984e308a6) (w 0xcc473e87910639 0x169471d80d301c2 0x18545878637132e 0x2bac12382f11676)) (q (w 0x2bb418f80570022 0x64024821f011e 0x2ca403380cf065e 0x3b22024c68505a2) (w 0x3bc4ba40678c26 0x2ca2024c0190092 0x8ac18080ef00ce 0x19e00c80490d0a))) (q (q (w 0x17344cb82b91945 0x7ec15a8e5b1b9e 0x1a1411582d103fa 0x396c715408f9bfa) (w 0x19c0478ad10676 0xc0401180dd01de 0x64024822b1bfa 0xac34282d11652)) (q (w 0x3ca024c25d0033 0xa3a033c4a90946 0x62c3d9408f8442 0x7e00f87ff103e) (w 0x11aa067c5010985 0x1a1411540d38272 0x3fe30682be81e7 0x2c62080c6890611)))) (q (q (q (w 0xf3c55e41418d16 0x2c633c80b08293 0x31da0c5c23d1399 0x1c05641c788b2) (w 0x76e522844e815b 0x6aa0fec00514c9 0x182404141ab8792 0x16630980588107)) (q (w 0x2b1210ac60d008d 0x11645af422b8936 0x8e623e84508463 0x10a0f0c1e1046d) (w 0xf2c18240438366 0x8165fa8204846f 0x60c012832d1cf1 0x9623f84530382))) (q (q (w 0x74a0d5c3cd0355 0xf3c11b41d381ce 0x4060808204846f 0x81619a83330011) (w 0x383212bc4350849 0x2982136c37f06f6 0x2ec7994297933e 0x7140438171054e)) (q (w 0xad6218841e854f 0x37da15ccf2102d5 0x309c35142bd823a 0x61c0b6828e857f) (w 0xbf626486528583 0x2ba180c98904e5 0xdb4458430581aa 0xe32184ca470ffa))))) (q (q (q (q (w 0x1344272431d8c96 0x2eca196c4d504ee 0xd8c641432f8366 0x8ac28285828663) (w 0x4ec09b88428457 0x28c0f6863c826f 0x107427485271992 0x28e14d84a316b6)) (q (w 0x15cc2bb845f1cd9 0x78c00081e08667 0x1f3c19288368003 0xc6c18a8dfb01da) (w 0x3cc1298dfc83c3 0x295c3ba839c84a7 0xcd63d0879d0e52 0x8de6c2848d046d))) (q (q (w 0x15641378af1158d 0x2b2423f823684df 0x1b211bcb5d1b86 0x1e2c16984a705e2) (w 0x43c17b810880db 0x45c72e87fc85ef 0x2a4a08bce431142 0xce61e483cb0b22)) (q (w 0x1abc272844d07c1 0xce42c1825d16b6 0xafc100878d1382 0x9941a985fd1822) (w 0xce61bf867f0d52 0x2ae419684e10491 0x12b4145820304ba 0xdfc65c83570aa2)))) (q (q (q (w 0xce42a1867f04ca 0x11dc19682a28493 0x32e425682490af6 0x15441bf820304ca) (w 0x193c19c867f0a86 0xb7a101c37f0402 0x17dc12185930202 0x150c1bf828b0cfe)) (q (w 0x80432741018672 0x3ecc12e420186fe 0x185413e8e0b061e 0x32e425683530d5e) (w 0x80413582650aa2 0xce42a181010406 0x19fc2db867f06fe 0x3746a6410186fe))) (q (q (w 0x15642a18ad1028a 0x99418f86a90046 0x37f407982a5043e 0x19fc1bf81011652) (w 0x2abc00e40dd8056 0x5160038d628203 0x53e1b089d3029d 0x80624e850309d1)) (q (w 0x1f343f281a70fb1 0x80e0cf8808834f 0x2b52121cad70309 0x12fc0844249845a) (w 0x126221804884bb 0x9ae60589791301 0x972151c9471c61 0x1410d425d898a)))))))) (q (q (q (q (q (w 0xb7e0778ace8437 0xafe35382bf0721 0x39f405580a705e9 0x176a055c2d1161e) (w 0xb26307841b0592 0x38c4460818d1015 0x210c0c6875e85a3 0x8b611682cc831b)) (q (w 0x371a166cfb716b5 0x26c2187c9a113c6 0x1a04541431f85fe 0x20c016824e865b) (w 0x11cc340832d081a 0x8c62b68230805b 0x4a127c1250309 0x378a009c383070e))) (q (q (w 0xb2c73e4339836e 0xd061c08dfc867f 0x29211bc1cd046d 0x9f46a388450542) (w 0x9f617688371296 0x3a3415381870095 0xc458280870d52 0x8041ea802f0f92)) (q (w 0x9941318ad10356 0x9f453f825504c2 0x86c65089030d5a 0x359c18b8ae7058a) (w 0x23b4002821301de 0x2a22017c02b1296 0xd141d0822f1cee 0x1b7c36e89f70e3e)))) (q (q (q (w 0xcf401588c912ba 0x98e15e89268097 0x184c667809d1206 0xb1416e821703c6) (w 0xe841cf82331512 0x28ec38f83450686 0x1b7c36e804b13ee 0x232417f89671292)) (q (w 0xcf4015883705e2 0x128c131404b92ba 0x92c666874f092e 0x240c03d8b3b005e) (w 0x257401588371192 0x258c240810c813b 0x354443d89350546 0x23241d0828700a6))) (q (q (w 0xdac43d40538056 0x31c22a86b10ab6 0x2b243f9840f0642 0x5bc49b842b0a0e) (w 0x1c7c1d0839f00a6 0x23ac43383430e22 0x23244a5894911da 0x10400d802b106e)) (q (w 0xc52086c0c509d2 0x13a408682c500fe 0xcec18a407f818a 0xd141178a891536) (w 0xb6c649871f0e22 0x1c2406882c701ea 0xb1404b80030da2 0xbfc26a88eb10ce))))) (q (q (q (w 0x31419e802b1192 0x137474040038082 0x10ac200852d08a6 0x127449b851b0b8a) (w 0x249c03f816f092e 0x1d3c38f80530d3a 0xc1a187170e22 0x20dc4a588ed0ec6)) (q (w 0xe062801b0c5a 0x182c1a281c312c5 0xbc640887b1dee 0x31404e806d0006) (w 0x252c316804b02ee 0xac41b82f11192 0xe319895d067a 0x24dc48182370149))) (q (w 0x20543fc82150c26 0x23b41b1836112d2 0x6e01588c91296 0x128c51282211705) (w 0x47440a89270d06 0x20da020c113022a 0x104001802f0036 0x1c83705e2))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,18943649122957368540276134029824450600),(1,4929204954612256571821934950965280),(4,1026919682631073927),(7,1026919682631073931),(9,8412584596254762442899),(11,657604719695413264),(12,133603213631566),(14,1094496220117393614),(15,864778000343892001),(16,532372856547274895651708911754),(17,1094477526137757831),(18,1013423729169129617),(19,1094484123408851079),(21,1581239),(22,73451135930691976011661450),(25,7674750846158937096327),(26,65289410570967669760229511),(29,100614307520609),(30,941344690761965702),(33,68917073725751215067996305),(34,1008925627301560472),(35,131953677353057),(36,117661637238967),(44,8080610766818475344011),(47,15973605571),(49,3752698912905893307607043270770714),(51,73450324165839400142561414),(54,1094503366741385363),(59,878307482668359705),(62,113261912768559),(64,309519165923766780676683456544),(65,9224457533571548659885),(66,7637740264971633303691),(71,626465367804920604102992543777),(72,7084198277837396107289),(76,1008911879848984609),(77,864778000343957537),(79,8302030247998388715677),(80,968374535870193809),(81,619043470557192353144456798402),(85,75566829861467523177210039),(86,842273747310395539),(88,1139544310817661106),(89,16980467758),(90,703175635050066454381190127628),(91,532372856879338791031484235862),(95,8855446047466539458593),(96,995394484165582994),(100,9224358432388037197980),(101,977399330331181209),(102,14094090329),(103,1013429227600052344),(105,842260551895662620),(107,8458383848189244921429798760701983),(110,1139534413333717165),(121,1094478076094898315),(123,86446239720617418101612566),(124,240188176272882659873069162527),(125,66496823744058005491163275),(126,8265069192108837552161),(127,1094507216642728117),(128,8966113033551817031834),(129,5071191731706911683804820590133386),(131,55617266144289887205113992),(136,310372248648528833011484091986929035346056),(139,8043618172539943247899),(140,5111786262684194522481567974113414),(143,1008889889078911009),(144,968376734893449351),(145,132503030833198),(155,8080538682834816122944),(160,986391685037965471),(161,837756402579759239),(162,1094492920776671379),(163,981886983952629915),(164,9335147007963584798933),(166,123314123386405014953541657),(167,19647221536763092773609498),(169,1917034),(171,1013428125940572305),(173,972895731307700371),(174,34458075608697675058839570),(175,708167595791243854139286085654),(178,968374537145081902),(180,1058448728715944075),(183,981885334416572513),(186,972895730905047175),(188,16779190318),(189,229),(196,968376734893449369),(197,132502896615563),(198,58034195383254618657267743),(199,58035339139943329654644769),(208,9298253512116429840519),(210,539806843754135039706569719943),(211,8265006121922442043416),(213,118210990121095),(218,1013428127618302105),(220,626466575550026991478968123531),(221,67705232969259177191153689),(223,12986944727088460570656),(227,972895730300936330),(229,48060594291948071934803992),(231,792357796324581012256233742368),(232,73450656243292862095245459),(233,968387181864665235),(234,79171750060079),(235,1572928),(236,240186966941167111731060932625),(237,9224426000128558121099),(239,7932816108158230544408),(240,7932924208287813410846),(242,194621209362531),(243,873790146729820294),(244,873792345753075846),(245,873796743799586950),(246,124804368777350),(247,7158178969948368552070),(248,85766269542459),(249,15033376864),(250,873791246241448070),(251,873793445264703622),(252,873797843311214726),(254,968376736504078475),(255,1008911880251703329),(256,1094492921246458006),(257,8264843959344669401113),(258,8412584594056007590023),(259,1026919682631073959),(261,96718234826097406861639709),(262,118211795427475),(268,990912328102273183),(269,8634008573885799587975),(271,1094506113641406611),(272,1139531116342124698),(275,864770298594459679),(277,72846562344933715405889744),(278,564568668072133516712740069521),(280,972895731106586830),(283,8412728725738234290321),(284,72846451628440476129616079),(287,68009678276660909224493103),(289,8781587041618364645515),(290,7600923336367873310753),(292,68917073748282959448973457),(293,1059731987518848873676346228762),(294,9298167939323516395550),(295,87421711728779),(296,7932964730244871307328),(297,73450877464594764998754476),(298,1053944578930204810),(299,1067481769178652810),(301,1292583126337929242),(302,7859263322892843270280),(303,68917073743775511530954897),(308,67705712670180088998838368),(309,309512515282083774287235506198),(310,1139535512979595432),(311,5132056289260196125301374752891025),(312,132505044336838),(313,65289927079803932852248712),(315,14497112150),(316,11142342363015744405542),(319,75566239389998634444882090),(324,193),(325,1139534414541709485),(326,36574175444396339576037408),(327,1008911880251736097),(329,37783396411922195417620512),(331,589328375404613873343524905095),(333,1094495670428688586),(335,4929207434422893781021946627555522),(338,1094478076094898330),(340,123158188507169),(341,7674534665130150518817),(342,12987070831177367224352),(343,9335079445720152088721),(345,8301998717852187885720),(346,1053962173599563979),(348,5111711971772808855189187672096916),(350,104576031409769848825667615),(351,626473226745130338876258680988),(352,554663635604325655665584472097),(353,1277980),(356,9224435015573411848331),(358,76171551102257461477392519),(359,596756016009297069663049056450),(360,1031429878388588577),(362,73451135930684825226264710),(363,8781677121311386239183),(364,619036518643388704525888225426),(367,968389382498607239),(368,8855405529915917942896),(369,8855446079355061403737),(370,1012669107979486760398422941730),(371,626470506330030856275813327042),(372,923349534779777160),(373,128150416794022560659816468),(376,1917155),(377,134704335896755),(378,1094477526070411414),(379,7969808679346279465096),(381,70730204191756075540758662),(382,138554908549300),(384,4624921765511848427887129443590280),(385,65289410557456870878118033),(386,64987511238522682488291475),(387,15772377263),(388,1135009371148263485),(390,76171292595615206279823494),(391,279803768576604373966018437152),(392,8265006121920630620221),(398,9335178534809303949469),(399,55),(401,1071974372951154827),(403,36269877760486248263516184),(404,102816619511962),(405,1094492919233421465),(406,8966203116539547852970),(407,824246153520488583),(408,37782916774043986778521632),(409,8276094665860160089353458796740640),(410,115154648939325402485588016),(412,1013410532143898771),(415,619043470225141949867436187794),(416,9335146978823103660189),(419,1126033512673271955),(434,8634085138376321482785),(435,932341339932147846),(440,7158160953350030549130),(442,1022435325195247754),(443,8043645193034236928064),(450,8301994203254759858316),(455,58035339135439730027274273),(458,120407194779787),(469,132503433502889),(470,58034269170230913495998497),(480,1094498968963309715),(500,8966135550450710536373),(505,1085496716705276043),(506,1094495120404390089),(511,47153494035810483368894497),(516,842273747310395526),(517,68917073739274662092333259),(520,1058469622188753101),(528,139104395944111),(529,75566497788544600430035082),(532,1523770),(533,601707776166416069465973735574),(535,14765744282),(546,68917073721254765286047891),(556,14497276099),(563,309519165923708233881460408337),(567,19647258394225192691089440),(568,626471110756047178741516460226),(570,7453326872378002735243),(571,8412728724089973891266),(573,58639986625279972223303814),(579,14429708442),(584,76171219038350534145302728),(588,12470512451469814947858),(597,981902380739747986),(604,1139548160517415093),(613,601706869250690431258845610178),(620,702645114417717281),(627,7969961829224621981831),(632,113259362320431),(645,72846193360509894789431449),(658,8302021236950171861131),(670,16912449657),(671,68917073739262014017183889),(726,9297870667660967288857),(733,1179664),(741,8265109735504090431638),(758,107214665932886),(769,1080994218401956012),(793,242),(814,1008911881862365217),(826,1020099166546597742856454406176),(846,8966144560948835467414),(857,1071974372951539846),(858,14499438098204019736582),(859,14647012050793696149510),(863,15089887040847405711394),(865,3514655),(871,118477903405421912725274630),(876,3514653),(878,3383583),(887,3187043),(903,102815075917963),(904,3383611),(909,824246152782233734),(916,3547457),(920,711649014735487006),(921,80273610948710),(922,15052993570294320398402),(923,1085491220020134095),(926,3481935),(935,3514715),(943,702641815480746012),(945,80273610948728),(948,2064508),(957,37783101309053563100954672),(964,1139544311555612853),(965,1094493471136735379),(966,16443400371),(968,16443482301),(969,132506252337354),(970,1058466873409683663),(972,3416445),(982,1080969473349263407),(1000,810742502202245148),(1001,684627416971264024),(1005,1245208),(1020,16980533486),(1053,7932924192900087103622),(1054,819735405792378934),(1055,837749804301860922),(1057,864771402066083904),(1063,981864992377716826),(1065,1008886590141939808),(1073,579421832517504857890245132423),(1076,132505111486662),(1078,1135006073687965820),(1079,113813011087535),(1081,100616656593031),(1088,12886392896),(1116,117660630065216),(1138,1126033512673812693),(1155,12282224791),(1160,1785946),(1161,1130537113307701449),(1178,11806425149670160719904),(1193,1099011914909573335),(1197,98968060395688),(1206,12322934001327489499206),(1209,130855776895177),(1210,214),(1216,10551947470165694996502),(1218,129206509478033),(1219,1008925627771396248),(1221,3383599),(1227,1126033512673747122),(1229,619038936716429399463579328666),(1230,8781677119112228790479),(1231,8412670175645416308881),(1232,11806425149669892284448),(1233,8855419025868775497821),(1235,4361178634399294756335854894129287),(1237,1753209),(1238,1491065),(1240,182),(1241,1008911880251637793),(1242,8965991420966902775942),(1243,123705729663121),(1244,14630723674),(1245,118209782210714),(1250,109962371203209),(1253,8966104026349407748235),(1258,8154325639884241059904),(1262,118208238706841),(1264,3514721),(1270,29319845686869884500394006),(1272,3383643),(1275,3416379),(1276,1292566082363932698),(1278,1134987379708313724),(1285,137453719216323),(1288,1099011913835569335),(1291,76472970792326687528386754),(1292,14315123807345938333762),(1294,968361341193633816),(1299,14430003350),(1301,16778911919),(1302,118209782218911),(1307,986406526632845459),(1308,29319698112943136233275424),(1309,3416411),(1310,1071974922707345558),(1312,1085491218744606873),(1319,837756402579324955),(1320,12550856883),(1322,72544330835982463664701584),(1323,3481969),(1324,1135030266030686301),(1326,6494024117452704669832),(1327,623994626362167563072124059817),(1328,1071974922774503559),(1331,118761685803158),(1333,720663362091008147),(1334,65289669010057027776749704),(1336,76171219038350531997565096),(1339,1099011914909311159),(1341,8265127720761850642528),(1346,87421711687819),(1348,837765196256469035),(1362,8855301948225745174700),(1365,972895730905194646),(1366,1013428127551529110),(1367,1094495120404332698),(1369,68917073748282960992985282),(1370,7084252354570109820987),(1371,118211594215559),(1372,8412710711340798935190),(1376,120407194779795),(1380,8412728726839155589314),(1381,7084401006900703273116),(1384,105565532823704),(1385,1026942225236975816),(1386,8412728729038447247554),(1387,1071971074416271499),(1389,824256600021844102),(1394,120407261962379),(1395,1094477526070509718),(1396,123709555318944),(1397,8966176068551893532811),(1400,123709823721632),(1401,9298253512116429856951),(1403,123705729695889),(1404,9039899997201130422428),(1405,1966192),(1406,1094495120471548054),(1407,4612172457219889520669),(1408,87971601817739),(1409,118211594494102),(1412,79171682951199),(1414,1126020317460406426),(1415,1094498968359362743),(1418,1022417731398590602),(1422,16309379247),(1426,29319698112917294823981078),(1428,16309403835),(1433,29319845736440270149648410),(1436,102815075917981),(1437,1425454),(1444,16309403883),(1445,16309379279),(1446,16779141327),(1454,123708816728209),(1461,130307229155533),(1466,129206576603275),(1473,9298285046662287753426),(1474,1835104),(1476,16309428459),(1479,100616052662425),(1482,118208238706823),(1483,1441249191900184608),(1484,8458383848191200402402953375744026),(1486,981886983818403975),(1493,27808651527870649867649046),(1496,19647258430245742634549270),(1497,100616052662407),(1498,123709487833241),(1504,34155991687204313848217632),(1509,972895731106177177),(1518,1139544311555875029),(1519,972895730301067417),(1520,1139544311555596466),(1524,37783211944482009621430304),(1527,138554908508349),(1534,72846193360509896198996128),(1537,8412710713539151020189),(1541,11806479192865622130720),(1542,1094495670428213395),(1543,11806479192865622065184),(1546,10671538209),(1551,16980517099),(1557,1126030213669077197),(1571,123616834470152191827386402),(1573,103916131229862),(1580,1135039612953682121),(1596,118208171556999),(1600,8781677118012179792007),(1605,37781330205425513064038426),(1606,8412728729037172129949),(1615,309514329630133965006056054801),(1618,123705729720474),(1619,7084252339176946802713),(1621,6899902026121131114550),(1624,869287647553724561),(1631,968388282987135111),(1635,19647258443765338347929626),(1637,8781704123664878059675),(1638,968389382431228038),(1639,1094498968963571890),(1640,1094498968963571893),(1641,8781523973630522900614),(1642,13893132463),(1644,720663362091008139),(1646,118208238706835),(1647,968391031765778567),(1648,968376734960574611),(1650,1914088672081821738),(1658,1135026960918650973),(1664,58639691477383589835980938),(1666,564568668145920500156685615261),(1669,113260302041135),(1682,986391134678106271),(1689,824256600088977543),(1690,9298285046662287532210),(1693,7084391984856363483200),(1695,995415378779332754),(1699,101716571013289),(1701,8264857502583775559738),(1704,113811266068650),(1712,968361891486474387),(1714,7932924197847889428614),(1715,968374537145409671),(1720,16175194339),(1723,9335178504020361101482),(1730,8412728724089973784721),(1734,12987016787981905813536),(1740,8892393607402695819432),(1741,72846193360509896266252482),(1743,138555244306627),(1745,1013423729169260689),(1751,626471413208890032881357258924),(1761,68917073721255315042222240),(1763,12987016787981637378080),(1764,5132068671078256096845052765372572),(1766,9298167906338033598497),(1767,9298285046662287491250),(1774,71939498806625747118448812),(1777,824246703410618515),(1780,71938244428025984948822154),(1790,1094478076094898346),(1792,9335178533709792256157),(1794,9335178530961349107900),(1799,8412557571359201657000),(1802,981870489063325789),(1806,1012654900665982928595003260938),(1816,1294366),(1817,1139513522210095258),(1821,1026919682631098536),(1831,80273610948663),(1833,16175194158),(1834,100065357152390),(1843,8855139800492855271457),(1852,1013428677307007121),(1853,68917073725751215135105169),(1855,16779190447),(1857,12765583798204147130397),(1858,11584825526706189361181),(1862,8412728728487013326993),(1866,63145348290970494991996903881989120026),(1869,13577348638134156230704),(1870,8458383848191200402402401539301402),(1873,11677196305),(1874,117657408495663),(1875,623997344747949569275357003930),(1878,11677589535),(1881,113257751109663),(1884,864770297587687455),(1890,7158165463545855164550),(1895,792357796324418850233786949664),(1897,279803768724178326555694850080),(1904,7674768860558251925640),(1910,7674750846159474008204),(1912,66196547657538609962229900),(1913,5387097863744825712671),(1915,1053944579064004651),(1916,113261375586335),(1918,9335147005211651268781),(1919,1687630),(1920,37783396411922195417628704),(1921,7674566196924947456136),(1938,14362869824),(1945,1026919682966642856),(1952,79171682951215),(1953,8154384211972057038987),(1969,8855301930079440609313),(1971,711652310518341665),(1977,13824811039),(2000,71938761044935443884327032),(2009,7933045820878902190230)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2576109 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9bc1c280691b5d 0x15642c38b5d1b0a 0x290456a850a8037 0xc9427e81d8805f) (w 0x15142c24041835a 0xac69d89ba8097 0x1fe2a1852880a7 0x1d443138729172d)) (q (w 0x2bfc08d85190bc2 0x8c204ec3630a6e 0x1cdc2c18d9b093a 0x3461fa8ad4814b) (w 0x1c943498a571d35 0x1f4a086c3a1066a 0x1f845428b951ac2 0x2ecc6f181ca8387))) (q (q (w 0x1f5433281c28397 0x69c0c38f670396 0x47e08f87e50732 0x18ca0beca1d02f9) (w 0x35c31941a7999e 0x70e342863281af 0x18ca0e5c5430a4d 0x1fe431941d98c7a)) (q (w 0x6600c863283c7 0xcea10ac4431362 0x514319423181c2 0x8b400e8e8c828b) (w 0x14fa116c5071cf2 0x26c00f82d1030e 0x141c13b822c84c7 0xb440c3897509aa)))) (q (q (q (w 0x8b6147809b003e 0x5a132c11f0fb1 0x1e920d7c843035e 0x1f3a137c7a90326) (w 0x9be13781a9032e 0x9f608e83630685 0x18ca150c4a30c65 0xb2c31942a38d06)) (q (w 0xb1e3258632854f 0x18ca165c6370c65 0x18e431942d18c6a 0xcd631d863285b7) (w 0x18ca1a2c6810c65 0x19e4319434b936a 0xd5e24e863286ab 0x18ca1afc4a10c65))) (q (q (w 0xb4c319436b894e 0xdb6557863285a7 0x18ca1b7cb0f0c65 0x2ca431943739706) (w 0xe0e575863286f7 0x18ca1c2cae70c65 0x2f7431941498292 0xe264728632870f)) (q (w 0x18ca1c5c9970c65 0x1e2c319438d9712 0xe6e5a586328733 0x18ca1cec9130c65) (w 0x3344319439f981a 0xe9669a86328743 0x18ca1d3caf30c65 0x254c31943a99b9e))))) (q (q (q (q (w 0x8e0118632875f 0x18ca1d8ca770c65 0x2f8431943b39bfa 0xede6cf8632876b) (w 0x18ca1dccb490c65 0xfd431943bf9422 0xf1634e86328787 0x18ca1e3c7890c65)) (q (w 0xcac31943cd9732 0xf4631686328657 0x18ca1e9cb1d0c65 0x272c319429f853e) (w 0xf061e0863287b3 0x18ca058c0b10c65 0xb5431943e18996 0xf8e215863285ab))) (q (q (w 0x18ca0d0c1a10c65 0x744319430d861a 0xf961f4863283a3 0x18ca1a3c3470c65) (w 0xa6c319401d803a 0x3ce07986328537 0x18ca1f3cefd0c65 0x3fc31942a5854a)) (q (w 0xfa674e863281ff 0x18ca17ac2f50c65 0x19c319421f843e 0x9e013863280cf) (w 0x18ca051c0a30c65 0xc7431941018202 0x94e1298632863b 0x18ca036c06d0c65)))) (q (q (q (w 0xd04319432d865a 0xcfe19f86328683 0x18ca001c0030c65 0x80431943eb95fa) (w 0xb3616686328403 0x18ca1f7c4710c65 0x2ac319402d805a 0x29605286328157)) (q (w 0x18ca068c0d10c65 0x924746422d845a 0xfc610989b08493 0x144426e83fd0051) (w 0xe144d840298b96 0x297a1f8c3f101d6 0x393c65543f583f6 0x4e41f881351aca))) (q (q (w 0xfde6b2883c87e3 0x3a521f8c3f1090d 0xda608d853706d2 0xaf21fdcbb50fb5) (w 0x6b408f43fd892e 0x9a65ca8268823f 0x112201c4631471 0x4a465240458792)) (q (w 0x225432b888e880b 0x2a605482da882b 0x266a133c2670725 0x39ea1c9c1290546) (w 0x6dc1c9441f839a 0x109668285848727 0x1612215c5450039 0x67c3ee442d8a0e)))))) (q (q (q (q (q (w 0x3542218c8b51002 0x46c493423d847a 0xeb446c411b902a 0xc02219c00b0022) (w 0x2e544214301802a 0x80a21acd61150a 0x329c45e4203835a 0x23a101c2650406)) (q (w 0xffc421408f8396 0xffe67a89368397 0x10ee1848ab51195 0xea21ec5071795) (w 0x734025443f8436 0xeb61d688528097 0x267a220c99f08a5 0xef4229844786ae))) (q (q (w 0xc943e4444982f6 0x57a226c06f0f4a 0x1c7c00c80670dba 0x110c137844d0746) (w 0x137c0ba8e31018a 0x3ae401587ad01c2 0x1124138886f1676 0x3ae2138ce310056)) (q (w 0x47412d44498056 0x1eec3d8815f04b7 0x9bc037815f8032 0x2cec77984190892) (w 0x100424b84430c26 0x5c20c815e8893 0x125c03784010886 0x9bc04887da82bf)))) (q (q (q (w 0x9c4015815f0123 0x38c426f817501c2 0x26020afc0c5014e 0x24424b842904b6) (w 0x106448880190056 0x5d422483bd19a6 0x57c59d80a709be 0x38c4138840101c2)) (q (w 0x115a048c443018a 0x96e1de815f888e 0x2604427444782f6 0x6403386dd107e) (w 0x2cec17089a10e3e 0x64c22386130c16 0x31422188430fa6 0x5d4718802b014e))) (q (q (w 0xc6c04880e109be 0xcec25c83a480cf 0x180c552808b0452 0x16240ff42e195a2) (w 0xbc41704447830e 0x1ab4309860b0896 0x14420d840f0056 0xc2c07083bd02be)) (q (w 0x5ec13880670122 0x5ec12d809080cf 0x96e0b78b8482bf 0x2bec214820b100d) (w 0x1b745d589d50e3e 0x159c07b81170d1a 0x96c2c1841f0a5a 0xef400c835702de))))) (q (q (q (q (w 0x2cec0ba802b092e 0x112c223817b0886 0x1540af86130c16 0xac062840f0832) (w 0x9c407084df1c62 0x5d40338ec50122 0x25d405383bd09be 0x19e0bd844080ab)) (q (w 0x15602a84e312e9 0x2262048c1c501f5 0x26c2053c43b0612 0x3bb41ea405580aa) (w 0x267c033840f00a2 0x241c4d8405182f6 0xbc419a405580aa 0x3d0c0b64067868a))) (q (q (w 0x5ec11b406580ca 0x3de0bd83d481c3 0x2b2207dc17b08ed 0x5ec007411782f6) (w 0x260bd8008801f 0x300a0afc17b17f9 0x5ec64041c582f6 0x8de0bd8a168417)) (q (w 0x361212dc17b1339 0x5ec569427182f6 0xc260bd8e0e85c3 0xf12185c17b1571) (w 0x5ec71d433582f6 0xa7e0bd829e877b 0x11121e2c17b07c5 0x5ec0e843d582f6)))) (q (q (q (w 0xf8e0bd840a83a3 0x323211cc17b0471 0x5ec088440b82f6 0x10e0bd80428223) (w 0xb5a12fc17b04bd 0x5ec6e142d782f6 0xabe0bd82ae8877 0x267a220c17b1e65)) (q (w 0x5ec173444582f6 0xa5e0bd829685cf 0x81a224c17b1bb9 0x5ec102420782f6) (w 0x4e0bd8012840b 0x6a017c17b005d 0x5ec1f7401b82f6 0x9260bd824887df))) (q (q (w 0x342052c17b0149 0x5ec0dc40d182f6 0x107e0bd841e8373 0x10921c9c17b0725) (w 0x5ec167442582f6 0xc060bd8300859f 0x29c20bdc17b1565 0x19c16d43f587ea)) (q (w 0x237c32b88ea80cf 0x9fe13f83a68897 0x3872226c3611d09 0x342a227c44b018e) (w 0xe1404383750092 0x84411182291676 0x8c004827f074e 0x4ac18640238386))))))) (q (q (q (q (q (q (w 0xde41be8023025e 0xecc1a0815502b2 0x512011c127025e 0x1261b584ed07b6) (w 0x9ba0aac41706d9 0x5660ff809b01c2 0x9fe305848114c1 0x207a1a0c9f902ed)) (q (w 0x9bc3ec87b30322 0x208c03b87dc84df 0xe9e00a843280ef 0x64449c80e10f95) (w 0x23bc41c85ad032a 0x28c20881168323 0xc246bb40a38542 0x8a408541958012))) (q (q (w 0x2e428381c904e6 0x8a613a8ada8393 0x1260248417046d 0x15ca184c0d50615) (w 0x1b2208c9a31cce 0xb8c20844338736 0xed419d42e39266 0x104610f837a876b)) (q (w 0x10ee21d85550b0d 0x113e0bb8075089d 0x1ada228c36b0609 0x112c50c44538896) (w 0x1186225873488af 0x532234c44b0d69 0x112c199414d8896 0x8e01183288667)))) (q (q (q (w 0x3d8c0cd81891065 0x2fe49988c7017e 0x2aa08fc56b023d 0x63c1c740ab8386) (w 0xe3e00e8d3e831f 0x269a0cac67f0329 0xac23d444b87e2 0x23e33e808e88d7)) (q (w 0x4ec1ca80550a55 0xa844ba43958832 0x10641b6897488e3 0x441f0897488ef) (w 0x2e121e5c3cb0792 0x182c1e583e1808e 0xf2e20c800512e6 0x22ac45880811151))) (q (q (w 0x1a540e740819132 0xd0c388871f0f2e 0x76431f82c50102 0xbc43058b3b05a2) (w 0x10e41648ad700b2 0x8b402681131856 0xe5400682d90a5a 0xf2c11b80a70546)) (q (w 0xac00884710832 0x11dc09884430032 0xe245a682f0809b 0xb641e5804d01ee) (w 0x11dc238800d0262 0xa8c1ca84430032 0x149a026c9b10022 0xba202cc2a30542))))) (q (q (q (q (w 0x1f2c14d89fd0062 0x37340cc81c5025a 0x2c0c06585071272 0x23bc150833507d6) (w 0x6443fa8839030e 0x21b410281068103 0x1ac04382b70562 0x66c3e588cb0062)) (q (w 0x61c49c8dcd0332 0x141c57440a79072 0x27f40d580f7014e 0x1fd4100818711de) (w 0x32c400940a78322 0xdca009c0b902e2 0x261416b82f10d5a 0x1ac009801d0872))) (q (q (w 0x6640cd87cb1196 0x3dc28389391b9a 0x29c1b58b0309d2 0x80441c818711de) (w 0x4e04081910fea 0xb2040c6130415 0xb623985f10592 0x2cea017c1bd005d)) (q (w 0x10cc0a240a787a6 0x3bc10540e381c6 0x20e40cd88ca820f 0x116428380f082e3) (w 0x195c47640f1944e 0x66639981e90323 0x3220c8c1910e65 0x662064ca0b0a9e)))) (q (q (q (w 0x860108d67002a 0x260403c84690d9d 0xc417b419980ea 0x35c41d4419b81be) (w 0xbb416d41ab8d5a 0x358413441bd85f2 0xcf46a58180839f 0x67416141e9972a)) (q (w 0x1c3a0cec7db0b76 0x540784205830e 0x142406f803481e3 0xa8461580ca806b) (w 0xdac054420b87d6 0x3ae0758c148153 0x29b211bc2f106e5 0x1a407b800907ba))) (q (q (w 0x26ca034c00b00d6 0xa240c382ab0b12 0xcc205406b81d6 0x1ac0ff826f0b16) (w 0x3ac0058289030e 0x3ac14484468067 0x102c0b1803480d7 0x1a201ac00b0b16)) (q (w 0x66c0878109017a 0x37c01a89b30062 0xa240c3803300d6 0x1624147403381d6) (w 0x3ac14481870066 0x26cc0188ee08067 0x61c28380cb051e 0xcc075800b0512)))))) (q (q (q (q (q (w 0xd6070826e8067 0xcc0ff80698136 0xce075800b0512 0x7c283840b0b09) (w 0xa240c3826f1366 0xcc1fc80eb0016 0x43e070809a80d7 0xa24035803103fe)) (q (w 0x1a2018c0eb0016 0x1ae075800b0512 0xa0c14282230881 0x102c1c784e682c7) (w 0x2f407d85850a8a 0x424019800b000e 0x61c035850701be 0x3042c240338062))) (q (q (w 0x141c17b81090066 0x1c0c3806b01be 0xa2415440318062 0xc607580310067) (w 0xeb402681310201 0xa6c144828f0062 0x714065830280d7 0x1ac00a80d50172)) (q (w 0xa3c0ff829b0a9a 0x4a035c2891366 0x354252812d011e 0xa2414781ff001a) (w 0x23e0b889388027 0xeb42a7813100b1 0xa3c0188013011e 0x2ec13340138512)))) (q (q (q (w 0x24602e809102da 0xfb4048851d09c9 0x3dc01c8089010e 0x1742098ef10196) (w 0x26cc14781ff030e 0x24634683bb0512 0x15340e280390601 0x5ac17782b88183)) (q (w 0x2e425283050182 0xc40c38091075a 0xa244d9828f03fe 0xeb2048c68d0776) (w 0x4c0488131025a 0xc4144828f00d6 0x1f6c283804a8027 0x1cc40cb8193002e))) (q (q (w 0x12e01882891086 0x4c2a281870859 0xa240258011006a 0x4412440358026) (w 0x12e144809b003e 0xd4025818d0e61 0xd600980310512 0x12e00a828904c5)) (q (w 0x3842c2850704dd 0xd400a804b0a8a 0x4e14481870026 0x61c2c280d10b11) (w 0x210a01ac2890862 0x5ec12f852509b2 0xc401a8501022e 0x36c2028431146e))))) (q (q (q (q (w 0xd6144818702fe 0x67c00b81df0fb5 0x4a409b875f0346 0xc414480350276) (w 0xd61508187146e 0x214c42181ad02f9 0x61c51b80310512 0x2b92025c013006a)) (q (w 0x12e009804b030e 0x4ec09481cb14f5 0x4c51b80350096 0x4e0188289030e) (w 0xa240c389dd0405 0xd40c381ce806b 0x36c08f82508097 0x2a140258c150512))) (q (q (w 0x89401f404b806a 0x3da01fc089011a 0x214a035ca271606 0x36c66c803114d6) (w 0x2360c382890132 0x33640468a6b035d 0x26406d8031030e 0xd601a804b0512)) (q (w 0x12e212842b0b09 0x2ed40ce408d822e 0x5c0d483fa8123 0xc4144809b9086) (w 0x61c58081871ac2 0xcda048c0350122 0x42c01b8a2d03f2 0x2f2c262825d093e)))) (q (q (q (w 0x61c018828904e2 0x162406d850714ce 0x1622060c1870a0e 0x10ac2c340d1830e) (w 0x394128819f0ebe 0x1f6c0188289030e 0xfa06fc0c1136e 0x61c2828117086e)) (q (w 0x942c483bb0062 0x96060818701be 0x7d40cf80430fa1 0xa2442181f903ee) (w 0x11640c38cdd0062 0x28b44d640438fb6 0x942428043019e 0xd4012c1870182))) (q (q (w 0x742c240438122 0x121408b8013030e 0xd404880430022 0x45c030803e8027) (w 0xc40da85890a0a 0x4a01fc1870022 0x244021803f08fe 0x440704013806a)) (q (w 0x4c144822d006b 0x10e144822c807f 0x56c05b40618026 0xa2426a8271022e) (w 0x1162048c4850062 0xa2404880770a0e 0xc407880e08123 0x4c01f80610122)))))))) (q (q (q (q (q (q (q (w 0x9cc0e4803c807f 0x141c018818701aa 0x5c0cb8842807b 0x61c02540178e62) (w 0xf400b80110a0e 0xfc137801f0062 0x4c01982890026 0xfe02a84e48067)) (q (w 0x26ca025caad07b6 0xa240c3826f036a 0xaa401980d080c3 0xaa2048c2890026) (w 0x4c14480910a0e 0x7fc03b810e8123 0x4c14480610122 0x1dc03440138066))) (q (q (w 0xe41e18f028067 0x2c3418481c5075a 0x61c09982a100b2 0x26cc14781ff0062) (w 0x4c0e18289074e 0x4ac05c84508073 0x4c01883ad0696 0xa241d3828f03fe)) (q (w 0x4bc1c1865c80c3 0x4c144828f00c2 0x17423a801280ef 0xa244d9828f00c2) (w 0x2ec1bc81668123 0x9343bd808e816f 0xb0403d835b0702 0x2f422280fd003a)))) (q (q (q (w 0x88c22d80bf0222 0x297404482870576 0x91c59d800f006e 0xd9401c83a70482) (w 0x26cc02e80b700ee 0x7fc1478061025e 0x23e0c380130512 0x88c22280bd0221)) (q (w 0xdc0448087056a 0x1441ed80f6806f 0x59c032801d017a 0xdc007837d02da) (w 0x1dc05b808f0122 0xe4030812f00ba 0xa3c0ff8013030e 0xde14483a71366))) (q (q (w 0x61c10682710b11 0xe628384d504ee 0xe4398841f0319 0xc414484d504ee) (w 0x162201cc0370a0e 0xe400f8017007a 0xc414481870a0e 0xdc1448033006e)) (q (w 0xdc07a8068802f 0xce14480170022 0x8b401b8035002d 0x89c12240358512) (w 0x10941448035103e 0x1f6c2838035003e 0xdc14481870066 0x10a00fc0170022))))) (q (q (q (q (w 0x5642838ae9011a 0x4401b8289030e 0x81400bc01f002e 0x338404d401f8026) (w 0xa240c38013002e 0x9400b40338062 0x5fa00fc01f0066 0x80c06d81e9031e)) (q (w 0x5c0188289030e 0x10d2012c01f0026 0x99404c81cf035a 0x5c00f80250312) (w 0x4e0c382890026 0x2e546b080a11ca9 0x13b200bca850366 0x2cea00fc4eb04b6))) (q (q (w 0x14b41e640258476 0xce00989748063 0x19d45d882e508c1 0x14bc298867109f2) (w 0x26044f68b250dba 0x1cf41754035823a 0x24c623896d06ba 0x66423083d7012e)) (q (w 0x13f427c84eb1782 0x13bc33686690ce2 0x14bc01a80c50cb6 0xd623180f90a62) (w 0xf5c4f883fd09d9 0xd46e384030eaa 0x117429d8574806b 0x1afc0a68332806f)))) (q (q (q (w 0xde19380370642 0x108417380830205 0x13420b86870bde 0x7ac0f681a68073) (w 0xa8c2a7839f03b6 0x3241db403d8542 0x141c1f540438546 0x1761f1829a80a3)) (q (w 0x2cea030c1070075 0x73400d4065887e 0x12a00dc8e10f82 0xea025c40b013e) (w 0x2bc4159406982ea 0xabc07081cd04e2 0x47448840778ab2 0x10ba043c4290107))) (q (q (w 0x44c4b488150a9e 0x8845274089822a 0x26ac32b82a112ae 0x21c21480890226) (w 0xa9c0b1408782e6 0x29a044cd67062e 0x3bc01d408d80f6 0x78a048c335011f)) (q (w 0x39fc77c80938c16 0x84c044409786aa 0xa044c0ef0c22 0x5cc7598b3b07a6) (w 0x23b414b8a548137 0x95c354409f87be 0x1f241ad8445197e 0x183c77b806f198e)))))) (q (q (q (q (q (w 0x2cec2968291013e 0xd5c27780811666 0xb7c0ba80ef092e 0x23b42b58047000a) (w 0x27e4b18355124e 0x2bc03382c70185 0xb4c1b580e70162 0x29845ba81470ec6)) (q (w 0x1f24157847f01c2 0x23b40b9860f1d46 0x26c04f89371456 0x2052057c09706aa) (w 0x10ec3e48361039a 0x3bdc1f7806f198e 0x28ac59d8291015e 0x23b404d809f126e))) (q (q (w 0x25d404b896306aa 0x10a404389691362 0x26e7b98b3a812f 0x1f0204fc3551cfe) (w 0x2be49787eb055e 0x2ca049c093013d 0x371a04fceff00f6 0x384497808f019a)) (q (w 0x764162844d101a 0x28ec3aa82bd092e 0x238436f86dd13ee 0x101c26a80348163) (w 0xaf405a8498806b 0x8cc36c874f00b6 0x53c12584270d92 0x7c408b874508a6)))) (q (q (q (w 0xc9422780c7101a 0x2bc03b82710b06 0x5dc0628035125e 0x1f0403a80790162) (w 0x2164470891f00e2 0x2bec77f81531276 0x7426a83550cae 0x24c04f82f1070e)) (q (w 0xf440438429012e 0x339201ac9b112ea 0x146c0a9874d046a 0x1bbc200860f03ca) (w 0x11b422b8cbf00c2 0xa34297853108b6 0x13bc24b8b3b1666 0x23c03482df0102))) (q (q (w 0x24ec57d89ab0076 0x3141ea405b8cae 0x2dd45d88733130a 0x38423f81f114c2) (w 0x3a8c05787c1064a 0x24bc47089ab0c1e 0x7340f840698cae 0x8d421d87c1198e)) (q (w 0x1a40a983ef00de 0x24bc5158b3b0522 0x2bec470891f00b6 0xf441aa89ab0cae) (w 0x21c21480970126 0x25c29e89b1006a 0x16e210809a806b 0xa8416f81eb034d))))) (q (q (q (q (w 0x25d4034c3c1009a 0x16c305803905e2 0x3ab201cc1730086 0x172a02dc1730006) (w 0x6c35480ef0416 0x20341ad854f007a 0xa84151844d0686 0xbc40d382c5070e)) (q (w 0x2d746e3892e8037 0x333403584ef0286 0x5dc062833507d6 0x6c38b86c313c2) (w 0x16c32b80710f82 0x3bfc04f82f1070e 0xe457d81730086 0x12200dc9750542))) (q (q (w 0x1a417881ed06ea 0xa8400d804d05be 0x6e0b9804312ea 0x1da201cc21b1675) (w 0xd404384290036 0xa64000401b9362 0x303c49a82dd052a 0x1b744fb871f04fa)) (q (w 0x9ac4c083410dbe 0xb3a000c11d06c6 0x9f449b82c50062 0x8bc4fb80d7065a) (w 0xd144c083410dbe 0xc608e836311da 0x13bc22d83991f41 0x5bc3ab82ad0aea)))) (q (q (q (w 0x1a3449b83ff01ae 0xb841854035924e 0xd411c8793005a 0x314083801f07b6) (w 0x249c1b183450062 0x46200fc60f115e 0x115420d840d07aa 0x41c01a83c50063)) (q (w 0x7c4b18001018a 0x16fc04689030c1e 0x23b44a483d1068a 0xd8c49389b105fe) (w 0x25d400d868d115e 0xd8c78081f2803f 0x246c03088f2806b 0xe6416a403d806a))) (q (q (w 0xb413f83f3022e 0xd1432b8eff0f82 0xf473f8b3b00de 0x1a341a283b70c12) (w 0x183c479402d8852 0xc201ec035007a 0x406283c5020e 0x195c77f893b0c1e)) (q (w 0xd141db85bf15f6 0xf44dc82ff0d1a 0x6c0468429005a 0x25d44d883d1003e) (w 0x182c24887928003 0x7c0b78936803f 0x9fc3b18a3d15ae 0x240c03684810c16))))))) (q (q (q (q (q (q (w 0x3143e48afb00f6 0x322c1a0806f0522 0x5cc0018a891676 0xe0a983630d1a) (w 0x27440680e11611 0x2940af860d0b02 0x384406402d91c2 0x178c0388aff0f82)) (q (w 0x7459d802d15f6 0x2384221840700f6 0x7a016c657123e 0xc623e886907b6) (w 0x368c140805719a5 0x1f0459d86130436 0x434143829d0522 0x1b40188afb0bc6))) (q (q (w 0x247c01a802d1dfe 0x54c001865711c2 0x10a404183630d1a 0x7a000c0010036) (w 0x25d2001c47d18b2 0x8da000c9b10002 0x20543b18549083a 0x12c215401f8546)) (q (w 0x24432b8a4f125e 0xdb402c80ef003e 0x10c15081d1066a 0x1a3408a89750226) (w 0x6c21481730002 0x85c12c8036803f 0x1d541a18c0f05ba 0x1b7c36e89f70e3e)))) (q (q (q (w 0xd8c0bb8bb10682 0x3ab2016c8671292 0xb34018c2f10112 0x110c01680c5199a) (w 0xa8417f82a30d1a 0x13bc31f8be8805b 0x1e541f580a90a5a 0xbc41ba876302aa)) (q (w 0x240c026806905be 0x5cc02182a3005a 0x1a52016c2a106c6 0xbc431f80a30a5a) (w 0xd0c16281a700ce 0xa8415189f70f32 0xde2218fb2806b 0x5ec01b805d1205))) (q (q (w 0x5dc18d80c507d6 0xd439086df1816 0x5cc021802d126e 0x3bfa016c2a106c6) (w 0xec16f82cd0062 0x1f6a018c2a10546 0x5dc19280c500a2 0xd439086df1816)) (q (w 0x1a3432b8031125e 0xb41b181730086 0x6c214801f12ea 0x3da000c9b10002) (w 0x256a00dc0cb1556 0xc5418b82a7041e 0xa84581829e803f 0xcc00081d6805b))))) (q (q (q (q (w 0xc607381448003 0xf6c065803f0035 0xda448f401b81ee 0xde1078b3a806b) (w 0x2cea01ec2131675 0x184c59d403f848e 0x12613d8b3a8087 0x2cea025ccd31675)) (q (w 0x34cc59d405199aa 0x16e2258b3a80b3 0x2cea02ecd471675 0x37a459d40619a02) (w 0x1ae17d8b3a80cf 0x2b2037c2750811 0xeac59d407184ea 0x860108b3a80eb))) (q (q (w 0x2cea03bc27503a5 0x21459d40798316 0x20e2248b3a8103 0x94a042c3071675) (w 0x6e459d408784ea 0x23e0f78b3a811b 0x2cea048c23d1675 0xfc459d409386ce)) (q (w 0x26e6658b3a812f 0x2cea00fc01f1675 0x740af40898112 0x6e100801a813b) (w 0x206c41b80651051 0x1961448001063e 0x29c4d8803907c1 0xa240008e30813f)))) (q (q (q (w 0x19c560804a8003 0x1360288043009a 0x19e02180910105 0x90a041c0430771) (w 0x10cc0768093078a 0x44ba80510086 0x20c04f89b10072 0xe6c00180648107)) (q (w 0x196021808303c6 0x1d4007812300cd 0x1b4025400f8106 0x12e021805f00d6) (w 0x60c127808103b9 0x17e07689bb0656 0xe7402a83e501ed 0x1acc19f8185081e))) (q (q (w 0x34007805f0646 0xbc4001804d0096 0x78c144839b0072 0x19402880430106) (w 0xcbc5ce400d9362 0x75a007c0e9030a 0x7c466340398512 0xfdc0c28113024a)) (q (w 0xa4411a843301da 0xc7c57d842912ea 0x26c401c81530002 0xa2006c00d0736) (w 0x6dc022898710c6 0x337c034814b0362 0x6140c1897502ea 0x14003800b01d2)))))) (q (q (q (q (q (w 0xe6c1788001001a 0xee2003c0331362 0x772006c0070c16 0x60c24084730036) (w 0x61412181250006 0x10cc0768a2707ee 0xa24006897503c6 0x26c4003860b063e)) (q (w 0x41c4ba40038002 0x1c30589b10006 0xcec12a805c8007 0xa9c02d800795a2) (w 0x31e4044816500c2 0xa240718047000a 0x44d884d50bda 0xc3c77f400d92ea))) (q (q (w 0xfac7d984ef0636 0x2e7200dc0ed0542 0xa3427889bb0142 0xe400d8eff08c6) (w 0x3400089b1008e 0x2e1457d89750006 0xf640de8006801b 0x17b421e8fb3005a)) (q (w 0x135420a82a101da 0xa8c001831f0512 0x1e000800d12ea 0xce45808bb308d5) (w 0x694235401b836e 0xed2014c4d50bda 0xbcc18c8315006e 0xa241aa83c7057e)))) (q (q (q (w 0xe623385ba805b 0x2ed401c802d0ed1 0x54c0148005199a 0x26dc00d80a705e2) (w 0x7407680e30bda 0x75c57d842909aa 0xa244d88eff12ea 0x1c000800d0006)) (q (w 0x1e63c8d64800b 0x2c00880150321 0x55c0ea8f408037 0x344ba8eff005b) (w 0x26c400080050006 0xec42940058066 0x2ecc54281ba801b 0xe60c3809904ca))) (q (q (w 0x25d4021c0ed0669 0x11600089b10252 0x333455b811300c5 0x3b415080431f66) (w 0x75c214897503e2 0x26c40018289008a 0x1043f540438002 0x243e0887308ca)) (q (w 0x3804278803b0cae 0x141aa831d02f2 0x7414481d71dfe 0x26a004c00312ea) (w 0x11ac003803d0112 0x3b40028e53049e 0xa4c48f40078002 0x249a01dc65712ae))))) (q (q (q (q (w 0xec3e48969193e 0x75c0018eff0012 0x1c00b84290512 0x4021897501c6) (w 0x1e3411440079362 0x3c2dd4009999a 0xf1c15f80730012 0xd540f181791ae2)) (q (w 0x740768eff000a 0x2e14003800312ea 0xa244d880010086 0x25422f815c8013) (w 0x3a0c0df8575055a 0x1b643a789e102a2 0x2054493811b0496 0x296401d894912d2))) (q (q (w 0x2e1400381f10012 0x75c214897501da 0xc14480431dfe 0x1e00089b107a2) (w 0xbf42fd8ad11b91 0xe840bd81171f66 0xbc1f582a1075e 0xc14483930546)) (q (w 0x3b4002838d05e2 0x7ec6cc40098002 0x17ec35483911596 0x141448355078e) (w 0x195c01a880c801f 0x1c8470a87110f32 0x302c198874f0e3e 0x44c18d82870496)))) (q (q (q (w 0x26ec2f0801f07ea 0x394c014822b00f2 0x7c407680e302a6 0x1da414481d70852) (w 0x160408b8505001e 0x7404e81b7014a 0x41c682f10006 0x1400389750012)) (q (w 0x55c2dd80731362 0x26c40038eff12ea 0xe01980010006 0x2c00880150e35) (w 0x4001831f1106 0x2001c13f0003 0x4e40004005827a 0x261a78000800f))) (q (q (w 0x2005c1270001 0x4d4000400f86a2 0x561a980008023 0x200bc3590001) (w 0x2944000401d8386 0x960128000803f 0x2014c03f0001 0xdfc000402f8692)) (q (w 0xd61a680008067 0x201dc36f0001 0xe0c000403d86f6 0x1061c28000807f) (w 0x2021cd3b0001 0xecc00040458762 0x1361df80008097 0x2028ce330001))))))))) (q (q (q (q (q (q (w 0x1c4000405580de 0x1760d0800080b7 0x202fc30d0001 0x484000406181a6) (w 0x196079800080c7 0x2033cea70001 0xca400040699672 0x1b60b4800080d7)) (q (w 0x2037c2190001 0x3fc0004071854a 0x1d6145800080e7 0x200cc0190001) (w 0xbd4000407984da 0x20e0a080008103 0x2044c21f0001 0x3740004027804e))) (q (q (w 0x21e04380008123 0x2049c0ab0001 0x14c000409583fa 0x2661f3800080a7) (w 0x2046c08d0001 0x3494000409b842a 0x23e0478000813b 0x204bc0970001)) (q (w 0x65400040238046 0x62088000813f 0x25d2019c033013d 0x26c4178801f034e) (w 0x343b14085810a 0x8c0468bee801b 0xc4006808f00ca 0x114221838b02ca)))) (q (q (q (w 0x7400c801f0126 0x26c404280a705e2 0xc604b8974801b 0xe4101400d801a) (w 0x1965f782ca8073 0x52017c01d005e 0x381200ac01d00ca 0x844ba40658546)) (q (w 0x7c02883bd006e 0xde01480251362 0x7c038838b005d 0x29c17889b1003a) (w 0xbe4d8806b006e 0xc4c18c8c4b0461 0x164287402b8056 0x5941e483cf16d6))) (q (q (w 0xc032808f0c06 0x2401280a71362 0xe006802f006a 0x24c0f180490041) (w 0x29c17889b10006 0xe01780090052 0xc02e834700bd 0xa405382f11362)) (q (w 0x3c0bc802f001e 0x7d40154003805e 0x2344ba816503ce 0x7c0258023068e) (w 0xc01782f106aa 0x52004c0a71362 0x2400e801f0716 0xc05382f11362))))) (q (q (q (q (w 0x2603d80038062 0x108c2958057002d 0xd5403f400d8546 0x10c0cf87d2801f) (w 0x56008800700c2 0x38c4004c0090031 0x1f400140179362 0x81a004ce310012)) (q (w 0x1d402080550422 0x29408b84df0356 0x1cc01d81a7071e 0xc01e80011ae2) (w 0x1a41014001803e 0x2ccc45d4021830e 0x1424b837709de 0x2adc03181c70226))) (q (q (w 0x14c0208081004e 0x24009809501da 0x202009c8bd1102 0x7c002809d06e2) (w 0x4e0098f248047 0x84417883b50749 0x3b40298041062a 0x9645c801f003a)) (q (w 0x210c074823f0305 0x22400f800300da 0x2324012801d0d5e 0x4e00488810026) (w 0x58457c82f10089 0x98402b806f0302 0x8c04e8083007e 0x26c400f8009000a)))) (q (q (q (w 0x262c1178278804b 0x824108871f013e 0x2bec41d80411342 0xc07681e100ee) (w 0x26400f806d02e6 0x173c69f86aa8053 0x27c03c82f9037a 0xc5402d82110676)) (q (w 0x2e1458a80470082 0x1b404c80290126 0x4c004801d0006 0xae01289b1003e) (w 0xc54178821d0769 0x7c00480ed0082 0xbc4049402f9362 0x26c4015802f0063))) (q (q (w 0xc441f4402b804a 0x3b4c01ac8091236 0xc6c1d18a590e42 0xc5414881130016) (w 0xc0768afb0102 0x1da400c801f003a 0xb8c6c68034806f 0x3b3c390872713c2)) (q (w 0x44c005831b14b2 0x740018081062a 0xdc3b48019003e 0x4c4d880250056) (w 0x1b4178400b8012 0xdc049800b162a 0x7c00980090056 0x2401080251362)))))) (q (q (q (q (w 0x15c3c885288017 0x14011809d0106 0xbc17880450126 0x7c004801d183e) (w 0xbc41d240219362 0x7c00e80ed062a 0x824143846e804b 0x10e462589c50116)) (q (w 0x15a40ee80670792 0xd7c037818102c2 0x8bc02b804f06b6 0x8c04e8083001a) (w 0xc00f801d000a 0x26c40058021071a 0xf2006c0090026 0x9400680931ae2))) (q (q (w 0x2c0108009071a 0x378c01c400b9362 0x2400581870406 0xca005c9b10026) (w 0x1754020804b0422 0x8c235809301d2 0x22400f806d0052 0x27402b800e801b)) (q (w 0x3e00f80050046 0x1343c8825f1d49 0xbc043800f0956 0x244044800d0292) (w 0x64009800903c6 0x3600580031362 0x3e00c802d0005 0x2c540c181c11d49)))) (q (q (q (w 0x1b4011800f0126 0x3e0018019003e 0xe5c23782091895 0x9841ad84050f5a) (w 0x2740418af7045e 0xc4001801f000a 0x24006800f004a 0xe00589b10026)) (q (w 0x24c002839300cd 0x8401e8d7100e6 0x7c004801d0002 0x52000c00b1362) (w 0xc0c381811766 0x26c00489b10002 0x2f7c4ba40018512 0x11ac0138b8f020a))) (q (w 0x20418a80070022 0x5c4d8801f01b2 0x1b0002 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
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
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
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
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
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
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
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
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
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
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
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
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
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
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h7 h59 h95 h111 h115 h124 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2576109 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z3948,(R u1 Z12 1),(R u1 Z12 1)⟩,(R u82 Z910 82),Z1852,Z2799⟩,⟨⟨Z391,Z4035,Z391,Z391⟩,(R (R Z1179 u71 71) u95 95),Z2047,(R u127 Z3161 127)⟩,⟨⟨Z599,Z4111,Z599,Z599⟩,(R u59 Z1345 59),Z2250,Z3540⟩,⟨(R (R (R Z774 u71 71) u95 95) u111 111),Z1536,Z2479,Z3830⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3967,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1000 82),Z1900,Z2889⟩,⟨⟨(R u65 Z440 65),Z4055,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1211,Z2096,Z3222⟩,⟨⟨Z638,Z4128,Z638,Z638⟩,Z1406,Z2311,Z3615⟩,⟨Z790,(R (R Z1630 u31 31) u64 64),(R u98 (R u82 Z2583 82) 98),Z3879⟩⟩,⟨⟨⟨Z194,Z3987,Z194,Z194⟩,Z1057,Z1955,Z2977⟩,⟨⟨(R Z510 u66 66),Z4072,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1230,(R u98 Z2148 98),Z3335⟩,⟨⟨Z664,Z4144,Z664,Z664⟩,(R (R Z1469 u31 31) u61 61),Z2357,Z3703⟩,⟨Z812,(R u34 (R Z1729 u2 2) 34),Z2710,(R Z3912 u115 115)⟩⟩,⟨⟨⟨Z277,Z4009,Z277,Z277⟩,(R u82 Z1107 82),Z2018,(R u63 (R u59 Z3035 59) 63)⟩,⟨⟨Z548,(R Z4092 u115 115),Z548,Z548⟩,(R u18 Z1297 18),Z2205,Z3463⟩,⟨⟨Z713,Z4162,Z713,Z713⟩,Z1503,Z2377,Z3764⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z1795 u115 115),Z2753,Z3929⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3952,(R u65 Z26 65),(R u65 Z26 65)⟩,Z917,Z1874,(R u127 Z2834 127)⟩,⟨⟨(R Z401 u71 71),Z4040,(R Z401 u71 71),(R Z401 u71 71)⟩,Z1184,Z2055,(R u127 Z3165 127)⟩,⟨⟨Z613,Z4115,Z613,Z613⟩,Z1369,Z2258,Z3559⟩,⟨Z778,Z1541,(R (R Z2486 u111 111) u128 128),Z3848⟩⟩,⟨⟨⟨(R Z139 u71 71),Z3972,(R Z139 u71 71),(R Z139 u71 71)⟩,(R u82 Z1010 82),(R u34 Z1906 34),(R Z2910 u128 128)⟩,⟨⟨(R u65 Z449 65),Z4060,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1215,Z2109,(R Z3227 u128 128)⟩,⟨⟨Z648,Z4132,Z648,Z648⟩,Z1421,(R Z2326 u111 111),Z3619⟩,⟨Z794,Z1649,(R u59 Z2602 59),Z3897⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3994,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,Z1064,Z1985,Z2997⟩,⟨⟨Z517,(R Z4077 u124 124),Z517,Z517⟩,Z1262,(R u98 Z2157 98),Z3375⟩,⟨⟨Z668,(R Z4149 u124 124),Z668,Z668⟩,Z1478,Z2362,Z3733⟩,⟨Z816,(R u98 Z1735 98),(R (R Z2726 u55 55) u61 61),(R Z3916 u124 124)⟩⟩,⟨⟨⟨Z287,(R Z4014 u124 124),Z287,Z287⟩,(R u82 Z1114 82),Z2025,(R u59 Z3074 59)⟩,⟨⟨Z555,Z4098,Z555,Z555⟩,(R u18 Z1308 18),(R (R Z2219 u111 111) u123 123),Z3488⟩,⟨⟨Z719,(R Z4167 u124 124),Z719,Z719⟩,Z1510,Z2381,Z3800⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1810 34),Z2768,Z3933⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3957,(R u65 Z30 65),(R u65 Z30 65)⟩,Z951,Z1886,(R u127 Z2847 127)⟩,⟨⟨Z405,Z4045,Z405,Z405⟩,Z1191,Z2059,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z617,Z4119,Z617,Z617⟩,(R Z1388 u95 95),(R Z2275 u124 124),Z3589⟩,⟨Z782,Z1547,(R Z2537 u115 115),Z3861⟩⟩,⟨⟨⟨Z172,Z3976,Z172,Z172⟩,Z1025,(R u98 Z1932 98),Z2957⟩,⟨⟨Z459,Z4064,Z459,Z459⟩,Z1222,(R u34 Z2119 34),Z3317⟩,⟨⟨Z653,Z4136,Z653,Z653⟩,Z1428,Z2331,Z3635⟩,⟨Z804,(R (R Z1656 u95 95) u128 128),Z2654,Z3902⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3999,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1071,(R Z2005 u111 111),(R Z3015 u124 124)⟩,⟨⟨Z536,Z4081,Z536,Z536⟩,Z1274,(R u98 Z2163 98),Z3427⟩,⟨⟨Z694,(R Z4154 u115 115),Z694,Z694⟩,Z1493,Z2367,Z3741⟩,⟨Z820,(R u98 Z1740 98),Z2735,Z3920⟩⟩,⟨⟨⟨(R u7 Z309 7),Z4021,(R u7 Z309 7),(R u7 Z309 7)⟩,(R u82 Z1121 82),Z2039,(R u59 Z3081 59)⟩,⟨⟨Z559,Z4103,Z559,Z559⟩,(R u82 Z1322 82),Z2229,Z3495⟩,⟨Z723,Z1527,(R (R Z2456 u47 47) u64 64),Z3814⟩,⟨(R u18 Z894 18),(R u98 Z1828 98),Z2782,Z3937⟩⟩⟩,⟨⟨⟨⟨Z88,Z3962,Z88,Z88⟩,(R u18 Z983 18),Z1893,(R (R Z2880 u55 55) u64 64)⟩,⟨⟨(R u1 Z421 1),Z4050,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1200,Z2088,Z3209⟩,⟨⟨Z625,Z4123,Z625,Z625⟩,(R (R Z1393 u95 95) u123 123),(R (R Z2300 u47 47) u61 61),Z3596⟩,⟨Z786,Z1606,(R u34 (R u18 Z2557 18) 34),Z3874⟩⟩,⟨⟨⟨Z185,Z3980,Z185,Z185⟩,Z1048,(R u98 Z1942 98),(R Z2961 u123 123)⟩,⟨⟨Z486,Z4068,Z486,Z486⟩,Z1226,(R u34 Z2131 34),Z3323⟩,⟨⟨Z658,Z4140,Z658,Z658⟩,(R Z1444 u124 124),Z2341,Z3680⟩,⟨Z808,(R u98 (R u65 Z1689 65) 98),Z2692,Z3907⟩⟩,⟨⟨⟨(R Z244 u71 71),(R Z4005 u115 115),(R Z244 u71 71),(R Z244 u71 71)⟩,(R u18 Z1077 18),(R (R Z2010 u71 71) u111 111),(R u63 (R u59 Z3024 59) 63)⟩,⟨⟨Z544,Z4086,Z544,Z544⟩,Z1286,(R u59 Z2180 59),Z3456⟩,⟨⟨Z705,Z4158,Z705,Z705⟩,(R Z1499 u95 95),Z2371,Z3760⟩,⟨Z825,Z1753,Z2748,Z3925⟩⟩,⟨⟨⟨(R u7 Z318 7),Z4030,(R u7 Z318 7),(R u7 Z318 7)⟩,(R (R Z1151 u31 31) u55 55),Z2043,(R u127 Z3151 127)⟩,⟨⟨Z581,Z4107,Z581,Z581⟩,(R u82 Z1329 82),Z2240,Z3506⟩,⟨Z751,Z1532,(R Z2461 u64 64),Z3826⟩,⟨(R u82 Z903 82),(R u98 Z1838 98),Z2789,Z3942⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3949,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z912 82),Z1854,Z2802⟩,⟨⟨Z398,Z4037,Z398,Z398⟩,(R (R Z1180 u71 71) u95 95),Z2051,(R u127 Z3162 127)⟩,⟨⟨Z607,(R Z4112 u124 124),Z607,Z607⟩,(R u59 Z1350 59),Z2253,Z3542⟩,⟨(R (R (R Z775 u71 71) u95 95) u111 111),Z1538,(R (R Z2482 u111 111) u128 128),Z3831⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3968,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1007 82),Z1901,(R Z2906 u128 128)⟩,⟨⟨(R u65 Z443 65),Z4056,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1212,Z2102,(R Z3224 u128 128)⟩,⟨⟨Z645,Z4129,Z645,Z645⟩,Z1412,(R Z2323 u111 111),Z3616⟩,⟨Z791,(R (R Z1631 u31 31) u64 64),(R u98 (R u82 Z2586 82) 98),Z3881⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3988,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,Z1058,Z1958,Z2978⟩,⟨⟨(R Z511 u66 66),(R Z4073 u115 115),(R Z511 u66 66),(R Z511 u66 66)⟩,Z1231,(R u98 Z2151 98),Z3337⟩,⟨⟨Z665,Z4145,Z665,Z665⟩,(R (R Z1470 u31 31) u61 61),Z2358,Z3704⟩,⟨Z813,(R u98 Z1730 98),(R (R Z2721 u55 55) u61 61),Z3913⟩⟩,⟨⟨⟨Z281,Z4010,Z281,Z281⟩,(R u82 Z1108 82),Z2019,(R u63 (R u59 Z3036 59) 63)⟩,⟨⟨Z550,Z4093,Z550,Z550⟩,(R u18 Z1302 18),Z2211,Z3464⟩,⟨⟨Z715,(R Z4163 u124 124),Z715,Z715⟩,Z1504,Z2378,Z3765⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z1796 u115 115),Z2755,Z3930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3954,(R u65 Z27 65),(R u65 Z27 65)⟩,Z924,Z1880,(R u127 Z2840 127)⟩,⟨⟨(R Z402 u71 71),Z4041,(R Z402 u71 71),(R Z402 u71 71)⟩,Z1187,Z2056,(R u127 Z3166 127)⟩,⟨⟨Z614,Z4116,Z614,Z614⟩,Z1370,Z2262,Z3560⟩,⟨Z779,Z1542,(R Z2487 u128 128),Z3849⟩⟩,⟨⟨⟨Z141,Z3973,Z141,Z141⟩,(R u82 Z1011 82),(R u34 Z1917 34),(R Z2911 u128 128)⟩,⟨⟨(R u65 Z450 65),Z4061,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1216,Z2112,(R Z3229 u128 128)⟩,⟨⟨Z650,Z4133,Z650,Z650⟩,Z1423,(R Z2328 u111 111),Z3620⟩,⟨Z795,(R Z1653 u95 95),(R u59 Z2609 59),Z3899⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3995,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z1065,Z1987,Z2998⟩,⟨⟨Z518,Z4078,Z518,Z518⟩,Z1265,(R u98 Z2158 98),Z3382⟩,⟨⟨Z669,(R Z4150 u124 124),Z669,Z669⟩,Z1480,Z2363,Z3735⟩,⟨Z817,(R u98 Z1736 98),Z2727,Z3917⟩⟩,⟨⟨⟨Z288,Z4015,Z288,Z288⟩,(R u82 Z1115 82),Z2027,(R u59 Z3075 59)⟩,⟨⟨Z556,(R Z4099 u124 124),Z556,Z556⟩,Z1311,(R (R Z2221 u111 111) u123 123),Z3489⟩,⟨Z720,Z1513,Z2435,Z3801⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1813 34),Z2776,(R Z3934 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3958,(R u65 Z31 65),(R u65 Z31 65)⟩,Z960,Z1887,(R u127 Z2852 127)⟩,⟨⟨(R u1 Z408 1),Z4046,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1192,Z2060,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z618,Z4120,Z618,Z618⟩,(R (R Z1389 u95 95) u123 123),Z2285,Z3591⟩,⟨Z783,Z1548,(R Z2538 u115 115),Z3866⟩⟩,⟨⟨⟨Z174,Z3977,Z174,Z174⟩,Z1032,(R u98 Z1936 98),Z2958⟩,⟨⟨Z460,Z4065,Z460,Z460⟩,Z1223,(R u34 Z2122 34),Z3318⟩,⟨⟨Z654,Z4137,Z654,Z654⟩,Z1432,Z2332,Z3639⟩,⟨Z805,(R (R Z1657 u95 95) u128 128),Z2664,Z3903⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4000,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1072,(R (R Z2006 u71 71) u111 111),(R Z3017 u124 124)⟩,⟨⟨Z541,Z4082,Z541,Z541⟩,Z1277,Z2166,Z3434⟩,⟨⟨Z695,(R Z4155 u115 115),Z695,Z695⟩,(R Z1495 u95 95),Z2368,Z3756⟩,⟨Z821,(R u98 Z1742 98),Z2738,Z3921⟩⟩,⟨⟨⟨(R u7 Z310 7),Z4022,(R u7 Z310 7),(R u7 Z310 7)⟩,Z1126,Z2040,Z3085⟩,⟨⟨Z560,Z4104,Z560,Z560⟩,(R u82 Z1323 82),Z2230,Z3496⟩,⟨Z724,Z1528,(R (R Z2458 u47 47) u64 64),Z3816⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1829 98),Z2783,(R Z3938 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3964,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u82 Z997 82),Z1894,(R (R Z2881 u55 55) u64 64)⟩,⟨⟨(R u1 Z423 1),Z4052,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1201,Z2091,Z3211⟩,⟨⟨Z628,Z4124,Z628,Z628⟩,Z1394,(R (R Z2302 u47 47) u61 61),Z3601⟩,⟨Z787,Z1620,(R u34 (R u18 Z2560 18) 34),Z3875⟩⟩,⟨⟨⟨Z186,Z3982,Z186,Z186⟩,Z1051,(R u98 Z1943 98),(R Z2962 u123 123)⟩,⟨⟨Z497,Z4069,Z497,Z497⟩,Z1227,(R u34 Z2132 34),Z3325⟩,⟨⟨Z659,(R Z4141 u115 115),Z659,Z659⟩,(R Z1446 u124 124),Z2343,Z3682⟩,⟨Z809,(R u98 (R u65 Z1692 65) 98),(R (R Z2695 u115 115) u124 124),Z3908⟩⟩,⟨⟨⟨(R Z270 u2 2),(R Z4006 u115 115),(R Z270 u2 2),(R Z270 u2 2)⟩,(R u18 Z1088 18),Z2011,(R u63 (R u59 Z3025 59) 63)⟩,⟨⟨Z545,Z4089,Z545,Z545⟩,Z1288,(R u59 Z2186 59),Z3458⟩,⟨⟨Z706,Z4159,Z706,Z706⟩,Z1500,Z2374,Z3761⟩,⟨Z828,Z1777,Z2750,Z3926⟩⟩,⟨⟨⟨(R u7 Z320 7),(R Z4032 u124 124),(R u7 Z320 7),(R u7 Z320 7)⟩,Z1168,Z2044,(R u127 Z3152 127)⟩,⟨⟨Z588,(R Z4108 u115 115),Z588,Z588⟩,(R u82 Z1331 82),Z2241,Z3521⟩,⟨(R (R Z771 u71 71) u95 95),Z1533,Z2472,Z3827⟩,⟨(R u82 Z906 82),(R u98 Z1839 98),Z2793,Z3944⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3950,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z914 82),Z1860,Z2804⟩,⟨⟨Z399,Z4038,Z399,Z399⟩,(R (R Z1181 u71 71) u95 95),Z2052,(R u127 Z3163 127)⟩,⟨⟨Z610,Z4113,Z610,Z610⟩,(R u59 Z1351 59),Z2254,Z3543⟩,⟨(R (R (R Z776 u71 71) u95 95) u111 111),Z1539,(R (R Z2484 u111 111) u128 128),Z3832⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3969,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1008 82),Z1903,(R Z2907 u128 128)⟩,⟨⟨(R u65 Z446 65),Z4058,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1213,Z2103,(R Z3225 u128 128)⟩,⟨⟨Z646,Z4130,Z646,Z646⟩,Z1413,(R Z2324 u111 111),Z3617⟩,⟨Z792,Z1643,(R u98 (R u82 Z2587 82) 98),Z3895⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3992,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1059,(R u7 Z1971 7),Z2989⟩,⟨⟨Z512,Z4074,Z512,Z512⟩,Z1235,(R u98 Z2152 98),Z3339⟩,⟨⟨Z666,Z4146,Z666,Z666⟩,(R (R Z1471 u31 31) u61 61),Z2359,Z3706⟩,⟨Z814,(R u98 Z1731 98),(R (R Z2722 u55 55) u61 61),Z3914⟩⟩,⟨⟨⟨Z282,Z4012,Z282,Z282⟩,(R u82 Z1109 82),Z2020,(R u63 (R u59 Z3037 59) 63)⟩,⟨⟨Z551,Z4094,Z551,Z551⟩,(R u18 Z1303 18),(R (R Z2217 u111 111) u123 123),Z3465⟩,⟨⟨Z716,Z4164,Z716,Z716⟩,Z1507,Z2379,Z3773⟩,⟨(R u18 (R u1 Z840 1) 18),Z1799,Z2762,Z3931⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3955 u115 115),(R u65 Z28 65),(R u65 Z28 65)⟩,Z941,Z1881,(R u127 Z2841 127)⟩,⟨⟨(R Z403 u71 71),Z4043,(R Z403 u71 71),(R Z403 u71 71)⟩,Z1189,Z2057,Z3177⟩,⟨⟨Z615,Z4117,Z615,Z615⟩,Z1375,Z2267,Z3568⟩,⟨Z780,Z1545,Z2488,Z3854⟩⟩,⟨⟨⟨Z146,Z3974,Z146,Z146⟩,Z1021,(R u34 Z1918 34),Z2912⟩,⟨⟨(R u65 Z452 65),Z4062,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1217,Z2115,(R u127 Z3254 127)⟩,⟨⟨Z651,Z4134,Z651,Z651⟩,Z1425,Z2329,Z3632⟩,⟨Z796,(R (R Z1654 u95 95) u128 128),Z2652,Z3900⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3996,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1069,Z1990,Z3001⟩,⟨⟨Z519,Z4079,Z519,Z519⟩,Z1268,(R u98 Z2160 98),Z3417⟩,⟨⟨Z670,Z4152,Z670,Z670⟩,Z1481,Z2364,Z3738⟩,⟨Z818,(R u98 Z1737 98),Z2730,Z3918⟩⟩,⟨⟨⟨Z293,Z4016,Z293,Z293⟩,(R u82 Z1119 82),Z2028,(R u59 Z3079 59)⟩,⟨⟨Z557,(R Z4100 u124 124),Z557,Z557⟩,(R u82 Z1316 82),(R (R Z2222 u111 111) u123 123),Z3491⟩,⟨Z721,Z1516,Z2446,Z3806⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1826 98),Z2779,Z3935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3959 u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z966 u115 115),Z1888,(R Z2855 u115 115)⟩,⟨⟨(R u1 Z415 1),(R Z4048 u124 124),(R u1 Z415 1),(R u1 Z415 1)⟩,Z1197,Z2063,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z621,Z4121,Z621,Z621⟩,(R (R Z1390 u95 95) u123 123),(R (R Z2297 u47 47) u61 61),Z3594⟩,⟨Z784,Z1551,Z2541,Z3868⟩⟩,⟨⟨⟨Z176,Z3978,Z176,Z176⟩,Z1038,(R u98 Z1937 98),(R Z2959 u123 123)⟩,⟨⟨Z472,Z4066,Z472,Z472⟩,Z1224,(R u34 Z2125 34),Z3319⟩,⟨⟨Z656,Z4138,Z656,Z656⟩,Z1437,Z2333,Z3641⟩,⟨Z806,(R u34 (R u1 Z1668 1) 34),Z2665,Z3905⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4003,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1074,(R (R Z2008 u71 71) u111 111),(R u63 (R u59 Z3019 59) 63)⟩,⟨⟨Z542,Z4084,Z542,Z542⟩,Z1280,Z2170,Z3439⟩,⟨⟨Z700,(R (R Z4156 u115 115) u124 124),Z700,Z700⟩,(R Z1496 u95 95),Z2369,Z3758⟩,⟨Z822,(R u98 (R Z1745 u66 66) 98),Z2739,Z3923⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4027,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1129,Z2041,Z3091⟩,⟨⟨Z565,Z4105,Z565,Z565⟩,(R u82 Z1325 82),Z2233,Z3498⟩,⟨(R u7 Z735 7),Z1529,(R (R Z2459 u47 47) u64 64),Z3817⟩,⟨(R u82 Z901 82),(R u98 Z1836 98),Z2787,Z3939⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3965,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u82 Z998 82),Z1898,(R (R Z2883 u55 55) u64 64)⟩,⟨⟨(R u1 Z426 1),Z4053,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1202,Z2093,Z3212⟩,⟨⟨Z634,Z4126,Z634,Z634⟩,Z1400,Z2307,Z3613⟩,⟨Z788,(R (R Z1628 u31 31) u64 64),(R u34 (R u18 Z2561 18) 34),Z3877⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3984,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1052,(R u98 Z1948 98),(R Z2964 u123 123)⟩,⟨⟨Z498,Z4070,Z498,Z498⟩,Z1228,(R u34 Z2137 34),Z3327⟩,⟨⟨Z660,(R Z4142 u115 115),Z660,Z660⟩,Z1447,Z2345,Z3684⟩,⟨Z810,(R u98 (R u65 Z1694 65) 98),(R (R Z2697 u115 115) u124 124),Z3909⟩⟩,⟨⟨⟨Z275,Z4007,Z275,Z275⟩,(R u18 Z1095 18),Z2013,(R u63 (R u59 Z3029 59) 63)⟩,⟨⟨Z546,Z4090,Z546,Z546⟩,(R u18 Z1290 18),Z2198,Z3460⟩,⟨⟨Z707,(R Z4160 u124 124),Z707,Z707⟩,Z1501,Z2375,Z3762⟩,⟨Z829,Z1781,Z2751,Z3927⟩⟩,⟨⟨⟨(R u7 Z323 7),Z4033,(R u7 Z323 7),(R u7 Z323 7)⟩,(R (R Z1176 u71 71) u95 95),Z2045,(R u127 Z3153 127)⟩,⟨⟨Z590,Z4109,Z590,Z590⟩,(R u82 Z1332 82),Z2242,Z3536⟩,⟨(R (R Z772 u71 71) u111 111),Z1534,Z2474,Z3828⟩,⟨(R u82 Z907 82),(R u98 Z1840 98),Z2794,Z3945⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3951,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 (R Z916 u66 66) 82),Z1866,Z2805⟩,⟨⟨(R Z400 u71 71),Z4039,(R Z400 u71 71),(R Z400 u71 71)⟩,Z1182,Z2054,(R u127 Z3164 127)⟩,⟨⟨Z612,Z4114,Z612,Z612⟩,(R u59 Z1356 59),Z2256,Z3553⟩,⟨Z777,Z1540,(R (R Z2485 u111 111) u128 128),Z3842⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3971,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1009 82),Z1905,(R Z2909 u128 128)⟩,⟨⟨(R u65 Z447 65),(R Z4059 u115 115),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1214,Z2106,(R Z3226 u128 128)⟩,⟨⟨Z647,(R Z4131 u124 124),Z647,Z647⟩,Z1418,(R Z2325 u111 111),Z3618⟩,⟨Z793,Z1644,(R u59 Z2596 59),Z3896⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3993,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,Z1063,(R (R Z1979 u47 47) u55 55),Z2990⟩,⟨⟨Z513,Z4075,Z513,Z513⟩,Z1259,(R u98 Z2154 98),Z3341⟩,⟨⟨Z667,Z4148,Z667,Z667⟩,(R (R Z1473 u31 31) u61 61),Z2361,Z3726⟩,⟨Z815,(R u98 Z1732 98),(R (R Z2724 u55 55) u61 61),Z3915⟩⟩,⟨⟨⟨Z283,(R Z4013 u124 124),Z283,Z283⟩,(R u82 Z1113 82),Z2021,(R u59 Z3073 59)⟩,⟨⟨Z554,Z4096,Z554,Z554⟩,(R u18 Z1306 18),(R Z2218 u111 111),Z3467⟩,⟨⟨Z718,(R Z4165 u124 124),Z718,Z718⟩,Z1509,Z2380,Z3774⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1802 34),Z2767,Z3932⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3956,(R u65 Z29 65),(R u65 Z29 65)⟩,Z948,Z1882,(R u127 Z2846 127)⟩,⟨⟨(R Z404 u71 71),(R Z4044 u115 115),(R Z404 u71 71),(R Z404 u71 71)⟩,Z1190,Z2058,Z3196⟩,⟨⟨Z616,(R Z4118 u115 115),Z616,Z616⟩,Z1381,(R Z2273 u124 124),Z3582⟩,⟨Z781,Z1546,Z2512,Z3860⟩⟩,⟨⟨⟨Z159,(R Z3975 u115 115),Z159,Z159⟩,Z1023,(R u34 Z1924 34),Z2948⟩,⟨⟨Z455,(R Z4063 u124 124),Z455,Z455⟩,Z1218,Z2117,(R (R u127 (R (R (R Z3263 u95 95) u111 111) u123 123) 127) u128 128)⟩,⟨⟨Z652,(R Z4135 u115 115),Z652,Z652⟩,Z1426,Z2330,Z3633⟩,⟨Z797,(R (R Z1655 u95 95) u128 128),Z2653,Z3901⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3998,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1070,Z1996,(R Z3013 u124 124)⟩,⟨⟨Z525,Z4080,Z525,Z525⟩,Z1273,(R u98 Z2161 98),Z3424⟩,⟨⟨Z693,(R Z4153 u115 115),Z693,Z693⟩,Z1490,Z2365,Z3739⟩,⟨Z819,(R u98 Z1739 98),Z2733,Z3919⟩⟩,⟨⟨⟨(R u7 Z308 7),Z4019,(R u7 Z308 7),(R u7 Z308 7)⟩,(R u82 Z1120 82),Z2031,(R u59 Z3080 59)⟩,⟨⟨Z558,Z4102,Z558,Z558⟩,(R u82 Z1319 82),Z2223,Z3493⟩,⟨Z722,Z1526,Z2453,Z3809⟩,⟨(R u18 Z891 18),(R u98 Z1827 98),Z2781,Z3936⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3960,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u18 Z981 18),Z1892,Z2859⟩,⟨⟨(R u1 Z420 1),Z4049,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1198,Z2064,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z622,(R Z4122 u124 124),Z622,Z622⟩,(R (R Z1392 u95 95) u123 123),(R (R Z2299 u47 47) u61 61),Z3595⟩,⟨Z785,Z1552,(R u34 (R u18 Z2551 18) 34),Z3873⟩⟩,⟨⟨⟨Z184,(R Z3979 u124 124),Z184,Z184⟩,Z1046,(R u98 Z1938 98),(R Z2960 u123 123)⟩,⟨⟨(R Z483 u2 2),Z4067,(R Z483 u2 2),(R Z483 u2 2)⟩,Z1225,(R u34 Z2126 34),Z3321⟩,⟨⟨Z657,(R Z4139 u124 124),Z657,Z657⟩,(R Z1442 u124 124),Z2339,Z3661⟩,⟨Z807,(R u34 (R u1 Z1669 1) 34),Z2671,Z3906⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4004,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1076,(R (R Z2009 u71 71) u111 111),(R u63 (R u59 Z3023 59) 63)⟩,⟨⟨Z543,Z4085,Z543,Z543⟩,Z1282,(R u59 Z2173 59),Z3452⟩,⟨⟨Z701,(R Z4157 u115 115),Z701,Z701⟩,(R Z1497 u95 95),Z2370,Z3759⟩,⟨Z823,Z1746,Z2747,Z3924⟩⟩,⟨⟨⟨(R u7 Z317 7),(R Z4028 u115 115),(R u7 Z317 7),(R u7 Z317 7)⟩,(R u7 Z1132 7),Z2042,(R Z3097 u64 64)⟩,⟨⟨Z568,Z4106,Z568,Z568⟩,(R u82 Z1328 82),Z2236,Z3505⟩,⟨(R (R Z747 u31 31) u47 47),Z1530,(R (R Z2460 u47 47) u64 64),Z3823⟩,⟨(R u82 Z902 82),(R u98 Z1837 98),Z2788,Z3940⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3966,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z999 82),Z1899,(R (R Z2884 u55 55) u64 64)⟩,⟨⟨(R u65 Z434 65),Z4054,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1210,Z2094,Z3221⟩,⟨⟨Z637,(R Z4127 u115 115),Z637,Z637⟩,Z1401,Z2309,Z3614⟩,⟨Z789,(R (R Z1629 u31 31) u64 64),(R u98 (R u82 Z2577 82) 98),Z3878⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3986,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1053,(R u98 Z1949 98),Z2965⟩,⟨⟨(R Z509 u66 66),Z4071,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1229,(R u98 Z2145 98),Z3328⟩,⟨⟨Z663,Z4143,Z663,Z663⟩,Z1455,Z2356,Z3697⟩,⟨Z811,(R u98 (R u65 Z1695 65) 98),Z2700,Z3911⟩⟩,⟨⟨⟨Z276,Z4008,Z276,Z276⟩,(R u82 Z1103 82),Z2016,(R u63 (R u59 Z3030 59) 63)⟩,⟨⟨Z547,(R Z4091 u115 115),Z547,Z547⟩,(R u18 Z1293 18),Z2200,Z3462⟩,⟨⟨Z711,Z4161,Z711,Z711⟩,Z1502,Z2376,Z3763⟩,⟨(R u18 (R u1 Z833 1) 18),Z1790,Z2752,Z3928⟩⟩,⟨⟨⟨Z353,Z4034,Z353,Z353⟩,(R Z1177 u95 95),Z2046,(R u127 Z3154 127)⟩,⟨⟨Z597,Z4110,Z597,Z597⟩,Z1341,Z2247,Z3538⟩,⟨(R (R Z773 u95 95) u111 111),Z1535,Z2476,Z3829⟩,⟨(R u82 Z909 82),Z1850,Z2795,Z3946⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
