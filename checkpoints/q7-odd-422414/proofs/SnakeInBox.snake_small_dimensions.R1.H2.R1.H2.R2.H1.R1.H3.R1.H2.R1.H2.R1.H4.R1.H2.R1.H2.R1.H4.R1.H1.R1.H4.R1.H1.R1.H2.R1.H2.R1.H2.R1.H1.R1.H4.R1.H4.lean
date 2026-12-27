import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1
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
private def s2568399 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 1876064) (lf 90119) (lf 90119)) (lf 12416524455) (lf 13893197963) (lf 3227941)) (node (lf 43432789794827) (lf 132503030833297) (lf 1777753) (lf 3539297)) (node (lf 47832446984199) (lf 35737953558569) (lf 108807456308923179341512744) (lf 113259898847256)) (node (lf 18144022470673) (lf 35738222010417) (lf 134156727894226) (lf 16644333688))) (node (node (node (lf 1543626759) (lf 128658296356966) (lf 1543626759) (lf 1543626759)) (lf 90068884532266470469812234) (lf 114363102478478) (lf 3309875)) (node (lf 927828394321764486) (lf 92487031319405306755432466) (lf 136903762043033) (lf 3342701)) (node (lf 118209782210711) (lf 101717107875993) (lf 1925227) (lf 14362001436)) (node (lf 53330676293657) (lf 696397) (lf 1693419988130136120) (lf 113262180548666))) (node (node (lf 84122371432583) (lf 7315365933) (lf 132505178595473) (lf 3440961)) (node (lf 3422724115) (lf 3825639445) (lf 1859683) (lf 3506553)) (node (lf 7969822186296669536392) (lf 3959840811) (lf 1941613) (lf 10603986974)) (node (lf 1384611) (lf 127007083520135) (lf 16376496316) (lf 126456722931776))) (node (node (lf 13624254603) (lf 166029074677774) (lf 5973385237) (lf 3490127)) (node (lf 14161436819) (lf 31339772698647) (lf 1612345848116297798) (lf 9664225296)) (node (lf 33537051025429) (lf 35738221912093) (lf 132506990739632) (lf 13825064995)) (node (lf 100616656707719) (lf 14027399367) (lf 3391763) (lf 13825253454)))) (node (node (node (node (lf 548883) (lf 16241279072) (lf 548883) (lf 548883)) (lf 11879653513) (lf 5436448843) (lf 3162407)) (node (lf 5301723143) (lf 132504104607889) (lf 66526963769431) (lf 3309923)) (node (lf 118207768879251) (lf 66524279136281) (lf 132506789404873) (lf 126454038577176)) (node (lf 35736342749209) (lf 1441187618644951072) (lf 2007157) (lf 113261912113206))) (node (node (node (lf 4764917767) (lf 131957099724906) (lf 4764917767) (lf 4764917767)) (lf 129205167022219) (lf 53331750412365) (lf 3424567)) (node (lf 88520417992841) (lf 133602810945683) (lf 136354006220952) (lf 3457393)) (node (lf 7896026205551489900690) (lf 136902151184565) (lf 7181459499) (lf 15704342556)) (node (lf 105563922088088) (lf 1630279) (lf 136905574121656) (lf 15369453626))) (node (node (lf 92919001391241) (lf 15906218155) (lf 131955422724240) (lf 3547567)) (node (lf 5570256915) (lf 7852171285) (lf 1089997568963535010) (lf 3219847)) (node (lf 17044376608787) (lf 12685107379) (lf 15906726061) (lf 128653464518686)) (node (lf 1482921) (lf 127008023044231) (lf 3227907) (lf 136352327729216))) (node (node (lf 11476885643) (lf 4362477609) (lf 48934106488855) (lf 3342675)) (node (lf 1237015) (lf 1396146124410372118) (lf 128108608643271) (lf 126453501706256)) (node (lf 18144022454287) (lf 12685107373) (lf 1990771) (lf 786467)) (node (lf 819747502366670982) (lf 14564335817) (lf 3490073) (lf 131955220676686)))) (node (node (node (node (lf 1335431) (lf 15704342629) (lf 1335431) (lf 1335431)) (lf 15637749897) (lf 1695823) (lf 3359023)) (node (lf 87420906365063) (lf 1080969475564830864) (lf 66526963769429) (lf 3457383)) (node (lf 100615582834823) (lf 66524816023593) (lf 136905372803273) (lf 136349643374616)) (node (lf 53330676293663) (lf 12953460897) (lf 136905641320629) (lf 15369420854))) (node (node (node (lf 10134610055) (lf 136355548954736) (lf 10134610055) (lf 10134610055)) (lf 1053944578863022218) (lf 53331750412305) (lf 3211577)) (node (lf 6493974569610265067656) (lf 133603213598867) (lf 1663131) (lf 3277173)) (node (lf 48930482233367) (lf 136902151184537) (lf 130307900334251) (lf 10603487262)) (node (lf 417827) (lf 98530627489893313900199942) (lf 942187) (lf 133053390143546))) (node (node (lf 1812062219) (lf 12684992653) (lf 12470512450370236071954) (lf 3211591)) (node (lf 10403094675) (lf 16443154611) (lf 893029) (lf 3416479)) (node (lf 32437673615371) (lf 12550758555) (lf 62129454063665) (lf 12214255651)) (node (lf 1876149) (lf 1035945575865442438) (lf 3326211) (lf 827459))) (node (node (lf 9664831626) (lf 7583703057) (lf 1540278906820018198) (lf 3490135)) (node (lf 47830836387863) (lf 12282388647) (lf 127558852821158) (lf 136349106503696)) (node (lf 1288047087694594062) (lf 1581243) (lf 64329148424243) (lf 15436374118)) (node (lf 3288670247) (lf 14564270217) (lf 3359007) (lf 14362124374)))) (node (node (node (node (lf 89070240874630) (lf 16241279077) (lf 89070240874630) (lf 89070240874630)) (lf 7181017131) (lf 1504245711217672206) (lf 3506479)) (node (lf 113810124955783) (lf 32439284424723) (lf 53332287234073) (lf 3309929)) (node (lf 118208171532435) (lf 101717107974297) (lf 9150666052579048063144) (lf 12482723868)) (node (lf 53328528777233) (lf 614467) (lf 2039929) (lf 133053121708086))) (node (node (lf 13355901063) (lf 7315234859) (lf 62128917192777) (lf 3244349)) (node (lf 7674638256168252850312) (lf 3825639475) (lf 193520556769360) (lf 3375481)) (node (lf 119307817394325) (lf 1531963) (lf 129758144512170) (lf 105563719991326)) (node (lf 1466531) (lf 127007486189767) (lf 2007277) (lf 117660629778496))) (node (node (lf 5033385995) (lf 2886000655) (lf 16309182611) (lf 3342667)) (node (lf 12013723795) (lf 12685058197) (lf 1941733) (lf 86871082516496)) (node (lf 12550660251) (lf 35738222026797) (lf 1657386792259289136) (lf 12885426211)) (node (lf 6912548903) (lf 5973352521) (lf 3514795) (lf 16241279043))) (node (node (lf 2080514063) (lf 62126769446953) (lf 118761685926038) (lf 3440993)) (node (lf 47832446984211) (lf 828762948696850582) (lf 1908841) (lf 100065759117336)) (node (lf 10671546511) (lf 1532063) (lf 134706483716307) (lf 16107462768)) (node (lf 3288670217) (lf 58829174317131) (lf 3490079) (lf 131955757547606))))) (node (node (node (node (node (lf 155655) (lf 15435874400) (lf 155655) (lf 155655)) (lf 11342766217) (lf 129206509461643) (lf 3260709)) (node (lf 5301723147) (lf 106114751733905) (lf 53332287348821) (lf 3162467)) (node (lf 84023517438318590189256710) (lf 35737953558553) (lf 108807751456828358694338600) (lf 117657945423896)) (node (lf 35736342749213) (lf 1441187618913452080) (lf 134156727894194) (lf 102266795671606))) (node (node (node (lf 2617368583) (lf 131956831289446) (lf 2617368583) (lf 2617368583)) (lf 102815948431499) (lf 114363102445710) (lf 3326259)) (node (lf 927828394254614662) (lf 133602945179827) (lf 136903761928345) (lf 3285391)) (node (lf 118209782145159) (lf 136901614297257) (lf 7315742795) (lf 786460)) (node (lf 53330676293649) (lf 11953940565911115726914) (lf 1693419987324829752) (lf 117660227125306))) (node (node (lf 110510650499207) (lf 11879686315) (lf 132505178546321) (lf 3473729)) (node (lf 1812127763) (lf 7852204085) (lf 106994141370980030466244642) (lf 3539321)) (node (lf 7969822190145161576584) (lf 3959840795) (lf 13429720636300764741676) (lf 10604027934)) (node (lf 1417379) (lf 127008023109831) (lf 3162371) (lf 128655746220096))) (node (node (lf 10403045515) (lf 1450033) (lf 7852433429) (lf 3539279)) (node (lf 7748434236364146507923) (lf 1396146674501828646) (lf 1612345848116297766) (lf 113259361976336)) (node (lf 10478020867438799962132) (lf 11658617006051033448476) (lf 132506990543024) (lf 13825761358)) (node (lf 127005875314855) (lf 14564270279) (lf 3162391) (lf 15369617486)))) (node (node (node (node (lf 9518817198302440800262) (lf 16643981408) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 15637815465) (lf 7315497035) (lf 3162411)) (node (lf 5301854223) (lf 864788446778294416) (lf 53332287348761) (lf 3342691)) (node (lf 87421443301511) (lf 35737953542169) (lf 132506789404841) (lf 128653061865496)) (node (lf 53328528793625) (lf 12953559225) (lf 66528306159701) (lf 117659958689846))) (node (node (node (lf 9597689991) (lf 133056611369066) (lf 9597689991) (lf 9597689991)) (lf 837764100167843978) (lf 62127843434573) (lf 3473719)) (node (lf 97317584773263) (lf 102816619585683) (lf 136354006106264) (lf 3482023)) (node (lf 7896026205551489900678) (lf 136901614280857) (lf 7181262891) (lf 16107044892)) (node (lf 105563922088080) (lf 47834058006599) (lf 136905573990584) (lf 126456320278586))) (node (node (lf 110511187435657) (lf 12685025453) (lf 1728595) (lf 3178821)) (node (lf 5570453523) (lf 12416622771) (lf 1089999767986790562) (lf 3244411)) (node (lf 17044376608779) (lf 12685107371) (lf 16175177901) (lf 131951999451166)) (node (lf 1876137) (lf 963883583378350214) (lf 3260675) (lf 13825065027))) (node (node (lf 13624369291) (lf 7583703081) (lf 1540279456911474758) (lf 3359063)) (node (lf 17044108140563) (lf 12416639155) (lf 128108608643239) (lf 128652524994576)) (node (lf 18144022421519) (lf 12953559221) (lf 7852679267) (lf 1335392)) (node (lf 1035927981128999074) (lf 15638077641) (lf 3522841) (lf 133054732320846)))) (node (node (node (node (lf 1204363) (lf 15705350250) (lf 1204363) (lf 1204363)) (lf 8560118009301034123400) (lf 1504246261309063238) (lf 3408175)) (node (lf 113809185431687) (lf 1466419) (lf 53332287332377) (lf 3506535)) (node (lf 118207768879239) (lf 66524816023577) (lf 136905372803241) (lf 10603446300)) (node (lf 35736342732825) (lf 106115557171377) (lf 16443662517) (lf 126456051843126))) (node (node (node (lf 11208351879) (lf 136355683172466) (lf 11208351879) (lf 11208351879)) (lf 1417261) (lf 62127843434513) (lf 3359035)) (node (lf 7674566190327676371080) (lf 6863008549520194945170) (lf 14161633435) (lf 3309941)) (node (lf 84628054252200188107210772) (lf 136901614182553) (lf 130307900137643) (lf 10940039198)) (node (lf 811043) (lf 98531217785703672605851654) (lf 942139) (lf 136351925076026))) (node (node (lf 2885804043) (lf 15906349229) (lf 16309215443) (lf 3293511)) (node (lf 12013707411) (lf 12685090997) (lf 958565) (lf 3383707)) (node (lf 10404224881745549475850) (lf 846779546229620890) (lf 1657386792527921232) (lf 12215148598)) (node (lf 1026919682631073954) (lf 1646665) (lf 3350935) (lf 15435874371))) (node (node (lf 11543879818) (lf 35737416605713) (lf 118211661586583) (lf 3539287)) (node (lf 47832447000599) (lf 12282388631) (lf 1044962122311188646) (lf 10200776728)) (node (lf 1288047087694561294) (lf 1581239) (lf 7718330419) (lf 15704342563)) (node (lf 3825541159) (lf 15638012041) (lf 3408159) (lf 15369683030)))) (node (node (node (node (lf 1105927) (lf 16242221170) (lf 1105927) (lf 1105927)) (lf 3959775243) (lf 113813078204559) (lf 3522863)) (node (lf 711647915559436422) (lf 63225878470707) (lf 66526963769369) (lf 3342697)) (node (lf 118209782145171) (lf 136901614297269) (lf 8855486620552901755048) (lf 12885426204)) (node (lf 53330676293661) (lf 680003) (lf 66527500640313) (lf 136351656640566))) (node (node (lf 13356032135) (lf 4094042157) (lf 62128917192721) (lf 3277117)) (node (lf 7674638256168252833928) (lf 4094074931) (lf 193520556769312) (lf 3424633)) (node (lf 6789122479188201341064) (lf 4094124083) (lf 129758144315562) (lf 10603749406)) (node (lf 1859747) (lf 113812943986823) (lf 16443613373) (lf 12885688384))) (node (node (lf 5033517067) (lf 166029477363750) (lf 133055269986450) (lf 3359055)) (node (lf 14161207443) (lf 16443154581) (lf 2007269) (lf 100065222246416)) (node (lf 12550627475) (lf 35738222026781) (lf 132507057856721) (lf 12886237248)) (node (lf 6912663591) (lf 7047094345) (lf 3547567) (lf 16643981379))) (node (node (lf 43432789811215) (lf 62126769446929) (lf 972895731106496662) (lf 3473761)) (node (lf 30238650327047) (lf 1515577) (lf 66528037642343) (lf 102264782405656)) (node (lf 720663361889681550) (lf 1499295) (lf 134706483716275) (lf 16241279011)) (node (lf 7046832169) (lf 58829174300683) (lf 3522847) (lf 133055269191766))))) (node (node (node (node (node (lf 155659) (lf 15704342624) (lf 155659) (lf 155659)) (lf 15637749927) (lf 15772246155) (lf 3309861)) (node (lf 2080497671) (lf 132504104607913) (lf 66526426882133) (lf 3228003)) (node (lf 87421443301523) (lf 66524816023607) (lf 108807751488355205353373736) (lf 10201333784)) (node (lf 53328528793629) (lf 1441187618913452064) (lf 134156727763122) (lf 105565330604086))) (node (node (node (lf 4764852231) (lf 133056342933606) (lf 4764852231) (lf 4764852231)) (lf 129205167038635) (lf 113813011087502) (lf 3359031)) (node (lf 44532435656719) (lf 102816485367955) (lf 136354006221000) (lf 3375473)) (node (lf 6715326495144419672198) (lf 136901614297241) (lf 7315742763) (lf 1875996)) (node (lf 88521357598865) (lf 1876169) (lf 136905641238713) (lf 12483035194))) (node (node (lf 92919001325703) (lf 12684992683) (lf 131955422773448) (lf 3506497)) (node (lf 5570224147) (lf 4094074901) (lf 133606435250403) (lf 3162491)) (node (lf 7969822190145161560200) (lf 3959775259) (lf 16175177963) (lf 15369224222)) (node (lf 1482915) (lf 118211393151111) (lf 3187075) (lf 131954281152576))) (node (node (lf 11476787339) (lf 4362477613) (lf 1761367) (lf 3277139)) (node (lf 99516071190675) (lf 1396146674501828630) (lf 1612345848116068390) (lf 117657408552976)) (node (lf 10478020867438799962124) (lf 12953559227) (lf 132506722107568) (lf 14362001443)) (node (lf 127004935774343) (lf 15638012103) (lf 3293463) (lf 126457662455886)))) (node (node (node (node (lf 1138823) (lf 15435874405) (lf 1138823) (lf 1138823)) (lf 12416524425) (lf 7315529805) (lf 3244331)) (node (lf 87420906365067) (lf 1080969475564863656) (lf 66526426882121) (lf 3359079)) (node (lf 100615985504407) (lf 66524816023605) (lf 136904835915977) (lf 131951596797976)) (node (lf 35736342749201) (lf 12953559217) (lf 13724904574675183108148) (lf 12214599734))) (node (node (node (lf 10134560903) (lf 136355146301546) (lf 10134560903) (lf 10134560903)) (lf 1053944578930204834) (lf 53331750412361) (lf 3506487)) (node (lf 114909770817679) (lf 133603213631667) (lf 1728715) (lf 3506545)) (node (lf 7896026205551422750854) (lf 106115288604825) (lf 13355929156955920744490) (lf 16241279004)) (node (lf 319523) (lf 56630687948871) (lf 136904768684216) (lf 128655343566906))) (node (node (lf 110512261243017) (lf 11879686285) (lf 47834460741651) (lf 3293509)) (node (lf 82814444134824463330082835) (lf 12685058227) (lf 827491) (lf 3277179)) (node (lf 32437673631771) (lf 12550824107) (lf 1080994218402152620) (lf 133051511095326)) (node (lf 1482925) (lf 1035941177416278150) (lf 3285391) (lf 14362001475))) (node (node (lf 13624500363) (lf 4362477585) (lf 1540279456911474710) (lf 3424599)) (node (lf 17044108140551) (lf 101717107957911) (lf 127008828350631) (lf 131951059927056)) (node (lf 17044242358287) (lf 12953559213) (lf 7852679251) (lf 1876131)) (node (lf 1035920284480454790) (lf 14027399305) (lf 3244315) (lf 136353267253326)))) (node (node (node (node (lf 1335435) (lf 16107044965) (lf 1335435) (lf 1335435)) (lf 1400875) (lf 1504246261309063182) (lf 3440943)) (node (lf 113810124972175) (lf 32439284441139) (lf 66526426865689) (lf 3539303)) (node (lf 118209782161559) (lf 94298575369917379513745432) (lf 132506789159081) (lf 1335324)) (node (lf 53328528777241) (lf 869298094524989600) (lf 16712114357) (lf 128655075131446))) (node (node (lf 13355835527) (lf 3288703019) (lf 62128917192781) (lf 3391803)) (node (lf 7674638247921714299016) (lf 8929043885775664726162) (lf 14094516378) (lf 3342709)) (node (lf 84628054252200188107210760) (lf 7084382990303170461848) (lf 129207851638955) (lf 100066161770526)) (node (lf 1368227) (lf 98531217821732469624815622) (lf 876603) (lf 12885450816))) (node (node (lf 5033287691) (lf 8707709976289488486540) (lf 14430134419) (lf 3342663)) (node (lf 14161191059) (lf 12416622741) (lf 1876195) (lf 83572547584016)) (node (lf 10671579283) (lf 1548349) (lf 1657386792527921200) (lf 12482723875)) (node (lf 1368103) (lf 5436416071) (lf 3449251) (lf 15704342595))) (node (node (lf 1171471) (lf 62126769446957) (lf 118761685926086) (lf 3318163)) (node (lf 30238650327059) (lf 100617327796375) (lf 127558852591782) (lf 86871619387416)) (node (lf 1288046537603203086) (lf 1581215) (lf 7718199347) (lf 15704809578)) (node (lf 2751782921) (lf 8560262142083443769480) (lf 3440927) (lf 126458199326806)))) (node (node (node (node (lf 1006706695) (lf 16643981413) (lf 1006706695) (lf 1006706695)) (lf 7181131819) (lf 114363102478534) (lf 3162419)) (node (lf 927820697673220230) (lf 63225610002451) (lf 136903762043081) (lf 3359083)) (node (lf 100615985488007) (lf 106115288719513) (lf 9150634525732254580904) (lf 548892)) (node (lf 35736342700049) (lf 811075) (lf 1693419988130267224) (lf 105565599039546))) (node (node (lf 7305658333200028598407) (lf 3288702989) (lf 132505178595529) (lf 3350935)) (node (lf 1204243) (lf 7852171315) (lf 193520556703776) (lf 3449251)) (node (lf 7969714099905612644488) (lf 4094124075) (lf 1062978719843958954) (lf 113260301500446)) (node (lf 434221) (lf 127008023060679) (lf 2007229) (lf 12885729344))) (node (node (lf 9597722763) (lf 166029477363726) (lf 7852433491) (lf 3440975)) (node (lf 12013756563) (lf 1499191) (lf 1892455) (lf 102264245534736)) (node (lf 12550627467) (lf 33539064438813) (lf 132507057856689) (lf 548899)) (node (lf 6912532487) (lf 7047159881) (lf 3178761) (lf 117661569302606))) (node (node (lf 5301739535) (lf 106114751766673) (lf 118761685827734) (lf 3490145)) (node (lf 47830836371463) (lf 35737953558581) (lf 62129454243913) (lf 105563317338136)) (node (lf 1318945) (lf 105565600006302) (lf 134706483585203) (lf 16241680498)) (node (lf 7046897705) (lf 12175328511995280900106) (lf 3178789) (lf 136353804124246))))) (node (node (node (node (node (lf 548875) (lf 16107044960) (lf 548875) (lf 548875)) (lf 12416589993) (lf 128656686538890) (lf 3326245)) (node (lf 43432789794823) (lf 132503030800529) (lf 53332287348809) (lf 3260771)) (node (lf 100615582834835) (lf 66524279136297) (lf 136905372803303) (lf 15369175064)) (node (lf 18144022437905) (lf 1441187618913386528) (lf 133605831098546) (lf 12214362166))) (node (node (node (lf 2617434119) (lf 136354877866086) (lf 2617434119) (lf 2617434119)) (lf 129204227498123) (lf 1712209) (lf 3408183)) (node (lf 82209907429036952849072136) (lf 133603213615283) (lf 119311374549144) (lf 3441009)) (node (lf 7895918115861830975622) (lf 106115288703129) (lf 7181459531) (lf 15435874332)) (node (lf 106113677861009) (lf 1867976) (lf 136905574121688) (lf 12483076154))) (node (node (lf 110511187370119) (lf 11611234445) (lf 114912791167120) (lf 3522881)) (node (lf 3422773267) (lf 7852236853) (lf 1053968771944571042) (lf 3187075)) (node (lf 1269787) (lf 11584825526706189451290) (lf 132507057873069) (lf 126454441230366)) (node (lf 1417385) (lf 127007486173319) (lf 3195139) (lf 133053792796736))) (node (node (lf 13624270987) (lf 7583703085) (lf 48934106587159) (lf 3293523)) (node (lf 12080816274) (lf 1396146674501730326) (lf 1612345298024710182) (lf 9664462864)) (node (lf 1302559) (lf 12685107381) (lf 1085497268139327664) (lf 14362632278)) (node (lf 127005875298439) (lf 13490512009) (lf 3424537) (lf 128656685744206)))) (node (node (node (node (lf 1204359) (lf 15436914790) (lf 1204359) (lf 1204359)) (lf 15637881001) (lf 5436448781) (lf 3309867)) (node (lf 113809185431691) (lf 1080969475564863632) (lf 66526426882073) (lf 3424615)) (node (lf 118208171548823) (lf 35737953443865) (lf 136904835915945) (lf 133051108442136)) (node (lf 53328528793617) (lf 12953526449) (lf 16712114419) (lf 12214640694))) (node (node (node (lf 11208302727) (lf 133057014022256) (lf 11208302727) (lf 11208302727)) (lf 1053936882281627786) (lf 62128917192783) (lf 3522871)) (node (lf 97317584773257) (lf 133602945163411) (lf 1728667) (lf 3539313)) (node (lf 1253401) (lf 136902151184553) (lf 130307900334283) (lf 16643981340)) (node (lf 352291) (lf 56630151012359) (lf 1121530463204868280) (lf 131953878499386))) (node (node (lf 1138699) (lf 15906250925) (lf 12470512451469814947906) (lf 3342661)) (node (lf 10134659219) (lf 12148170901) (lf 860261) (lf 3342715)) (node (lf 32437673615379) (lf 12550824091) (lf 1974385) (lf 136350046027806)) (node (lf 1876141) (lf 1035945575462789254) (lf 3293443) (lf 786499))) (node (node (lf 95117487743115) (lf 7583834161) (lf 1540279456911376406) (lf 3473751)) (node (lf 30238650343447) (lf 12416639143) (lf 127558852821190) (lf 133050571571216)) (node (lf 1288047087694594070) (lf 864795044787683500) (lf 7852679219) (lf 15435874339)) (node (lf 1384489) (lf 15638143177) (lf 3391773) (lf 14362083414)))) (node (node (node (node (lf 1335443) (lf 16108003440) (lf 1335443) (lf 1335443)) (lf 3959791659) (lf 1504246261309030414) (lf 3457327)) (node (lf 113810124955787) (lf 63225610018867) (lf 66526963769417) (lf 3211625)) (node (lf 100615985488019) (lf 94300641405253634983526424) (lf 136904835670185) (lf 12214255644)) (node (lf 35736342732817) (lf 581699) (lf 1117027414004498612) (lf 131953610063926))) (node (node (lf 11208417415) (lf 4094009387) (lf 53331750395921) (lf 3522875)) (node (lf 7674638256168252850316) (lf 1482805) (lf 53332287299617) (lf 3252619)) (node (lf 101715094462601) (lf 9150449853405433594024) (lf 129758144512202) (lf 102265185058846)) (node (lf 1400995) (lf 118211393167559) (lf 207815348928570) (lf 113262583201856))) (node (node (lf 2885902347) (lf 3288653839) (lf 133605092909203) (lf 3244363)) (node (lf 10403111059) (lf 16443187381) (lf 1908965) (lf 9663905808)) (node (lf 10671579275) (lf 35738222026805) (lf 1657386792527724592) (lf 12483584058)) (node (lf 3691323431) (lf 7047028807) (lf 3482023) (lf 16107044931))) (node (node (lf 17043571204107) (lf 35737416572945) (lf 972895731106496662) (lf 3375457)) (node (lf 47830836371475) (lf 12282290327) (lf 127008761233574) (lf 10939990040)) (node (lf 10805829787) (lf 1532087) (lf 63228563054643) (lf 16107044899)) (node (lf 3825606697) (lf 1663051) (lf 3473695) (lf 128657222615126)))) (node (node (node (node (lf 2617319431) (lf 16644874360) (lf 2617319431) (lf 2617319431)) (lf 7181000715) (lf 936862535504150670) (lf 3277107)) (node (lf 927828394321764490) (lf 92487031301390908245950482) (lf 119311441666201) (lf 3244397)) (node (lf 118208171532423) (lf 136902151184567) (lf 9150666052578913616040) (lf 13825064988)) (node (lf 53328528744465) (lf 696393) (lf 1693419988130267192) (lf 12482797626))) (node (node (lf 9740205152083657170950) (lf 7315267629) (lf 114912858284177) (lf 3375425)) (node (lf 1812111379) (lf 4094107701) (lf 1585320401054597152) (lf 3473785)) (node (lf 7969822190145161576596) (lf 4094124059) (lf 129207784521898) (lf 117658348077086)) (node (lf 10773348927599370633250) (lf 118210990497927) (lf 1941693) (lf 15369502784))) (node (node (lf 11476770955) (lf 166029477330958) (lf 7852466261) (lf 3457359)) (node (lf 14161240211) (lf 31339772796951) (lf 57731273252903) (lf 105562780467216)) (node (lf 837756402512576650) (lf 35738221977629) (lf 132506990739664) (lf 1335363)) (node (lf 88859811120682653817520134) (lf 5973286921) (lf 3457297) (lf 13825212494))) (node (node (lf 2080497675) (lf 132504104607917) (lf 118211594469526) (lf 3514795)) (node (lf 47832447049751) (lf 66524279136309) (lf 66528037642281) (lf 10201096216)) (node (lf 18144022470681) (lf 1581121) (lf 133605898215603) (lf 16643981347)) (node (lf 11879653543) (lf 15772278987) (lf 3195173) (lf 827488))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1b9a41ac45308e9 0x13442a1483784e2 0x9c413786de89a3 0x20ee21784129073) (w 0x108241ec3e9074d 0x156241fc42507c2 0x1e412e48419072 0x2116369868c9087)) (q (w 0x18fc2f8c6d30be1 0x1852424c16f108f 0x2136347884b8d7a 0x213e40184fb1015) (w 0x1c32428c6d30c7d 0x214e41888070936 0x191a42ac0650135 0x215e1c486478bb6))) (q (q (w 0x216634786bd0be9 0x17e41c485d90c89 0x217635e86ba90b7 0x21862cf885f8c82) (w 0x1af435348638712 0xfa425548658d76 0x21a626284ee90cf 0x1842435c49f074d)) (q (w 0x1af433c486d8da6 0x21be25f86bb8d76 0x64425f48718b42 0x21d627d859c90e7) (w 0x5cc43bc5f10ced 0x21ee36986b890f3 0x1ae243ec6d30ced 0x21d4270887f908a)))) (q (q (q (w 0x1b4c319488189f6 0x1d2c21d86d88c67 0x193433a86049107 0x175c3484885837e) (w 0x18464288610910f 0x147a428c87b0c49 0x20f4211487b840a 0x222e36986a49113)) (q (w 0x17ea446c43f074d 0x1adc34f45fb8bb6 0x150e0df85430c02 0x1a92447c1db04b5) (w 0x9bc1c4489190da 0x185c35585f69127 0x225e1ad872a912b 0x107244cc3a90845))) (q (q (w 0x44c23e489b911a 0x210627d8840913b 0x227e39b821d04b9 0x22860c8818d0dcd) (w 0xe2425f859b0ab1 0x228e31f86770d4a 0x22960dc82b10031 0xb8a30ec6c70c39)) (q (w 0x13fc2aa48a7860a 0xfa423e44ff84d6 0xf841d348a987c2 0x22b644a81709157) (w 0x22be19e833f04c2 0x22c60c580ef02e5 0x1702459c2cb0565 0x18fa45ac2450492))))) (q (q (q (q (w 0x15142af46338c66 0x1c7c1ff8728916f 0x22ee2a2853a9173 0x161245ec4a10b59) (w 0x151429b48bf8b1e 0xe1c42381729183 0x231628885a69187 0x19f2463c7670031)) (q (w 0x232e32288c98cfe 0x233e1c388cd897a 0x198232fc6ab0cbd 0x234630c86618cfe) (w 0x12f2469c5d50c51 0x1b4431a48d590ee 0x1d6e3ad80188c6b 0x623b5c76b0031))) (q (q (w 0xf0c20e47578eae 0x2366465838691af 0x97c30bc5d70c2d 0xdbc2e048db8c86) (w 0x73c0e884d909b6 0x1db63b6801891bb 0x1b4c31248df874e 0x238e42882e691c3)) (q (w 0x18fa472c85f0b41 0x23a617388e791c2 0xb9c475c5d90c59 0x1af433648ed8bf2) (w 0x11bc477c5f50cdb 0x19ae369866a91e3 0x1aba479c8d30be9 0xba247ac5590bb6)))) (q (q (q (w 0x6247bc5f911d6 0x176c30d47538ea6 0x197247dc25f11f3 0xc143fe48fd8cda) (w 0x1e6a47fc7b90f16 0x24063c6878b0912 0x17e2481c66b0ced 0xc1440545d98bb2)) (q (w 0x17fa2fcc78d0f76 0x24160df86310d92 0x180c15085cd0c3d 0x1fcc3b381d28b9b) (w 0x1d9e32583a28c3f 0x241e26c84db0b81 0x174e0df85d30c0d 0xb061d182c11109))) (q (q (w 0x160a303c58f0b55 0x11e2442c4d509b6 0x25c3ad490988aa 0x163c2c1490b8f6e) (w 0x243e2628538921b 0x62488c8db070d 0x1b4c32d491382aa 0x139248bc677122b)) (q (w 0x163c2d349198d1e 0x247632f85f69237 0x18a22eac5d51231 0xb6407346299096) (w 0x1074033809a9097 0x23c40b949198846 0x248635e865c923f 0x248e3d5835b0e4d)))))) (q (q (q (q (q (w 0x2496396835b0f61 0x5ca493c4fb09c9 0x241418b492990b6 0x241606880e6862f) (w 0x39a3b1c7630031 0x136c2c0492b859e 0x22540b9492d89aa 0x6d40f6492f84be)) (q (w 0x7fc102856483db 0x15841f5851c9263 0x53439349338ac6 0x16a249ac7ab0e8e) (w 0x159249bc4d709b6 0x1aa249cc3e907de 0x94c29d493b8bae 0x1b4c34e4253848a))) (q (q (w 0x1b4e1e384228d3b 0x155249ec26d0711 0x83c499493f9122 0x71c0e683369283) (w 0x101e20384b49287 0xf24a2c20103d5 0x21ac23b4947878a 0x252e1e284249293)) (q (w 0x9824a6c4270845 0x1b1c2e146298c52 0x253e0df800b0bfa 0x167a10fc219043e) (w 0x162c2d0495189f2 0x1cdc04a86dc8b17 0x126c2d049538f42 0x20b418287c292ab)))) (q (q (q (w 0x974308838692af 0x17142e1800a92b3 0x17161f083ce8b87 0x168a4adc0390845) (w 0x10824aec2e710a2 0x1c422e2c4250b8a 0x7aa4afc303060a 0x10f41d341eb836a)) (q (w 0x176e2ed863692c3 0x14da31bc3090b41 0xc244aa49638982 0x259624d886f12ab) (w 0x13224b3c1db09cd 0x18aa264c1bb09aa 0xffc21249698bae 0x194033853e92d7))) (q (q (w 0x25be182838892db 0x25c621d82710ab1 0x14e24b9c4fb0b45 0x222c32d49758a8a) (w 0x175e2eb86428cb7 0x222e0ff8209128d 0xe242ebc5d70d51 0x251e43581428d53)) (q (w 0x9724bbc3050e71 0x115425a493f927e 0x239c172497982b6 0xe9a4bec38512f7) (w 0x25a4348497f876e 0x25a621e84228d23 0x9724c0c5090abd 0xffc25a49839122))))) (q (q (q (q (w 0xf9c1f28212930b 0x9bc13686ec930f 0x262e18487c89313 0x11f24c6c3b90845) (w 0x114c25a498f876e 0x264e35e868e9323 0x167a4cac3c30849 0xec23f48e391c6)) (q (w 0x22a41d34997806e 0x1edc04c890a9333 0x158c105851c9217 0xf1423f451d8abe) (w 0x26761f183a69337 0xa3e14881c7051d 0xa46272869105cd 0x146a4cfc2cb0669))) (q (q (w 0x26862d385ab041e 0x186a4c1c9830aad 0x1bdc00c461b91ea 0x23d646982e48def) (w 0x268e14a8299129d 0x160a0e0c1c10031 0x13e42d449a58982 0x131e26a84c6934f)) (q (w 0x12fa46cc8d90975 0x19fc35649a98876 0x26ae22984788d5b 0x107244ec86b1139) (w 0x122c25d49ad87fe 0x169c10785aa935f 0x11fc1f184789363 0x26d647383889367)))) (q (q (q (w 0x6fa4dbc0790db5 0xaf42b785cd8b9a 0x16cc229882e9373 0x26f6477846c9377) (w 0x21dc25d49bf82de 0x270e078816e9383 0x13d24e2c2ad0b0d 0x16024e3c3eb07c2)) (q (w 0x23cc0b949c9898a 0x23941c249cb85ca 0x105448b84b8939b 0x141c2b249cf885e) (w 0x274e48184be93a3 0x13e42b249d588de 0xe242d189d784c6 0x21dc25f49d98626))) (q (q (w 0x5ba4eec17113b7 0x21bc2d149df829a 0x23c2437c4fb0936 0x270e4e180f10916) (w 0x24624f0c3c308fd 0x10824f1c4230066 0x19f24f2c06b00c6 0xab42c1467d8d5a)) (q (w 0x13f421c85528d5b 0x279e48b841289fb 0x23ac33849e9897e 0x27ae47982e491d7) (w 0x154a4f6c9db02dd 0x23c40b749ef885e 0x27ce0ff81ec93e3 0x1892327c64f0745))))))) (q (q (q (q (q (q (w 0xb9425d862590fa 0x27de03a817293eb 0x18ba338c67f0ce1 0xe423c462f8c92) (w 0x109c20e49f988ea 0x108401a841c93f7 0x27e41e6847493fb 0x10744fe83ce93ff)) (q (w 0x280e21785569403 0x192a502c0ff02dd 0x192e1d186830d8e 0x11b2503c4fb09c1) (w 0x16b2504c6790cda 0x282e28784f10402 0x13c2506c2eb0b05 0x28462878a0f83c6))) (q (q (w 0x13da509c3c709ed 0x169a43dc4ef10f6 0x163c2c04a158a0e 0x8541fb853a942f) (w 0xe8e32683a29433 0x1672326c2290a75 0x245c25e4a1b8d76 0x287e03d8a1d882a)) (q (w 0xb92510c15d0969 0x24843474a2381fe 0x1a3643e868c8d1f 0x11d243ec3ad1075) (w 0x141c2af49218786 0x1ee03d8170944b 0xe22513c3a9082d 0x34c4954a298606)))) (q (q (q (w 0x131e0dd84c69257 0x165a0f4c1b503d1 0x6ec265459789b6 0xad60dc82b48997) (w 0x8b2115c1b70455 0x6dc117422d836e 0xace0dc82b2845f 0x1532118c1b70461)) (q (w 0x135c28c454d89b2 0x146e26b851a8a33 0x22ca28fc4d70a3d 0x6d44a248b38372) (w 0x14062678500928b 0xed22c6c4d30b19 0xe641fe43b5872e 0x8860d7822087fb))) (q (q (w 0x1412281c4cf0a05 0x6c41504505899e 0xa7e0d8829e8543 0x113a228c39b08a1) (w 0x6b40ef444f8736 0xece1cb83b283bf 0x130a1d8c3970761 0x1e0448944c38366)) (q (w 0x26e626989b89227 0x2a10fc1af043d 0x174400545cf8b9e 0x171e2e3800a8ba3) (w 0x2a2e4c5c90015 0x1784066400b8b96 0x172e2fe81be819b 0x6fa2f0c5ff037d))))) (q (q (q (q (w 0x180c0df45fd8c02 0x6fe30281be8bff 0x16da300c6cb0b6d 0x1b3c2db46038d9a) (w 0x16de36285b68c0b 0x3322f7c6d10bdd 0x1af42f340cd8da2 0x177e35585de8bcf)) (q (w 0x17aa2f4c67f0bd1 0x1b1c34145eb8c92 0x178e36385e28c93 0x182a304c6c70c11) (w 0x1b1c2db460b8d8e 0x171e36485c68b6f 0x1a122f0c6c90bc1 0x1adc2e4467f8d6e))) (q (q (w 0x17f635b85fc8b93 0x2a341c6a30d0d 0x1a8c2ff400b8d46 0x179633a85e48bff) (w 0x199a329c6750ca5 0x19d42e746678cea 0xe8e33a83a28b9f 0x1742311c63d0c45)) (q (w 0x6d400c45d18c7a 0x7160e28018836b 0x620ddc1bb0031 0x6e400c41b7836e) (w 0x70e0e180188373 0x6231ec75f0031 0x1dc400c46758e66 0x1a1e3be80188d0b)))) (q (q (q (w 0x62351c7790031 0x1e0400c46ab8e2a 0x663ba80188d6f 0x74a008c01103a5) (w 0x5c0e94015802a 0x13341ce84c2802f 0x130e26a84ca83a7 0x270a265c1b11371)) (q (w 0x79c15944cd8316 0xbb617688b28d7b 0x1b1600a80110371 0x155a363c35b0709) (w 0x173c31046c98bae 0x1b3648e81708d97 0x24ec2ab46cf8832 0x1c562e8868a8da3))) (q (q (w 0x168a399c065045d 0x13e43afc38910be 0x1dc62b1855f04c6 0x2692366c6cd0829) (w 0x3c44df47758526 0x1df6079846c8ef3 0x1a623c0c0330369 0x1a5c28043a38746)) (q (w 0x1d444c46998bc2 0x175c2ac485f88de 0xeb427048998712 0x26e601a847e934b) (w 0x11aa4e1c19b11b1 0x941da4a2b9206 0x28be0d08384945b 0xef4518c50909dd)))))) (q (q (q (q (q (w 0x157a51ac4c51467 0x158251bc3e507c2 0x50251cc56307d6 0x28b42094a3b85b6) (w 0xa242b24a2d882a 0x28fe2628536947b 0xa8c520c5930b05 0x15401085d09487)) (q (w 0x19a4522c4170826 0x11ac23780c508a2 0x104c02a83fc818b 0xea423e4a47882e) (w 0x292e2e9869a9493 0x157a526c509074d 0x232c25d4a4f8b72 0x13d2529c38514a3))) (q (q (w 0xef428489b305ee 0x295602785c29367 0x26aa52bc3bd074d 0xf942784a59822a) (w 0x282425d4a5b89ee 0x29761ad89c29413 0x11d252fc3c908f9 0x23540b74a61946e)) (q (w 0xfa41f788b694c7 0x299e2b782e494cb 0x29a6317829305c9 0x29862a28a6514c1) (w 0x29ae2c982a70b05 0x39a536c5090991 0x33e0a18145019e 0x1ad2537c5450ee1)))) (q (q (q (w 0x47c52f4a718ba6 0x13bc01d81e894e7 0x16b4177803b89e2 0xe9a53ac4f11416) (w 0x12741d34a778a22 0x29ee28684ee94f3 0x16b253ec4a3074d 0x141c53a4a7f8662)) (q (w 0x165418d85a89503 0x2a161a585389507 0x2a1e0c580f113a9 0x143c544c3230b59) (w 0x158410385ac9517 0x161a546c5450a26 0xa042b34a8f88b2 0x2a4e33e84bc9523))) (q (q (w 0x161254ac3ef074d 0x16a254bc591054e 0x192c0e94a99952a 0x2a6e2a585c08c97) (w 0x49254ec6490b95 0x82c28d4a9f801a 0x2a8e1e184ee9543 0x14da552c2490455)) (q (w 0x1df2553c5450992 0xbbc0f4477d8916 0x2aae28683a69553 0x155a556c5b90b4d) (w 0xa41d94aaf8cfa 0x1292558c46d08d6 0x1aec25d4ab394ca 0x9d413c85d28d77))))) (q (q (q (q (w 0x15c62b882e484eb 0x7a255ac0ff02e5 0x114c2c04ab78066 0x2aee27c84f49573) (w 0x108c55ec3b9074d 0x2b062018420957f 0x2b0e22b811b08f1 0x2b1622c815b0969)) (q (w 0xe9a563c97f1069 0x215c3404ac994ca 0x2b2e103856490af 0xaca566c3ef0949) (w 0x151451c42cd859a 0x2b4633e84be959f 0xea44a64ad38aa6 0x284a56ac075129b))) (q (q (w 0xf1c27a4a1383ce 0x36c4904ad783ce 0x8aa56cc3c308fa 0xfbc43d4adb8806) (w 0x286c25f487b89de 0x2b7619985ac9437 0xee453d4adf8a1e 0x2b86163859e94f7)) (q (w 0x26a4571c67d0ab1 0xeec2114ae58876 0x2ba627d855895cf 0x2bae22983b708e9) (w 0x169a576c5950b55 0x3bc4e54aef907a 0x2bce2c985c095e3 0x2bd601b80db0369)))) (q (q (q (w 0x88257bc3c508f9 0x12fa57cc5cb0c16 0xb0257dc31310ae 0x7dc11e840f08c2) (w 0x12d20b1c16502c6 0x1e320b2c3ff08b2 0x106c25a423d8336 0x1e6a160c45508fe)) (q (w 0x267423f440f8626 0x131429f441b88f2 0x2bf6217878c88c3 0xf1457fc88908f9) (w 0x126c1898a529603 0x2c16308825c9607 0x2c1e0a781510ba1 0x2c2613282690b95))) (q (q (w 0x2c2e1328269037d 0x1e4400b80150ea5 0x2c3e18885d2961b 0x14fa586c0111619) (w 0x6ac09d4b118992 0x2c561ba87349627 0x2c5e0d1818f0f0a 0x163248fc0f1123d)) (q (w 0x245c20a4a7194e2 0x2c363c88b0c9633 0x1d7e13784fb0ebd 0x21fe2d1887f09c9) (w 0x1d4a58dc85d10e9 0x2a3a58ec093011e 0x160a58fc753114a 0x1d4a590c2a70b22)))))))) (q (q (q (q (q (q (q (w 0x1632591c0d713ca 0x154a359c2bd0d66 0x198421584130816 0x102e42286a50d26) (w 0x108a592c1990e25 0xd4a1e2c3c50126 0x10f420e4b278b7e 0x2cae16882b49653)) (q (w 0x2cb623a8af508f9 0x13dc27c81d512b9 0x186c12f4b2f89de 0x23a647483888c37) (w 0xaca598c0d90371 0x2cce2c3858105a2 0x11e41e6c3e30799 0x114c2c34b3588fe))) (q (q (w 0x16041688586966f 0x8dc4a742d188a6 0xb4415985869673 0xc0c4744b3b88a6) (w 0x13dc10281e891d3 0x2643694b3d89de 0x14fc5528536967f 0x2d061f784f4954b)) (q (w 0x10825a1c3c309ed 0x2cf2455c4251156 0xffc29f4b458786 0x7740ec894e968f) (w 0x2d2613886dc83bb 0x207a5a5c5410a75 0x182c2e54b4d926e 0xa6e14d82e2969f)))) (q (q (q (w 0x135426b8aa3101d 0x28a61378a2896a3 0x96a57fc3c315fd 0xf0c27a46118c22) (w 0xfbc1f2847c96a7 0x18fc47082e296ab 0x11e401a83cc96af 0xd427b43cd88fe)) (q (w 0x114c2614b598066 0x2d6e01a8b5908fe 0x2d2a5aeca5708fd 0x116c5104b4b842a) (w 0x2d861bd878c96bf 0x2d8e10b821b129d 0x25a25b2c1db1005 0x141c27849698776))) (q (q (w 0x2da61dc8b4096cf 0xf3a5b5c3e5079d 0x14442af43cf87c6 0x14e42a486c496db) (w 0x22cc16584d7069a 0x2dbe2d589b10b4e 0x160c1a684ad0a7d 0x2a625b8c58f0b02)) (q (w 0x2dc415988b303a2 0x160c2c080e116de 0x9bc49f4a998b1e 0x1f404586d8927f) (w 0x1cf403c86e296df 0x10bc5694b7196de 0x2d965b2878c95a7 0x2c662178b19097d))))) (q (q (q (q (w 0x1b7a5b9c0ff08d9 0x2dd63dd8739031e 0x1e8439e814d0e3d 0x1d2c0a6872a96ef) (w 0x3bc4944b798f5e 0x2df607f89ca96f7 0x1eda5bfc42f0829 0x15542178b8184de)) (q (w 0x175432e45538aa6 0x2e0e1d6887d0bab 0x2e163db808b0e71 0x206c00a80110d0d) (w 0x540088756970f 0x19d25c4c0170f52 0x5c3a28011002a 0x165c2e04b8b8e8a))) (q (q (w 0x5400b875a971b 0x12f25c7c7bf0022 0x1aec2d04b918862 0x2e561e3803c9727) (w 0x13da5cbca5b0795 0xeb43dc4b99898a 0x13142784b9b8f82 0xda42a48b8c973b)) (q (w 0x2e8642284e2973f 0x1fa25d1c5490a71 0x10525d2c4310876 0x15142b04ba7922a) (w 0x2eae22b8b349753 0x2eb6194832f0021 0x17025d7c9150831 0xeb43c44bb18b1e)))) (q (q (q (w 0x2ed603980b09767 0x1145dbc0e70275 0x15342e04bb98216 0x11e44fc81249777) (w 0x2efe5ab8382977b 0xfa5e0c53b0e91 0x158200fc3df003e 0x24c33a403f840e)) (q (w 0x10bc25e43df811e 0x2f1627d85549787 0xf844984bc784de 0x2f2628a84f109de) (w 0x2f2e14082871715 0x2f360d3804b0279 0x2f025e7c5070ac1 0x97420a83f70a56))) (q (q (w 0x1a0433b88f9122a 0x98c1218b71097a 0x152c38981991472 0x10f439e8741084e) (w 0x1d141d384430db2 0x16541b385c09783 0x2f4e53b856497a3 0x156c5774bd58e8a)) (q (w 0x215c25d4aef8e8a 0xca437a87390342 0x16a42408a7d05f6 0x215e2ca87450b4e) (w 0x2f54131855d0e82 0x2bbe2ca8bd115de 0x26c42d685b9007d 0x144c565403f8a26)))))) (q (q (q (q (q (w 0x2f563a2883d1597 0x20f45ea8a4f0b51 0xfe2898745007e 0x2e2a527c5b10e99) (w 0x2bbe577803f807e 0x163c5eac5b30e99 0x2bbe4d88aef0e6e 0xe9a5ebc5950b4d)) (q (w 0x2f6e2888bd98e8a 0x2f5a5eec5450b81 0x2bbe5778b8b17b6 0x1d042b2826310ad) (w 0x2bbc01f8745107a 0x110c1d3403f97b6 0x13145068a9890af 0x2bbe1f7851e941b))) (q (q (w 0x2f5e1f783e310d1 0xf2a5edc7451579 0x1b411543cb96ba 0xec1f283ca97bf) (w 0xabc06c8bdf038e 0x13143a2800f01c2 0xf041d343cb97b6 0x1b43a283cb0cea)) (q (w 0x116433a434d869a 0xd342c383a70782 0xd36262874500da 0xf2e22c84050ce9) (w 0x16025f0c8d104bd 0xf041e58be38b72 0xe9c262834d0a72 0x98c05a434d8e8a)))) (q (q (q (w 0xf2e130825b16e2 0x2dbc20b84310e81 0xea5f2c0b50db2 0x2f940ff8b8b1486) (w 0x17c1e586190cc2 0x92439e83a912da 0xd3429f8215147e 0x2f6c1f383e507c2)) (q (w 0x13145ec8a5b03aa 0x19d422c8be280bf 0x28fc5ec83c100be 0x243a02fc4c5069a) (w 0x28445c58549116a 0x163c54c85830546 0x290c5c5434d898a 0x8140068227167a))) (q (q (w 0x17c43484c509ee 0x160c153822a8797 0x9245c58a118b26 0x21a426284f7040a) (w 0x28425ecc3cb00be 0x28461e584c5039a 0x2cf235ec6bd0ce9 0x13dc35e800f055e)) (q (w 0x8941e58a8f0d7b 0x13dc1028a111716 0x2f6e02f8869098a 0x1d025e0cbc10ac5) (w 0x21b435285590876 0x2d436c827104b6 0xfac1f9867516b2 0x2f043a5851f17b6))))) (q (q (q (q (w 0x89435e85830b1e 0x28445c58243048e 0x13e410a83cb17b2 0x131427b820503aa) (w 0x16321e5c05f10d2 0x99c2e984950d6a 0x155427f85a30b3e 0x18ac470893b0d72)) (q (w 0x50437a830905c6 0x1d0c3988b3d006e 0xb3c39a84f703aa 0x160c14982a30596) (w 0x2e2c1f982b70b26 0x1d3c3a5851f10f6 0x1d141a685450a92 0x13dc10284f90ad2))) (q (q (w 0x14e42a0805f10d2 0x11f202fc4c50796 0xffc210434d85ee 0x1ecc24786fa8797) (w 0x1e6c24786f8892b 0x28461f5851e8d7b 0x2f06244848f0e09 0x2f04388848b1015)) (q (w 0x1fbc24d87029783 0x2f6e24d86f497b3 0x2f665e08bd90ff9 0x2f8e380848b0fb9) (w 0x2f9623a83e513fd 0x2f9e402848b0e15 0x1d225f4c4890f91 0x227c12e84151432)))) (q (q (q (w 0x1b6439e8b710862 0x286602f874c913f 0x2eb400a80170031 0x2eb619783291026) (w 0x2fae23a83e50b59 0x136c26b84a70b4d 0xdec39b4bed874a 0x68c3a04bef86ee)) (q (w 0x1e22450c8a10db2 0x1e625f8c797085e 0x22c3c44bf38b66 0xd6c0cd88ce97eb) (w 0x2dd64508b74919f 0xf7a00fc1f5003d 0x5c36241f5812a 0x1ace2b786b287bf))) (q (q (w 0x2faa362c1cd173d 0x122c5434b9f893a 0x2ee60e48bb8950f 0x2d6a0eec1ad03b9) (w 0x340504b5b8062 0x3c095409f813e 0x3c5dc40a18252 0x4ae0d08b028253)) (q (w 0x105a2a6c2490a99 0x2c0e1d6843100fa 0x26e25c4c7a91711 0x3c0af49b98062) (w 0xffc4554bb9801a 0x2fde1d684e497d7 0x2fe626b84d90ac1 0x1c6a5fdc58f0b51))))))) (q (q (q (q (q (q (w 0x296c28f4bfd832a 0xdb430f4bff89e2 0x2f7e5ef85369803 0x90c1154c038a72) (w 0x30164878a3f00da 0x140a603c3930b81 0x2644b445039496 0x1b9c21987de9497)) (q (w 0x1d1c27d874e8867 0x5400b86b69813 0x13da605c81f0022 0x100c2e24b97972e) (w 0x15fc25a4403801a 0x35c0924c0d8986 0x165e2cb8a9a981f 0x6ea038c07104a9))) (q (q (w 0x13540088015002e 0x304e00b81b49823 0x1e2a31dc5ff0c75 0x13ec2cf46bd8d7a) (w 0x305e22989f8982b 0x30660a581490ba1 0x13d2510c4051441 0x1b6260dc4c70792)) (q (w 0xeb439e4c1d84e2 0x3161d680c4983f 0xc2424780f312b9 0xc6c1918c1092bb) (w 0x45c08e86f69843 0x540088018822f 0x6da08ec813002e 0x1d8a611c0170022)))) (q (q (q (w 0x1f8c00b80150022 0x1f940ed8788984b 0x16b441e8564984f 0x72c14285131853) (w 0x16645a68c289857 0x30a62cc8b4d14ee 0x30b62e0855d0b51 0x2022426c84d04bd)) (q (w 0x30a2617c5b10976 0x141c01d4c2d985a 0x25d42d8811c9863 0x540088b87036e) (w 0x163c2ca8c11002e 0x9fc6158c2d09b6 0x16cc5c44c299852 0x24345c38365185b))) (q (q (w 0x2d3400b8c1107be 0x30a41b5836d0b32 0x29f42d74c299856 0xe8e1d185049857) (w 0x4742da83711711 0xcbc19485450a96 0x25d45d645059852 0x30ce4868b870b62)) (q (w 0xcbc60881b9036e 0x30ca61acc290652 0xc7c19c88b30456 0x30a4194832f1822) (w 0x30de1b285c09867 0x4426d8c330f52 0x30a41978329186a 0x301c5d44c338a0a))))) (q (q (q (q (w 0x24345c385b1175a 0x136c26b8c371166 0xc7c2828c33002a 0x30a4194832f1822) (w 0x135c1c98560863f 0xcbc282831f002e 0x136c2e08c290652 0xca4282831f002e)) (q (w 0x2a6a18fcc29065e 0x9fc61485610b4a 0xc7e282831f06da 0x1faa038c23100e1) (w 0x16c43d6423180fa 0x3bc38143938b66 0x76c148450581fe 0x5c008876a8523))) (q (q (w 0x3c43d14bad802a 0x1e2a603c6fb0e6e 0x141628286f901e2 0x61e0c3818b0dcd) (w 0x2e1a5d6c8011759 0x76c4974b87802e 0x97446884149853 0x1e6c0ed882691a3)) (q (w 0x30d622085649867 0x20d261cc4530835 0x20d261dc3e507de 0xe9a61ec3e107d2) (w 0x22c43c4c3f9876 0x22c20c4c419786 0xb9a622c3ad1887 0x14c59c4c4781fe)))) (q (q (q (w 0x2f1a624c25f04b6 0x138a354c26f0d52 0x1dd22b5c59f0ad6 0x167c45384e30b12) (w 0x1dd642e88d31326 0x138a625c2251745 0x85412d46918d22 0x313e1378386989b)) (q (w 0x314618181890709 0x30c629c29905d1 0x42408981b698ab 0x316604587de98af) (w 0x24a262dc08b125d 0x1ad262ec26d00f2 0x135c2d346238c46 0x20e43e24c5f89b6))) (q (q (w 0x81c1464c619312 0x2cc104828c98c7 0xccc6124c65816e 0x25ec5144c678656) (w 0xeb420b4c698606 0x1514144856298d7 0x1ff45ec8afa98db 0x1cfa57dc7030fde)) (q (w 0xffc3ee4c6f80f2 0x28be1898a2e98e3 0x14fa029c0530441 0x14c12f4c73880a) (w 0x75452d405384b6 0xd641ab8b0e98eb 0x2c3e13783871126 0x31de18382ff0ba5)))))) (q (q (q (q (q (w 0xe9a63cc0750795 0x26b43ee4c7b94b6 0x6ea63ec427085e 0x1b941e58093011e) (w 0x109c217843b0fba 0x320646484bc98ff 0x1b4a641c0750845 0x100457a4c858126)) (q (w 0x32261ff89fc990f 0x322e04784010841 0x1fba646c5070b51 0xca42d54c8f8322) (w 0x3ec2e14c918b22 0x32562858ba89927 0x1fda4a8c58912a1 0x12443274c978b6a))) (q (q (w 0x326e51c83a69933 0x5bc2fa833b11e9 0x32762d987fa91eb 0x1e8a64fc545179d) (w 0x7541714ca1993a 0x163c53e85aa9947 0x329e1ad8720994b 0x144449c8aad1471)) (q (w 0x1fec2a48bb0955b 0x32a62da85b30fee 0x2a94655c96d1155 0x74a657c3ff195b) (w 0xa413084e7043a 0x19242f181030042 0xa6c14a82991612 0xa6e0ed82e305ce)))) (q (q (q (w 0x30d2324c939074d 0x131465649398512 0x75c1714cad8fe6 0x7ec2714cb1860e) (w 0x170c34585cb03a6 0x98403f80850ba2 0x324a659c1db04b6 0x74c2714c9381ea)) (q (w 0x32cc132825a996b 0x229c14a82990682 0x18fc43688e1108a 0x6441c285b50b66) (w 0x4ac14d4cb383b6 0x21b4470884504b6 0x1f3465981db0c7e 0xa6e3f887650fde))) (q (q (w 0x32ce1c2819b0e41 0xa6c4708341114d 0x1ff447f8cb30c7e 0x1e2c0ed87b90fde) (w 0xe9c2888ba88537 0x1fcc131826f0ff2 0x13e417d8bfa996f 0x264c31f84e31966)) (q (w 0x32dc12d861510da 0x1e2c0ed87ef0682 0x16d43fb8a990982 0x1ee414d85b30ff6) (w 0x29f43814cb98f46 0xbec65dc3030c0e 0x1fec65c8cb7177e 0xa6c2da85b30fee))))) (q (q (q (q (w 0x1e2c3d187f303b6 0x178c081429b8f72 0xb9c4aa8b090042 0x238442e825b04c2) (w 0x32cc31f864110da 0x160c1be858902ce 0xa4c14a82990682 0x1fbc3c587650fe2)) (q (w 0x1fd42da87f7098a 0x1ff447f85b30ff6 0x229c3d187b90536 0x32cc31f88e10f16) (w 0x1fbc3dc88ff0ffa 0x2efe0ea8c7a8bc7 0x1fdc3fd84c50bc6 0x1e8c3f985b50b66))) (q (q (w 0x2a622f1c29b0fea 0x1fdc3fd8cb3898a 0x1fd42f185b50b66 0x1e8c65387a30536) (w 0xdd439f429b8f72 0x300265bc16d0bc7 0x324c2f14c0186d6 0x32f64e389809973)) (q (w 0x1fe465fc5451935 0x330613187f304ce 0x24ca661c07f0bc5 0x7bc13587f90a8a) (w 0x98c6608cc31346 0x1f34130825b0042 0x13743b287f30fe2 0xa145d44cc583b6)))) (q (q (q (w 0x331e27c84fb0ff2 0x13940e980290e29 0x1514579471589c6 0x331c3fc8c010c3e) (w 0x1ac42c64cc789f6 0x168c0e984910d06 0x2ea2664c4e30b3e 0x13ec66387f904fe)) (q (w 0x264c6644cc789f2 0x33141734ccb90ba 0x1ae46644cc583b6 0x331431588e1110e) (w 0x1fdc3fe8ccb0c2a 0x178a662c29503b6 0x330c66089a3010a 0x1fc43e6826104b6))) (q (q (w 0x332e3fe83070eca 0x1fcc1d78caf0fb9 0xebe3d185b50fee 0x173c66181750bc5) (w 0x13040e98689075e 0x264c2ec84e309ca 0x1f3466586150c32 0xd0c14c81db0eca)) (q (w 0x331c1a08cc505be 0x16d42d987f70ff6 0x1ff43d187ef0536 0x2c1c2f14cc58f16) (w 0x1f341a38261004a 0xacc2c14ccb8eca 0x1d943e68715017a 0x76c27184c10ff6))))))))) (q (q (q (q (q (q (q (q (w 0x3342e74ccd8f16 0x86c1a28ccd075e 0x1a2c333844f1996 0x124415b82c90d12) (w 0x332426081d30b12 0x138c272859f0b46 0x185c44386350d72 0xb8c315862711c2)) (q (w 0x76c3f787650f9a 0x16cc3fd8cc70f16 0x1ff43d185b50fee 0xd1a066ccc50536) (w 0x18bc2ed82e9196e 0x1a2c0e984e30d2a 0x98412d8cc118ee 0x76c3fb87650fe2))) (q (q (w 0x5442f281028593 0xa40e987150d12 0xba427184e518aa 0x18d44698993068e) (w 0x1f3416486130c2a 0x40e18481db0eca 0x1a543178cb905d1 0x172c34581d309c6)) (q (w 0x40c10d821718ee 0x331406682ff060e 0x1fc43e681db198e 0x1ff414d878b0eca) (w 0x16cc3fd85b50fee 0x14243fc40cd8f46 0x40e0f7826b0076 0xb9c66180211345)))) (q (q (q (w 0xb263b287f10f9a 0xf8437281a70171 0x1c0c434827107ce 0x167c4aa84f90a02) (w 0x1a6c16488e10d72 0x98c66081030ba6 0x1fc4130825b00ea 0xa543fa84c50eca)) (q (w 0x502081c3d30f16 0xf9c196829581ce 0x1c0c07488690076 0x167c4aa82e709f2) (w 0x40c30a885d11a6 0x2f5c1498a410f16 0x1fd43f984c5074e 0x2cf41dc87dc8207))) (q (q (w 0x2a92164c01b0112 0x268c027808318e2 0x98412d8cc10592 0x1e8c3b287f10f9a) (w 0x1fcc26283a70f16 0x1f741ff8cac8593 0x18642ec81750116 0x40c18382df0592)) (q (w 0x160c2c3858908b2 0x1e2c14983430682 0xdd439f84c50fde 0x1fec2da87f70fea) (w 0x40e14d87a30b66 0x1d40458beb0fb9 0xbfc2e542c98fe6 0x18bc0ba82e31926))))) (q (q (q (q (w 0x9ac5bf86630bf6 0xfdc1ff87f90fba 0x86c1a2846112ea 0x97c1308cc1042a) (w 0x1fbc3b287f10f9a 0x1fec2da87f7098a 0x534390421b8b66 0x3ec07a8b63068e)) (q (w 0x32c417182e905fe 0x184c30a863511a6 0x1fc43e681030436 0xb243fe878b0eca) (w 0x1fd414d83750e7e 0x1e8c2da87f7019a 0x3343fa84c5177e 0x16d42d987f70ff6))) (q (q (w 0x173a066c7a30fe6 0x187a081c08500fe 0xca41978c011952 0x181c54a8bfa8437) (w 0x16cc3fd821b8436 0xa6c3d187f3019a 0xb7e10b825a819b 0x15a42908cc71969)) (q (w 0x113e07082b2875f 0x1c822edc0f50bc5 0x2b84664435d86ba 0x18ac47088870d72) (w 0x842e745e385c6 0x9841748cc30bb6 0xebc34a88f90c5e 0xc1c63b81bf0d16)))) (q (q (q (w 0x331c1ae85e305fe 0x1d943f887cd03b6 0x863fd87f70f16 0x1fbc45781850e41) (w 0xdd439f82c9177e 0x1fcc01087f5098a 0xcf419d829b0fde 0x1fec2da87f7019a)) (q (w 0x1ff2010c7a30b66 0x16cc3fd80210436 0x863d187f30536 0x31ea066c5450ac5) (w 0x141439f421b898a 0x160422c82b28537 0xd7644a825c8593 0x187a1d7c4c5172d))) (q (q (w 0x14ea2edc31b0646 0x2f4a2f1c243049e 0xa0430f45e590ae 0x2e443ee4613850e) (w 0x18d616985c08c4f 0xb5c31a46678b26 0x1a6e08388c68c6b 0x181c5fd83ef1541)) (q (w 0x1b941ff86268e2b 0x199c30f82810bc6 0x19142d988c90ff6 0xbec13182070712) (w 0x25045d446278a8a 0x189e2a287f30c4e 0x301430f824b0b2d 0x326c2a28635040e)))))) (q (q (q (q (q (w 0x1e8c3f985450c4e 0x1f741ff82528c4f 0xc8421785c10c3e 0x15642a085890632) (w 0x13ec354859f17b2 0x1ff401087f50ebe 0x24ec320885d04de 0x189c3fc88930c86)) (q (w 0x12ea333c2fb0fde 0x283a354c31917b2 0x313448748c7841e 0x187c5ff854903aa) (w 0x327401084c5118e 0x21b446486670d52 0x9bc449863f0c8a 0x1e8c17d86270ff2))) (q (q (w 0x502313c7ef0042 0x277c1d380e90096 0x1c84381863f0be2 0xb6439f812b070e) (w 0x164c2e0837b06aa 0xb6601087a30fe6 0xb642648bdf12e9 0x734499828b04c6)) (q (w 0x1ff43f787f30392 0x2acc2a287b90c4e 0x109c467872085b3 0x1e8c30f820b116e) (w 0x199e13187b90fde 0x1c843ee8431119d 0x178c14086e507fe 0x1fbc3d182630cce)))) (q (q (q (w 0x15143f98c9b0f72 0x131452142d985b2 0x1aa622189808ccf 0x15143f98c051935) (w 0xb663d182d9193a 0x116463f8a930ab1 0xa8c2c985851482 0xf2a463c26f0042)) (q (w 0x2f643ee80cf0156 0x2974213842f0902 0x2ae3f78721119e 0x2aa4a0cca7070d) (w 0x231c313828d0412 0x1e8c13785b30ff6 0x1fe43fe87f509f6 0xb6414787b90fde))) (q (q (w 0x12c2178afa851b 0x2ac1ff83a70fba 0x1fcc147828d0bc6 0x16cc3fd88c70c4e) (w 0x1fd427d87a304de 0x1fbc16c87f90ffa 0x75427240ab8f72 0x18fc1d48987108a)) (q (w 0xd6c467838718fa 0x187c3f983a70e42 0x9bc2d987fb118e 0x1ee43f784fb0f46) (w 0xffc4b18a06851b 0x18fc3ee83a9108a 0x233c1c3842f18fa 0xa342a4872106b6))))) (q (q (q (q (w 0x1fbc3d187f50156 0x1fe413786270ffa 0x28fa055c7b905b2 0x15043ee890f15b6) (w 0x24ec4668555085e 0x13c427c89410c86 0x9bc3d1861f03c6 0xa360108667098a)) (q (w 0x2c3c21a84391931 0x232431f88a30976 0x85412d861910da 0x15245ff890f03aa) (w 0x1f34262828d038e 0x1ff43d187650fe2 0x2ac64e87f904de 0x1ee43f787a305b2))) (q (q (w 0xa361bd873e8157 0x167c2d1845f0b19 0x1fdc2da87a285b3 0x142422185648873) (w 0x1e8c0558c9688bf 0x109c12580cc8157 0x232430384bd0bb6 0xe1c46c86450902)) (q (w 0x15140108bb106aa 0x326a313c7a3193a 0x1fcc2a2862704c6 0x189e3f787a3192e) (w 0x231e303848111b1 0x176c1298bc318e1 0x842d987fb118e 0xe1c32288c90ff2)))) (q (q (q (w 0x9bc3f787a306aa 0x1ee405586270ff2 0x16cc46387fa84a7 0x1fbc3d185db194e) (w 0x9bc3d18ca90042 0x13d22edc6270ff2 0x176a313c4a707c6 0x2ae3dc80ab04a6)) (q (w 0x325a129c5951775 0xa32055c7a30156 0x1fbc01080ab0322 0xabc54740ab8f72) (w 0x176e1828716851b 0x25ba365c6cb0541 0x21e425f48c784da 0x258e1d484f49283))) (q (q (w 0x54e2e485ed02a5 0x5cc2f6c89504c1 0x261e21380b4912b 0x283e1cb839b08e1) (w 0x31e0d880c70d95 0x2812365c2770711 0xd8a4f5c0ff13d6 0x1e4461463b8c76)) (q (w 0x2a8602580b4951f 0x2dca56dc3ad12cd 0x145c2d64ae18cd6 0x2752587c3a715f7) (w 0xeae1d58487085a 0x1bb2547c26d151d 0x2d8e5d286e3085e 0x129a5cbc62505c9))))))) (q (q (q (q (q (q (w 0x2e962d585a907de 0x144c5e9c2870ac9 0x2fd439a4bdf8882 0x257c20786f897eb) (w 0x257c4c586fc881f 0x141407986f49317 0x22c0b94c0188ca 0x308a626c0f1180b)) (q (w 0xcac2d54c23802a 0xccc0a04c558b2a 0x152c2b14c718092 0x31f65d0867698f7) (w 0xc441868361037d 0x31fe1378893070e 0x325e140828707bd 0x206a64cc2bd018d))) (q (q (w 0x9bc4034ca7925a 0x1f9c2d887ea9953 0x2e1e40d8b86995b 0x32c637883050db5) (w 0x32d61c3838504da 0x280a368c6d10bed 0x1f436f4a0384de 0x16c44094cb78f6e)) (q (w 0x280c33e8bc29027 0x2f0c33e89ee9973 0x33061378b848cfb 0x2b8e2178ae31785) (w 0x330e5e188cb1125 0x1392662c4910ecd 0x2f8463544e5909a 0x7cc18b484d83b6)))) (q (q (q (w 0xe2412f835f06c2 0xc5e30c8645070e 0x16725f0c42710e5 0x16b2663c4d3099e) (w 0x239c6234cc98a0e 0x332e28683f491cf 0xe22666c3610b95 0x2e52667c19111ce)) (q (w 0x104088809303ce 0x9561aa825483cf 0xed25cac5b30fd5 0x142c2b243d587aa) (w 0x334e6498b0899a3 0x30d266ac8c90975 0x31a61ac2870a2a 0x18a41744cd78576))) (q (q (w 0x33665e187968c53 0x1b5a66dc52b0829 0x16aa66ec19b0346 0x31266fc32b0b22) (w 0x2fda062c9150cd6 0x12242d14bf783b6 0x232c5e14ce1860a 0x176e2ed872e99c7)) (q (w 0x33963c483050fd9 0x302e58683051815 0x5400880170d55 0x4400b86a28d57) (w 0x66c38f4ce7802a 0x33ae101814299d3 0x1c6a2c8c5910b51 0x16cc3ce45a9830a))))) (q (q (q (q (w 0x33be1218c2299db 0x1d1a678c1850e31 0x472679c73d18d6 0x20aa67acb890b6a) (w 0x33de1c987b10b6a 0x33e63fd85b10fed 0x1c7a67dc36d0b2d 0x2c0c3754cfd830a)) (q (w 0x2c0c36e4cff9042 0x33fe67f85b50f56 0x34063d085b50fcd 0x1eac3d78c150f65) (w 0xdb41b58c10982b 0x1ecc2da882c9a07 0x1d242da87369a0b 0x6140c786d69a0f))) (q (q (w 0x245466d825c9a13 0x336e340867711f2 0x24540b88cf30e7d 0x33ce34086770bf6) (w 0x131a60ecc1d0e95 0x16d43ca4d0b8a0e 0x8744144d0d8f06 0x2c9436c4d0f8f5e)) (q (w 0x22c39b4b259a12 0x2d243d74d098f42 0x34460c289de9693 0x260e10a85411305) (w 0x7020c0c1810e45 0x6843e24d13880a 0x62c37e4d158e1a 0x6143794d178322)))) (q (q (q (w 0x6543894d198316 0x12ea68ccd190dea 0x205c6734d1b8cee 0x34761d6882299cf) (w 0x347e380849b0fd9 0x1eca527ca4f0e91 0x13ec3e04d218936 0x348669086fa9a47)) (q (w 0x12f468f842f10a5 0x67c37a4d258976 0x62c36a4d27831e 0x97a693cd270db2) (w 0xffc5524d2984e2 0x34b603a88aa9a57 0x1eba697c3df1219 0x247a698c8290b6a))) (q (q (w 0x73467d491f875a 0x300e2a28c0299f7 0x208248fc08b123d 0x3492699c7ab0b6a) (w 0x12d40a3816f10ee 0x5bc0458b769a6b 0x13b423f4d3782e6 0x34ee43d847c9a73)) (q (w 0x27841e18b510afe 0x48c0dd4d3d89ba 0x109c46b4d3f8236 0x1fac21886ee9a83) (w 0xf0c5a88d3a9a87 0x248464388d69a77 0x2d44551887b1422 0x2d465ff84dd0786)))))) (q (q (q (q (q (w 0x2502643c4dd1a75 0x135c2774941885e 0x2e9e2188ba689df 0xf0c23e4d3b8cee) (w 0x351e114853e9a8b 0x304e00a80111825 0x12aa6a4c9bb0f5d 0x12ae23c847f07c6)) (q (w 0x25c26a5c3c31111 0x9c4572497189f6 0x22b6456825c9a9b 0x1fe2355c7250d55) (w 0x1fda6a7c70d0916 0x122c3d14be797ce 0x24b461c4d518df6 0x1f43f64d5388a6))) (q (q (w 0x8c43774d558de2 0x355e16d89048463 0x30fa086c10d022d 0xb74600411789ae) (w 0x30fe18f8cfa9803 0x140a499cbf91265 0x7342cb4503899e 0x86e26d821a8b2f)) (q (w 0x3172547c18d151d 0x6c44d14c5d831a 0x17960e785e49347 0x179267dcbf90c91) (w 0x116c20345e58502 0x356e1248c229ab3 0xe9a572c4fb15c9 0x90c1174d5d83a2)))) (q (q (q (w 0x35861d489ac9abf 0x2a6a60fcc1f0e8d 0xea44b54d638b12 0x359e2d986dc9acb) (w 0x16cc37d4d698dde 0x1bea6b6c70f1ad7 0x277a6b7c70b0b6a 0x9c43754d7181e2)) (q (w 0x1e8a10ec21d1a1e 0x283c3e64495892a 0x1fdc247870a941f 0x1e8c24487a49ae7) (w 0x1fd424787088f47 0x2c6e2448b1a9aeb 0x2c9437381810e81 0x2c960bf87228303))) (q (q (w 0x35de24d843b0da9 0x2d0c643820516a1 0x2f5439b4b519546 0x2e242d98b8697ab) (w 0x20942d987aa9713 0x1e942d98808990f 0x35ee03a896a9af3 0x1d3c3a08ae50db1)) (q (w 0x35f62d987ae95cb 0x12244034d7f905e 0x1eca6c0c8310ff2 0x36164198d838b66) (w 0x36142448c9d0f45 0x10bc4ea4c9d9af2 0x1e943d08d87875a 0x1f9c6c388049b13))))) (q (q (q (q (w 0x1eca6c3cd890b6a 0x16d46b94d898f46 0x201224ac4951a0a 0x362e3d28d738b6a) (w 0x34d26c6c18f1351 0x264269ac453080a 0x46c2554d8f880a 0x46c4844d9188ae)) (q (w 0x36562178c6a9b27 0x1bda6cbc3130ebd 0x1b7a6ccc75b0626 0x3304130419f833e) (w 0x348c2d14cc184b6 0x19e4323885d1126 0x1bea691c4bf0d02 0x100a6cdc79d0342))) (q (q (w 0x10fc20f4d9d811e 0x100425a8473074e 0xc4c36a4d9f811e 0x368627d875f1a9a) (w 0x1ba43a3831318b9 0x5ca6d0cda10e12 0x22c4518da38be2 0x368a6d2c26f085e)) (q (w 0x35dc36a88a300f2 0x206a6bbc49b04de 0x45434d48139026 0x184630883868d37) (w 0x367c3db8b851281 0x13ec24d8d4d0dbe 0x1efc3e086fd0e72 0x3694380494181d2)))) (q (q (q (w 0xc4c38386f51b3e 0x368e0748da10ebe 0x35dc6d28d9f1a3d 0x3a424d87070dea) (w 0x367c6d287e49aef 0x36846d1880f0e8e 0xdec09389411aee 0x49e074801306e6)) (q (w 0x1b5e36e8a5d0dad 0x12d4407c44b1411 0x34cc2448d869283 0x12244a084050802) (w 0x3a409381150156 0x224a093c37706e6 0x2b442ac4d778c8e 0x361e0478ac095a3))) (q (q (w 0x1c6c217814d19e5 0x36745c287b70976 0x16cc3e187c71872 0x1efc6a686df0b6a) (w 0x16cc3e34cf38e72 0x12240558c391b43 0x1f043ce84fb19e6 0x28ac0554cf38f7e)) (q (w 0x112c1d489910976 0x361c25a841f19ee 0x1c7a6d1c401011e 0x368c6d2c7a114ba) (w 0x2b44213842f0dae 0x1b5e27d826f1a9a 0x22ac5cacb950f41 0x25b429b84d915c6)))))))) (q (q (q (q (q (q (q (w 0x114c2648cf7080a 0x120424480ab08f2 0x1b5e13784fb0dae 0x9bc491c92311b1) (w 0x114c2d9882495c7 0x120424480ab08f2 0x33cc36b87ab15c6 0xddc1b9812706f6)) (q (w 0x67e0cf86fc824f 0x1ce236bc5b50f85 0x2b8e1bd85a98b52 0x66c0c8837b0e25) (w 0x49c6d1cae319e7 0x454484412786e6 0x122424d80ab0dfa 0x5943e34da78902))) (q (q (w 0x36a62da85b30f86 0x16cc25a84590f8d 0x2e143db8b1907ee 0x1e741bd8da71b52) (w 0xdcc57183730eb6 0x35ba58cc12706ee 0x36643808d6d02ca 0x16d41ff811c82cb)) (q (w 0x7040e181c51282 0x41c34d87570ec6 0x6d417c4d9981d2 0x34ac67b4da78372) (w 0x26142634da98992 0x36a415784590b0e 0xfd409c80b89b57 0x12c0f6820513e6)))) (q (q (q (w 0xe9c17c83d101c6 0x1fac61c82af08b2 0x1e843f186e30b66 0x36646d38dab0146) (w 0xc4c213842f02ca 0x1d7c6a68ad105f6 0x38e1bd84fb04de 0x71434d8c391711)) (q (w 0x1bdc3b681c10386 0x122424d80ab1b26 0x38e1b980e30902 0x12042448ac30155) (w 0x1a142d988251246 0xddc1b980e30f56 0x33cc58c826f024e 0x361c3db40e39632))) (q (q (w 0xc52093c427085e 0x5c4081863101d6 0x99c2fd81bf0bc2 0x27b434082c304d6) (w 0x12fc50d8d2315a2 0x1ed46a686df024e 0x1f0427d87590f7a 0x2ac52c86fc824f)) (q (w 0x49c24084890936 0x1f0c3e381570e72 0x51c16e85b50b66 0x11e405541278f3a) (w 0x1eda09cc4810912 0x109c21783a9135a 0x13042c48a1b1102 0x1f0c3e385870b0a))))) (q (q (q (q (w 0x37c09c85b50b66 0x49c3ad80dd01ae 0x2b8c3e084fb0f3a 0x341c1e5873c824f) (w 0x10bc2108da482cb 0x9bc27d8ad1084e 0xddc093806300d6 0x9bc49180e306e6)) (q (w 0x38c1b98377024e 0x35bc5638d3483db 0x45438386f51ada 0x14fc67b42c381d2) (w 0xb0c23c84530992 0x1204244849b0156 0x1ac034815703da 0x7b61b9837701c6))) (q (q (w 0x43606b810d02bd 0x220218ac1551b4d 0x130426385891ac2 0x36946d485870b0a) (w 0xc540af80dd01be 0xc4c213842f021a 0x13ec3af8ad105f6 0x436137892304de)) (q (w 0xc5606b869b0ded 0x114c3ab85b30d0d 0x2ac18a813901be 0x7b408684890936) (w 0xdcc1bb80e3024e 0xdcc071812719e6 0xeb43f440e386ee 0x19ac4c4846b1b3a)))) (q (q (q (w 0x12ec395867714ba 0x12d40558d810896 0x20a441784051322 0xdcc3e285b50b66) (w 0x38c41183770f5e 0x100c61e83a6821b 0x16d441488170796 0x49e3d785b3105e)) (q (w 0x7b604589c102e1 0x36041618d491669 0x18fc51781ed0902 0x1fa404581710be2) (w 0x1d2c395835b024e 0x4340a3806302ae 0x38c3d783730f8a 0x30e4055410d86ee))) (q (q (w 0x1c343678107075a 0x1d2c5bc812b0116 0x1fa4395837b06b6 0x116425a83f707fe) (w 0x16d42d98829105e 0x1ebc40b83730f8a 0x40c0b841278d46 0x29743408b0b0bf6)) (q (w 0xd6c4e6830d0976 0x16143a5872b0b12 0x4e42d9882f02aa 0x51c06e80d701be) (w 0x43435180bd024e 0x1f5c3bb83730f8a 0x208c1bb87af102a 0xdec3a5410d81c6)))))) (q (q (q (q (q (w 0x1f140868191024f 0x1f1a071c37301c6 0x33da086c7c30b62 0x1e82161c4c7051a) (w 0x64438943158b66 0x1cf21e8c5a90336 0x233a210c7b70322 0x367437888390876)) (q (w 0x9bc46745a98f92 0x1cbc2d487ed085e 0x1f241bb87b31a0a 0x18c61ff85c48b53) (w 0x1fb45e1891710f9 0x116425a83f707fe 0x1adc1bb8d051b0a 0x209c41887fd0b52))) (q (q (w 0x36122d4c37301c6 0x1a6e1bb8d051b1e 0x46c1bb8c391b09 0x207c2d4869b0d6e) (w 0x198418b45a981c6 0x2a1c137808b18d6 0x100c3f6842f075a 0x20743bf82dd0ffa)) (q (w 0x45469a4317904e 0x30f420d83cb01d2 0x1cbc18b8453074e 0x207c03181570e9e) (w 0xc5e1b987c91062 0x1d404586310fd9 0xe1c31f85f102e2 0x100e1b987c904de)))) (q (q (q (w 0x100c561886b1b21 0x244c3a7872f06b6 0x34146c283170d6e 0x16a40a383770f66) (w 0x38c3e48831103e 0xdec3a7431786e6 0x38c3e483170322 0x6ac09e40e386e6)) (q (w 0x100e18886ca862f 0x300c4ba82450b2d 0x6ec0db8974848b 0xbe44f98ba88b53) (w 0x16842ce82fb09f2 0x162425d867910ba 0xbe2318c5450b82 0x2ea44998205041e))) (q (q (w 0x1a6e17c89f30a8a 0x2fe4365c5bf1935 0x1c1e1aa88d904c6 0x12d408a84050ded) (w 0x2ac6c9849b0272 0x50237bc4810912 0x1eda3b6c3e307ce 0x16c438748819736)) (q (w 0x22045d749138e16 0x1c1c33b87b7170a 0x16c441047078976 0x91467b4923904a) (w 0x27ce26480e306ee 0x13e467f84430abd 0x19e448a885d0b3a 0x28be24484bb0cee))))) (q (q (q (q (w 0x35bc69b849b1381 0xdec07481151a0e 0x340451780ab1872 0x6e42c485b90802) (w 0x12d42c38581074e 0xddc16184c7125a 0x73c1458bf89383 0x10741d384410396)) (q (w 0xea41d68d011652 0x12ec33b866b08d6 0x31141bd8d06945f 0xeb4235866f0cbe) (w 0x28bc1fb84011a02 0x34cc22584530156 0x28be071837306ee 0x28bc0e181c119e9))) (q (q (w 0x270422980ab0912 0x38c1b983770586 0xb0e26389f31486 0x227a4e0c9610839) (w 0x164c0748d371796 0x17ec48a85c10c62 0x1c1c13182af11f2 0x28e42d486810cee)) (q (w 0xfdc20284bb14c2 0x12d437b8985074e 0xddc2a28373125a 0x38c16189f306f6) (w 0x170431a836e8c63 0x15e42bf82270d36 0x250429b853b01d2 0x16a405584050912)))) (q (q (q (w 0xddc318845908a6 0xdcc4f982c30a8a 0x18c2e242c381c6 0xddc67b45c580d6) (w 0x151425885368c63 0x38c26486310def 0x37c2c347078586 0x7b4683489f81ba)) (q (w 0x1d5a0f6c14702ae 0x34024f9c0190b6a 0x12244f985c503da 0xb0c1b983770156) (w 0x17ec0b78d0683db 0x35ba2e2c4bb0d02 0x3a408a85c50936 0xdec4e2892d0836))) (q (q (w 0x227c0a381ed08a6 0x7b61618707098e 0x16a403580691175 0x1a60f680e30586) (w 0x162434d82fb1725 0x37c1bb81390b0a 0xdcc03480dd01ae 0x1c1c0f682c301c6)) (q (w 0x68c0d086d480d3 0x4e62208d8680d7 0xddc0f6cda10f39 0xdcc6d142c386e6) (w 0x66436f406980d2 0x322a2e2ccdd0e36 0x365c37a469b8882 0x4c5af46d58e96))))))) (q (q (q (q (q (q (w 0x135c26c855e8e0f 0x224c13788da925b 0x13be277887a938b 0x2d0a43dc0971581) (w 0xf0c56c8b2d0376 0x28be200870693e7 0x7a214dcc010535 0x13d41fa8931005e)) (q (w 0x2cfc0dd4a598a12 0x7045ff4a5d898e 0x6ec59f8a87836a 0x9340394ac1967e) (w 0x20d2059c0b30172 0x267c2c14ac394ae 0x11d24cfc5ab1362 0xf1c4b54ac787c2))) (q (q (w 0x135426c853695b3 0x50c16a80e695c7 0x262c3c24b19827a 0xd4018847c96bf) (w 0x1c140c387409737 0x10843ef41879a4e 0x20140c887c28843 0x1edc0d186e2975f)) (q (w 0x2ebc3a44bcb8fbe 0x1bf40bf873897f3 0x6243794c8b8e36 0x33ce08f8b309937) (w 0x12f2597c309165d 0x10c403e8cff9a76 0x1c140ce86e69a47 0x235403d406b80d6)))) (q (q (q (w 0x364176407b8862 0xbb662f89a0833b 0x26860c580ef1881 0x227264dc1831935) (w 0x135c01d4d27877e 0x1d0269ac4d50396 0xf443dd87230306 0xd361a689c69a77)) (q (w 0x1d2a6b0c8ed02dd 0x172a6c7c73d085e 0x9bc1c14d91861a 0x28362c78a0c9b27) (w 0x1ae035819f0f75 0x67e44985d70aa5 0x1f122a9cce90f6d 0x103c1c44897912e))) (q (q (w 0x34562178d1499d3 0x326c37a81930e25 0x76c36d4c8b9916 0x10c450f46e98dd2) (w 0x326e0898a5e943f 0x36661aa821506a5 0x1c040d08a511451 0x1f7c3db87e90f12)) (q (w 0x63e0c78a1e9b3b 0x1dd250fc4c11549 0x76c3cb4775860a 0x13e433e4da19046) (w 0x23b64768c049b47 0x3696394819b1009 0x1dd26d3c0ef11d9 0x154c3ef4da983b6))))) (q (q (q (q (w 0x1cac0cd88068aa7 0x134433f869e9b57 0x130463e467f83a6 0x1c2c0ed8da68d3f) (w 0x1c5263ec7491042 0x30446974715840e 0x36b6289855e9a5f 0x36be3db89290e79)) (q (w 0x2e1a6d8c847189d 0xa6c39a4db3840e 0xbac459429b8a0a 0x36d60ed86289167) (w 0x151e2a385e30ac5 0x11c26dbc8ef08e1 0xac1fa4db9875a 0x2df43c94dbb806a))) (q (q (w 0x2df26dec7f50e8e 0x30a43fa4dbf96e2 0x1b926e0c73f0f16 0x1e40b94c6f98de) (w 0x37160ea892e9b87 0x371e24984990c9d 0x1f1a6e4c2d70669 0x232c25f4dcb86ea)) (q (w 0x373e42381709b9b 0x1e626e8c08f0845 0x48c57b4dd386ee 0x375653b85ac95ef) (w 0x29a6ebc08b082d 0x24745bf40a78876 0x146e5aa851a9bb3 0x5c26edc8cd0711)))) (q (q (q (w 0x90c6d94ddd829a 0xd761ae81729b67 0xdec3cc4ddf80f2 0x301421789da9bc3) (w 0x9c0f98b3893b7 0x97c12e80c300ae 0x17ec47c817302e2 0x11544f04b39857e)) (q (w 0x9c02b85d09bc7 0x5c412f825d0186 0x22c2f8886d180a 0x289412789d0804f) (w 0x37966e6893c849f 0xe1a281c1fd0a05 0x379e32383891672 0x3ac09980bf02dd))) (q (q (w 0x3ae27c8ce0817f 0x372e6e5819b0e59 0x372c3a681850e59 0xde43a64dcb9012) (w 0x37362178dcc9bd3 0x1f1a6f5c5fb02e5 0x5543434ded86e2 0x37c652888929bdf)) (q (w 0x2fac67b4df38626 0x37d640d809506f2 0x191c44983051bc1 0x1fac21784bf0d02) (w 0x37864198dcb1bea 0xdec3cc83051985 0x2c046f74df59b96 0x1fac04a817b02ae)))))) (q (q (q (q (q (w 0x43c0d2881b1bea 0x122424d87fb0e1e 0x105a6f0c8331bc2 0x37be21784bf122e) (w 0x188e2c686230541 0x53401485c90c01 0x5c46eb80c30296 0x1a0433b85fb122a)) (q (w 0x2f0c2178c410053 0x1fac04588090e5a 0x372c3bd87d9135a 0xa26fac5210e9a) (w 0xa60458bc3085e 0x1f640a68c190c09 0x37de290874d0ef6 0xce42dbc5b70ecd))) (q (q (w 0x1fec2648d2b0906 0x1bbc1db83b91b0e 0x109c21d84351bea 0x17c433b84bb097a) (w 0xf4c6e587d91032 0x21ac4c74df58a42 0x3b407e870f0ff6 0x1d46fa81711bee)) (q (w 0xa43f583ff107e 0x372c3bd87d901d2 0x148440d83a70e9a 0x37d44fb883e8053) (w 0xa462087eb07fe 0x206c1d3874d1b96 0x11c424184508053 0xae415040ed88de)))) (q (q (q (w 0x19cc31782e9188e 0xddc3cc81db01da 0x2f43a689df0f62 0x3fc318879881db) (w 0x2c310866501da 0x209434380bd0206 0xeec1dc84010ff6 0x108c41f83a9076e)) (q (w 0xa46e5877b0fb2 0x21403f80750e5a 0x1d3403c86ef087e 0x311a076c81b074e) (w 0x26b24fbc5f511a6 0x210a6fac3e907c6 0x23f420c484384e2 0x56c06d840691fb))) (q (q (w 0x37e6335846e9bef 0x1d6a67fc43119fd 0x5d26fdc11f0232 0x94405d4dfd9b6e) (w 0xfc3a74dff8496 0xccc1958c229c03 0x381656585ac9c07 0x25a2703c32b0b5d)) (q (w 0x1b43834dbb9b76 0x3cc3c24707845e 0x103c5af4e098dfa 0x31360c48c4c96bf) (w 0x169a705c0e70279 0x383e50a8e0d97ca 0xe9a2d2c5a507e9 0x130c5404e11946e))))) (q (q (q (q (w 0x1c1c1164e138a8a 0x282c54684c2845b 0x24f2383c5131236 0x1f7c5e58a0b919a) (w 0x93c2f284270dc6 0x165438387b7184a 0x385666482fb142a 0x540088a7b11bd)) (q (w 0x25841278c11002e 0x1c1c26d85951c2a 0x16c45c34017942a 0x152c5658595023a) (w 0x22dc2af85ad0b4e 0x237e4968a771236 0x237c21e8c5f074d 0x1e94363872291bf))) (q (q (w 0x241c1d34e158f76 0x29de53b85a69c2f 0xddc3d04e198fc6 0x38642c787eb0b66) (w 0x386e11289749c33 0x386270ec7e3074d 0xda41594e1991be 0x315463380e11536)) (q (w 0x163c4cf85810b06 0x267e46f8e190c0e 0x309c12d8c810c31 0x109c42b87df1796) (w 0x8545678b6d04c6 0x15143f189751c3a 0x13242c78a769797 0x237c70c87e31796)))) (q (q (q (w 0x267c6564a77802e 0x5c46f8a77098e 0x1f7c2a0819e802f 0xda41bc85c10842) (w 0xbec27c820f184a 0x181c48d858f1642 0x1edc2638cad1a02 0x14f24cfc0170fd2)) (q (w 0x30942a488b5095a 0x160454c831b041e 0x14f6303891b0b1e 0x18fc1c481a10fbd) (w 0x309c137825b10da 0x319c29c8701042a 0x145c54485ad05f6 0x5c3f487b7184a))) (q (q (w 0x1e843f183a717a2 0x267c29e87eb0b66 0x2a2411285389513 0x14f43f585b30f42) (w 0x6244744a89933e 0x2bec61248e981de 0x23a43808c5518ce 0x1e241d38c2704de)) (q (w 0x1f8c1bc873d06ee 0x1fac2d987a10fd2 0x1edc00b85490a7a 0x2e82544c99f1512) (w 0x155461086a5184e 0x13043f285410a92 0x309c1928be295f7 0x30ec3ef84e30976)))))))))) (q (q (q (q (q (w 0x19142a988451192 0x2ec41aa83830c7e 0x1f943db826f15f6 0x13e417d84c90982) (w 0x2e86245894095f7 0x246c2c78afb05d9 0x267c54484c90c0e 0x14f2176c0170fd2)) (q (w 0x2aac48d453d898a 0x2a263f18cad133f 0x2bee2ca8aab0b4d 0x18fc3ee88e11445) (w 0xbec06c889316ba 0x16b43c482931656 0x1434210837706a6 0xe9c25884ad0e7a))) (q (q (w 0x89429d85c106f2 0x1f8c3db854906d2 0x16cc3d080170fd2 0xbb4544853d0fd6) (w 0x367424587de8843 0x13d452b87dd0e02 0x2a2c56f85ad0402 0x2bec2108c250a1e)) (q (w 0xbb63f1801705da 0x14ea210c26f1131 0x33943db450f8b7e 0x2a2622085628a7b) (w 0x2a2e39f8c6f02e1 0x323c05583790e7d 0xdcc0104afb86fe 0x2bec3dc83711797)))) (q (q (q (w 0x2f2e5e580aa95f7 0x168c1c48551097d 0x17c442e863f0cee 0xfa47054c218bea) (w 0x274442b86e4984b 0x27463f9826304da 0x16b22c8c3290b21 0x2e92633c5a71b92)) (q (w 0x210a640c60714fa 0x185c647c5570a4a 0x372613885f71276 0x9bc449808b1609) (w 0x10641ea84149c17 0x3014295865501f6 0x9bc0458e0b004e 0x23a21eac9150be2))) (q (q (w 0xde4010441584de 0x38761b880209c33 0x14c17181bd0541 0x224c31f886d11c2) (w 0x13f41d841bd84de 0x14a429283b189ce 0xffc2b48b1089fb 0x194427e87f7037a)) (q (w 0x40c2e3860f0c42 0x96c173821501ea 0x21b447088451276 0x1d94449863f0c86) (w 0x76c26e8afb0f9a 0x22c3ee808500fe 0x22341e541bd84de 0x15a467c85298fe6))))) (q (w 0x24ec0e983b08c1f 0x190c10c8239108a 0xd8462786110c7e 0x171c34481bf0ca2) (w 0x21403f808b0206 0x3b184de 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(5,14794586003383372562438),(8,1026919682631073927),(10,1026919682631073931),(11,1121528812863488078),(12,1053922586415644778),(15,1188999232510689289),(16,117660227911766),(19,1022662088029662530511866953759),(20,73148682768031129430401053),(29,1044962122311057576),(31,1121528809910419486),(41,91284894117785883143143462),(47,1094503917570736158),(52,9150620989088540336225),(53,105563317993505),(56,584378427639960483573223522442),(61,3579024152264481914897),(79,113260302041231),(80,963870386419859607),(83,673473537104535523494402834440),(85,117660630597718),(89,7674566190327676354696),(95,708186330525489717430808944659),(98,68623707732133345900019043124610875426),(99,282270278373146871828672757766),(102,132506923434160),(103,7969822201140747640968),(113,9150666050926625734753),(117,113647623771502378138214455),(118,708174850120987880243994566671),(129,14942159955973921456143),(134,133056612008000),(139,16309362903),(142,1053941280395296874),(147,131953677172766),(148,6789163015433742393479),(149,544988885588344857),(156,1085496716705276043),(169,163425615864559321056148537350),(177,25942769221037435847080815516898551768567796441114),(178,7674683291064813076510),(192,10604380193),(195,86871620321313),(199,436892599530545169),(206,102266997989527),(207,4178651781483469062619582400233504),(218,91819019944070),(219,94018043199622),(220,98416089710726),(221,124804368777350),(222,291300483519092162199400307359895263633423),(223,14905419600110310195234),(224,92918531571846),(225,95117554827398),(226,99515601338502),(233,194621209395299),(238,255045873673483131460744527882),(239,10847144912192706764806),(243,8523328107792261324935),(244,100066833784966),(245,126456052383911),(246,133053793386560),(250,932325396946477086),(269,1103515515141021862),(270,72544183090852946040463403),(271,264949393987766173110248816646),(272,10994736881380184383498),(277,102266125508746),(278,1089999767046815915),(279,128654404575370),(280,1089984369185931279),(286,819690869933482013),(290,9150675064176684843194),(295,1121528813870252205),(297,9187559541273404022956),(298,8707655931444491026493),(314,123616834470152191827386402),(326,133605830877331),(327,131954281685136),(328,3837386676579871416342),(330,65288783471741156182868104),(333,963870386419859479),(335,11289920813158069854226),(336,11289920815357093109778),(345,837769598330101906),(346,1089971177462849682),(352,7933032281490435760271),(353,16241844288),(356,73753441132027985081565363),(358,851282596369686674),(360,133605831139509),(364,113652751966364216383176756),(367,1360119526280503334),(374,1121515068297052238),(394,113262180851790),(395,534848131240486041465318932616),(399,16712081601),(422,69823436044573509705842871),(430,1771076599854733115406),(457,15704998003),(465,2434166482744992868098160277864488),(469,3579060206902842753046),(471,73450914551752541345202310),(472,46902555015086162342717379337055730754588795147336739709771726863),(473,12027736546106405347334),(474,12027736550504451858438),(482,968388282986668167),(485,129206576603278),(486,8486470663288824971407),(487,1035947225669755014),(488,105563720261665),(490,37726271151365450999930871942200414743788496617503),(495,1026919683100868776),(510,1486246156249423882),(513,11806461178465904492561),(515,1053957775351300234),(517,13245271208861257801798),(519,1116992773347090489),(522,4169256924873257902105),(525,125358755692694),(528,4169432579004432842784),(537,927820695659610193),(540,128657223270486),(551,950361788171845811),(552,1522279351851835410),(559,1085494517279621265),(560,1094503917571096746),(586,9150639020532969963609),(597,1117010919181975702),(609,16242262243),(611,15705358563),(612,16242229475),(613,4316799350066922192914),(614,3579060201952221806617),(616,1639370194860736556),(626,3837386676579334406158),(631,9150666051479267909830),(638,4103824455047398447393088000175342836106182662),(639,1657391190910009385),(640,13282160193960348811304),(641,297137347494716231541116469282),(642,963870386016215063),(647,129206173802666),(652,1117024664621465768),(653,8855486620552029077654),(654,74962293209726508034818248),(655,1117024664621220008),(660,8670933598772931969110),(670,9150512907648506642489),(673,269902968788123804504984715298),(675,1085496716772851885),(678,131957302050987),(681,113262583201825),(693,931039112868091513011654033446),(696,93696068076206599713513494),(709,13872496542212319518776),(710,1675403390463148084),(712,1121529913448865973),(715,1117025764669620397),(722,616568194240501072015941640328),(724,1085496712611577990),(731,282282369181013649247013716026),(737,14351864145614343323654),(738,105562780737569),(739,14499438098204019736582),(740,14647012050793696149510),(741,14315123789751604543522),(742,2312442300355490579888528234397714),(743,14942159955973048975366),(744,15089733908562725388294),(745,15089887040847405711394),(746,1508763056686546982),(747,3023169),(748,3514655),(749,1116992767508553756),(751,3481873),(752,14499591230488700059682),(753,129206173704365),(754,136905372311697),(755,3449113),(756,3514649),(757,3547417),(758,157782737469454),(759,3416349),(760,3383583),(764,1116998272918749241),(765,3547423),(766,14647165183078376472610),(767,14794739135668052885538),(768,217710953578554),(769,219909976834106),(770,224308023345210),(771,136905506881720),(772,3186983),(773,3186987),(775,7896138788394677198934),(776,2398346971950981890080),(777,8892294512816187121750),(779,3481903),(781,4169432579003291844622),(782,3186995),(783,963869287847886934),(785,35365286459710967164330002),(786,2892087),(787,8560329701026528805016),(788,2029367051181713702926),(791,3547447),(792,16242262199),(793,2629947),(794,15839207605),(795,13872496542762075086873),(797,247606446115881701997610811420),(798,80273610948675),(803,3547457),(804,132506453745840),(805,282282369181081207639739269186),(806,1062978718233223307),(807,15052993570294320398402),(809,3318087),(813,3023183),(815,3481935),(816,3514703),(819,1094503917570941109),(821,3383639),(822,3449175),(824,3514711),(826,711649014735487006),(830,4169450606599229530144),(831,4206348599445921824812),(833,3285347),(834,1035908187906162790),(835,1089951383434608754),(838,2941281),(839,2941263),(840,1400676665629884454),(844,2271889873848535090615370251567138),(845,132505043869835),(846,3383659),(847,1589895470011703334),(849,1080944184179867760),(852,1085497268072161425),(853,98967590600732),(854,1099011914909311159),(857,222109201236019),(859,1116972981198831736),(861,207264452116512),(862,9150548930945954291766),(866,1117025764266959021),(867,11806208973589243494429),(868,1445717610041311280),(869,132506453516464),(870,24181431311140196295327758),(871,23879015370781403396653070),(872,1292595222710714416),(873,1040445877024571527),(874,4868169539872460803255099275345950),(875,128655745876027),(884,1035927979517337616),(891,132506923581595),(899,1121528813870317737),(906,9187573055373639557289),(921,128654404575375),(937,819735405792378934),(939,837749804301860922),(941,864771402066083904),(943,36574175471422335386845216),(945,927821796849270862),(947,14315123807345938333762),(949,80273610948704),(950,7416487435122425118868),(952,596758433233301074223644999712),(954,1042418959786412277015595376678),(956,26599578134303431016529945),(958,12618009843415447429145),(960,91819019985034),(977,963872582959571002),(1031,7784962896653636075542),(1033,16242262245),(1050,133605160050886),(1051,79172421287985),(1052,105562780868657),(1053,12322934001327489499206),(1054,15302598865),(1055,113813011112078),(1056,111228259602855062919766096),(1057,1360149212691685393),(1058,3383655),(1059,2629919),(1060,1445673074652561430),(1061,12684796050),(1062,31133049948876931300982798),(1063,1117019159009239136),(1064,3088695),(1065,1117024659184681049),(1066,770202407363797126),(1067,132506453680273),(1068,2941215),(1069,1292568830941724704),(1070,3449209),(1071,103370832354878964826816527),(1072,1445722008624889912),(1073,36574286156377732283760672),(1074,3088753),(1075,136354006179992),(1076,1094503917638443206),(1077,125358889951385),(1078,3383599),(1079,299615645461932312132019552281),(1080,36574286124865180886564896),(1081,12986944725439260139551),(1082,13872496542763753201752),(1083,2892063),(1084,1589788262728384526),(1085,1058460275534192779),(1086,100949475365906288218857546),(1087,36573843430029008950460454),(1088,8486466157489234174016),(1089,8855148803293056737310),(1090,16309330098),(1091,3481959),(1092,1026940025945243790),(1093,64987400553562886739443847),(1094,125358353014929),(1095,1360143716006101034),(1096,3023151),(1097,1441214007528063008),(1098,1549697656571709014030),(1099,1080969471201878075),(1100,34155991687204313848217632),(1101,1026934528051560593),(1102,1026938925829267591),(1103,133605830647955),(1104,86871082803233),(1105,1020099166546597742856454406176),(1106,1094477525801844870),(1107,11437526296992653131814),(1108,118211527385238),(1109,125358218756238),(1110,1771076599854733148174),(1111,2250768510263448821774),(1112,10551974489564368805902),(1113,102266997989522),(1114,16375980203),(1115,132506923630800),(1116,111607544397852),(1117,132506923385002),(1118,1121523864993988761),(1119,136905506832562),(1120,132506923581642),(1121,19647258394216945615552526),(1122,1121530463808848073),(1123,11806461178466844016657),(1124,3514721),(1125,2892097),(1126,176478126473248),(1127,3579028674007930372125),(1128,2951834876849242325006),(1129,3449143),(1130,157786428801056),(1131,1040449725382910154),(1132,3579064702805016444960),(1133,176474837794830),(1134,15369502906),(1135,136905372664015),(1136,3383607),(1137,36574286156372784414244886),(1138,1445722008624758840),(1139,11843201539279130247199),(1140,2398324453952576544793),(1141,2810167),(1142,23878351220444054044270614),(1143,2810143),(1144,1292581477405999126),(1145,2547999),(1146,151046518514938761147261861910),(1147,1292563332980850710),(1148,3547439),(1149,238047488950286),(1150,1544778107864006670),(1151,9150548936445525671993),(1152,1117010367546597430),(1153,2892119),(1154,12080865429),(1155,1876156),(1156,118761685434515),(1157,7084265876919165763648),(1158,136905506963634),(1159,1094504467595583658),(1160,2398346971950713405454),(1161,133056611680280),(1162,3383631),(1163,2892111),(1164,7674777888648294695046),(1165,136905507012824),(1166,2744607),(1167,31133086873890274568036377),(1168,1040450275608510671),(1169,133056612319334),(1170,1089973372055986237),(1171,13208413754460270542886),(1172,19647110820264355939139598),(1173,1466517),(1174,16175112400),(1175,1771058585456223633422),(1176,132505111175335),(1177,9150670557827942449320),(1178,1035930179480633371),(1179,16711983288),(1180,1085495067438227601),(1181,3481969),(1182,1441187618644819985),(1183,4169450606597081743374),(1184,61056435924611024069853206),(1185,1116998273120780461),(1186,126456253825191),(1187,68916704646735860700725384),(1188,8412683686993449918614),(1189,968387732895285383),(1190,113808983597127),(1191,2028404384168011861222355525255174),(1192,1693488165703065656),(1193,6862832853051513225232),(1194,13872496542762679066649),(1195,9150639008432972570679),(1196,2398346971950981840910),(1197,936862532081139847),(1198,4464580488031405129753),(1199,1116976274834137143),(1200,132506453680335),(1201,127558852329543),(1202,36574286124860781162135577),(1203,1612345298024710199),(1204,1085481323139809415),(1205,129206509420686),(1206,129207784038539),(1207,11806461178466844147744),(1208,13577348635934461796369),(1209,13872496541113814548536),(1210,132506923581610),(1211,7084261359569871495198),(1212,118211057508499),(1213,1445686270402904086),(1214,19647258430258388293386262),(1215,125358755668167),(1216,1085497268072218825),(1217,8744526868602383892494),(1218,129206710821018),(1219,6493907013966452818001),(1220,131951059542065),(1221,1116998270905163831),(1222,1040445877025054862),(1223,972895730905194646),(1224,133605092835482),(1225,3449191),(1226,1040449725315760270),(1227,118211594215559),(1228,125358755684502),(1229,968389382498336903),(1230,15302598855),(1231,1121529913382043864),(1232,4169401053256614141977),(1233,2028404386284037923462673126735878),(1234,13208337187768711700559),(1235,136905573728361),(1236,12987016787981636993041),(1237,133605160050838),(1238,129206576603334),(1239,1585320400987095065),(1240,136905573990569),(1241,8892371093253520957623),(1242,1400655221998616608),(1243,819734300642762767),(1244,118211594018951),(1245,1080982122229792827),(1246,1292581477406097430),(1247,26599578134303431016529942),(1248,1085492868415045830),(1249,3579064702805016444957),(1250,4169256925423013724174),(1251,127007620407462),(1252,1099011915513651410),(1253,16926990841650492131688462),(1254,36574286084320138514333728),(1255,4169401058206027431950),(1256,75264524642103361567989809),(1257,1544788004408262688),(1258,29319698144468883111936022),(1259,132505110650929),(1260,7626978365443625745080110658355225),(1261,34155733468823773904101398),(1262,29319698112917294823981070),(1263,10551803340134145040406),(1264,1040449725517127830),(1265,7674777888648898789520),(1266,114363102093451),(1267,1589814654229102662),(1268,29319698112943136233275424),(1269,26296202859679909463449626),(1270,29319698112917294823981078),(1271,13577312604388730871887),(1272,26599578080260235488083990),(1273,8523368657784717525126),(1274,29319698004843549425926166),(1275,10588822942266880737311),(1276,118761685926023),(1277,113813011087441),(1278,114363102478471),(1279,8486475169637500305608),(1280,8486466158589753508040),(1281,13577312604388260962369),(1282,10551929453568162258970),(1283,13208413754460270772294),(1284,3579064714901120614422),(1285,3579028674007728914449),(1286,1121529913650503865),(1287,188030850195478),(1288,1117024664621293736),(1289,1040455772629557383),(1290,1121530463808970968),(1291,136905506963666),(1292,1058472916629209118),(1293,36574286156395326617550880),(1294,3579028681705518268430),(1295,1058456975589851235),(1296,129206710657163),(1297,11437373169657520209951),(1298,1121528814205984976),(1299,1504311682318065678),(1300,11806425149669825052697),(1301,1589819052812550214),(1302,827042477460455760500823244872),(1303,1089988771460898955),(1304,1085494518957547718),(1305,1085494518957662409),(1306,8966203116541158547657),(1307,132506990485703),(1308,132506990485680),(1309,74054676273597726984421512),(1310,1085495067505336465),(1311,1094504467595583690),(1312,133605830860978),(1313,133605830877365),(1314,8296332496021207130562548075782162),(1315,100957481266335730660638790),(1316,118761685434439),(1317,1085481323139948679),(1318,132506789404900),(1319,133056611729438),(1320,176478126538784),(1321,3579064702805016510496),(1322,14352192925980401221638),(1323,127008895590599),(1324,72846304000435343800713398),(1325,127008761258150),(1326,70730536206127803474788490),(1327,1040450275608019079),(1328,1085496717242679497),(1329,3579028655864109285398),(1330,132506923507913),(1331,11437508310082001494038),(1332,1950157048700657686),(1333,133605830910133),(1334,1090003616613032137),(1335,596758131001846170566351323168),(1336,289712427268365146958739079202),(1337,1040450275608092807),(1338,1121523866068074712),(1339,9187564045424666345550),(1340,136904500256983),(1341,1121523315976560841),(1342,136904500256921),(1343,1121523865061171353),(1344,1121528813870399704),(1345,136904768413877),(1346,1062978719843852475),(1347,74962256293718157952106630),(1348,1085497266461343889),(1349,86446092020557445412945946),(1350,1121528814138753193),(1351,292766963208470545),(1352,8892393620597372199057),(1353,202866405539872),(1354,15638233305),(1355,1121529911972421813),(1356,1121529913650462902),(1357,134156593365165),(1358,13097638680886774136866),(1359,6715326495144419672203),(1360,62871559003796005113151628),(1361,1044962122311327951),(1362,1058470170803519626),(1363,1090003616747274442),(1364,101716101226630),(1365,136904835916004),(1366,136905372541104),(1367,1589832798117167152),(1368,846849518089030855946956030024),(1369,1117025214511390934),(1370,10551929453568162258958),(1371,100066833784975),(1372,134156727894231),(1373,127006881923177),(1374,127008895525063),(1375,1040456872208490638),(1376,614090803558058118686878875786),(1377,1094501718346629335),(1378,133604220297363),(1379,972895731106586825),(1380,132506923598041),(1381,1121528812326559913),(1382,136355079987414),(1383,132506923376816),(1384,34155991763778153507848224),(1385,34156139369260888915304480),(1386,113804889874447),(1387,1044962121035997319),(1388,1058472919917772935),(1389,13208332681419566997559),(1390,1121523865060974745),(1391,1121523315305160857),(1392,15237406969485557424159),(1393,15772459210),(1394,5030428814283527379512238442545182),(1395,936862535436583047),(1396,13577348635934461657136),(1397,1094493471136932041),(1398,136903694680245),(1399,1117024664621359272),(1400,16926990841650492131713038),(1401,133606502006965),(1402,116009685147786),(1403,972895730905047175),(1404,2150183023526277184971203076702218),(1405,14362001441),(1406,819717260024864822),(1407,8523422700980246069390),(1408,8412683685340961161351),(1409,12322888965331752706065),(1410,176474837827598),(1411,123615100291544634567647238),(1412,14315123796898967068706),(1413,14905419607257672720418),(1414,819754099772031030),(1415,1121521666037842089),(1417,475424591503148559011811557512),(1418,106115086336030),(1419,819708462119526417),(1420,7969714099905612628104),(1421,127243907148985244444270679),(1422,7637771781922016583734),(1423,73450582312183234219262006),(1424,1121529913046163637),(1425,62871780391747587306209334),(1426,52778772979737),(1427,1067455927970775194),(1428,1085481323207401670),(1429,1103514961828012178),(1430,972895730300936330),(1431,571996609764109550677863374870),(1432,98416425255046),(1433,8966135548799832473746),(1434,8486470663288824971398),(1435,133605831139506),(1436,71946493676245460195525287123248996366),(1437,8966135551548611543186),(1438,1040455772025569414),(1439,1040445877024710791),(1440,1040450824424702118),(1441,1040455773166624934),(1442,8523413693780991590534),(1443,129207784562858),(1444,1080966174814453809),(1445,129206173147179),(1446,15369437304),(1447,11031603344631304355874),(1448,9150666051479267893455),(1449,1044962121573064870),(1450,128107534688406),(1451,1445686270402904102),(1452,127008760782983),(1453,1053969320827281543),(1454,1040456872678277270),(1455,1116998272919207993),(1456,10671095862),(1457,1080977169931051089),(1458,126456051793959),(1459,1121528813870399654),(1460,1040450824827379878),(1461,1049465171377447046),(1462,1121528814205796553),(1463,86871082917903),(1464,113260302041103),(1465,12617969311018801094687),(1466,105563720646689),(1467,927843788423544859),(1468,1080966175754420251),(1469,160949132097932079029763121166),(1470,26296202859679909463449614),(1471,12322934001327489499150),(1472,927847083938529329),(1473,279805884750272098667825020966),(1474,927847086958313487),(1475,1089970077414260850),(1476,1089973376486047912),(1477,810742502202261534),(1478,1117025764334076084),(1479,864790096045736000),(1480,1585320400450224145),(1481,4464634536726706454560),(1482,133054732910670),(1483,1589801458478759958),(1484,1094503917571063974),(1485,118761685377159),(1486,1094503917638443174),(1487,1121514518809747640),(1488,61056435924610470622994454),(1489,129207784284330),(1490,1121530461996646552),(1491,15237447497483620065294),(1492,132506923630768),(1493,73450730012249808406995078),(1494,98967590600800),(1495,1053947873034772511),(1496,136905507045564),(1497,7600878270131204579382),(1498,53199082463660704275710088),(1499,55617229250799540561395848),(1500,102265185853575),(1501,1099010266178748588),(1502,65289927304997658451706002),(1503,127008895680551),(1504,136349643120727),(1505,1585329197751590944),(1506,13577348635934797389872),(1507,13577348635934797389889),(1508,1085494518957547689),(1509,14362820694),(1510,65289410719586457463455889),(1511,1121528814205984944),(1512,136905036882101),(1513,1085495067505139857),(1514,133053390503966),(1515,1094503917571219657),(1516,136353804386393),(1517,5829855740962542395422),(1518,134156593750204),(1519,1121528812259319953),(1520,12987449133545864831007),(1521,7896134288640320413774),(1522,8597218685024632193230),(1523,1053959970750283865),(1524,9150449805020680085568),(1525,129207918780558),(1526,136904567341208),(1527,12281397278),(1528,8855364996965891448886),(1529,133053121257526),(1530,927841589400092687),(1531,13208337187767973437495),(1532,1053947876525031457),(1533,136905507012792),(1534,864744459064320025),(1535,9150666051479267508390),(1536,711652309847171095),(1537,1085496717980680364),(1538,1288072926284996630),(1539,7896044219949998620695),(1540,9150620975343235571742),(1541,74960116241692341310070841),(1542,1053967120931905690),(1543,6715326496793754263686),(1544,124806650757288),(1545,1026919682631073959),(1546,931005871798895159290219675704),(1547,133605160050823),(1548,123615100178952994481725446),(1549,8634121186418619629703),(1550,1080950781651591198),(1551,8486430102296889712670),(1552,710614156725252678529719926816),(1553,1026919682631098536),(1554,517519691585273116622387822728),(1555,1035941176207327271),(1556,31131869213115185679745038),(1557,9187577554575086256281),(1558,837768498281513075),(1559,1585400116922744864),(1560,9187564043226314096808),(1561,1117019163639873575),(1562,1085481323140030609),(1563,134156257861819),(1564,133605965357206),(1565,133606300901577),(1566,133605092892873),(1567,133057081778349),(1568,4169401053255070638102),(1569,1504245711217672223),(1570,12322888959833657655327),(1571,11437373169657520111647),(1572,411077715929231053555777610326019267510278),(1573,129207784399021),(1574,10551929466764516384793),(1575,1441214007528095776),(1576,11806208974138932191257),(1577,11437247068317056942099),(1578,136903694655641),(1579,968367938397724810),(1580,113256140365839),(1581,2914801757321091604502),(1582,292764764185214993),(1583,16711983320),(1584,131954281414705),(1585,1080969476101775532),(1586,594274090083926924079702065292),(1587,75264192533143952200892568),(1588,34154552728568325870919702),(1589,12322888959833724805134),(1590,1085496716772778129),(1591,963857191340261391),(1592,75263602025642968384438417),(1593,129207784259723),(1594,127008761258023),(1595,123617129618052973334986786),(1596,129206576603151),(1597,132505111232685),(1598,4746653347430740316531365471772704),(1599,8194885798074592952549514999496733),(1600,9187577560622400454840),(1601,114363102445583),(1602,1040445877024596103),(1603,133056343523430),(1604,129206576603271),(1605,105563720712225),(1606,1121530463808970936),(1607,911215146982866876630619643921),(1608,1121529912375124149),(1609,117570471175457090184601610),(1610,1085496718316142761),(1611,8892357563211104788625),(1612,289712426013869455805281026054),(1613,1040450275608043655),(1614,1117025762857664601),(1615,1121528814138876080),(1616,133055269781590),(1617,1396207697464320050),(1618,1121529913180356761),(1619,15369650290),(1620,131947838316593),(1621,8670996659617236861067),(1622,133056612122702),(1623,1058471271925932218),(1624,9150404794861318774800),(1625,1121529913650503862),(1626,96723215973965195295293472),(1627,927847086018789391),(1628,4169450602749730758688),(1629,5050921699085026383583491989643319),(1630,1085497268072161446),(1631,132506923598000),(1632,91281500304240868482957350),(1633,4169401053257285435424),(1634,960678044181284148693388820546),(1635,206716307021912),(1636,1121528813870317752),(1637,75264155639664602150125704),(1638,960671696029296936800586317853),(1639,240186664156269352916145717279),(1640,1085494517749383337),(1641,16616688747294119177346784401440301066),(1642,235851754438688),(1643,282270278483854357868694290438),(1644,106394327382951211756339232),(1645,13023883245184839188494),(1646,79171347292193),(1647,1121529912375025817),(1648,113643491624268673533354039),(1649,1445717609303105568),(1650,9150512902143969075257),(1651,1080962878159519856),(1652,96723215973969593341706272),(1653,65288783422209257534333078),(1654,105565599457344),(1655,1026919682966642856),(1656,837722860897443871),(1657,968372336846889098),(1658,1053944579467083944),(1659,16242262202),(1660,133056612188246),(1661,16175014064),(1662,927794854787031071),(1663,3579024175354293133326),(1664,128656686399566),(1665,124807523311784),(1666,136355146842232),(1667,128655343992862),(1668,927843788423381007),(1669,1121528814071783651),(1670,128655344189494),(1671,1080992565912535083),(1672,10551974491763392094230),(1673,1058457524204880006),(1674,72542633411202530060918817),(1675,864774697848676383),(1676,86871619936289),(1677,226505905602592),(1678,8855473044873370263623),(1679,9150512885652569923662),(1680,9150422813660022513722),(1681,436892599530553361),(1682,106394622792125097779666976),(1683,1026938926030594183),(1684,1360149212423135246),(1685,1058470171139063946),(1686,125358218756111),(1687,9187573048773214306472),(1688,131957100331120),(1689,128658297012326),(1690,15504023734),(1691,86445796998760748584001558),(1692,8523418197380820164758),(1693,12886196257),(1694,614091710584567810178229362838),(1695,1022435325195247754),(1696,1040449725315760209),(1697,8929151952371149709393),(1698,1040450275608486038),(1699,1058470170803527819),(1700,1080982122230399088),(1701,8523422702080295035022),(1702,4169432588351824986129),(1703,8855401009271242760281),(1704,7896044216647773003834),(1705,16309215382),(1706,1117005966950203407),(1707,16442941589),(1708,73148646126795141430788234),(1709,1067478468093370536),(1710,1638581),(1711,128654740119690),(1712,16926990787607296603275286),(1713,132503769030773),(1714,129206508961863),(1715,102264246001680),(1716,133053390389264),(1717,102264782872600),(1718,133053390454808),(1719,128655343943704),(1720,86441406101644783734988825),(1721,15704260667),(1722,8486466127797655748697),(1723,1950120765420929056),(1724,16241868896),(1725,129206509420559),(1726,131953878524016),(1727,133057014612080),(1728,1117024663345430617),(1729,136351925076083),(1730,136355683713144),(1731,1058460275534078091),(1732,1117010367815032890),(1733,15704997984),(1734,12987016787981636984849),(1735,8855364983771751915550),(1736,960678044181140015910979174434),(1737,1441214007528095800),(1738,100949475365906288218857486),(1739,36574175471422335386648601),(1740,842270997188419627),(1741,7084387477404552478753),(1742,72543150100227313032167502),(1743,68916704750315353461104779),(1744,1080990366620844071),(1745,8596691704486682026016),(1746,128649974521889),(1747,23878351220444054044270617),(1748,127248408177052279909130295),(1749,131948912058401),(1750,1121528814205796521),(1751,4178651795082777512440015679045646),(1752,1292595219824869408),(1753,8929057396574412693618),(1754,3800277004654282457102),(1755,1292580927314640918),(1756,12618036865013211848726),(1757,72846340893923491622494343),(1758,4665484102188652763256395961466894),(1759,4178567610929197779327296697794591),(1760,4665484102188652691194402668986382),(1761,1288047087694561297),(1762,6161428710995370622990),(1763,123314123386405014953541657),(1764,10588940063896416542737),(1765,16241279009),(1766,11843318655411645177888),(1767,1445673074652561422),(1768,936862535235281035),(1769,133053457252406),(1770,1121528813668991160),(1771,1504246261309030431),(1772,10588940058398791647246),(1773,3579028674007729045536),(1774,10551803340134145040398),(1775,1771076599854733115409),(1776,614091405364353001480388354113),(1777,1040449725315334291),(1778,29319698112935438443610129),(1779,8782530966338704686186579215245326),(1780,133053457252382),(1781,1950076232918024206),(1782,133053457252416),(1783,34155733468823776454246414),(1784,4169401058205087760416),(1785,36574175444400737622425625),(1786,129207180583113),(1787,8634004070833780318346),(1788,1860035030454681622),(1789,7932964730244871307328),(1790,26297162157915291007500302),(1791,7674696810111240904840),(1792,1085462078800461854),(1793,9187505471138766872729),(1794,9187564043775399035049),(1795,9187577554574280925337),(1796,7084369463005371957271),(1797,34155069282441685218099231),(1798,75264635318065312367788238),(1799,75264635367604908268863694),(1800,132506990706887),(1801,9187568552324238205144),(1802,11806781000563592462368),(1803,1638588),(1804,117659959287894),(1805,1085496717980688557),(1806,117660697673814)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568399,get4 s2568399 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568399 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa4c4868529098d 0x5bc2fa88d305d2 0x1fec1d8814901ea 0x23fc18082fd0c1e) (w 0x1fc43dc8721037a 0xce457d87cd0eca 0x1d43c581db09ba 0x1cfc04587dd18de)) (q (w 0x841b880211c32 0x52c64943b18fde 0x1cfc6e081710a53 0x1e2c57d87cd0eca) (w 0x1c841b085cb06f2 0xc0417e86190bb2 0x9bc4e2825f1222 0x1d943f880210f72))) (q (q (w 0x1e2c0ed84dd15f6 0xec401083710c1f 0x1a2621d84bc8763 0x232434447218fde) (w 0x2c46138825f0c32 0x23fc1d38c751389 0x1fcc57d84c51966 0x38743dc83b10fea)) (q (w 0x23fc652829a98eb 0x1fcc57d89c5125e 0x1ee41378e190e7e 0x32ec47f4dc19c3a) (w 0x32ee3dc87f30f16 0xe9c2aa83b91575 0xf5412e87dd0a4a 0x32ec449863f10da)))) (q (q (q (w 0x1fcc3c58dc103aa 0x379c35783b10fea 0x1f3470c873f0fe2 0x2bec3dc826f0eca) (w 0xf5663a87f71c3a 0x1f7455dc88d157d 0xf5455fc0750116 0x1cfc1d887f50fe6)) (q (w 0x1fcc55f43d59c32 0x1cfc1d887f5157f 0xee44d64c759c32 0x1fba65dc88d074e) (w 0x24a26e0cafb1786 0x2bec381829b0606 0x1f72381c73f0f16 0x1a0467c8cbb1b82))) (q (q (w 0x1fc41ea8c751bce 0x1fcc57d87cd0eca 0x386439f83b10fea 0xec670e87b904de) (w 0x1b921eac0e10569 0x31bc6f386810e42 0x386439f87f10762 0x1ee413787650f9a)) (q (w 0x29a1d8ce1d15f6 0x17743f78d8d003e 0x271402b80ef1926 0x31bc5458c5d1086) (w 0x1e2c3e687650e7e 0x18fc43685f104de 0x191446486430bbe 0x2bec1d882fb1126))))) (q (q (q (q (w 0x7e01083790dca 0x13e412e85250aa9 0x2aec1fa87f700ea 0x109c24083b91976) (w 0x2f0c25e84bb0fba 0x29e3f787f315f6 0x29a2eec43f1319 0x24ec31f886d04de)) (q (w 0x224c32288c90c86 0x12c1d882fb15f6 0x6f430740a7803e 0xdfc01083390f16) (w 0xe9a0dec3b105f6 0x6f43fa87f3014e 0x29e70c873f0fde 0x1fd40538abf0e05))) (q (q (w 0x386439f87ef037a 0x1ee200fc26f003e 0x7e010801f06e2 0x12fa053c2bb0b99) (w 0x73412941bd885e 0xec631a8b8c84a7 0xe9a2efc1fb0d31 0x7fc45b860f938e)) (q (w 0x187c34cc50b192a 0x1fcc2e0836706d2 0x1fcc34c47218a8a 0x1b9234cc01f0ff2) (w 0x29dc35487ef031e 0x13243f986c5074e 0x2b3a421c4c30a8a 0x26361d388570516)))) (q (q (q (w 0x130c3f98ac91086 0x13e4431484387ee 0x1ff447f886384c6 0x210c51285630abe) (w 0x1ee439085890d32 0x14ec1bc83710e7e 0x151401084c915f6 0x1a6600f87f90986)) (q (w 0x1c862b188630abd 0x16543fe88ff131a 0x1ee43f98afb0c3e 0x1fe42a285c10b12) (w 0x384427a4843803e 0x210c2858c9503fe 0x15143f983710696 0x84112801f0ff2))) (q (q (w 0x2e3441e870690c7 0x142c45b81c90a8a 0x210a4c6c4c30992 0x210e010861f06ce) (w 0x132426188630d31 0x1fbc69186e48d33 0xfdc1ff87dd10ae 0x2bec67c85450a6e)) (q (w 0x1a6400f87f90fe6 0x82c1b8884290c7 0x25d406688b7044a 0x8434c801f0ff2) (w 0x1574615469990c6 0x33e2421c59517a2 0x6ac61246998d32 0x3ec60c486387da)))))) (q (q (q (q (q (w 0x1fba545c17102e6 0x191421388c9097a 0xd542dd83850e42 0x231a55fc58915f6) (w 0x215c37287ef119a 0x1fcc57d8721084e 0x98c42b8564984b 0x2bec46383890dca)) (q (w 0x144c5fd4c758fe6 0x7c3fc82fb11fe 0x309265dce1d0d32 0x2ec42c487fd11fe) (w 0x1e2c1b4854b1536 0x1ee434c801f0ff2 0x30926c6c0211c3a 0x163c3fe88ff0b72))) (q (q (w 0x7c3fc878b0b12 0x309670e87b90d32 0x12ec64983f91989 0x1a744648c050a5a) (w 0x31d431f86450be2 0x2bec3e687650fe2 0x380c4e8870287f3 0x7c3fc87f317f6)) (q (w 0xde470e87b90d32 0xfe2296cd8d0042 0x22c29687fd11fe 0x1b445587dd0fde) (w 0x854399822f009e 0xf4c28484af06a6 0x161426084c7074e 0x1ee43f9878b0b06)))) (q (q (q (w 0x36341bc873f1c3a 0x15143fb85410d32 0x1fe40108c250b82 0x81c3b6406d803e) (w 0x271c27a892b19a2 0x76c074829b0fea 0x238417182e503aa 0x1ee43c58c750c7e)) (q (w 0x7c3fc83791c3a 0xa9c30f8cbb0526 0x363434c802100da 0x14b63f983a687f3) (w 0x1fe4296851507f1 0x1b4153861f003e 0xfe66c686990042 0x2fec48d820719f5))) (q (q (w 0xfe43fe852d8a26 0x1fe403682a70c3e 0x36340108699003e 0x246c103864880db) (w 0x131a1fcc51317f6 0x81c5d485650c1e 0x1582324c7f30402 0x39c589469d8b7e)) (q (w 0x317438180e908b2 0x184c10486e518de 0x1614324869d04c6 0x1a6400f87f90b06) (w 0x32ec1a483790e7e 0x363401083670c3e 0x82670e87b900da 0x13e42858da90fe9))))) (q (q (q (q (w 0xfe43fe8abf0412 0x187c65d83850c82 0x3634036835506ce 0x1e2c57d8e1d0f72) (w 0x1a6400f87f90fe6 0x754694401f8042 0xe9c44689c70db6 0x1e5c25e868111f2)) (q (w 0x27043c8878d084e 0x1e4420e842500ea 0x2c5c44686da8043 0x1cd2036c7910f1a) (w 0x1b4010420982e6 0x11643c04021883a 0x1b61d384b5138e 0x5541fcc88d0135))) (q (q (w 0x34d40368b3d0376 0x183a036c41d084a 0x1074212806d0066 0x24bc39c406d9a6a) (w 0x2dd46308c011222 0xd5442583710282 0x2ad4683460f86a6 0x2d22309c6190bb2)) (q (w 0x87612f8261043a 0x184c0be8143030d 0x7a4100860f043a 0x10f41f689c703aa) (w 0xe9c606801f025a 0x2cf441e84611322 0x25c04780630042 0x1b4006801300ca)))) (q (q (q (w 0x109403a841d1a6a 0x120c243864e8043 0x1e6c4b9879280db 0x18fc35c89d8830f) (w 0x11742b6858c843b 0xad2243c6b508d6 0x19622b6c45508a6 0xe842268a47148a)) (q (w 0x245433580c508d6 0xeb425f86770b6a 0x8ec162894e889b 0x2fc09981f9003a) (w 0x7e60b981350712 0xe1413982771b21 0x26742114273870e 0xd9c1b48ce684ef))) (q (q (w 0x7e60fc8384858b 0x201a2c6c8490709 0xc143ce460f8322 0x372c55a46138f66) (w 0x224a324c7990e9a 0x1e643e38833060a 0x1a7668b87ba8d33 0x165a372ca230e81)) (q (w 0x152c49947038ad2 0x9bc12d4765838e 0x1e2e5648a768f03 0x20223eec3cb19ed) (w 0x1a2437747ef8912 0x191446488091bc2 0xdec6e5882f0d32 0x1fc62cc83750f8e))))))) (q (q (q (q (q (q (w 0x43c38789250255 0x38441ba87c708fa 0x206c3f8854506f2 0x191c49e86ee8fe7) (w 0x12ec3b8868110ae 0x15143f987fb0912 0x1e641828dcb1036 0x1fc41ba87c706f6)) (q (w 0x1fce404837919ee 0x20f23fec37919ed 0xc146e58a6f1036 0xdd43e3837b0f32) (w 0x1ff43f984810fe2 0x206c56487fc8fe3 0x300c1218cbe8fe7 0x206c2648cf712ea))) (q (q (w 0xfdc5d347fd86f2 0x14ec37782310c7e 0x98c6d988570712 0x157c17d82d70986) (w 0x2a0450a8e130ac2 0x10443fe85071992 0x206c40487f3002e 0x20cc1ba87c71b96)) (q (w 0x175c50142318fe2 0x23245e1880885af 0x175e4928c4f0c8a 0xde46e58231105e) (w 0x233a3f8c3750f8e 0xee439689ad084e 0x1ec440d83a71012 0x9bc3f887eb0fe7)))) (q (q (q (w 0x1f1c1bc8231105e 0x1fc61bc8cf706ea 0x23e41c3833d111d 0x1d43ee47fd8c8e) (w 0x12f448887eb084e 0x202434089251786 0x8c4417826f0ffa 0x1f1c1bc87b11b96)) (q (w 0x1fc441281db06ea 0x1fea118c37b0f32 0xd5c0df47f195fe 0x132427488b686af) (w 0x1a6c2208d2b135a 0x3a407f87f09093 0x375441947f19036 0x233e40d82fb060a))) (q (q (w 0x25843ee89fd10a9 0x206c1ff853b1092 0x1f7667b85450462 0x2126456833f12b1) (w 0xd1447fcdcf070d 0x24960458849067a 0x8c43a689339b96 0x98c3ee87eb0f62)) (q (w 0x35724b9ccf7019a 0x30fc1228b8714da 0x82c4b987c7063e 0x25ce67b80cd116e) (w 0xb6c4b281450e1d 0x30441f688090b12 0x20f42e08c031066 0xc7c1428427074e))))) (q (q (q (q (w 0x206c4b98545187e 0xdcc3cc8cf71b96 0xb6e1c7838d0722 0x2024014c0290e59) (w 0x33dc11882db105e 0x17602e807285b7 0xe3602480b90176 0x1e421d86d102e1)) (q (w 0x33dc014882e871f 0xcc4e340298462 0x20221c8c0930892 0x206c16d8cbf0052) (w 0x98c492402999ee 0x8c45ea87b11b96 0x1f743f580290f8e 0xb6e67b881b197e))) (q (q (w 0x1f1c118893317a9 0x11263f587b10052 0x2dc05a804b0351 0x112205bc3a700e6) (w 0x1f1c16d882f04de 0xb741be44498052 0x1f7613789248da3 0xffc65549338fd6)) (q (w 0x206c657844892cb 0xcf46d8444999ee 0x25ce137884902e2 0x1f1c67b826f0fe5) (w 0x132416d882f0052 0xb6c41789330892 0x8c45ea80290f8e 0x5ba16dc7b11b96)))) (q (q (q (w 0xa2224c5fb01d2 0x26b43f5402986e2 0x24ce4e9846c8fe7 0x1d3216bc2d7189d) (w 0x11c0a049d18462 0x33410588b693a7 0x36c06a814093b3 0x29f419988bd08b6)) (q (w 0x20fa536c517009a 0x379c3404a6f87fe 0x29de045826f1786 0x374a55fc30316f5) (w 0x26d44534b138606 0x62457849b5860a 0x230c170891095e3 0x2bc61818af0962f))) (q (q (w 0x4ec09f83f1074d 0x504054813e96f7 0x2e9e21583fc8153 0x27e42b8961013d) (w 0x21ba5d4c4311199 0x19ac3be486f885e 0x28a4634863f0aea 0x309627d82909803)) (q (w 0x24ba4cec99d0b59 0x16546154c6f80f2 0xc0c1734c2b8656 0x370a655c0ef18eb) (w 0x236c49e4cbb831a 0x168246dc26d00f2 0x331651184890ade 0x15aa664c4550381)))))) (q (q (q (q (q (w 0x2ea2b5c6950d86 0x36dc55a4d17834e 0x192c2704d2981fe 0x221c20b842d0852) (w 0x62434e442d8cbe 0x1d2c13787388c97 0x34d66a788068d3b 0x310a5c0cb810fd1)) (q (w 0x1d1a48ecc05123a 0x10cc4034d4f8116 0xf6c281443396c6 0x2d8e03a8dea87b7) (w 0x122c6c6c0f308dd 0x20dc49787409b23 0x21844494837900e 0x19540ed83b490c3))) (q (q (w 0x2a2c20b826101f6 0x24542958c050c92 0x19dc69188f90bf6 0x215c25e86ef0d02) (w 0x1e643ec877b084e 0xed604581671b96 0x3a407f8b55003d 0xc1449181db11da)) (q (w 0xdc42b2810d0a12 0x1e644158cf7076a 0x20244198dcb0c62 0x204c39683a707a6) (w 0xa9404981b88c93 0x1ccc46d83530dde 0x108c0ed84b10802 0xc144918b871382)))) (q (q (q (w 0x434284851507ca 0x32b421e83710aca 0x18c43cc8cf70c92 0x165c1d388331b96) (w 0x33dc6f488130d96 0x5c1da85648b2f 0xf4c28888090e5a 0x293c18f83a719f6)) (q (w 0x33dc409859706f2 0x4321dac6311056 0xddc0148799157e 0x22c2cbcdcb19ee) (w 0x165a324c3b504c6 0x35722cbc3b504c6 0x23a40ed89230772 0x4345c383770f32))) (q (q (w 0xa2414082870846 0x1d403c86ef0882 0x33dc3248cad0b2e 0x333a2cbc3b504c6) (w 0xedc4918cf903b6 0x20cc6ae83050772 0x192453e80168c93 0x4345c383770f32)) (q (w 0xa0414388090846 0x32b437784410512 0x204c03a808b00f2 0x1c3c1da826319ee) (w 0x13c449140178b2e 0x18fc46783888c93 0x248c0ed825f10da 0xc7c0868a7d1502))))) (q (q (q (q (w 0x98c6e588130986 0x5c2cb870f076a 0x28cc1d345978f32 0x7c12f81db1246) (w 0x24a431f80ff10da 0x204c26183050712 0x5c1da82631b96 0x37b42cb88330f32)) (q (w 0x1fbc617401799ee 0x33dc1bb8016876b 0x1a1a00bccf71bd2 0x6a405d459782ba) (w 0x24bc1378dec8fdf 0x1c3c693801e919f 0x2a0616e80ef01fe 0x13cc28683710d31))) (q (q (w 0x5c4178cf70986 0x248c1e082dd1b96 0x17c40ea81db0c7e 0x372c4178173119e) (w 0x204c67b80171502 0x2a0624488748783 0x1bbc1dd888d0845 0x1d40458079195a)) (q (w 0x17021e0c8130782 0xec61d88b8d1476 0x37a467b83c11ba5 0xf0640983a719ee) (w 0x224a2cbc15b0b2d 0x23cc0764a3b96ae 0x3fc0ed88cf05d2 0x29ec67c88091246)))) (q (q (q (w 0x2cc41d384070836 0x204c261829301c2 0x165c6e58017105e 0xde452783c10d0e) (w 0x14a41b140ed99ee 0x854456895906ba 0x17f41a981030c72 0x8cc1b481bf0b96)) (q (w 0xd8e17e83010672 0x2c5c3088085043d 0xd8c117835306aa 0x1f643bd830105fa) (w 0x165c6e5882b1032 0x5c417826f19ee 0x1a1c05e86310f32 0x13f440443638782))) (q (q (w 0x171c4478c470ca2 0x21b447088451276 0x190c045807f010a 0xd8c44989c50c7e) (w 0x20ac3ec877b03b6 0x5c417826f1b96 0x1a1c05e86310f32 0x1fc417344fd8782)) (q (w 0x1d404588e1195a 0xd8c44989c50c7e 0x1e646e58017105e 0x13f44918bbf0c62) (w 0x130c1bc8a4f01da 0x33dc31887991026 0x14341f18a7481db 0x88c1a94363967a)))))))) (q (q (q (q (q (q (q (w 0x145c56e422386d2 0x1c3c2518c55002a 0x20bc1bc8a4f082a 0xe9c1b1892303b6) (w 0x33dc409801701da 0x18c43cc84c30782 0x73415a822289fb 0x165c076801309fa)) (q (w 0x3b63188cf70782 0x9bc5e38525111d 0x295c1da8cf889fb 0x2cf46e5882b1026) (w 0x191446483c10986 0x190c49d84fd1246 0x372c34c863f10da 0x1e64076883306fe))) (q (q (w 0x20ac00b882f0c62 0x2f0a00bccf71bda 0x2f0c40240ed8d02 0x1a0400b85b11052) (w 0x10c45e986ea876b 0x2b745f343c1884e 0x12fa27ec5130902 0x5c2d884fd0782)) (q (w 0x2014289868108ca 0x5c2d8811d076a 0x2a6c5e18828876b 0x159c14086ea8783) (w 0x20a421384310a22 0xe9c2dc8bc3097a 0x204c1b488050782 0x1a0400b85b119ee)))) (q (q (q (w 0x1c2c2408e068783 0x144440289af0976 0xd9c2ca8253074e 0x33dc40983c1076a) (w 0xed634080170b62 0x20141e0c4890975 0x14a634083c089fb 0xed4416868109f9)) (q (w 0x12fa1dac0170b62 0x22c6f344fd8912 0xf41dd83a68c73 0x2aec3f34699808a) (w 0x301437580751246 0x3bc62e817303b6 0x204c1bc8a4f1956 0xe1431f85f111c2))) (q (q (w 0xd5431887950606 0x1ca41b2810d0326 0x20ae00b85b119ee 0x7540ed84f90c91) (w 0x238442e88a70b46 0xe142b7863f0c82 0xd542618183139a 0x18c43ca83050e52)) (q (w 0xd9408680170b62 0xde4527464999ee 0x20b467b8649119f 0x16b2324c0170b62) (w 0xccc289881314fa 0x33dc1b38369023a 0x5c2d8882b0e16 0x9bc46c46498c92))))) (q (q (q (q (w 0xd540cd86491052 0x33dc3948365021a 0x16c440280170b62 0x10dc25e4649802e) (w 0x17c44648a8b0c9e 0x12441c2863f0c8a 0x233c03c8305092e 0x1ca43ea87731022)) (q (w 0x36943188795100a 0xd5400b85b10c92 0x10de67b8365021a 0x222c03989870979) (w 0x1d404580e90fce 0x5740b8816f0032 0x4346d2814702b6 0xda408e804906ca))) (q (q (w 0x20ac3858cf706ce 0x193a445c0170b62 0x22c6eb84291516 0x20441d4897f195a) (w 0x1e5439487d50ee6 0xd940868da50c62 0x204c00b85b119ee 0x1f9c6cf8cc88c9f)) (q (w 0x11f40748113180a 0x293c445864f08ea 0x232421b86eb06f2 0x18fc32285f1122a) (w 0x125c2488385003e 0x1e541aa83050912 0x12046d288050c62 0x474415870b0c92)))) (q (q (q (w 0xd94086836706d2 0x204c00b85b119ee 0xd9640983a6821b 0xd9428b85bd0b5d) (w 0x1204086882d0666 0x474415870b0c92 0x16c467b836706d2 0x24c41f410d802e)) (q (w 0x1dcc4088a770fce 0x56c0ae80190faa 0x56452787290306 0x12c440983a719ee) (w 0xd9600b85b1100a 0xfd221bc09312d1 0x12ec00f8481077e 0x157431c8681076a))) (q (q (w 0x1f543b9881104c6 0x124602180170b62 0x11dc27c8bf719f1 0x19dc25d848107ea) (w 0x5c42fa85f11326 0x1d401a80311246 0x32b424880b708be 0x20a454d8857086e)) (q (w 0x1e54086804306ca 0x640a3837f0c62 0x1ca40c1815b02ba 0xe9c67b8159149e) (w 0x16c440284af1026 0xe3a1b2c5b9002e 0xeec4e0882904f6 0xd94375807b0fce)))))) (q (q (q (q (q (w 0x57400c81470a82 0x293c394818302b6 0x204c1d38cf702b2 0x5c2d888050962) (w 0x7c1df894880f7 0x3a407780ff0e16 0x16940a043658f2a 0x11dc5f380470762)) (q (w 0x167a1c7c4810b82 0x20a4288882d060a 0x108c27c8cad085e 0xe3c016803107ea) (w 0x17046ab85890f2a 0x298c213810d00f6 0x12ec24085f510ba 0xd940b785f10cee))) (q (q (w 0x57400c83a7095e 0x51c409863102b6 0x56452787290306 0x5c2d8880519ee) (w 0x33e41da8cac80f7 0x17ec03d83bf0776 0xe9c257836502de 0x293c39480190306)) (q (w 0x51c0ad815902ba 0x5c2d88cf71026 0xeec6ac407b8c62 0xd96007800d077e) (w 0x31f21c7c3a708fa 0x29e44358b5f06f2 0x10bc4148a33071e 0x18c43ca8cf70986)))) (q (q (q (w 0x66c40983a706fe 0x5c2d88729100a 0x1ec0078d59195a 0x21ac1c743b5801a) (w 0x17ec60280ef0e16 0x204c1da84bd0d02 0x1ca4402819b0f2a 0x293c65680170b62)) (q (w 0x340078d5906f2 0xe3e67b863100f6 0x1e542618a3318f9 0xed600b85b10c62) (w 0xc0c1da8c411051 0xe3c07481131226 0x32b46ac8379149e 0x1ec318879519ee))) (q (q (w 0x20140cd8813074e 0x3400b85b10e52 0x12b44fc438f801e 0xe9c1b2883f1112) (w 0xbec4a3870a86cb 0x76c13688db157e 0x2d6c37581ab1246 0x1d401580310126)) (q (w 0x204c1bc8a4f06ca 0xdfc318879519ee 0x1ca4402819b00f6 0xd961c780170b62) (w 0x1c2c1a9892b16f5 0x317455f821505f6 0x6ac07f826d06ba 0x2640498a4f0dd6))))) (q (q (q (q (w 0x33dc40980750062 0x20140cd837f021a 0xed600b85b10e52 0xe1c34080791671) (w 0x12f446686eb1bb6 0x293c213888d18c2 0xed44b4837915ce 0x33dc1c7836519f2)) (q (w 0x1e543ea87731022 0xe9c03d837f0c62 0x1ca4402819b1026 0xfd21b2c0170b62) (w 0x8cc08e8517133a 0x1bac0df804b111a 0x76c49780790206 0x94c49180ff04de))) (q (q (w 0x237c53d8a4f1052 0x1c2c416837914fa 0xc0c18082fd060a 0x1dcc40884c305f6) (w 0x43431887950faa 0x20140cd8813074e 0x6405e8cf90e52 0x16c41b28cf7145e)) (q (w 0xd8c416411d802e 0x238442e8923198a 0x333c31f864103b6 0x18c43ca84c30712) (w 0x20140cd8813074e 0xd9400b85b10e52 0x20a42a58a8886c7 0xd8c131826f016e)))) (q (q (q (w 0x3fc62e86eb111a 0x18c43ca8813149e 0x33dc5178cf906fe 0xde408e80170b62) (w 0x12b423a40b799ee 0x2dc1db883f1112 0x225205bc813074e 0x4641a98a4f042a)) (q (w 0x3a40868cf701b2 0x26244978a4e823b 0x100404780971382 0x248c0ed811d0032) (w 0x1e5426180e9168a 0x20140cd807b0c62 0x2dc03a83650e52 0x16c440983a7076e))) (q (q (w 0x2c44414411d802e 0x100404789c10dd6 0x1ca4402819b1026 0x1e540ed80b700ea) (w 0xd8e00b85b10c62 0x248c1b182c10031 0x1ec31884c3168a 0xe9c1db80b706ca)) (q (w 0x47400b85b11026 0x248c1378c28823b 0x20b446f8a7b1052 0x19dc25d84810912) (w 0x293c07f8ab50be2 0x1d408e8cf906f2 0x1e5467b84c3016e 0x66c40983a70c62))))))) (q (q (q (q (q (q (w 0x5c2d88729100a 0x8bc1248a38816f 0x29dc1a988291abe 0xde42038a4f01c2) (w 0x1f543b988110026 0x20140cd8813074e 0x1ec05b8cad0e52 0x33dc00b85b1021a)) (q (w 0x169c182882c823b 0x21ac13185b90712 0x1c2c31f85650abe 0x3bc43688a916aa) (w 0x76c44a826101d2 0x22c4148a331246 0x8541168a4f14ee 0x130c1a9822306f2))) (q (q (w 0x1e543ea87731022 0x20140cd8813074e 0x1ec05b8cad0e52 0x6467b810d0c62) (w 0x5c2d88365023a 0x210c4da882c80f7 0x1ca4402819b04c6 0x7345958bbb0596)) (q (w 0x130c52d892303b6 0x7240f48813074e 0x2bc4385811d056a 0x22c03d82930f2a) (w 0x2dc6568379149e 0x33dc086863106ca 0x272a111c0170b62 0x20b418289b519a6)))) (q (q (q (w 0x22c0ed8223155a 0xde452d8a4f1246 0x1f543b988110986 0x66c40983a70f2a) (w 0x13c6568729100a 0x2eec15b82930032 0x7240f481cd1656 0x2dc08e807b056a)) (q (w 0x16c4086863106ca 0x1f0a03dccf7002e 0x16c467b807b06e2 0x13646ad4017802e) (w 0x2de36b879c80f7 0x2ac2448d731b11 0x34e4263410d8b32 0x385208ecb3708a6))) (q (q (w 0x1e7c0a94223935e 0x8b600e81610eaa 0x4d4099833f00a2 0x17ac1c28173017e) (w 0x11b433986470bf6 0x9260788189137e 0x740b0875502a5 0x4d4099833f00a2)) (q (w 0x17ac0b78173017e 0x16844e686c30bf6 0x16142c4858f1a0a 0x3c4124844b0736) (w 0xdec6838189002e 0xcfc116401d86ee 0x5cc09a8133009e 0x12ac0748d3f02de))))) (q (q (q (q (w 0x1b0c2fd85eb017e 0x163c68285a1139a 0x2cdc22985850b12 0x2dc0c4801d0156) (w 0x35bc1bd8d07002e 0x131a09ac2fb06ee 0x20d426a815394ae 0x92600b822d966e)) (q (w 0x246c62f8aab098d 0x12041248495121a 0xddc00b8373026a 0x2fec49b8a94826b) (w 0xb0609a80170c0e 0x125400ec3130039 0x2dc6828d6f0872 0xd8e1bb82c106e6))) (q (q (w 0x1b0c32388931a61 0x161424085890b42 0xc4c1b184530492 0x34141b980b70312) (w 0xdec68380170582 0xe9a160c3771ade 0x114c26a84c71366 0x5c00e80ab166e)) (q (w 0xddc6b7837f0582 0x12041248494803b 0xdcc05b40ab86ee 0xddc68280ab003a) (w 0x2fec685890c803b 0x5c09a82c1003a 0x181c49b8a7c803b 0x2ae00e8017064a)))) (q (q (q (w 0x34da09ac4d5074d 0x12b42fd841d1a76 0x341c225846d0ce6 0xd8e6e889188583) (w 0xd8c6808d3b1809 0x16242ce86c30bf6 0x4d41f582c10b0a 0x2ac682837b1a0e)) (q (w 0x13a427c801706ee 0x2f2c0dd810d098e 0x3a40888115020e 0x7427582f906e6) (w 0x131c1bb80ab1a0a 0x97c1378d0e820f 0x16d43d242c184c2 0xd8e05b8baf0322))) (q (q (w 0xd961608cd50c31 0xe3e36e85b50dd5 0x1e40458d011576 0xed626384d500ea) (w 0x98c136845f0dd5 0x11de2da88af1222 0x109c21889e31a01 0x9b46f38681097e)) (q (w 0x1e7c3aa8d070dba 0x1a0425d44918f4e 0x124422f82631bce 0x11dc3aa879f0f4e) (w 0x474276810d06ca 0x2dc68281d505ee 0x2ac1b98363026a 0x5c26383b51b16)))))) (q (q (q (q (q (w 0x4761bb837b1a0e 0x5cc21c810d11e1 0x13d407481150752 0xd8c1da811d05f2) (w 0x41c682837b1a0e 0x2ac1bb801d06e6 0x32f41d34107898e 0x47626a854b05de)) (q (w 0xc7424082490219 0x740558d05020e 0x1ddc2ef424986ee 0xe142d18893058e) (w 0x19e4323885d0712 0x137426984bb0d02 0x131c08e82490466 0xd8c6c5813507a6))) (q (q (w 0xc8418c8cf51a0e 0xbec00e831d016e 0xdec0558d05020e 0x362c1b18b9306ee) (w 0x2ac68282fb063a 0x74124837b1a0e 0x346a083c377020e 0x434235811d8cd6)) (q (w 0x341469983ad1b16 0x2cdc21c85870896 0x2ac1b98017020e 0x1aa4160413586ee) (w 0x2dec47c81d50356 0x12ec17d868105f2 0xe9c2dc80e71726 0x341400e8d8b021a)))) (q (q (q (w 0x136c2c48a43051a 0x5c0838b370b06 0x22c0558373016e 0x4d41bb837b1a0e) (w 0x34c2124c0e9026b 0x226c0d542c18a96 0x2e4c17d8b7b0eda 0x4341d384ad01ce)) (q (w 0x3a41248d011b16 0xa34682801d06f6 0x16241bb8b371486 0x41c2c3858309b6) (w 0x9260558373002e 0x25841c7898918dd 0x4d468042ef911a 0xbe40ea82ef05ef))) (q (q (w 0x160c26d837b1a0e 0xdcc05b8017020e 0xbda177c24906ee 0xbec62e838f111a) (w 0x136c1bd8d0705de 0x2dc00b81070b06 0xbbe124837706e6 0xbec17c8ae70369)) (q (w 0x16841d3840100ea 0x17ec35c894102e6 0x26fc339866b028e 0x34046c5810d08da) (w 0xdec68382ef026a 0x136c2c4828d1a0a 0x10e42c3844b0b06 0xddc00b8107166e))))) (q (q (q (q (w 0x4d612480ab06e6 0x17ec55e8c8302e5 0x434034846d0ce6 0xdcc21c8d051b16) (w 0x17ec60242ef8222 0x3404086846d0ce6 0xdcc21c8d0505de 0x362c086893285df)) (q (w 0x4d417784270872 0xdec68383730492 0x2cdc0558d05003a 0x112c2c184db06ee) (w 0x7600b81070b0e 0x341c00e837306c5 0x341a00ec37706f6 0x112c57040ab86ea))) (q (q (w 0x1c642da8728820f 0x2dc0c280aa826b 0x362c09a80ab8336 0xa0c19683948493) (w 0xde41b88d3a8507 0x4bc32542ef8492 0xa0e0d38282825f 0x36ea0bfc17f1ae1)) (q (w 0x4c6fb42f7887a 0xc660c48abe85f3 0x147218ec18d11b5 0x133c2ef4363925a) (w 0x11de18f878a86cb 0x30aa248c1cb14d9 0xdfc0cf449783a2 0x13a626a898c833f)))) (q (q (q (w 0x37ca275c19114ed 0x166403444ed8936 0x14761d28d2680d3 0x2ea22aec32b1085) (w 0x9b447f41998332 0x8c64c45a580f2 0x1446238a230b42 0x18c61368dde8bbf)) (q (w 0x19264618d9906b9 0xaf423180c10c45 0xc2431b813305ca 0x18bc2f5848f01e6) (w 0x118e33586b90ce6 0x1f243dd84891281 0x192e25d8d8a8c47 0x39c0a0864f8902))) (q (q (w 0x1914464810b001e 0x1b5e13182070712 0x34044648431097d 0xf446380990c8a) (w 0x12941c683e3071e 0x71c682810b1b16 0x4a624081290402 0x4f409483e90949)) (q (w 0x42c00e8d0d05de 0x1914464864a8253 0x694086838f118e 0xbbc36b80e70252) (w 0x3414182800f06fe 0xb02094c01d1a1a 0x191446480711352 0x362c086838f118e))))))))) (q (q (q (q (q (q (q (q (w 0x3414006837f034a 0x1c6085800f176e 0x19140a088c90c9d 0xb061aa838501ce) (w 0x12041478d630b41 0x39c09d8141034a 0x98c1c4864110ba 0xcdc67a82c100e2)) (q (w 0xdfc23282ef0252 0x3414182810b001e 0x1c600e83791a1a 0x11467a81cf074d) (w 0x1c61bc8071008e 0xd843aa83ad06c9 0xe24363846b0b46 0x191c335885d070a))) (q (q (w 0x192c34086770cf2 0x153c5258d01026a 0x362a094c3d3056e 0x35740948d311be2) (w 0x1c42c985850896 0x5c6828305021a 0x74686846505de 0x2972038c37f06f2)) (q (w 0x6f425f8d01084e 0x3444986451192 0x128c50a4129801e 0x329209dc58f074e) (w 0x34c4177812905f6 0x221448684c70276 0x12044cf4129802e 0x131c6c581290277)))) (q (q (q (w 0x5c038890d110a 0x19dc325407186f2 0x122c3be81298cd6 0x362c2258d0d1ade) (w 0xbbc00b858f0b0a 0xb0600e837900e2 0xb921c6c3031725 0x191c31783850676)) (q (w 0x112c236867308c6 0x362c1c685890b0a 0xc0c1608d05092a 0x15a40388d6f01e6) (w 0x343423282ef002e 0x2822038c01d06f2 0x29542e542c18912 0x192e3aa8757071b))) (q (q (w 0x16d43b9838d0031 0xd7c09a438d8c96 0x20442da87a68c97 0x1b1e2da879e8c9f) (w 0x122452846d78faa 0x8ec134838c8edb 0x193c3b683850712 0x192c529438d8dae)) (q (w 0xb0407c8101071a 0xc1400b844b08b2 0x16245c9438d8912 0x12241c685850c97) (w 0xc1403882ef002e 0x741bc8d0d1a0a 0x25021c6c3791b16 0x362c6b780f3095a))))) (q (q (q (q (w 0x143448d848114fa 0x11640dd8157074e 0x163c4428585098e 0x5c038838d121a) (w 0xde400e8d0d05de 0x1614184864a80e3 0x343417780171a0a 0xe36225848b003a)) (q (w 0x5c19888851949 0x1c41ba80b68f17 0x18bc511407186f2 0x1de433984630686) (w 0x5c2b4838d16e6 0x341c00e8d0d05de 0x16123bcc59900e2 0x12241778017101e))) (q (q (w 0x3fc17784890c96 0x7468680711a0e 0x2e82325c2fb1b16 0x16146b784af095a) (w 0x192c682858f0662 0x341c6c580ff002e 0xbbc00e8d0d00e2 0x163c3c58ba48c97)) (q (w 0xed455a478b802e 0x112c5b986730bf6 0x122400b85850b06 0x341c325878b1a0a) (w 0xbbc00e8d0d00e2 0x26a23f3cd8b08ca 0xe3c698807910f2 0x20461418285101f)))) (q (q (q (w 0x33d413e827f101d 0x164c2de83951022 0x341c07f8489002e 0x35bc1848778901f) (w 0x341424487e7101e 0x34346c5864b0f16 0x1c423282ef003a 0x12245c9477986e2)) (q (w 0x192e1b8864a8fcf 0x35bc0d38079071d 0x19ac55a8b73071a 0x12ec34086770bf6) (w 0x192c3c58d050912 0x1de423282ef1b16 0xdc468680711a0e 0xb046c5438d803a))) (q (q (w 0x341c07f82ef0896 0xb0600e8d0d00e2 0x192e232838d0219 0x940d682bb129d) (w 0x8ec0f880c900a2 0xb9c1728b7308de 0x19ac1c48a05156a 0x1ae432385fb0c5e)) (q (w 0x192c4e685a10d86 0xc1416085850b12 0x1b5c32782ef002e 0x341c07f838d016e) (w 0xb0600e8d0d00e2 0x4ec07f812908d9 0x22142c284c70896 0xb04682890d0b1e)))))) (q (q (q (q (q (w 0x7400b8d0d1a0e 0x3042094c07105de 0xd4a09dc36906ce 0x4ec5d884af0a9a) (w 0x246c4d884c70a0e 0x4a400b890d0b1e 0x22c13186488583 0x20fc37887ed08be)) (q (w 0x22d42a687330c62 0x12b41d38353042a 0x207c17785c1095e 0x192469687ec8c97) (w 0x1cce40f8c4104de 0x1bc439986a91b01 0x12b41d3880b151e 0x192c1aa85bf095e))) (q (q (w 0xbbc00b8583098e 0x1f2440f812908ca 0x1c43a780ff071a 0x7424082c10f36) (w 0x16f403283528c97 0x1cce0ae84011156 0x20c43788dc91975 0x207c2138961111a)) (q (w 0xc404983168ef3 0xe9c5ec804715ce 0x39c39986b70ef2 0x3fc416881f08ca) (w 0x1f24325859308b2 0x1d3c00e879b071a 0x4a424082c100e2 0xa544af4317802e)))) (q (q (q (w 0x2bd401788ed066e 0x2cf400681d503ca 0xea41d6882709ee 0x1f24225808b1a52) (w 0x1fb2017c79b01fe 0x164c2bc802f062e 0xb043a784590c96 0xbbc00e80170902)) (q (w 0x1ada017c38d00e2 0x108c1d384010776 0x30143f687791156 0x17ec55a8075103e) (w 0x3fc5b984590ce6 0x1d3c3cd87c9105a 0x1c4177801d002e 0xbe017844b071a))) (q (q (w 0x7a214ac1bd0e81 0x8bc29684f5001a 0xe9c45a854d07c6 0x745d884af06a6) (w 0x131c1608aab0b1e 0x5c094890d110a 0x8041998626845f 0x2aac5fd822f0276)) (q (w 0x24341608885098e 0x4a42328017005e 0x1fb403a8276805f 0x1a0413784eb1bce) (w 0x260440588310976 0x207c17783e90b72 0x22fc40e877f0fb6 0x120400b8587098e))))) (q (q (q (q (w 0xb060228212845f 0xbc45f881f074d 0x37640b94317802e 0x20c4275880a89ef) (w 0xe343e480710e9e 0x22fc40e877f0fb6 0x3712296c017005e 0x28e465e808b04c6)) (q (w 0x3fc177852d0b72 0x1c43a7801d0f36 0x161c26388bf0b0a 0x14b618b8017005e) (w 0x20c403a826f0c91 0x1de425889810846 0x1fb41dc85b90042 0x161c26383170a5a))) (q (q (w 0xe343e4812905de 0x743cd80ff105a 0x22fc2c280710e9e 0x1d02017c017005e) (w 0x25dc39a43178fce 0xf7415d83648a5b 0x18fc2cf85a1070a 0x6b4132826f10ba)) (q (w 0x24a45be85f50be2 0x3fc0458c0511da 0x189e13283648a9b 0x1e1431c84eb061a) (w 0x331c2ce87870ea2 0x19e42fd885d156a 0x12241e0808b0d02 0x19262cc85f90a5a)))) (q (q (q (w 0x1f9c3c6854d0f75 0xe9c1e98649062e 0x136c2c384c709ba 0x7400b85850b12) (w 0xbc1c6807105de 0x1f9c2a6878c8c93 0x98c22f86da8a9b 0x1a043238639127a)) (q (w 0x1e3427583c10f2e 0x153426987870ea2 0x1ac416c464b89ba 0x9bc42e85ff06ca) (w 0x6c415e81d704ca 0x2df447689290bea 0x134c32580ff156a 0x22c26e83d30a9a))) (q (q (w 0x1e1407f8622857b 0xd9215ec599057a 0xe242d1835f06c2 0x19e4323885d070a) (w 0x12241e08cc30d02 0x1ce439887410e26 0x15a426e83d3057a 0x134e07f8db8857b)) (q (w 0x1e3440183ad1a51 0x162418b87e70116 0x5c15e84c70b06 0xe3403882ef003a) (w 0x12b4257844b005e 0xe0431c42bd8c92 0x32d422f8796862f 0x1e3c3a8878709d6))))))) (q (q (q (q (q (q (w 0x1e4c18b838704c6 0x1e3c3c2846b075a 0x191c33587870ea2 0x2504340867701fe) (w 0x17e429684890782 0x1c4177801d057a 0x112c0178599071a 0xaf632484ad095e)) (q (w 0x5c15e8885074d 0xc5e2ef8ab4857b 0x1a042fd80791569 0xbbc36f87bb0782) (w 0xe3400e8785005e 0x19ac42f8ab48a9b 0x122434086770bf6 0xbbc3dd83c1111a))) (q (q (w 0x1e1407f87bf005e 0xe3415e87b7003a 0x137c1d9454d8a9a 0x177c06584708bbf) (w 0x7543c087968197 0x8546af84f50ac2 0x16741a983b909f2 0x16242de85b9098e)) (q (w 0x100425885850b0e 0x15340948017095a 0x1a0447c8791074e 0x1e341e0867910ba) (w 0x11942cc890105de 0xbc00e82bd0f12 0x9cc1af8ccc8bbf 0x3dc0a584030b86)))) (q (q (q (w 0x5cc0b886db01fa 0x20fc5628075163a 0x177c3c787510f0e 0xf0434086470bf6) (w 0x1e243c68717074e 0xbbc00e80170f22 0x153415e802f0252 0x17ec31783168bbf)) (q (w 0x26fc4a086730f9e 0x112c25784ad16e6 0x15a42d085890b0a 0x4a419c82ef002e) (w 0x15342ef830501fe 0x9466b4317805e 0x288c507846f00a2 0x19ac1c28ab5140a))) (q (q (w 0x1ae432385fb0c5e 0x5c2b483170d86 0x4a419c846505de 0x15342ef830501fe) (w 0x8c0634317805e 0x311c511835f00a2 0x18bc1c28ab5140a 0x1b9a011c6470bf6)) (q (w 0xd4c2ee82150c62 0x16142c385bd098e 0x1d40a3883f095a 0xbbc00b8ab5140a) (w 0x177c07f854d0252 0xc5c2448801074e 0xc06545dd805e 0x1ad430e82d90542))))) (q (q (q (q (w 0x6fc2e985cb0ca6 0xe240f882bb06c2 0x18fc6238a23070a 0x3fc2fa85f111a6) (w 0x19cc36185dd060a 0x1f3c3b487230046 0xc5c244848d0ffe 0xce417780170ad2)) (q (w 0x177c18282bd0252 0x1a02001c02f0a9a 0x1f7c38f83c10046 0x177c18280030f96) (w 0xbbc00b85690a9a 0xaf401781290672 0xbc17785288007 0x137c26588a68047))) (q (q (w 0xf5c2368ab101f2 0x161432a84870896 0x16840fd85890ba6 0x19e4335885d0b46) (w 0x5c1af83c10cee 0x1cc439a81290672 0x18bc24482bd0e86 0x191c1c283890476)) (q (w 0xc29687390046 0x74038838d005e 0xc389874105de 0x114c2c2400380e2) (w 0x1ae42d080238b12 0x5c00e8003003e 0x5c2638b36805f 0x1c600e8003003e)))) (q (q (q (w 0x3a4038845316b9 0xbbc01785f102de 0x74001801f110a 0x3a461c402f802e) (w 0x2732065c16f00e3 0x7c177835b0046 0x8e00b801d0006 0x74001822d003d)) (q (w 0x6ac0a14129802e 0xbc240812883f7 0x2d7c4358128805f 0x74001801f110a) (w 0x8b61bf8599002e 0x304099886b0de9 0xb9c17281f10b9a 0x1cc431785eb0902))) (q (q (w 0xde439a80710e86 0x3042e640718ad2 0xb946b781f10266 0x30e4074810f05ce) (w 0x34343278d070eaa 0x17ac317838900e2 0x1b0c1af83610c8e 0x162401185a1139a)) (q (w 0x114c09485850902 0x7c44282ef0ad2 0xbc00b801d0006 0xf242774023845a) (w 0xde409a402f94e6 0x17ec065871280e3 0x12042c485a10d86 0xbbc22981290b0a)))))) (q (q (q (q (q (w 0x74001801f110a 0x8c038822d002e 0x1c644683c48047 0x1eec4358b5f1725) (w 0x166444282ef06e2 0x162409484810046 0xc00f84530b0a 0x35ba060c017003a)) (q (w 0x17d442e863710d6 0xdd468383b502e2 0x30468680b70902 0x2cdc09485850b12) (w 0x2214177802308a6 0x5c00e8003003e 0x1d3c11783a68047 0x1614094888506f2))) (q (q (w 0x22fc68283710f92 0x74001801f08a6 0x8e01180c1802e 0xe12065c93109e9) (w 0xdc409987bb02c2 0x1c8c38286470bd6 0x16845c986c31b16 0x3a424080c105de)) (q (w 0x8c442886b1872 0x114c2c285890252 0x5c00e8003003e 0x34341848d6e8047) (w 0x21ac0118b5f06e2 0x114c09480c1117e 0x74001801f110a 0x1754635401d802e)))) (q (q (q (w 0x366c3d24023875a 0x48c08d81c28183 0x346459287048253 0x2dfc48b8bc28267) (w 0x115c158858682c3 0x8b615c80c683e3 0x1e0a117c52d0e9d 0xc14418423b8c26)) (q (w 0x1f1215dc7970f8a 0x1f043e486fd10de 0x201a15ec7bb0f6e 0xb663a087df1c16) (w 0xbbe3a386d50e9d 0x157a18bc2151159 0x1d021c6c5630416 0x347c6cb43b598b2))) (q (q (w 0x1f943f487010fda 0x1d2c04587e8878b 0x1164158858487af 0x132e1d6846a890f) (w 0x14fa22dc45b0969 0x249a03dc53700f6 0x1d6a26fc4170d1e 0x1fa2277c15702aa)) (q (w 0x3fc3a3454d9a3a 0xcbc1b745cd8f26 0x17765f987828bab 0x7440e581cf1711) (w 0x1e746268bee8bbf 0x17ec16d85b306e6 0x3040de45ff8d02 0x29e465084810bfe))))) (q (q (q (q (w 0x16cc1b98a7d1ada 0x2b243d785df05b6 0x16cc2ef80171af2 0x3cc60045ff85b6) (w 0x35e43d78d6d0182 0x29e45648a7d1942 0x16cc2ef80170f3a 0x3062ff85dd05b6)) (q (w 0x276c309c37517a9 0x3cc0ca831f0f5e 0x29e453e8ca11ada 0x17fc2ee84810bbe) (w 0xb6c2d987190182 0x37d41d340c19af2 0x5c0608b95032b 0x16cc6cd40c18bbe))) (q (q (w 0x2e546bf867d1b96 0x35e41f583e5135a 0x13e41d38bdd0a82 0x169c16986350652) (w 0x177c00b8c5515da 0xe9a169c5950182 0x2e8c5c443298bbe 0x2f522ffc4c9002e)) (q (w 0x70c2ee89a1023e 0x315c22a81291ada 0x2e546bf8be50a36 0x35a2094c017044e) (w 0x146e03a807d016a 0x188e1b9837b1a75 0x76c33b85dd097a 0x146c6358023122a)))) (q (q (q (w 0x33bc12381291942 0x2e245ca842f0bfe 0xfcc28b8c87135a 0xca428683eb07ca) (w 0x177c00b84f91af2 0x4a66bf82d30182 0x276a123c19b1985 0x2f5468c83730536)) (q (w 0x1e7419883751aa2 0xbec2d98719048e 0x35fc06085ad05b6 0x91c3ce43298252) (w 0x175c3e342478e32 0x16cc123451b9b96 0x184a123cd790a36 0x29fc2ee8d6d1342))) (q (q (w 0x16b417d824706e6 0x35e40948d7f0182 0xcc5544247972a 0x13241dc85ad09ea) (w 0x91c1ff883f1a56 0xe9c09480c1044e 0x177c00b82d31712 0x91e1948d78844f)) (q (w 0x2e542ef83a7077a 0x1524113853b07fe 0xca600b82d31712 0xca427a8b2d048d) (w 0x2e5420281290182 0x1524113853b07fe 0x91e00b82d31712 0x91c11384c90a71)))))))) (q (q (q (w 0x5c1698b890a92 0x12ec1db8d50844f 0x10bc46483f5172a 0xe246ed8645084e) (w 0x91e6b68d790342 0x91a169c1a91769 0x7b416d85b304de 0xbec0948d7f0182)) (q (w 0xe9c106832f0666 0x4a42d685df044e 0xbec2d641298182 0x12f434086470712) (w 0x215c1318d7919ba 0x14445b68a39084e 0xc7c2a281ed074e 0x5c2ef80c10252))) (w 0x183 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,15704932439),(5,14794586003383372562438),(8,1026919682631073927),(10,1026919682631073931),(11,1982698),(12,1053922586415644778),(14,1917106),(15,14362787926),(16,8966158065149775757494),(17,31435871731116696058249230),(19,1022662088029662530511866953759),(20,16241926258),(23,74962256293718162582790279),(29,1044962122311057576),(31,1121528809910419486),(41,91284894117785883143143462),(46,11543896205),(47,1094503917570736158),(52,1035928528602734689),(53,105563317993505),(54,123314123386405015691821122),(56,1026938926433181831),(61,1058470170803470504),(79,1085492868548903055),(80,963870386419859607),(83,2312442301262406305528384630046738),(84,65288783350142316842197135),(85,1053944573895909405),(89,7674566190327676354696),(91,128655746875456),(95,708186330525489717430808944659),(96,16712089786),(98,68623707732133345900019043124610875426),(99,282270278373146871828672757766),(101,8892375605649107108009),(102,132506923434160),(103,7969822201140747640968),(113,9150666050926625734753),(117,113647623771502378138214455),(118,1945617167941230624),(129,14942159955973921456143),(131,15237960912789815353375),(134,8634040102381926948953),(139,16309362903),(142,188572754444320),(147,131953677172766),(149,544988885588344857),(151,105555331112985),(153,86871619411999),(154,15704997916),(156,1085496716705276043),(157,124807254859944),(169,1053967672365736135),(176,4169401053257889218574),(177,25942769221037435847080815516898551768567796441114),(178,7674683291064813076510),(191,10551929455767118389273),(192,10604380193),(195,931005871429744064899861381174),(199,436892599530545169),(202,129207918862543),(204,1445708812001714193),(206,102266997989527),(207,510065452324945934145810792480),(218,91819019944070),(219,94018043199622),(220,98416089710726),(221,124804368777350),(222,12987016787981637378080),(223,14905419600110310195234),(224,92918531571846),(225,95117554827398),(226,99515601338502),(233,194621209395299),(238,255045873673483131460744527882),(239,10847144912192706764806),(243,8523328107792261324935),(244,100066833784966),(245,126456052383911),(246,133053793386560),(248,1094498968694907027),(250,932325396946477086),(252,239478555724302879372056982676053456799775627191435274),(253,534848132199739252945754128520),(260,86444911428887246354432014),(269,1103515515141021862),(270,1020135437826175646525613670425),(271,264949393987766173110248816646),(272,10994736881380184383498),(273,871606508806864325530632847385),(277,102266125508746),(278,282270278373169389826809610246),(279,9150449851754554531870),(280,16241647730),(285,9150449853955188408377),(286,819690869933482013),(290,9150675064176684843194),(292,15704997921),(295,1121528813870252205),(297,1121528264315601077),(298,8707655931444491026493),(313,7870367244415686452791706793541649),(314,123616834470152191827386402),(315,1026940026012426382),(321,869298093518168209),(326,133605830877331),(327,131954281685136),(328,3837386676579871416342),(330,106391301806169801298804766),(333,963870386419859479),(335,11289920813158069854226),(336,11289920815357093109778),(345,837769598330101906),(346,1089971177462849682),(349,9150666030035837517881),(350,5030631862445306798845111413702688),(352,70124486732194071539032199),(353,16241844288),(354,1080967826968477808),(356,73753441132027985081565363),(358,851282596369686674),(360,133605831139509),(361,3894658450784589274437850953236616),(363,34156139337725794375401504),(364,594273484366296193948409217056),(367,1360119526280503334),(374,1121515068297052238),(375,5030631862443535731234865896751134),(379,8892375597402702815367),(380,1053955575052951699),(394,113262180851790),(395,6309002663585047068686),(396,2398324453952106733582),(398,292764764655050769),(399,16712081601),(422,69823436044573509705842871),(427,1000285777286429109445917474850),(430,1771076599854733115406),(433,9150670557827942711496),(434,277330306866150144393750085666),(454,132506990543017),(455,128655343878160),(456,8855477601807365169287),(457,15704998003),(465,2434166482744992868098160277864488),(469,3579060206902842753046),(471,73450914551752541345202310),(472,614091408205471385089817624712),(473,12027736546106405347334),(474,113260301647887),(480,1585333595798167584),(482,5030631862445306618670890688716832),(485,129206576603278),(486,8486470663288824971407),(487,1035947225669755014),(488,105563720261665),(490,1089987120515678387),(491,1080977170870697999),(493,297137347494756763937762803746),(495,1026919683100868776),(508,68916483389388667432812678),(510,1486246156249423882),(513,11806461178465904492561),(515,1053957775351300234),(517,13245271208861257801798),(519,1116992773347090489),(522,4169256924873257902105),(525,125358755692694),(528,4169432579004432842784),(534,4739063541061453935310469338783698231520411662),(537,131955220938833),(539,1085481323139833991),(540,128657223270486),(548,1950141653927059482),(550,1271282688770091462077457424766480533688680471),(551,950361788171845811),(552,1522279351851835410),(557,1089988771125084306),(559,1085494517279621265),(560,1094503917571096746),(561,849263441162063704976221536281),(571,1121528814138851406),(579,134156727574675),(584,9187568535829147361433),(586,9150639020532969963609),(587,136904768397465),(597,1117010919181975702),(609,16242262243),(611,15705358563),(612,16242229475),(613,12618036865563303231567),(614,3579060201952221806617),(616,1639370194860736556),(617,103366957998188231465033759),(623,299615645461855750389538013198),(626,3837386676579334406158),(628,1090003616210059433),(629,279804675603010478815031083039),(630,4464621025926280642585),(631,864778550032515136),(635,279803768244540444497489870862),(638,12987052816778589241376),(639,1657391190910009385),(640,13282160193960348811304),(641,297137347494716231541116469282),(642,963870386016215063),(647,129206173802666),(652,1117024664621465768),(654,118210990121095),(655,1117024664621220008),(660,1945621565987807264),(662,7084369466306188484638),(670,9150512907648506642489),(673,269902968788123804504984715298),(675,1085496716772851885),(678,8855473096552094556231),(681,113262583201825),(686,75264524628577725655163033),(693,130568453148416927244681254),(694,968389930576674995),(696,93696068076206599713513494),(709,13872496542212319518776),(710,19647258430245742634549270),(712,1121529913448865973),(715,1089973924563828850),(722,2398346963154150572049),(724,1085496712611577990),(731,282282369181013649247013716026),(737,14351864145614343323654),(738,105562780737569),(739,14499438098204019736582),(740,14647012050793696149510),(741,14315123789751604543522),(742,8486322015906839584791),(743,14942159955973048975366),(744,15089733908562725388294),(745,15089887040847405711394),(746,75262605978041775933456553),(748,3514655),(749,1116992767508553756),(750,133053390700598),(751,16242221242),(752,14499591230488700059682),(753,129206173704365),(754,136905372311697),(755,3449113),(756,3514649),(757,3547417),(758,157782737469454),(759,3416349),(760,3383583),(764,1116998272918749241),(765,3547423),(766,14647165183078376472610),(768,217710953578554),(769,219909976834106),(770,224308023345210),(771,136905506881720),(772,3186983),(773,3186987),(775,1080925487582421023),(776,2398346971950981890080),(779,3481903),(781,4169432579003291844622),(782,3186995),(783,963869287847886934),(785,1499169),(786,2892087),(787,277330306866150151540777033762),(788,2029367051181713702926),(791,3547447),(793,2629947),(794,15839207605),(796,8782530970267750569991161833062431),(797,247606446115881701997610811420),(798,80273610948675),(803,3547457),(806,1062978718233223307),(807,15704997989),(809,3318087),(813,3023183),(815,3481935),(816,3514703),(819,1094503917570941109),(821,3383639),(822,3449175),(824,3514711),(826,711649014735487006),(830,4169450606599229530144),(831,4206348599445921824812),(833,3285347),(834,1035908187906162790),(835,1089951383434608754),(836,1585329197751205905),(838,2941281),(839,2941263),(840,1400676665629884454),(844,564563226061045640988470657159),(845,132505043869835),(846,1080969474288787486),(847,1589895470011703334),(849,1080944184179867760),(852,1085497268072161425),(853,98967590600732),(854,1099011914909311159),(857,222109201236019),(861,207264452116512),(862,9150548930945954291766),(866,1117025764266959021),(867,12483125315),(868,1445717610041311280),(869,132506453516464),(870,24181431311140196295327758),(871,23879015370781403396653070),(872,105565599809591),(873,1040445877024571527),(875,15704997955),(882,93697580623654449999962162),(884,1035927979517337616),(891,132506923581595),(897,1117025211356913779),(899,1121528813870317737),(906,9187573055373639557289),(912,596758433233301089616807788576),(937,819735405792378934),(939,837749804301860922),(941,864771402066083904),(943,36574175471422335386845216),(945,927821796849270862),(946,1117025214175510701),(947,14315123807345938333762),(949,80273610948704),(950,1445722007349682208),(952,596758433233301074223644999712),(954,1042418959786412277015595376678),(958,12618009843415447429145),(960,1360149214235279398),(977,963872582959571002),(1006,4169319980767008522271),(1011,4464634536726639345696),(1015,515041091276025262817923924104),(1016,599232802117798418224710410263),(1017,8929282591950352826446),(1022,130870020295329207393058848),(1050,133605160050886),(1051,594258976739951969489427546126),(1052,105562780868657),(1053,12322934001327489499206),(1054,15302598865),(1055,113813011112078),(1056,111228259602855062919766096),(1058,3383655),(1059,2629919),(1060,19647221500734295821770766),(1061,12684796050),(1062,31133049948876931300982798),(1063,1117019159009239136),(1064,3088695),(1065,1117024659184681049),(1066,770202407363797126),(1067,132506453680273),(1068,2941215),(1069,1292568830941724704),(1070,3449209),(1072,36574286196931570010882080),(1073,4239521317094072722497084622782608),(1074,3088753),(1075,136354006179992),(1076,1094503917638443206),(1077,125358889951385),(1078,3383599),(1080,36574286124865180886564896),(1081,12986944725439260139551),(1082,13872496542763753201752),(1083,2892063),(1085,1058460275534192779),(1086,100949475365906288218857546),(1087,36573843430029008950460454),(1088,8486466157489234174016),(1089,8855148803293056737310),(1090,16309330098),(1091,3481959),(1092,1026940025945243790),(1094,125358353014929),(1095,1360143716006101034),(1096,3023151),(1097,1441214007528063008),(1098,1549697656571709014030),(1099,1080969471201878075),(1100,34155991687204313848217632),(1102,1026938925829267591),(1103,133605830647955),(1104,86871082803233),(1105,1020099166546597742856454406176),(1106,1094477525801844870),(1107,11437526296992653131814),(1108,118211527385238),(1109,125358218756238),(1110,1771076599854733148174),(1112,10551974489564368805902),(1113,102266997989522),(1115,132506923630800),(1116,111607544397852),(1117,132506923385002),(1118,1121523864993988761),(1119,136905506832562),(1120,132506923581642),(1121,19647258394216945615552526),(1122,1121530463808848073),(1123,11806461178466844016657),(1124,3514721),(1125,2892097),(1126,176478126473248),(1128,2951834876849242325006),(1129,3449143),(1130,157786428801056),(1131,1040449725382910154),(1132,3579064702805016444960),(1134,15369502906),(1135,136905372664015),(1136,3383607),(1137,36574286156372784414244886),(1138,1445722008624758840),(1139,11843201539279130247199),(1140,2398324453952576544793),(1141,2810167),(1142,23878351220444054044270614),(1143,2810143),(1145,2547999),(1146,151046518514938761147261861910),(1147,1292563332980850710),(1148,3547439),(1149,238047488950286),(1150,1544778107864006670),(1152,1117010367546597430),(1153,2892119),(1154,12080865429),(1155,1876156),(1156,118761685434515),(1157,7084265876919165763648),(1158,136905506963634),(1159,1094504467595583658),(1160,2398346971950713405454),(1162,3383631),(1165,136905507012824),(1166,2914918868503589281814),(1167,31133086873890274568036377),(1168,1040450275608510671),(1170,2914878330060702744607),(1171,13208413754460270542886),(1172,19647110820264355939139598),(1173,1466517),(1175,1771058585456223633422),(1176,132505111175335),(1178,1035930179480633371),(1179,16711983288),(1180,1085495067438227601),(1181,3481969),(1182,1441187618644819985),(1183,4169450606597081743374),(1184,61056435924611024069853206),(1185,1116998273120780461),(1186,126456253825191),(1189,968387732895285383),(1190,113808983597127),(1192,1693488165703065656),(1193,6862832853051513225232),(1194,13872496542762679066649),(1195,9150639008432972570679),(1196,2398346971950981840910),(1197,936862532081139847),(1198,4464580488031405129753),(1199,1116976274834137143),(1200,132506453680335),(1201,127558852329543),(1202,1058471271925932171),(1203,1612345298024710199),(1205,129206509420686),(1206,129207784038539),(1207,11806461178466844147744),(1208,13577348635934461796369),(1209,34154552746572828708651022),(1210,132506923581610),(1212,118211057508499),(1213,1445686270402904086),(1214,19647258430258388293386262),(1215,125358755668167),(1216,1085497268072218825),(1217,8744526868602383892494),(1218,129206710821018),(1220,131951059542065),(1221,1116998270905163831),(1223,972895730905194646),(1224,133605092835482),(1225,3449191),(1226,1040449725315760270),(1227,118211594215559),(1228,125358755684502),(1229,968389382498336903),(1232,4169401053256614141977),(1233,2028404386284037923462673126735878),(1234,13208337187768711700559),(1235,136905573728361),(1236,12987016787981636993041),(1237,133605160050838),(1238,129206576603334),(1239,1585320400987095065),(1240,136905573990569),(1241,8892371093253520957623),(1242,36572404367797585294180384),(1243,819734300642762767),(1244,118211594018951),(1245,1080982122229792827),(1246,1292581477406097430),(1247,26599578134303431016529942),(1248,1085492868415045830),(1249,3579064702805016444957),(1250,4169256925423013724174),(1251,127007620407462),(1252,1099011915513651410),(1253,16926990841650492131688462),(1254,36574286084320138514333728),(1255,4169401058206027431950),(1256,16241279006),(1257,65289410679054060817121415),(1258,29319698144468883111936022),(1259,132505110650929),(1260,132506923434153),(1261,34155733468823773904101398),(1262,29319698112917294823981070),(1263,10551803340134145040406),(1264,1040449725517127830),(1265,7674777888648898789520),(1266,114363102093451),(1267,1589814654229102662),(1268,29319698112943136233275424),(1269,26296202859679909463449626),(1270,29319698112917294823981078),(1271,13577312604388730871887),(1272,26599578080260235488083990),(1273,8523368657784717525126),(1274,29319698004843549425926166),(1275,10588822942266880737311),(1276,118761685926023),(1277,113813011087441),(1278,114363102478471),(1279,8486475169637500305608),(1280,8486466158589753508040),(1281,13577312604388260962369),(1282,10551929453568162258970),(1283,13208413754460270772294),(1285,3579028674007728914449),(1286,1121529913650503865),(1287,188030850195478),(1288,1117024664621293736),(1289,1040455772629557383),(1291,136905506963666),(1292,1058472916629209118),(1293,36574286156395326617550880),(1294,3579028681705518268430),(1295,1058456975589851235),(1296,129206710657163),(1297,11437373169657520209951),(1298,1121528814205984976),(1299,1504311682318065678),(1300,11806425149669825052697),(1301,1589819052812550214),(1302,827042477460455760500823244872),(1304,1085494518957547718),(1305,1085494518957662409),(1306,8966203116541158547657),(1307,132506990485703),(1308,132506990485680),(1309,34154552733074675485425696),(1310,1085495067505336465),(1311,1094504467595583690),(1312,133605830860978),(1314,8296332496021207130562548075782162),(1315,100957481266335730660638790),(1316,118761685434439),(1318,132506789404900),(1320,176478126538784),(1321,3579064702805016510496),(1323,127008895590599),(1324,72846304000435343800713398),(1325,127008761258150),(1326,70730536206127803474788490),(1327,1040450275608019079),(1328,1085496717242679497),(1329,3579028655864109285398),(1330,132506923507913),(1331,11437508310082001494038),(1332,1950157048700657686),(1333,133605830910133),(1335,129206509445262),(1336,289712427268365146958739079202),(1340,136904500256983),(1342,136904500256921),(1344,113643491678320666228826199),(1345,136904768413877),(1346,1062978719843852475),(1347,74962256293718157952106630),(1350,1121528814138753193),(1352,8892393620597372199057),(1353,202866405539872),(1355,1121529911972421813),(1356,1121529913650462902),(1358,13097638680886774136866),(1359,6715326495144419672203),(1360,62871559003796005113151628),(1361,1044962122311327951),(1362,1058470170803519626),(1363,1090003616747274442),(1367,1589832798117167152),(1369,1117025214511390934),(1370,10551929453568162258958),(1371,100066833784975),(1372,134156727894231),(1373,1040456872140873870),(1374,127008895525063),(1376,614090803558058118686878875786),(1377,1094501718346629335),(1378,133604220297363),(1379,972895731106586825),(1380,132506923598041),(1381,1121528812326559913),(1382,136355079987414),(1383,132506923376816),(1384,34155991763778153507848224),(1385,34156139369260888915304480),(1386,113804889874447),(1387,1044962121035997319),(1388,1058472919917772935),(1389,13208332681419566997559),(1391,1121523315305160857),(1392,15237406969485557424159),(1393,15772459210),(1394,5030428814283527379512238442545182),(1395,936862535436583047),(1396,13577348635934461657136),(1397,1094493471136932041),(1398,136903694680245),(1399,1117024664621359272),(1400,2398324455051618361358),(1401,133606502006965),(1403,972895730905047175),(1404,2150183023526277184971203076702218),(1405,14362001441),(1406,819717260024864822),(1407,8523422700980246069390),(1408,8412683685340961161351),(1409,12322888965331752706065),(1410,176474837827598),(1411,123615100291544634567647238),(1412,14315123796898967068706),(1413,14905419607257672720418),(1414,819754099772031030),(1415,1121521666037842089),(1416,4169401030715082153998),(1417,8929066367482266591257),(1418,106115086336030),(1420,7969714099905612628104),(1421,127243907148985244444270679),(1422,7637771781922016583734),(1423,73450582312183234219262006),(1424,1121529913046163637),(1425,62871780391747587306209334),(1427,1067455927970775194),(1428,1085481323207401670),(1429,1103514961828012178),(1431,571996609764109550677863374870),(1432,98416425255046),(1433,8966135548799832473746),(1434,8486470663288824971398),(1435,133605831139506),(1437,8966135551548611543186),(1438,1040455772025569414),(1439,1040445877024710791),(1440,1040450824424702118),(1441,1040455773166624934),(1442,8523413693780991590534),(1443,129207784562858),(1444,1080966174814453809),(1445,129206173147179),(1446,15369437304),(1447,11031603344631304355874),(1448,9150666051479267893455),(1449,1044962121573064870),(1450,128107534688406),(1452,127008760782983),(1455,1116998272919207993),(1456,10671095862),(1457,1950137255880548374),(1458,126456051793959),(1459,1121528813870399654),(1460,1040450824827379878),(1461,1049465171377447046),(1463,86871082917903),(1464,113260302041103),(1465,12617969311018801094687),(1466,105563720646689),(1467,927843788423544859),(1468,1080966175754420251),(1469,8412544047914190815380),(1470,26296202859679909463449614),(1471,12322934001327489499150),(1472,1080977173152120881),(1473,279805884750272098667825020966),(1474,927847086958313487),(1475,1089970077414260850),(1477,810742502202261534),(1478,1117025764334076084),(1479,864790096045736000),(1480,1585320400450224145),(1481,4464634536726706454560),(1483,1589801458478759958),(1484,1094503917571063974),(1485,118761685377159),(1486,1094503917638443174),(1487,1121514518809747640),(1490,1121530461996646552),(1491,99740549559793661296336906),(1493,73450730012249808406995078),(1494,98967590600800),(1496,136905507045564),(1497,7600878270131204579382),(1500,102265185853575),(1501,1099010266178748588),(1502,65289927304997658451706002),(1504,136349643120727),(1505,1585329197751590944),(1506,13577348635934797389872),(1508,1085494518957547689),(1509,14362820694),(1510,65289410719586457463455889),(1511,1121528814205984944),(1512,136905036882101),(1514,133053390503966),(1515,1094503917571219657),(1516,136353804386393),(1517,5829855740962542395422),(1518,134156593750204),(1519,1121528812259319953),(1520,12987449133545864831007),(1521,7896134288640320413774),(1522,8597218685024632193230),(1524,9150449805020680085568),(1525,129207918780558),(1526,136904567341208),(1527,12281397278),(1528,8855364996965891448886),(1530,927841589400092687),(1531,13208337187767973437495),(1532,1053947876525031457),(1533,136905507012792),(1534,864744459064320025),(1535,9150666051479267508390),(1537,1085496717980680364),(1538,1288072926284996630),(1539,7896044219949998620695),(1540,9150620975343235571742),(1541,74960116241692341310070841),(1542,1053967120931905690),(1543,6715326496793754263686),(1544,124806650757288),(1545,1026919682631073959),(1546,931005871798895159290219675704),(1547,133605160050823),(1548,123615100178952994481725446),(1549,8634121186418619629703),(1550,1080950781651591198),(1551,8486430102296889712670),(1552,710614156725252678529719926816),(1553,1026919682631098536),(1554,36574175471412439178207254),(1555,1035941176207327271),(1558,837768498281513075),(1560,9187564043226314096808),(1561,1117019163639873575),(1562,1085481323140030609),(1563,134156257861819),(1564,133605965357206),(1565,133606300901577),(1566,133605092892873),(1567,133057081778349),(1568,4169401053255070638102),(1569,1504245711217672223),(1570,12322888959833657655327),(1571,11437373169657520111647),(1572,411077715929231053555777610326019267510278),(1573,129207784399021),(1575,1441214007528095776),(1576,11806208974138932191257),(1577,11437247068317056942099),(1578,136903694655641),(1579,968367938397724810),(1581,2914801757321091604502),(1582,292764764185214993),(1584,131954281414705),(1585,1080969476101775532),(1586,594274090083926924079702065292),(1587,75264192533143952200892568),(1588,34154552728568325870919702),(1589,12322888959833724805134),(1590,1085496716772778129),(1591,1771058585456223633425),(1592,75263602025642968384438417),(1593,129207784259723),(1594,11437274089914821189654),(1595,123617129618052973334986786),(1596,129206576603151),(1597,132505111232685),(1599,8194885798074592952549514999496733),(1600,9187577560622400454840),(1601,114363102445583),(1602,1040445877024596103),(1604,129206576603271),(1605,105563720712225),(1606,1121530463808970936),(1607,911215146982866876630619643921),(1608,1121529912375124149),(1609,117570471175457090184601610),(1610,1085496718316142761),(1611,8892357563211104788625),(1613,1040450275608043655),(1614,1117025762857664601),(1615,1121528814138876080),(1617,1396207697464320050),(1618,1121529913180356761),(1619,15369650290),(1620,131947838316593),(1621,11437274089914821238809),(1623,1058471271925932218),(1624,9150404794861318774800),(1625,1121529913650503862),(1627,927847086018789391),(1628,4169450602749730758688),(1630,1085497268072161446),(1631,132506923598000),(1632,91281500304240868482957350),(1633,4169401053257285435424),(1637,75264155639664602150125704),(1639,240186664156269352916145717279),(1640,1085494517749383337),(1644,106394327382951211756339232),(1645,13023883245184839188494),(1646,79171347292193),(1647,1121529912375025817),(1648,113643491624268673533354039),(1649,1445717609303105568),(1650,9150512902143969075257),(1651,1080962878159519856),(1652,96723215973969593341706272),(1653,65288783422209257534333078),(1654,105565599457344),(1655,1026919682966642856),(1656,837722860897443871),(1657,968372336846889098),(1658,1053944579467083944),(1661,16175014064),(1662,927794854787031071),(1663,3579024175354293133326),(1664,128656686399566),(1665,124807523311784),(1666,136355146842232),(1667,128655343992862),(1668,927843788423381007),(1670,128655344189494),(1672,10551974491763392094230),(1673,1058457524204880006),(1674,72542633411202530060918817),(1675,62871263855890825760309384),(1676,86871619936289),(1680,9150422813660022513722),(1681,436892599530553361),(1682,106394622792125097779666976),(1684,26297162157928485549760526),(1687,9187573048773214306472),(1688,131957100331120),(1689,128658297012326),(1690,1080981568514555993),(1693,12886196257),(1694,614091710584567810178229362838),(1696,1040449725315760209),(1697,8929151952371149709393),(1698,1040450275608486038),(1699,1058470170803527819),(1700,1080982122230399088),(1701,8523422702080295035022),(1702,4169432588351824986129),(1703,1035914782559559695),(1705,16309215382),(1706,1117005966950203407),(1710,1638581),(1712,16926990787607296603275286),(1714,129206508961863),(1715,102264246001680),(1716,133053390389264),(1717,102264782872600),(1719,128655343943704),(1722,8486466127797655748697),(1723,1950120765420929056),(1724,16241868896),(1725,129206509420559),(1726,131953878524016),(1727,133057014612080),(1728,1117024663345430617),(1729,136351925076083),(1730,136355683713144),(1731,1058460275534078091),(1732,1117010367815032890),(1733,15704997984),(1734,12617969311017995788313),(1735,8855364983771751915550),(1736,12618009843414642122777),(1737,1441214007528095800),(1738,100949475365906288218857486),(1742,72543150100227313032167502),(1744,1080990366620844071),(1745,8596691704486682026016),(1747,23878351220444054044270617),(1749,131948912058401),(1750,1121528814205796521),(1751,4178651795082777512440015679045646),(1754,3800277004654282457102),(1757,72846340893923491622494343),(1758,4665484102188652763256395961466894),(1759,4178567610929197779327296697794591),(1763,123314123386405014953541657),(1765,16241279009),(1766,11843318655411645177888),(1769,133053457252406),(1770,1121528813668991160),(1771,1504246261309030431),(1774,10551803340134145040398),(1777,1040449725315334291),(1778,29319698112935438443610129),(1779,8782530966338704686186579215245326),(1783,34155733468823776454246414),(1784,4169401058205087760416),(1786,129207180583113),(1788,1860035030454681622),(1789,7932964730244871307328),(1790,26297162157915291007500302),(1791,7674696810111240904840),(1792,1085462078800461854),(1793,9187505471138766872729),(1794,9187564043775399035049),(1796,7084369463005371957271),(1797,34155069282441685218099231),(1798,75264635318065312367788238),(1799,75264635367604908268863694),(1802,11806781000563592462368),(1803,1638588),(1805,1085496717980688557)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568399 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x191c1c4826319f5 0x10e40d089af0d02 0x127405b8d8b1ade 0x246c17d8ac90946) (w 0xe940608bfb063e 0x135455c41298a22 0x23741d34227874e 0xdba094c129063e)) (q (w 0x2fb44838b4d0662 0xe9c11381d1039e 0x89e060858f0b32 0x285c45f82cb1821) (w 0xb6e1378554848f 0x11ac2388d351c12 0x1a4c42286710d4a 0x19f218fc3ad09c2))) (q (q (w 0x1f0440187270336 0x2a64260831f1046 0x324418d832b05da 0x2f2c4d6844b1a5e) (w 0x14341f583e5048e 0x181c4d884f91876 0xe94060858f1236 0x1c0407989408637)) (q (w 0xc7e2a987df0f12 0xca625d8d150971 0x1eec38281931c29 0x191c33b83290e46) (w 0x1c22195c6730cd6 0x132c236879301e6 0xc7e257831f0656 0x2a0c123844b095a)))) (q (q (q (w 0x4a406081c90b22 0x374459424785f6 0xc7a195c8bf096a 0x2a64297832b0896) (w 0x91c6978323065e 0x37d45e58ba505f6 0x2f5c251849d07de 0x4a42a4831b0902)) (q (w 0x89c1d280c10b1e 0xbac68642478a82 0x26bc33b866b0efa 0x30e45e5431b803a) (w 0x741d2819d0636 0x362c09a80ab044e 0xc6e0608bb1048e 0x163c5fd8c3b1749))) (q (q (w 0x13d46518d0c863f 0x1a041f1862f05d6 0x2f2c28689af1236 0x112c50b841b098e) (w 0xc7c17d819d0636 0xa4c11383a51ade 0x362c09a80ab003a 0x2ae0608bb1048e)) (q (w 0x143422c84c7142d 0x3294192891b0566 0x7412980ab0946 0x89c1d28129048e) (w 0x34ba055c0c11762 0x16fc31a80c10baa 0x5fc1bd8740833b 0x232425d87a50e46))))) (q (q (q (q (w 0x120431f86450be2 0x11ba0bfc49d1796 0x2204123c42f089a 0x37d433587c10f6e) (w 0x1e743ac8677141a 0x88c3e287b5016e 0x15a40bf83851c2a 0x2f2c24082fb0182)) (q (w 0x37fc035417f893a 0x294c382406b82fa 0xcd4035817f0dfa 0xfc40ce81c706da) (w 0x4a424084a307d2 0xbec1aa8227074a 0x5fe05585bf0c6a 0x35bc4d68cc305d9))) (q (q (w 0x67638686fd0e0a 0x13842aa842b0cfd 0xbb41d6826f0842 0x201c40185b5135a) (w 0x23244d787a51b16 0x190c32288451276 0x13e42b483850c7e 0x91a111c0c11236)) (q (w 0x19dc17688810cd6 0x1f044d7848b135a 0x1eec05b879d0eb2 0x67411187c50f6a) (w 0xd54094856900d6 0xf941f5850d05f6 0x34bc1b6823307e6 0x16fc31a858f1362)))) (q (q (q (w 0x30ec5e580ab074a 0x3040bf891b044e 0x2f0c34684e080d7 0x26b426082ed1102) (w 0x1eec05b87c11532 0x30448d84f90f8a 0x153403a842c833b 0x2d440a87d71046)) (q (w 0x26b41768433085e 0x131c16442238a42 0x88a123c0c1003a 0x88e25d84bd0906) (w 0x232411189a51005 0x18fc3218645108a 0x13e42b4819d070a 0x2a642608bcb1236))) (q (q (w 0x6764d682ed0182 0x1c8c3dd81970dcd 0x5f46ff81978b8a 0x1ac1928247033a) (w 0xbec1aa81291876 0xfcc1f283eb0a1a 0xdb4128824b1236 0x163c0bf89b11a5e)) (q (w 0x89c1d285bf0c6a 0x2f2a035c0ab0182 0xfbc30340ab81fe 0x304113806b17f6) (w 0x1f1421787b680d7 0x4a621787ae8183 0x22fa0bfc18b123d 0x173206fc0df01ba)))))) (q (q (q (q (q (w 0x11b42358b731766 0x58a0cec46b183e 0x27c01e416387b2 0x44468388b707c2) (w 0x8bc3a2806903c2 0x1d3c18986f5009a 0x1363a085150e72 0x2f54035805f1811)) (q (w 0x305c5e5409f9a0e 0x592111c4810912 0x286c2178d8f0126 0x9bc034822315ca) (w 0x1ac3a783730e72 0x341c5ea805f0e8e 0x17e3a0874b013e 0x156204fcd190e81))) (q (q (w 0x59627d8c6b0cb6 0x89e1d680ff0521 0x20b2123c6bd030d 0x9463e1879512de) (w 0x1f143e08ae90f91 0x50c16a813c8593 0x17602e80b885ab 0x7218dc58f1361)) (q (w 0xd6c3db431f8526 0x123c10e43238e3e 0xcae18d8d2e864b 0x12ea197c26f0aad) (w 0xe1c1c284bd02c6 0x17c42f7863f0cee 0x202a0b1c35b0be6 0x3c5d543338336)))) (q (q (q (w 0x2c2416f85ca874b 0x314a16fc2fd0602 0xa9c00e43d981f2 0x131444f442b802e) (w 0x265c4d981e8885b 0x142427a893108a6 0x241c41e83a7077a 0x1c140cd86fc8873)) (q (w 0x64c391451b8de6 0x4bc24d84ba8327 0x162c08186b28b23 0x22c405f82e512aa) (w 0x17ec2f5862f10ba 0x3bc2c886810cf2 0x126c3ac87b5025e 0x2d7c3c287c90dfa))) (q (q (w 0x162e4358d44825f 0x164608481130eb5 0x17162908379016d 0xf0424086070f91) (w 0x17c417d86770976 0x1ce469d8ab516fa 0x1e143dc87bb0b8a 0x2dc14982ad1322)) (q (w 0x19c03a87c3003a 0x5544c245c580c6 0x17563db890b08b2 0x1f1444085450d51) (w 0x175e2088b7f0832 0x1ac54b85e50655 0xf0424080c10f92 0x245433b84bb097a))))) (q (q (q (q (w 0x1efc67f86df0bae 0x13ba2f2c41108ca 0x17be4c884531372 0x13140328b590139) (w 0x10442f7888108c2 0x19dc0cb84bc813b 0x1d404e8417122a 0x2763dd86df0862)) (q (w 0x2741fb819719fd 0x2763dd80750dbe 0x273c3e28c97159d 0x36461c87b90912) (w 0x2b6a154c7bf0552 0x175e3dc85d70d1e 0x1f042eb8dfb1871 0x1e142c384c1098a))) (q (q (w 0x1f241d382a906f6 0x12d41fb837900d6 0x2343ad84ef08b2 0x1d43df809d0122) (w 0x1aa046c5d50f76 0x1e143e4809d86ee 0x17561bc806a8553 0x1e122ebc37b0f09)) (q (w 0x24ec55a82c9013a 0x3184340867b0bf6 0xffc1d38b29097a 0x20d43dc89ad084e) (w 0xb263df87bb032a 0x17be0a388d502e1 0x1ce403a80930591 0xcc01a8b99011a)))) (q (q (q (w 0x120441a87b88be7 0x17dc32f89dd18d6 0x114c4dc45ff82e2 0x241463880108c27) (w 0x12040358a970a8e 0x12d41e084bb0f92 0x122415445478f7e 0x151c22584cb1a52)) (q (w 0x311426683f70dfa 0x109c06084310dbe 0x19b432f86770bfe 0x5c42fa85f70be2) (w 0x23439c803100ea 0x22043db87c10f72 0xcc01a8b990c26 0x23f426542a98be6))) (q (q (w 0x1b632c806d07fa 0x19b4265806b17d1 0x1b42148c6b0cba 0xddc3ce8b0702a2) (w 0x1ed43de8d290f0a 0x119c25d406d8eb2 0x24542fd867702e6 0x12d41fb84190cc6)) (q (w 0xaa40a3806d0896 0x1ce400d852100ea 0x1edc3e087b9011a 0xd45cc86131102) (w 0x34ec3dd85f30066 0x2fa43dd4033811a 0x17d4336846b00d6 0x1e141bb879d1bba))))))) (q (q (q (q (q (q (w 0x2dd416483a91a52 0x23439c8075011e 0x12d4225871b09ba 0x1024635403580ce) (w 0x1b3c2fb83fd0cbe 0x196469d814d1bba 0x37f407b80fd0ba2 0x1ce43ac87b5029a)) (q (w 0x34ec694406d8e36 0x1b43ce83770f0a 0x112c01a87b71102 0x1d40278067096a) (w 0x119404687390a42 0xf442f2403589ba 0x1edc1fb87bb074e 0x1d6c22c8985096a))) (q (q (w 0xcc3df8075006a 0xf043e44035811a 0x17c433b806b0f76 0x1d469d879d1bba) (w 0x1d6c0ad871b0e72 0x234019803500c6 0x10b44c280a2806b 0x13144b6875b08b2)) (q (w 0x23401980350f82 0x1d6c06c8c38806b 0x1efc262896d166e 0x1b601a87b90066) (w 0x35c4d581950799 0xcc3df80630eb6 0x1b401a87b908a6 0x261403380a280db)))) (q (q (q (w 0x1ee4229806d1322 0xd6019808d006a 0x19404788bb18c1 0x3043dd406d80ce) (w 0xaa62c78c80811b 0xb2629b89830a7d 0x68c5ba837b0dd1 0x1abc47c825f1526)) (q (w 0x2f5c1d343cd80ea 0x102661e844687a3 0x111e1b98377016d 0x111c01988ab07fe) (w 0x1d6c1b987bf0586 0x1e46f3403386e6 0x6a405942c384da 0x119e244846a888f))) (q (q (w 0x1fd441384fd1005 0x151e307874a899b 0x17961b9837b1915 0x9522f9c03112b5) (w 0x9561c4838504c6 0x6bc3d3879f1bcd 0x23e446c825d067e 0x12ec34085fb02e2)) (q (w 0x191c1c4804d0bff 0x13624084bb0d02 0x1e942da8df51009 0xd1419e85a48c1f) (w 0x183a318c8490b4b 0x1d4049828f009a 0x84c1f48ae704c6 0xcc56684a515ae))))) (q (q (q (q (w 0xdcc007800d06ee 0xc840f08623013a 0xa3e049828e809b 0x2124307c34512e5) (w 0x18d640387410f4a 0x17fc6c4860f1b01 0x1d2c1e688408c1f 0x183c3a787471106)) (q (w 0xf3603a89890c6a 0xf043d988490e9d 0x183e12e86191192 0x1bc43d985a50e9d) (w 0x17fc19e87368b4b 0x183c2d2848911b2 0x1b9c31887a48b4b 0x184c58045ff8e82))) (q (q (w 0xe3c21b83a68c63 0x18c45e580f118ba 0x3c66838313002e 0x18de0e581cf19e9) (w 0x35bc1bd82f301e2 0xddc15180b71a0a 0x2741b98017003a 0x27f4571896081e3)) (q (w 0x16946c5464987fe 0x325c1c7818d00f2 0x2f2c4b0856304c6 0x5c0e7854b0c62) (w 0xe32325cd07003a 0xbda1c6c1cb12c2 0x1140e583a7009a 0x72c318837b0416)))) (q (q (q (w 0x14541d3404d8222 0x84a17bc1cb0aca 0xe3402682f70ab6 0xbac3258cf5008a) (w 0x44405b837b05e2 0x7407882a3055a 0x2741b98649002e 0x13607389d2808b)) (q (w 0x3c08883a707de 0xab467a820f0396 0x3c600b801d0546 0x84e2408af70929) (w 0x224c320885d0b46 0x3c46b783130312 0x2dc27c837b1a0e 0x34c404e8d0506e6))) (q (q (w 0x5c00e82ad008a 0xab404e821281e3 0x1d7a109c017003a 0x35bc18982130bca) (w 0x2746828373016e 0x5c00e82ad1a62 0xc8416042f7808a 0x3c456b8d3305ee)) (q (w 0xa8c1568cf503c2 0x1a62078c017003a 0xa3c0f081cb0222 0x2b5c69982f706e6) (w 0x11467a80f10416 0x5c00e82ad0546 0x6246bb86c281e3 0xdec27c8d070b46)))))) (q (q (q (q (q (w 0xc4c17b8d3315ae 0xdcc05b8d6f0426 0x114698809d1a0a 0x78600b801d055a) (w 0x136088800f0099 0xbec44c843b1b15 0xe3c683818d009a 0x147c5778a1114ba)) (q (w 0x2b5c50981e709f2 0x274151800f001a 0x2dc13780f1038e 0x741568d3106e6) (w 0x1360f08045002e 0x6361dd804707e9 0x109c6c5810d15a1 0x79e69880b704de))) (q (q (w 0x2bdc0f3818d074d 0x13ec0e3851906e6 0x274682804d1a66 0x78431180451a62) (w 0x7415680f1039e 0x12b42c0418d802e 0x162435d8a8083cf 0x21ac6c58bcb03ce)) (q (w 0x2746828d3313fa 0x78431180451a62 0x7415680f1039e 0x131c00b818d0902) (w 0x2b446c540f1809a 0x63424080f1084e 0x13469984fb0c46 0x2dc6828d3104de)))) (q (q (q (w 0xdcc00b801d055a 0x2b42026c045013a 0x18c425240f184de 0x78604e8866831b) (w 0xfa40f081110319 0x26242ff4111813a 0x29bc21f80750132 0x26242d2418d874e)) (q (w 0x29bc21f80750132 0x274311818d074e 0x3c019804d008a 0x44457b8bcb001a) (w 0x116c1bd8bb88067 0x11602683ff001e 0xcc02281231331 0xce1bb804d1912))) (q (q (w 0xcc022c3ff15c5 0x9ec47d4033809a 0x12e46b481d50d02 0x35fc213888d138e) (w 0xee464e89c1135a 0x37d4034807513e6 0xffc1d38d7914de 0x5c2ef8d8503da)) (q (w 0xddc035803306e6 0x38c65488ac809b 0x178c446876500be 0x8ac42a8075006a) (w 0xdcc1d38a6f1a76 0x8541bb806b0066 0xffc14684c5110a 0x744c28155028e))))) (q (q (q (q (w 0xabc22c85850b12 0x13601981b7009a 0x1d5c2da8b470031 0x16e429d40198376) (w 0x7422c83ff0b0a 0xddc0268019055e 0xfe44d6405f8066 0xe9c1dc88ab06f6)) (q (w 0x177c1ff853f0992 0xcc026805f002e 0x351422d404d86ee 0x4c5378df500c6) (w 0x19ac235405f8802 0x132402f83a68223 0xddc00b85df12ca 0x16945e5405f809a))) (q (q (w 0x23c04b8d3d1312 0xee441f89c100ea 0x4d46c5819b00d2 0x7405b8d05074e) (w 0xddc035803306e6 0x636026805f0802 0x228431a83cd0c1d 0x1d4035806d0a8a)) (q (w 0x19429d8097011e 0x30e4036cbcb0802 0x2fac4b284c5006a 0x1341bb8373031a) (w 0x14dc67a405f80be 0x13540e581cf09b2 0xddc200805f03a2 0x35c4c2404d809a)))) (q (q (q (w 0x6dc00c405f81b6 0x13402f83770066 0xd4575806c8067 0x13141d38a6f1bea) (w 0xdcc1ff8ae312ca 0xd32036c03306ee 0xf0c46b83a707d2 0x18c5f5418d87fe)) (q (w 0x1b4264818d08b6 0x2b8c02f803312ca 0x132019c04d07fe 0xce019801d05e6) (w 0x1361d480751a51 0x1b6278820f17fd 0x6361f982110a3d 0x16120f0cdcd1125))) (q (q (w 0x2cca0f3c2cd0b7a 0x2d9a0f6cb3d08e6 0x2c02107cc131822 0x2d0c5a28ab7006e) (w 0x8ae2898e048427 0x202a147cac713fd 0xab63c6870512ba 0x1a1a160c985002d)) (q (w 0x44c261896b011e 0x2d441e18d450212 0x20cc24084890ff6 0xc4c0d08df0859b) (w 0xbde24d80290f8e 0xc862c4835517b9 0x20bc00b8b930256 0x684189849b05ee)))))))) (q (q (q (q (q (q (q (w 0x4ae01487c70e1e 0x3321a6c0ef1809 0x206c1c4826310ae 0x5c01487c70342) (w 0x1ac01487c71626 0x9042e98604871b 0x1e6401987eb1972 0x28a4627830f0616)) (q (w 0x191c1c6882f1126 0x20643bd84bb0d02 0x148401487c70342 0xc2e0358339002e) (w 0x22c465582570711 0x8c43cc874d0606 0x191c2fd862f06ee 0x1ac01487c70342))) (q (q (w 0x23b41d487f284af 0x3bc41281db0522 0x1d3418184f90a0e 0x8ac118879918ce) (w 0x1c3c01487c706ee 0x20bc21a85b68457 0x1a0425e84270456 0x1204249849904ae)) (q (w 0x1ac29083390616 0x68440c87d9002e 0x20cc01487c70e1e 0x327c412412b8256) (w 0x369c4e8422b83b6 0x1d342f8834c84af 0x98c1c482310c7e 0xc0c0d082570456)))) (q (q (q (w 0x8ae41980290f8e 0x330c0148b130f8d 0x68417b883300d6 0x8c601487c70e1e) (w 0xcc3cc88cd1451 0x1fac01487c70342 0x1bbc387843b0462 0x126c6f242318256)) (q (w 0x282a12bc1a10626 0xa43e381a10606 0x76c1e1882485ef 0x1d46c8825f0ff6) (w 0x109c4d683cb0752 0x18fc436866b05ee 0xcc3cc8303127a 0x1c3c0d087eb002e))) (q (q (w 0x1f1c09586ef04da 0x95c11542f78052 0x374c01487c70862 0x10c412b883300d6) (w 0x5c01487c70dde 0x4ac118882f05ee 0x13aa095c8090e1e 0x202440c87d90ef6)) (q (w 0x2232115c0290f8e 0x34a43fd42319036 0xea416084550896 0x361c03a85970d0e) (w 0x8c41e58c89135a 0xcc3cc80171b96 0x3442118c22b0fd6 0xb3403a8c210fe2))))) (q (q (q (q (w 0x20cc2648973060a 0x1ec40358caf029a 0x372c404812b1036 0x5c2a780290f8e) (w 0x8ac3f580330f32 0x162a115c72d0462 0x2bc09f42318212 0x2e1c17d80e50282)) (q (w 0x2acc2a282810ee2 0x1f1c6e580cd13b2 0x202441984890052 0x321434382310ff6) (w 0x206c09581390882 0x3224343805f0b32 0x5c115882f0272 0x20bc00b83ff154e))) (q (q (w 0xd9c1d840e58456 0x25d4677836307e6 0x2b242a288b7048a 0x4ac40d80cd13b2) (w 0x20bc00b84c90b32 0x8541ae41398456 0x4fe066897504c6 0x8c61d6848908dd)) (q (w 0x132409c80e9027d 0x8ac41780171b96 0x39607287eb0116 0xa045c389811ab9) (w 0x39406689d90a8a 0x396115882f002e 0x4e625a83f71439 0x20bc40d885701c9)))) (q (q (q (w 0x17bc09c40e58456 0xa042ae8b86827f 0x215c40d80cd13b2 0x5c072883300d6) (w 0x4ac40d822b105e 0xb0c34084bc81cb 0x202440c87d90ef6 0x1bbc01487c71b96)) (q (w 0x8ae213812b81ca 0xffc64488551175 0x20bc0958d430796 0x1dec16186810d12) (w 0x372c40488190fb2 0x1bbc0b380290f8e 0xa6115801701ca 0x7f41ee859b0745))) (q (q (w 0xa601489d081cb 0xb9a095c40d0a85 0x123c6c641fd8612 0xcc1ea89848457) (w 0x253425f4257802e 0x17c4336867708de 0x2e6401442cd8bea 0xc2e54c802885ef)) (q (w 0xab2187cb370051 0x2d94401880709f6 0x3cc3cb42ad9016 0x1e441b438d8e1a) (w 0x1e345b286e701fe 0x122434089a88747 0x1e455a85fb1b16 0x34c40358d05071e)))))) (q (q (q (q (q (w 0x311c0fb825e8763 0x185c2fa88d303ae 0x213441341f78bee 0xf363cd87ed1aaa) (w 0xfbe03a842316e1 0xa21fcc5870051 0x28e470b440d8b26 0x13042bb83f8886b)) (q (w 0x22fc01444418896 0x24dc53c8b0e8927 0x126653c8aec892b 0x3c00e88a5002d) (w 0xe9401444a58026 0x6c40d68628874b 0x281c3d541b1835e 0x243c01445138f5e))) (q (q (w 0x150e5ed874e8a3f 0xa2229c4530051 0xa9c01442a38546 0x156e2c18028854f) (w 0xa22aec5850051 0x229401444c5898a 0x130e2b484c28aef 0xa22bdc57b0051)) (q (w 0x15e4014457f8afe 0xad62b482b48af3 0xa22c0c58f0051 0x115c014445988b2) (w 0x15f62be802888af 0xa2158c2b10051 0x264401442af855e 0x13262b484c88b07)))) (q (q (q (w 0xa22c2ca350051 0x28fc014458790d2 0x163e41a80288b17 0xa22c9cac50051) (w 0x2cec014459795d6 0xb4616880288b4b 0xa22dbcb210051 0x15a436245d3963e)) (q (w 0x178e48680288bbf 0xa22f2cc170051 0x1ab401445ef9572 0x183e5d880288bff) (w 0x2e32311ca410051 0x2fec01446318ad2 0x192654b80288c6b 0xa2325cb330051))) (q (q (w 0x30f40144117822e 0x19fe61c80288cb7 0xa2343ca6b0051 0x181c014468d9876) (w 0x199e33380288c0f 0xa2347ccb30051 0x86c014446188c2 0x1a6669e80288437)) (q (w 0x30fa356c9c90051 0x354c01446b18ad2 0x1ade2b48d788d6b 0x912146c28d0051) (w 0x15a45ea42458ad2 0x1af62b48c9c8d77 0xa2362cac30051 0x1c5401446d58eea))))) (q (q (q (q (w 0x1bce50b80288ddf 0x2caa387c91b0051 0x329401447158ad2 0x1cce5ce80288e5b) (w 0x13a2010c0210051 0x15a424844e98ad2 0x5e2b480168923 0x116a3a6c8850051)) (q (w 0x37c014445b8ad2 0xcae195802881bf 0xa22eec5690bb9 0x88c014431b8636) (w 0x7c60f880288447 0xa2243c4870051 0xaa401444398872 0x10b621680288553))) (q (q (w 0xa21e8c3d10051 0x79c0144035806a 0x17162e2802883cf 0xa20f6c1ed0051) (w 0x102401447659356 0xf562b483d48813 0xa2160c5690581 0x15a412b46138c26)) (q (w 0xebe1d7802884af 0xa22b4caf30051 0x20e412f402999be 0x1de665886de8eeb) (w 0x101a3bdc8970f5d 0x220c2ab477d88a6 0x5d23c5c74b0e82 0xf6c2aa479991ee)))) (q (q (q (w 0x10bc4f443db8aae 0x1ca40c287488f63 0x1f1e1b887848f7f 0x5a3ecc3710bb9) (w 0x9bc31c47eb832a 0x1e5c3c483790e6a 0x1d443c78ac9032a 0x177400b87910f0e)) (q (w 0x1e140cd84bb0d02 0x1e3424087170fb2 0x1fc60c887c68fb3 0x277403a8a6f17e9) (w 0x196c0c2814d1202 0x34342ee83a70e2e 0x1cd421387910f06 0x1fd616187c68fe7))) (q (q (w 0x1d443c788570db6 0x1fd23fdc7910f0e 0x1fd63c387510f1e 0x1e243e3c4eb0f8d) (w 0x1e5c3fa86db111a 0x61425e86810ff6 0x1e1c3a8878f0e2e 0x1fcc3c88735084e)) (q (w 0x1b6c3fa86808fe7 0x109c3f8888d097a 0x1fcc03587910f1a 0x1e5a3fac7350f1a) (w 0x12f434087fb0f8e 0x1e3c3f9806b0fe2 0x1cd421387870ea2 0x1f1e3c687f50f12))))))) (q (q (q (q (q (q (w 0x1e1458a81850f19 0x7e211ec717047a 0x1b2a3f8c78516be 0x1fce30786cb8496) (w 0x157a3fac54b039e 0x1de23fdc68d0cb6 0x1f9c50d853d0862 0x17e439048098912)) (q (w 0x157c27c88090f76 0x1fb421883cc8abf 0x26b42af880b0de2 0x98c51b8981098e) (w 0x1314001455f9472 0x6aa1e6c3cd0e43 0x32dc067813902ee 0x1f9c182898b0a7a))) (q (q (w 0x13320bbc2dd032e 0x191442688c90e42 0x1b9c3ef825500fa 0xf340bb87bb0bf2) (w 0x109c4b0883d07da 0x15ec3fd801f0abe 0x65c2e085890af2 0x33bc125824d066e)) (q (w 0x28e4131828104fe 0x152c0e381cd05ba 0x1b920bbc1cf074e 0x362c470829306f2) (w 0x17e412a863f0006 0x1ce212ac2dd0f76 0x76c1bc825f00f2 0x167434b8501016e)))) (q (q (q (w 0x21743de87590bc2 0xc1c3bc82ff11f2 0x1f9c3408679060a 0x8cc12a84890782) (w 0x32f4619423385ba 0x1d3c07f8c6f03aa 0x20b42da87b306f2 0x17042c482330de2)) (q (w 0x92c126819712ea 0x98c140827f19de 0x71c0e682dd0a9e 0x28e41e9854b039e) (w 0xe9c2a582dd003e 0xe9c3fd8177039e 0x73c3f9854b039e 0x110c54841778a96))) (q (q (w 0x5c70d806a8467 0x218a125c1770992 0x7a400780370baa 0x289465e883d18ce) (w 0x71c0e682dd0496 0x73c1d385110466 0x8ce0bb86b10a96 0x1c0a125c19b0f49)) (q (w 0x73c0bb82330d96 0x1f24199872e82ef 0x7341b486308467 0x1e741258718849b) (w 0x95651b8a308497 0x20043a281850e49 0xe9c0258d168503 0x1cc199c28910ae))))) (q (q (q (q (w 0xa040998013066f 0xdcc11e81770302 0xccc68c43cd9a76 0xa0403983cd0e82) (w 0x6041b9823d02ee 0x521e6c0131a76 0x172196c327065a 0x215c1d383330096)) (q (w 0xa2414087411a32 0x8f40bb817d0302 0x51202ecd3b06e6 0x33ec2b080150422) (w 0xe542df884b06d6 0x1740998337065a 0xdcc144823d02ee 0x5f469d81810502))) (q (q (w 0x44c3b54015879a 0x3452b8b3c80bb 0xa061f18b408423 0x64a099c1670265) (w 0x2ff43dd41938342 0x27a0c9c51b0326 0x64c04fc13306ea 0xdc40c286b68267)) (q (w 0x6842d987188343 0xdc435d81a186e2 0x66c393432d9a76 0x1eea199c8030f82) (w 0x26f40b9416182c2 0x13042c485ee866f 0xea43c98a0710ea 0xdae3c8858f0d8a)))) (q (q (q (w 0x30dc2e080d903cd 0x2b4c2c485410aba 0x1e245af84fb10ea 0x6544358793030e) (w 0x29843cb836b07a2 0x1e441d384530836 0x19e442e8677108a 0x61e3cd823d0976)) (q (w 0x10bc062845d0995 0x36433f40c58cd6 0x2d7a0f3c5a5061e 0x1e6c3c68b9306e2) (w 0x8f4240886b14f2 0x1e440f385ef0b12 0x325c05a436b898e 0x10bc21887970db6))) (q (q (w 0x279c25e40b58f22 0x1843c6823d016a 0xea41f3878900ce 0x17942c785970ea6) (w 0xe9c1fb865b06d6 0xc3c15882d10b06 0x2d63c884c703ce 0x179436287531442)) (q (w 0xc3c158845314f2 0x106a168c79103ce 0x1e3425d86810892 0x174c39a85e50902) (w 0x114c11e815d02b2 0x2d20acc79103ce 0xe424084f3030e 0x19fc08b85e5132e)))))) (q (q (q (q (q (w 0x114c168878d0f22 0x288410880b485a3 0xac422982d10ea6 0x2d63c881e7061e) (w 0x2d605a814702b1 0x306a0acc791074d 0x8460ae81bb132e 0xdc43298c7f0f09)) (q (w 0x8442c183f7145a 0x61c26382f909ba 0x2d423287510f1e 0x24543408647085e) (w 0x1e243c681bd0cee 0x1a341e9823d0902 0x56420d849d0f36 0x84638b879108a6))) (q (q (w 0x12043c681871a19 0x1e5c1088159093a 0x8f44ef871682b3 0x1e141318ce8830f) (w 0x61c39a837519f6 0x19fc0748a7910d6 0x1a042fd86470f06 0x8f43c8878d0976)) (q (w 0x1fc20c3c1590902 0x5cc02886db147a 0x3a437c816f031e 0x45c33f8a7910d6) (w 0x1e1c3a8878f07ee 0x17ac2fd8647107a 0x1e443c684bb0d02 0x1cd43c48481047a)))) (q (q (q (w 0x5660ac818706f2 0x160c0a38bf502e1 0x61c1bc873502b2 0x1e3425d86810bf6) (w 0x8220acc481047a 0x19fc0dd80e90232 0x1a042fd80b50802 0x8f43c8878d0976)) (q (w 0x184c03a81590902 0x6ec0aa8734830f 0x160c0a389e502e2 0x9dc03a8613030e) (w 0x1a042fd883d016a 0x8f43c8878d0976 0x1cd20acc1590902 0x2c8c0ab842714c6))) (q (q (w 0x261402f81470ea6 0x8f449084c70f1a 0x3a42f280b508a6 0x1e320c3c1590eca) (w 0x17c433b88b719b2 0x1e0c39a871713be 0x35c3a98a2102ae 0x1d9407485e5047a)) (q (w 0x13141478be50f12 0x114c0ac8187016a 0x2042e88dc68413 0x106425d8429010e) (w 0x17c432f86770826 0x1d443c78c050bee 0x3a41d4823d0f0e 0xfdc0c3858f0f12))))) (q (q (q (q (w 0x1cd408486f9017a 0x101405a81bb0232 0x17943b282090b06 0x1e440a9878d02b2) (w 0x2d60ac858f016a 0x11340a9c06b1201 0x7c11e87870ea2 0x5662178783016a)) (q (w 0xc2c33b89010221 0xff41d084511786 0x291402a86590cd2 0x1e1c3a8883b082e) (w 0x148405a801f047a 0x6f2088c4c5085e 0x44448a867702a6 0x2d411e81590f26))) (q (q (w 0x151412a83a68223 0x5663c88153898a 0xe9c2c08a651189 0xa244928784830f) (w 0x10c406686db04c6 0x61c480844d084e 0x4443cb81590f26 0x1e4411e87870ea2)) (q (w 0x2d400f80f70f06 0x12b435641118f1a 0x286c2a085890b16 0x1e6c3c6842f15a6) (w 0x11a411e87970d1e 0xeb43c9858709f2 0x4441d480b5003e 0xeb43c98587149a)))) (q (q (q (w 0x7c3c881110752 0x2f8c3ef4111816a 0x1edc0b087c482b3 0x61e182838482c3) (w 0x1d5a104c6470705 0x61a108c15502ae 0x8e411042558eda 0x1d341a4890684ef)) (q (w 0x66c6718386851f 0x2e3c48383550e4a 0x20040e781d10396 0x223c47c856a85a3) (w 0xb443f1436b89f6 0x72c5c7826f008a 0x11640b81cf03a2 0x1204392826f1385))) (q (q (w 0x135c307870f06aa 0x73c0e58b8f09b2 0x74400b88171002 0x66c12a42d1808a) (w 0x187c40083550e4a 0x17fc5c7881f0f22 0x17bc0e882d10c6e 0x135402284db002e)) (q (w 0x11648381cb039e 0x30b400b8a8517b9 0x136c0e584d503a2 0x11414784d9039e) (w 0x73c0e8890706de 0x1d342278ca6808b 0x9ec2ab41cb83a2 0x16cc0e541cf8876))))))))) (q (q (q (q (q (q (q (q (w 0x1141b887a906e6 0xe42568424808b 0x36c09680310397 0x9c463741d18066) (w 0x1e54375882103b6 0x4bc39c427b9052 0x5cc60e878a825f 0x1a0433d85fb1276)) (q (w 0x7540c08837097a 0x132429d89c70a82 0xffc4b28065074e 0x26b4213896b00ea) (w 0x6ec29f428f808a 0x223414782d1836e 0xffc4d680311382 0x36c074845312d6))) (q (q (w 0xa3e02281d108e6 0xa3c0e8801708a5 0x1144b085f283a3 0x7440bc88aa851f) (w 0x11c400f4179808a 0x112c07483a908e6 0x6dc1bc801886df 0xdba00cc1d101b6)) (q (w 0x2640e543a18ce2 0x5e200cc1d10032 0x2ef200cc0190802 0xe9a0bcc04514f2) (w 0x11441e41cb808a 0xe9e022886a83a3 0x22721e6c0451331 0x11444443e3808a)))) (q (q (q (w 0x46022801087db 0x2b221fec04514f1 0x11453e4425808a 0x106e022841a8887) (w 0x2bfa224c0451601 0x114455444f808a 0xf7e02283de88d3 0x258224ec0451579)) (q (w 0x11461144cd808a 0x135e0228d4a89ab 0x25fa26cc0451381 0x11464b44db808a) (w 0x140602286c489e7 0x215a28dc0451c05 0x1146ea455f808a 0x15ee022872c8ac3))) (q (q (w 0x2dea2c5c04519dd 0x11444645a5808a 0x17860228aba8bab 0x11da2ffc04512c9) (w 0x1140384477808a 0x184e0228c1280e3 0x2faa195c0450655 0x114154461f808a)) (q (w 0xf4602283d08553 0x32fa109c0450425 0x1141074637808a 0x194e0228cae841f) (w 0x12620cac0450329 0x1140f34499808a 0x54e022815283cf 0x7f2022c0450fd5))))) (q (q (q (q (w 0x17e451141fd81e6 0x23e449d8c8e8cd3 0x9c425e86810cf6 0x19fe1bb87868cf7) (w 0x1a363e680ff141d 0x1a5e49080191a89 0x1cea358c3710d8d 0x1b2e62186c586f2)) (q (w 0xe22372c1910f9d 0x97c69d891d05c2 0x23e4323808b0f6a 0xe5c39d8c430cc6) (w 0x157c37046e78732 0x1b9c131826d0aca 0xf7c28587b506f2 0x1b5c00e842b02ee))) (q (q (w 0x1ac635885210f96 0x142c266849d0195 0x10ac0bb83df0dcf 0x1ac429086d7003a) (w 0x1b5e23387cc8d63 0x1572375c3fd0d2d 0x12243e747038b7a 0x1c9613186368e43)) (q (w 0x300a396c3050712 0x1ac43ea84c502ee 0x1f3a3a2c5b30672 0x1f34694871d030a) (w 0x187c03a84cd11ae 0x1f541cd839707fe 0x16140e5471d8d62 0xffc1e184d88b0b)))) (q (q (q (w 0x1d3651981ca8787 0x72c21a86a90515 0xe0a145c1c906ce 0x1f6c1aa8263060a) (w 0x304438384e9192a 0x1514212874d0516 0x198c323858502ee 0x1ed41e187cb1886)) (q (w 0x1e7c1cc839706e2 0xa2e35887d50e8a 0x197c621871d0f95 0x1f3407f8a0f0cde) (w 0xa2e1cc83970516 0x75421aca5b0395 0x1e7c14586c489d3 0x1d430f428b8e8a))) (q (q (w 0x1ac626683ca8b0b 0x1c761e680e914c5 0x27940af80d70835 0x1f6a3a2c453130a) (w 0x16cc3cf474d80d6 0xd04392825a8ef3 0x644362478b8f3e 0x1f6c39687918f9e)) (q (w 0x1ed4323841108ee 0xb8c47c878b06e2 0xe7427386950c5e 0xa2c3e981db072e) (w 0x1ea436587ca8f53 0x1e2c34986610732 0x1a5447c862f05c6 0xe5c1ce81db09ce)))))) (q (q (q (q (q (w 0x1f6a3c5c28b0fa6 0x1ea63da830508ee 0x1a4c33083990d95 0xe5c1ce81db09ce) (w 0x1ea2365c28b0fa6 0x1ea63c586cb06e2 0x1b823a6c3050e99 0x1064213807d18da)) (q (w 0x1f61cc83970826 0xffc26c8a3706c5 0x151403e87cb099a 0x19843a6806b0f6a) (w 0x1ea40ed84e70d26 0x1f4c1ce83970f16 0xc143da407d8516 0x159431a82850fb6))) (q (q (w 0x1f2c26681cb0a2a 0xb8c1ef82fb0d96 0x74215829302ee 0x16c427386950c5e) (w 0x1f43ea86c703b6 0xe741cb828b0fa6 0xa2e372873a80fb 0x1f5c3da87911125)) (q (w 0x1f2c34c86d68827 0xe6c1cc83971076 0x3a43e787db0fae 0x238448a866b05ca) (w 0x104a34cc29300fa 0x166418286990c7e 0xcd2209c07d0f6a 0x143431a870f0886)))) (q (q (q (w 0x16045dd81cb038e 0x10ac16e84130fb6 0x1f400e80170692 0x15542c089a6838f) (w 0xb8c29287db05f6 0x18bc352888f114e 0x139c34a884511f2 0xe5c0e387d303b6)) (q (w 0x1f5c3da826f073a 0x74149801700fa 0xe5c4b341c78a42 0x5ac3624413873a) (w 0x1f5c137825f05ce 0x1ed20b5c30500fa 0x1a5c3e5428b8516 0x1b2e02286968d33))) (q (q (w 0x310c20987cb0fa6 0xe641cb865f110e 0x18fc335868d0c86 0x1f5c13786e50712) (w 0x12045f046d780fa 0x1f4c1ff869711ae 0x310c34684130f96 0x245433588451192)) (q (w 0x1b941c4863f0c8a 0xe5c3e783790e76 0x1f43eb826f0732 0x1a323a6c7db060a) (w 0xe641cb8c430d32 0x104c3e9866b122a 0x1b163628699908a 0x19ac34c83fd0d19))))) (q (q (q (q (w 0x26b421787ca8d33 0xf941f585590f9e 0x1e2e45e81cb09f2 0x247403a8a6f0f95) (w 0x1f3407f8d290396 0x28a417d86ff0f16 0xe641cb86e50dae 0x1f43eb826f0736)) (q (w 0x1cec34c86a50c7e 0x1ed43a683790f6a 0x1a3a34cc1c70faa 0x71c3ea869905ba) (w 0xc0411b8af88daf 0xa2c1c4838705fa 0x1a5432388f9111e 0xde436b87d30826))) (q (q (w 0xce4003875d0fa2 0x1f43eb87b504de 0x5ac449428b838e 0x1a5432388f90c5e) (w 0xe741cb81db140e 0xe76182807d0fae 0xb1c2aa88650b3d 0x75c39985cb09f2)) (q (w 0x1f5c3ae87d103aa 0x80c05c41d780fa 0x1b84399803b03fe 0x155421380a509f2) (w 0x18ac03a893b0aae 0x9bc16e816b04be 0x5f4262807d0fae 0xe743e9851f0a82)))) (q (q (q (w 0xb8c27f80a682d7 0x185443688d30d4a 0x150430581d702d6 0x85411b851f0442) (w 0x24003875d0fa2 0x1f43eb826f0672 0x1f541ce87d3060a 0x1bfc1008cea800f)) (q (w 0x120409887330076 0x16242cf85a109f2 0xb8c07482930ab6 0x5f426282dd05ce) (w 0x1f3a004c8d310ba 0x13e42ac85a3096e 0x1a9400481d50e66 0x1f5c30a886d10ba))) (q (q (w 0x4c437f40a780fa 0xdbc149814305ca 0x162424086ad0ab6 0x234c336859f0b46) (w 0x5f426282dd10ba 0x29405c86e08263 0x4c43538559084e 0x1b427c818d0416)) (q (w 0x1d417b873317fe 0x29c12d825d03aa 0x1f43eb826f000e 0xe743e984c5060a) (w 0x1e0be87d50fb6 0x1b427c818d0261 0x240ea82f70e66 0x9bc00383830c82))))))) (q (q (q (q (q (q (w 0x1314182807d0fae 0x1f543ed839d0fa6 0x18fc1e886c4800f 0xe743e980070712) (w 0x9bc14587db060a 0x1f5403e87d70f6a 0xbda003c699038e 0x20ec3e7400983ca)) (q (w 0x104c3498661014b 0x29632f80a4814f 0x1f4a003c371000d 0xe5c0f384c5014e) (w 0x1f43eb82dd0732 0x16cc00386c70faa 0x1de2053c0070f3e 0x1c8423540b9800e))) (q (q (w 0x4c63e6839b072e 0x1f6c09880a50cdd 0xe641cb80a700d6 0x296003807d0fae) (w 0x1f4c053c4c50ca5 0x1b1c05c84130faa 0x221c05287cb000e 0x1c03541318cde)) (q (w 0xe6c1cb846682d7 0x13140178b44838f 0x1b8404a861e805f 0x104c42286a512e2) (w 0x71c3e6802f0fa6 0x4c43ea816b0fb6 0x1f5c16e86c70172 0x2943e5800700fa)))) (q (q (q (w 0x37d42cb402f8f9e 0x1f54346807d8396 0x1cec36380b90262 0x1c05287cb005e) (w 0x1f2a017c67f000f 0x1cec0c880330fba 0x1e1c1b987b506f6 0xbc3cf87cf000e)) (q (w 0x109c38e402f8fae 0xdec4f2873b014b 0x10042c18cdd028e 0x1e1c1b987b50d36) (w 0xbe01787cf000e 0x64435a80e91239 0x1ed41cc83970e76 0x1f3c003878706e6))) (q (q (w 0x1ad2017c02f0f96 0x1c3c3802f0242 0x18f409186b4805f 0xbe01780070f0e) (w 0x1e1c017811b0835 0xf02017c453000e 0x4c60e380b99206 0x5ae003837b0f0d)) (q (w 0x64401781310f99 0xdcc3da816b0e76 0xbe3e780070f0e 0x1f6c003809d0f0d) (w 0xddc3cf402f805e 0x74446b409d8b66 0x2743c341318d2e 0x1eea003c02f000e))))) (q (q (q (q (w 0x157c2b1402f86e2 0x5ae42d8170813b 0x97c0ea8cbd0395 0x299c2cf41c78e4a) (w 0x23b20ebc85d11a6 0x31420ffc1890606 0x82e0c4834d108e 0x2e5a12dc51d0395)) (q (w 0xa2e5c984bb0ade 0xdbe18480ef0316 0xe5e2688c770d41 0x35f44498ce30d6d) (w 0x22a45aa8ced116e 0xc541ba817d0476 0x187c0bd837b0396 0xde42d9806b002e))) (q (q (w 0x297c264439980ea 0x1ac00b8245084a 0xe761258cc28737 0x35f467685b30d6e) (w 0x112411d83150736 0x1ac0b38bef06ea 0x1d41bc83990422 0x12b420d43998b66)) (q (w 0x194c4ca84c88737 0x16cc00b8d0907fe 0x11261cc841380ea 0x2dc405983710351) (w 0x353c613446780ea 0xf1404582ee88d7 0xf8c433844685df 0x14740218466896f)))) (q (q (q (w 0x252c5b881cb1152 0x112403a839b0732 0x11241cd897905a2 0x25e41684449802e) (w 0x19d4045876285a3 0xbbc045854289a3 0x74456342ef878a 0xdc453081a918ca)) (q (w 0x115403a8c4b00e6 0x13fe5b881cb0212 0x11d40e883f10165 0x13241b883bd0352) (w 0x4240e58b7109fe 0xb441ff84d108aa 0xde42248075002e 0xdbe24d836e87e3))) (q (q (w 0x177439b8d6b0d6e 0x46c08c810909a3 0x16cc0358d830eae 0xbba08dc44907e2) (w 0xfac1f48c630b5a 0x119c0d484450162 0x1cc5b88075076a 0x2c64e38c8b170a)) (q (w 0x5e45de8371096d 0xb4091800f095e 0x25ac08f8b710226 0x5c224811b0072) (w 0x157c05842ef80ea 0x44c01b802d088e 0xe44b5811f16e2 0x5c0e580750892)))))) (q (q (q (q (q (w 0xfc61b483710236 0x2c623383710161 0xb408f85490a8a 0xe44b58113006e) (w 0x5c0e5844900ea 0x8941a944458236 0x17042af87150162 0x3c1b883f1088e)) (q (w 0x44c01b802d0246 0xe44b5811f16e2 0xbbc0e580750892 0xb6222811b002e) (w 0xb403584d11b05 0x46c091811f0226 0xa2a016c5b30892 0x177418486b71a42))) (q (q (w 0xdec0748d6b0266 0x360c2098399021e 0x67a01cc5b300d6 0x13e41eb8cb90a7a) (w 0x7a426483bd09ea 0xed40e484991a8e 0xcb415a82cb170a 0x16fc1bc837706a6)) (q (w 0x187c0e585410a8a 0x8a40ae853b06e2 0x3400984050072 0xb600b8075005a) (w 0x1204176837719c9 0x379c340837f0976 0x1d843f0802d04de 0xdc43db4039800e)))) (q (q (q (w 0xdc429e40398072 0x1fa2058c47706ee 0x5c39e80b10072 0x2e7c21782ba8073) (w 0x302a058c2fb0272 0x1014689875b038a 0x4ce6a382d08237 0x16ac29c85bb06a5)) (q (w 0x46c0db81b907fa 0xbec6258133080a 0xaec6d184f48267 0xad40e4849903d2) (w 0x14ec2a085bf06a6 0x6ec1de84050452 0x115417d81330992 0xb400b81cb0162))) (q (q (w 0x442648c4a8163 0x16b424c85170a1a 0xbec28e8b5f07fa 0x46c32681ba833f) (w 0x11542b08133049a 0x2c42a2842514c2 0xe41bb8371033e 0xbec00b861f0396)) (q (w 0xddc08d82d08073 0x177c5af825b06e2 0x2c61b88377002e 0x67c5cf84b305a1) (w 0xbec00b80b10396 0xdc41bb815d02b6 0x10c16940398072 0x6a463240b18a3a))))) (q (q (q (q (w 0xe6c09c8c57084e 0x2c40db82d108aa 0x894114802d00e6 0x187c3f480170396) (w 0xdc43e240b1802e 0x160a099c1ff0237 0x144116413987fe 0x281455a82e9188e)) (q (w 0x67e00385fb0c5e 0x131439989510ab5 0xb9c14981d5003a 0x6a6469885d05ca) (w 0xf240e2c45308fd 0x22404185c283d3 0xde43a5422d800e 0xa2e20686ac849b))) (q (q (w 0xb2e14985890ab5 0x2422168c48b097d 0x2502169c1090942 0x201c232838d1a6a) (w 0xdfe1e0880685df 0xe3603580e3100d 0xc4c3bd8b790b19 0x1d2c0c4806b1062)) (q (w 0x48407483770f8a 0x45608a870d06e6 0x4541bb8d490835 0x486593853a822b) (w 0x98c1aa80b106a5 0x584494820b0dda 0xdc4386818f0072 0x4243a5832d0146)))) (q (q (q (w 0x201c3f480e90232 0x25e416083f70736 0x1e5c51086a302b6 0x48201cc02d022a) (w 0x1a8c114815d080a 0x288201cc03908aa 0x56c09c40a388a6 0x2c601c80a30d46)) (q (w 0x1d2c3868da10265 0xe9407481190212 0x28c35180b10fd2 0xe422983f9098a) (w 0xbda01cc1150f2e 0x3bc0ff40a38792 0x7a401b80a28163 0x99416383648147))) (q (q (w 0x56c0ae86a28243 0x1d2c0c288068267 0x56c6be41618e56 0x7a6216801c8313) (w 0x7fe0ad800f0719 0x1d941d28195098d 0x35e06e80d7061e 0x1ac33b837f1061)) (q (w 0x35c3fc8a050be2 0x5543a5815b028e 0x5840c481ff0f2e 0x35f406e81e902aa) (w 0xdec3cb40d782b6 0x201c4298b9281bb 0x1c3441883091062 0x1d2c0c588068313)))))))) (q (q (q (q (q (q (w 0x62c24981888317 0x364386855d0b12 0x116435a81190212 0x62643b83c081b3) (w 0x201c395816113be 0x1d2c07f88310f5e 0x9520c5c0d90ff2 0x20c43cb87c50ef6)) (q (w 0x201c0c587f906ea 0x366035879701b2 0x3620c5c3750315 0x62c16e87c51b56) (w 0x7206cc79700d6 0x124c40380e3098a 0x364157828d001e 0x16f41a940d988b2))) (q (q (w 0x15dc1fc84870a6a 0x116425a80d9001e 0x364252801301ae 0x62e42885a081b3) (w 0x7a64038d350651 0x106a0ffcd7d01b1 0x38400780131662 0xa9412b80d88417)) (q (w 0x31c212bc0d703fe 0x339c38682bb0886 0xf5c2a48af116fa 0xde41a485c10e96) (w 0x1f140cd8d230dda 0x1fe41b8872b100e 0x95c3f484070416 0xa9425a879707ee)))) (q (q (q (w 0x2cc407081ff0556 0x4c007829301a6 0x12c66540d381ae 0xdfc0f488310886) (w 0x109c1d4854d0cee 0x2ad409f891d0be2 0x1d2c1eb879701fe 0x348c376837906ee)) (q (w 0x72c3fc87e9100e 0xb0425a83f703d3 0xe40ffc0d901ae 0x34c252800f06e2) (w 0x1434264807a81a7 0x360462a85a70922 0x1fe417789410902 0x1e5c07f84ad100e))) (q (q (w 0x72c1bc83770e96 0x35c06984550ff2 0x58203dc0d9094a 0x1ee03d80d386f2) (w 0x46e3a581910235 0x58621384bd100d 0x3c04d861f0039 0x82e1bc80e10026)) (q (w 0x13630f804d1359 0x95e070844b003a 0x1d2c12b811b100d 0x11543fc85d506f2) (w 0x35f410583770f2e 0x36406b82c101b2 0xfdc2a381e88237 0xdc420d84b50f8a))))) (q (q (q (q (w 0x4c59880d706f2 0x7a608d80e1001e 0x1f141bc854703fd 0x14346c041ff86e2) (w 0x36841d484f50396 0x225419b8d2903aa 0x3fc0ff844b01a6 0x8541bb87970ff2)) (q (w 0xde43a5808b06a6 0x46c3f480d703d2 0x115401c840681a7 0x4c00781e901a6) (w 0x1ea01cc11b01ae 0x3646be80390b7a 0x69404a817a8073 0x34e08c86b480f7))) (q (q (w 0x2ad206bc1db03f9 0x11e206cc187108e 0x1c10f41198212 0x7a600385c88237) (w 0x173a005c0070015 0x1c2e841ff800e 0x87e00387668417 0x171a12bc0070b85)) (q (w 0x1c0ee428d800e 0xa960038c1883bb 0x40a155c0071891 0x1c6494103800e) (w 0xc4e00389a285df 0x379a063c007018d 0x1c0134329800e 0x7e600381f8804f)))) (q (q (q (w 0x11321b2c00709d5 0x1c31c438d800e 0x58e00381628733 0xb0a072c00701c9) (w 0x1c06242c3800e 0x3161988606800f 0x16243408a690ab9 0x22c4028816e8737)) (q (w 0x191c2fd85eb03f2 0x1c3425d895f0d02 0x48c08981790f2e 0x1ddc40a86b501d2) (w 0x1794240803908a6 0xdc43e2819102ce 0x24720bcc24d100e 0x4941d384750752))) (q (q (w 0x1fa41bc874b0a8e 0x3a41fb840106ee 0x4cc35a86a3096a 0x114c1b887c502f2) (w 0x133c07241338072 0x5e6245817e81cb 0x1b6a0bfc40108d1 0x9363cb878d0d12)) (q (w 0x1d3a1d1c3a30e81 0x1d2c36c874712e2 0x25c047818087e3 0xf3420e441382fe) (w 0x12d426d84010032 0x10ec33d442d8802 0x111636d87970f2a 0xec469483a91651)))))) (q (q (q (w 0x1d46868d070396 0x104c0bf8097011e 0x112c019842d003e 0x1d021d8c401096a) (w 0xa6c5e08941066e 0xf3c1f3870f1632 0x104c03a849d16d6 0xcc006812d003e)) (q (w 0x4c22d817f012e 0x72c25a844b085a 0x76c588412d8802 0x1cd43a586d90e8e) (w 0x368449d81ce879f 0x17dc29285c50dd2 0x2ad413d835d125e 0x1114630807501fe))) (q (w 0x136401083a3079e 0x1d41b881ab025a 0x104c0bf8097011e 0x4c22d8033003e) (w 0x861d88401085a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,15704932439),(3,68623768606604394096035633998932336674),(4,8671010155020405497970),(5,1805962143481282566),(8,98967590600839),(10,16174530593),(11,1917043),(12,14161666199),(14,1917106),(15,14362787926),(16,128656753246347),(17,31435871731116696058249230),(19,124836680667673517824933919),(20,1121515066619011186),(22,14429347855),(23,12550144064),(25,1695927),(26,1058451475145834560),(28,16107331696),(29,1044962122311057576),(31,1121528809910419486),(34,14564319347),(38,581894690244092594686676697119),(41,91284894117785883143143462),(46,7932789085461021802592),(47,129206509035667),(52,1035928528602734689),(53,2039994),(54,9150666051479267647654),(56,118211392708743),(61,7637668203529170501777),(62,129207046365298),(70,1080977173152145472),(78,132506990280849),(79,12953255969),(80,963870386419859607),(81,1058472920454586482),(82,7933041257345689313306),(83,1058472919918133362),(84,65288783350142316842197135),(85,963872578529910807),(88,2914878327861008392217),(89,7674566190327676354696),(90,118209714733110),(91,128655746875456),(92,1544801199151833120),(95,708186330525489717430808944659),(96,8855365002463449587776),(98,1121515067424317554),(99,34456525915544701768908806),(101,8892375605649107108009),(102,132506923434160),(103,7969822201140747640968),(105,118208171499634),(107,11437526317885521584153),(108,299607786041985620508739362830),(110,131952066560054),(111,136899600736370),(113,9150666050926625734753),(114,4132543599405718667321),(117,113647623771502378138214455),(118,1945617167941230624),(120,34155991763778153507987488),(129,1823976542863245327),(131,15237960912789815353375),(134,8634040102381926948953),(136,581888040229869106081342677015),(138,131955825238128),(139,15638126706),(140,972895731106128019),(141,32342455257716895141478406),(142,188572754444320),(144,2373319253934111589753369781477410),(147,131953677172766),(148,8855274878243026100282),(149,269902968788146322503121567778),(151,614076294640216613692354863168),(152,127008023109834),(153,1080982120619196528),(154,15704997916),(156,1058464123824849010),(157,124807254859944),(159,63472184558449734371762190),(169,132506923622514),(172,963883580156223566),(176,1585399024256417824),(177,5821299173574735955843252532518938),(178,299615645461887276137289482254),(181,19647110820264355939172366),(187,16174653495),(188,3800466176182080233497),(191,13892698251),(192,10604380193),(195,11806461178467179749408),(196,1292599620019085344),(197,1400686012351053880),(198,136355549880457),(199,436892599530545169),(201,12886147105),(202,15772360911),(203,12886081569),(204,1445708812001714193),(206,846820507706706249576388157522),(207,71946777681972486200700469567958466566),(208,106110589870111),(212,127247965455200005283831830),(216,30238918754318),(218,91819019944070),(219,94018043199622),(220,98416089710726),(221,124804368777350),(222,12987016787981637378080),(223,14905419600110310195234),(224,92918531571846),(225,95117554827398),(226,118210788769906),(227,11142918917788910018574),(229,200),(232,1777873),(233,194621209395299),(235,127243907144476693860114454),(238,31133529438102815655477258),(239,10847144912192706764806),(240,34155733468823776118898720),(243,1017931725769457778),(244,1787947744971800582),(245,126456052383911),(246,4685796232327918672635962653196402),(248,1017931725836279922),(250,932325396946477086),(251,10588822941716185341966),(252,29233222134314316329594321042099601097795785900042),(253,534848132199739252945754128520),(254,11437526309087280939033),(255,1823976541990764550),(260,1950094376806318128),(261,1841990940500246534),(263,9187564043223227007144),(264,837756952268292154),(265,8523413693780991590568),(269,1103511116825542770),(270,1020135437826175646525613670425),(271,1747451636638908488),(272,10994736881380184383498),(273,6862796847897752903769),(275,31435871731116144759070751),(277,12618117929805699014681),(278,1751943688038268943),(279,9150449851754554531870),(280,103367622153040725921095702),(281,136352327729185),(285,9150449853955188408377),(286,12214255649),(290,9150670557277918281843),(291,7626800098753644282063944331755574),(292,15704997921),(293,105565598990369),(294,12987588791867315503136),(295,1121528813870252205),(296,792356587177400500631468638240),(297,1121528264315601077),(298,36573585103541737923993632),(299,1751918947952836614),(301,14429659271),(313,7870367244415686452791706793541649),(314,123616834470152191827386402),(315,10994750418568285085706),(320,127008157278374),(321,869298093518168209),(325,1058472920119418994),(326,1769933346462318598),(327,132505043918983),(328,3837386676579871416342),(330,106391301806169801298804766),(333,963870386419859479),(335,11289920813158069854226),(336,11289920815357093109778),(337,100617462112370),(338,15089589791726120427526),(339,102816485367922),(340,136903560462450),(341,50180385232885341968700090921890496518),(342,74962256289190369471234135),(343,100617327632498),(344,102816350888050),(345,837769598330101906),(346,819754100241612915),(349,9150666030035837517881),(350,5030631862445306798845111413702688),(352,115462613713011),(353,130869909614851019696758801),(354,1080967826968477808),(356,71032730740470033236230158),(357,124252666609715),(358,710640149700285549333606301718),(360,12986944724889504055321),(361,136903627317395),(362,7969808679346279465096),(363,34156139337725794375401504),(364,594273484366296193948409217056),(365,1657386792527921217),(367,7870322672226120327016601966919714),(374,1121515068297052238),(375,14351814606019314769930),(379,1058472919313989746),(380,1053955575052951699),(389,1121525514999611506),(391,124259243802738),(393,247605841542286926641138581510),(394,113262180851790),(395,6309002663585047068686),(396,2398324453952106733582),(397,136903694557298),(398,292764764655050769),(399,1916979),(400,132506922688573),(401,927847081589579835),(402,1020135437826175645975857856537),(404,1072086299564922604850210136078),(405,1121515066552057970),(406,10604142625),(407,1657386792527724609),(409,126456722931745),(411,26599578134303431016497166),(422,10551893424771143295001),(427,1000285777286429109445917474850),(430,1771076599854733115406),(433,9150670557827942711496),(434,34155844189820615022362655),(437,2454456322406842444385121481343014),(439,4464630033124864286745),(447,12987588758330063642656),(454,155185875094005305429377127042839549837335),(455,128655343878160),(456,8855477601807365169287),(457,15704998003),(459,2454441465010640245104871907622946),(460,1072086300081508007804458500127),(461,106695451740485815003176982),(462,475425194305599159075172991032),(464,1932160251974828183),(465,594280738806936863871806922784),(466,8486470661086043594866),(467,14564384921),(469,3579060206902842753046),(471,71032915262005098922950770),(473,12027736546106405347334),(474,113260301647887),(480,1585333595798167584),(481,1085496718316462287),(482,5030631862445306618670890688716832),(485,129206576603278),(486,14430118038),(487,4868347812306426788838388376256526),(488,129208120189042),(490,950359589014364275),(491,1080977170870697999),(492,11437373171306787553299),(493,61146921975065661993044060364001869858),(495,98968060395688),(497,118210788794503),(502,119310904770702),(503,936857584748593167),(504,911198831170329059500550266910),(508,124258908258418),(510,16711885015),(513,11806461178465904492561),(515,1053957775351300234),(516,968388832675364978),(517,13245271208861257801798),(518,16443154546),(519,1116992773347090489),(521,13892673569),(522,4169256924873257902105),(525,14430126230),(528,4169432579004432842784),(530,16175161561),(533,15705006261),(534,118211392782475),(537,131955220938833),(538,15503999142),(539,1085481323139833991),(540,8892371094353368023154),(544,97863179329587),(545,16711884953),(551,1040449725315334286),(552,1522279351851835410),(553,14430134386),(555,118211661160562),(556,14161174642),(557,963881381267652723),(559,1085494517279621265),(560,1058472919582457970),(561,849263441162063704976221536281),(564,13893189774),(565,69520835506141546326319119),(571,136905372819534),(579,134152969150578),(584,9187428918740993122419),(585,136903291977842),(586,136903627571369),(587,136904768397465),(588,136903627571381),(590,15503843527),(594,15705006227),(597,1117010919181975702),(609,15705333875),(610,129208120270962),(611,15705358563),(612,15436898419),(613,12618036865563303231567),(614,16174948559),(617,103366957998188231465033759),(618,98967590625448),(619,1040450825364299918),(620,132505044336838),(621,14430101703),(623,299615645461855750389538013198),(626,3837386676579334406158),(628,15503999015),(630,4464621025926280642585),(631,864778550032515136),(633,1085466478256726161),(635,279803768244540444497489870862),(638,12987052816778589241376),(640,127008090284146),(641,297137347494716231541116469282),(642,963870386016215063),(647,129206173802666),(649,886437612163849164542370693178),(652,1117024664621465768),(653,1121498023584948377),(654,118210990121095),(655,1062978720179241074),(660,1945621565987807264),(662,7084369466306188484638),(670,9150512907648506642489),(678,8855473096552094556231),(681,113262583201825),(685,134155586650226),(686,134154512908402),(687,16174948497),(692,129754990026866),(693,130568453148416927244681254),(694,968389930576674995),(696,93696068076206599713513494),(699,842271545871089778),(700,134705409843314),(701,136901546942578),(702,134704335839346),(703,124808731189362),(704,16712114290),(705,118211057238130),(706,15772278799),(707,1058473471284658290),(709,98967926169768),(710,19647258430245742634549270),(711,118761685827698),(712,7932964726946336424000),(713,111063224967282),(722,828750302635278484),(724,1085496712611577990),(731,1121520564580032626),(741,14315123789751604543522),(742,8486322015906839584791),(745,68311208710241123220471862),(746,14027448465),(747,105563787100214),(748,3514655),(749,1116992767508553756),(750,102266796138550),(752,127007485730958),(753,136904365719666),(754,118761685311602),(755,3449113),(756,3514649),(758,157782737469454),(759,134155586953330),(760,3383583),(761,114363102060679),(764,1116998272918749241),(765,3547423),(766,14647165183078376472610),(767,129207784562827),(768,217710953578554),(769,219909976834106),(770,224308023345210),(771,136903694680178),(772,3186983),(773,3186987),(775,136905036890226),(776,2398346971950981890080),(777,98967590600871),(779,3481903),(781,4169432579003291844622),(782,3186995),(783,15772278926),(785,124256962101362),(786,2892087),(787,277330306866150151540777033762),(788,2029367051181713702926),(791,3547447),(792,1117022462577901683),(793,2629947),(794,136904768422002),(795,16175161520),(797,247606446115881701997610811420),(803,3547457),(804,1121511768487010418),(805,8338874179505261527154),(807,15704997989),(809,129207784562874),(813,118211527385202),(815,3481935),(816,3514703),(819,1058472918307479666),(820,6288161053426657768778425201737759),(821,3383639),(822,3449175),(824,3514711),(826,711649014735487006),(830,4169450606599229530144),(833,3285347),(834,1035908187906162790),(835,124257364779122),(839,1121525515335155826),(840,1400676665629884454),(843,127008090284239),(846,1080969474288787486),(847,1589895470011703334),(849,1080944184179867760),(852,1085497268072161425),(853,98967590600732),(854,1099007517198532722),(856,132506923425934),(857,222109201236019),(858,14429634674),(859,12483190880),(861,102265185525790),(862,1117010367815245913),(868,1445717610041311280),(869,127008023109747),(870,24181431311140196295327758),(871,23879015370781403396653070),(872,105565599809591),(873,1040445877024571527),(874,1042382087290659613793833115686),(883,132506654990505),(885,136904701567183),(887,9187559539073642471538),(889,136904365981810),(891,132506923581595),(897,115461405950066),(899,1121528813870317737),(903,136904768684146),(914,16175161393),(918,96722957958226299228446752),(921,1058473471284396146),(930,71032324939173693551263858),(937,819735405792378934),(941,864771402066083904),(943,36574175471422335386845216),(945,927821796849270862),(946,118761685434482),(949,80273610948704),(950,1445722007349682208),(952,596758433233301074223644999712),(954,11142698190821445124110),(958,8634044613675988369522),(960,1360149214235279398),(972,16624574865262352122691598),(977,963872582959571002),(984,34155733468823776722993184),(991,1053929181337624609),(995,114911180210230),(1004,119309226369078),(1006,4169319980767008522271),(1011,4464634536726639345696),(1015,515041091276025262817923924104),(1018,136905372311666),(1022,130870020295329207393058848),(1058,3383655),(1060,19647221500734295821770766),(1063,1117019159009239136),(1068,2941215),(1070,3449209),(1072,36574286196931570010882080),(1078,3383599),(1080,36574286124865180886564896),(1081,12986944725439260139551),(1083,2892063),(1085,1058460275534192779),(1086,100949475365906288218857546),(1087,36573843430029008950460454),(1088,8486466157489234174016),(1095,1360143716006101034),(1096,3023151),(1097,1441214007528063008),(1098,1549697656571709014030),(1099,1080969471201878075),(1100,34155991687204313848217632),(1105,1020099166546597742856454406176),(1107,11437526296992653131814),(1110,1771076599854733148174),(1115,132506923630800),(1116,111607544397852),(1120,132506923581642),(1121,19647258394216945615552526),(1123,11806461178466844016657),(1124,3514721),(1125,2892097),(1128,2951834876849242325006),(1129,3449143),(1130,157786428801056),(1132,3579064702805016444960),(1135,136905372664015),(1136,3383607),(1137,36574286156372784414244886),(1138,1445722008624758840),(1139,11843201539279130247199),(1140,2398324453952576544793),(1141,2810167),(1142,23878351220444054044270614),(1143,2810143),(1145,2547999),(1146,151046518514938761147261861910),(1147,1292563332980850710),(1148,3547439),(1152,1117010367546597430),(1153,2892119),(1160,2398346971950713405454),(1162,3383631),(1171,13208413754460270542886),(1172,19647110820264355939139598),(1173,1466517),(1175,1771058585456223633422),(1178,1035930179480633371),(1180,1085495067438227601),(1181,3481969),(1182,1441187618644819985),(1183,4169450606597081743374),(1184,61056435924611024069853206),(1185,1116998273120780461),(1186,126456253825191),(1193,6862832853051513225232),(1195,9150639008432972570679),(1196,2398346971950981840910),(1198,4464580488031405129753),(1199,1116976274834137143),(1201,127558852329543),(1203,1612345298024710199),(1205,129206509420686),(1209,34154552746572828708651022),(1210,132506923581610),(1212,118211057508499),(1213,1445686270402904086),(1214,19647258430258388293386262),(1218,129206710821018),(1221,1116998270905163831),(1223,972895730905194646),(1225,3449191),(1229,968389382498336903),(1232,4169401053256614141977),(1236,12987016787981636993041),(1238,129206576603334),(1239,1585320400987095065),(1240,136905573990569),(1241,8892371093253520957623),(1242,36572404367797585294180384),(1243,819734300642762767),(1244,118211594018951),(1245,1080982122229792827),(1247,26599578134303431016529942),(1249,3579064702805016444957),(1250,4169256925423013724174),(1251,127007620407462),(1253,16926990841650492131688462),(1254,36574286084320138514333728),(1257,65289410679054060817121415),(1258,29319698144468883111936022),(1259,132505110650929),(1261,34155733468823773904101398),(1262,29319698112917294823981070),(1264,1040449725517127830),(1265,7674777888648898789520),(1269,26296202859679909463449626),(1270,29319698112917294823981078),(1271,13577312604388730871887),(1272,26599578080260235488083990),(1274,29319698004843549425926166),(1275,10588822942266880737311),(1276,118761685926023),(1277,113813011087441),(1278,114363102478471),(1280,8486466158589753508040),(1281,13577312604388260962369),(1282,10551929453568162258970),(1283,13208413754460270772294),(1292,1058472916629209118),(1295,1058456975589851235),(1296,129206710657163),(1297,11437373169657520209951),(1299,1504311682318065678),(1300,11806425149669825052697),(1301,1589819052812550214),(1307,132506990485703),(1309,34154552733074675485425696),(1315,100957481266335730660638790),(1316,118761685434439),(1320,176478126538784),(1324,72846304000435343800713398),(1325,127008761258150),(1328,1085496717242679497),(1335,129206509445262),(1336,289712427268365146958739079202),(1345,136904768413877),(1347,74962256293718157952106630),(1350,1121528814138753193),(1358,13097638680886774136866),(1359,6715326495144419672203),(1360,62871559003796005113151628),(1361,1044962122311327951),(1362,1058470170803519626),(1367,1589832798117167152),(1370,10551929453568162258958),(1376,614090803558058118686878875786),(1381,1121528812326559913),(1383,132506923376816),(1384,34155991763778153507848224),(1385,34156139369260888915304480),(1386,113804889874447),(1388,1058472919917772935),(1389,13208332681419566997559),(1391,1121523315305160857),(1392,15237406969485557424159),(1395,936862535436583047),(1400,2398324455051618361358),(1405,14362001441),(1406,819717260024864822),(1409,12322888965331752706065),(1410,176474837827598),(1413,14905419607257672720418),(1414,819754099772031030),(1418,106115086336030),(1420,7969714099905612628104),(1421,127243907148985244444270679),(1422,7637771781922016583734),(1428,1085481323207401670),(1431,571996609764109550677863374870),(1432,98416425255046),(1434,8486470663288824971398),(1438,1040455772025569414),(1439,1040445877024710791),(1441,1040455773166624934),(1443,129207784562858),(1444,1080966174814453809),(1445,129206173147179),(1447,11031603344631304355874),(1449,1044962121573064870),(1452,127008760782983),(1455,1116998272919207993),(1456,10671095862),(1457,1950137255880548374),(1458,126456051793959),(1460,1040450824827379878),(1461,1049465171377447046),(1463,86871082917903),(1464,113260302041103),(1465,12617969311018801094687),(1467,927843788423544859),(1468,1080966175754420251),(1470,26296202859679909463449614),(1471,12322934001327489499150),(1472,1080977173152120881),(1473,279805884750272098667825020966),(1474,927847086958313487),(1477,810742502202261534),(1479,864790096045736000),(1480,1585320400450224145),(1485,118761685377159),(1490,1121530461996646552),(1491,99740549559793661296336906),(1494,98967590600800),(1502,65289927304997658451706002),(1505,1585329197751590944),(1506,13577348635934797389872),(1508,1085494518957547689),(1509,14362820694),(1510,65289410719586457463455889),(1511,1121528814205984944),(1512,136905036882101),(1516,136353804386393),(1518,134156593750204),(1519,1121528812259319953),(1522,8597218685024632193230),(1528,8855364996965891448886),(1530,927841589400092687),(1531,13208337187767973437495),(1532,1053947876525031457),(1535,9150666051479267508390),(1537,1085496717980680364),(1538,1288072926284996630),(1539,7896044219949998620695),(1542,1053967120931905690),(1543,6715326496793754263686),(1544,124806650757288),(1546,931005871798895159290219675704),(1551,8486430102296889712670),(1552,710614156725252678529719926816),(1554,36574175471412439178207254),(1555,1035941176207327271),(1560,9187564043226314096808),(1561,1117019163639873575),(1562,1085481323140030609),(1568,4169401053255070638102),(1569,1504245711217672223),(1570,12322888959833657655327),(1571,11437373169657520111647),(1573,129207784399021),(1575,1441214007528095776),(1578,136903694655641),(1581,2914801757321091604502),(1582,292764764185214993),(1584,131954281414705),(1588,34154552728568325870919702),(1591,1771058585456223633425),(1593,129207784259723),(1594,11437274089914821189654),(1596,129206576603151),(1597,132505111232685),(1601,114363102445583),(1602,1040445877024596103),(1604,129206576603271),(1605,105563720712225),(1606,1121530463808970936),(1613,1040450275608043655),(1617,1396207697464320050),(1627,927847086018789391),(1628,4169450602749730758688),(1632,91281500304240868482957350),(1633,4169401053257285435424),(1639,240186664156269352916145717279),(1640,1085494517749383337),(1645,13023883245184839188494),(1648,113643491624268673533354039),(1649,1445717609303105568),(1650,9150512902143969075257),(1651,1080962878159519856),(1654,105565599457344),(1656,837722860897443871),(1657,968372336846889098),(1662,927794854787031071),(1664,128656686399566),(1665,124807523311784),(1666,136355146842232),(1667,128655343992862),(1668,927843788423381007),(1670,128655344189494),(1673,1058457524204880006),(1680,9150422813660022513722),(1682,106394622792125097779666976),(1684,26297162157928485549760526),(1688,131957100331120),(1689,128658297012326),(1690,1080981568514555993),(1693,12886196257),(1696,1040449725315760209),(1702,4169432588351824986129),(1712,16926990787607296603275286),(1714,129206508961863),(1715,102264246001680),(1719,128655343943704),(1722,8486466127797655748697),(1725,129206509420559),(1728,1117024663345430617),(1729,136351925076083),(1732,1117010367815032890),(1733,15704997984),(1735,8855364983771751915550),(1736,12618009843414642122777),(1737,1441214007528095800),(1738,100949475365906288218857486),(1742,72543150100227313032167502),(1744,1080990366620844071),(1747,23878351220444054044270617),(1749,131948912058401),(1750,1121528814205796521),(1751,4178651795082777512440015679045646),(1754,3800277004654282457102),(1757,72846340893923491622494343),(1758,4665484102188652763256395961466894),(1759,4178567610929197779327296697794591),(1771,1504246261309030431),(1774,10551803340134145040398),(1777,1040449725315334291),(1783,34155733468823776454246414),(1788,1860035030454681622),(1792,1085462078800461854),(1796,7084369463005371957271),(1797,34155069282441685218099231),(1798,75264635318065312367788238),(1799,75264635367604908268863694),(1805,1085496717980688557)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568399 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4b63a08545079d 0x1e6c4808a2b0781 0x1341d48b6b0b4e 0x4b400f84cd09b2) (w 0x11842ff8579032a 0x112c01080650a76 0x10b4009845b096a 0x1d404780970826)) (q (w 0x34200803302fe 0x2ad421388d4839f 0x9c4557427b809a 0x1b6c3cb824d0876) (w 0x150400f81cf04f6 0x19429d8461025a 0x116c25a844b0042 0x25c209842d0026))) (q (q (w 0xcc0bf8075011e 0x133402641cf8802 0x4b40e7878d0746 0x112c010853b08c2) (w 0x10b400f84b508b6 0x23c03280970826 0x1004009817f00ea 0x18c0bf40138066)) (q (w 0x6143d240138026 0xa7417440218e32 0x18e2d98020809b 0x2732032c257043d) (w 0x15c42d0408f8b12 0x2ca45004097860a 0x1fb41848700825b 0x73e12b85ca82ff)))) (q (q (q (w 0x1cda10fc4c50c95 0x4fa126c79d0322 0xa760458271885e 0x8ae386854d0455) (w 0x6f415f83dd0a05 0x18fc33b83870712 0xf3e2fd816e8763 0x172200c28719a1)) (q (w 0x33c439b405d8212 0x10b61b8806a8827 0x2eb2222c4c50075 0x111e3558b8b030a) (w 0x68422b83a708f1 0x72a224c09f0212 0x4dc03780bb07c2 0x27e423c84750386))) (q (q (w 0x27c0d083a708a6 0x11240be827d072a 0x1be04f8283088e 0x1d1a05dc3bd0395) (w 0x14041d480e9184a 0xe9c2d9858f0eca 0x1d3c1b9823d05f6 0x104c13e83950662)) (q (w 0xa0c223817d06e2 0x4de0378741013e 0x1bc09b81770e95 0xdcc11e8283088e) (w 0xe9c067406f813e 0x1efc40240498092 0x70e0ea82e8826f 0x5f404f8049088d))))) (q (q (q (q (w 0x1bc1b6806f0716 0x1be2508c548093 0x12c2ae82cf0289 0xe9c20681cb08a6) (w 0x12419381a1028b 0x5120d0c17d013e 0xc9c0be81a10d76 0x1261b8809f0092)) (q (w 0x1d9204fc3a90389 0x1240c04145874e 0x6060c9804986ea 0x9320d0c0491a75) (w 0x7165fc8d8b0b6a 0x60e38c81830e6d 0x1ad2084c1090749 0x92a0c0c181021e))) (q (q (w 0x60602481810b66 0x60e2d9818319d9 0x12602481811a75 0x6820c0c2b506a5) (w 0x4da024c04906f2 0x66c394413786ea 0x1d2209bc1370f86 0xdc40f3419b86ea)) (q (w 0x686263801706e6 0x1402126c1131335 0x68400b81cb093e 0x1224062882c8343) (w 0x7414982e8818b 0xe7c60283b303b6 0x2c328866508a2 0x14401280c9051a)))) (q (q (q (w 0x2ad4502846d08de 0x19dc2fd862f0cd6 0x4dc3b984bb0d02 0x1e540d087f701fe) (w 0x5c1ba874906e6 0x68406287f68017 0x2e0058481002e 0x1f9a012c0e90d69)) (q (w 0x66a062c4bb0736 0x1c2c1b9879501de 0xa4c4fa40c98016 0x66e24d8309003a) (w 0x1c2c216882d0192 0x4dc1b987950016 0x32628681ca8017 0xa4c22041a18e1e))) (q (q (w 0x9f60ed8adb05d2 0x1dc2097c12f0f75 0xd641c34283884e 0xb3e1c689d4851b) (w 0x87208ec11d1b21 0x25c236421d884e 0x25e42e88d30cda 0x17a42ec863f03f1)) (q (w 0xc9e31f872c83f3 0x982198c1ff1615 0x19da1b6c1af035a 0x1e22062c0c5020e) (w 0x1fb2083c0ff0222 0x2ad21c5cbc30782 0x82c345439593ee 0x1ad45e5420b83a6)))))) (q (q (q (q (q (w 0x1e221cdc0e901fe 0xe7e3db87ed0e5a 0x9cc201835906ad 0x2d0a12bc25703fe) (w 0x1a5c6c441b5836a 0xec42ac42738902 0xcfc0c34357885e 0x30840d4816f0c82)) (q (w 0x8542a4851e874b 0x7540f187810c26 0x2e446b341e38cce 0x72a1d8c3150d6e) (w 0x1a041d883e18d52 0x151431b82630732 0x16cc18a87a70eaa 0x10362a283e08807))) (q (q (w 0x1e9c3aa83650f5d 0x100e20187a10f4a 0x100a216c6a506ad 0x11060a984038b66) (w 0xca41fb866316fd 0x3424223c26f0592 0x10bc3aa87a702ce 0x1e9422087af0893)) (q (w 0x111a226c403098a 0x20743bf8831085e 0x59c5bc44478116 0x11440c4817088a3) (w 0xf442808bcb0116 0x100c26284470fba 0x1cba223c441089a 0xa342164451829a)))) (q (q (q (w 0x1f74403428d8c7e 0x1134223844108af 0xbd408b87328883 0xbd626286b5061e) (w 0x18fc43681e30869 0x54c3f48323189e 0x100c22084c50f42 0x2f2c24483a483c7)) (q (w 0x1e2429e81e70736 0x1f7c0a987e903c6 0x131422087a10fda 0x109c63c41e38806) (w 0x100e01981e2874b 0x377221ac0ff012d 0x10d43c187170b0a 0xf0434086790bf6))) (q (q (w 0xffc0988bcb0912 0x78c2018d830d6e 0x33b4098c1e3014e 0x3302201c15303c7) (w 0xd1447c82f703aa 0x37bc4ee86810752 0x2e145e5848909fa 0x1f243ce816705ea)) (q (w 0x100c3e287bb0182 0xbd60f181310f6e 0xd0c31781c305ed 0x27544f686810752) (w 0xe6c5e5848909fa 0x131417a878503ce 0x1e7420180c103c6 0x70e09887bb0f92))))) (q (q (q (q (w 0xffc0f1803508d1 0x1902098c1310386 0x78e0c381c38352 0x6a419f85f51409) (w 0x10720f1c30503c6 0x34ea17ac3b9087e 0x4c6098840382ce 0x10d63d983c10f49)) (q (w 0xe2e1e0838b1061 0x72a21fc131002d 0x3412220c4531366 0x19dc21a44478262) (w 0x11860b9844d8be2 0x5040d580af0ac9 0x169428489c70502 0x118460381cb01ce))) (q (q (w 0xabc17882f305d6 0x2f2c045801d0546 0x1e8421f81670882 0x342409f40af8262) (w 0x5063d0816708a6 0x1a04045826f0651 0x10bc0a08bcb09fa 0x1e843d280af0f5e)) (q (w 0x111c21f87a70eaa 0x5343b98162815f 0x193c09a85b51bba 0x4c468081310116) (w 0x2be0988d8b015e 0x4c405781911b15 0x196c21c8a58815f 0x72a0a0c1cb077a)))) (q (q (q (w 0x3ec0b9419188be 0x78e07f81e281f7 0x2be057816706f9 0xa8e0d687810eed) (w 0x2cc2157c033015d 0xa3e00986b5051e 0xee421e83ed14b1 0x2f2c5be80750396)) (q (w 0x8ec00e8293051e 0x2bc15781310f06 0xa3c5e542eb887e 0xbac686801d03c6) (w 0xabc05784470262 0x10f452c42eb887e 0x3141e042f18772 0xb9a062c0ff0912))) (q (q (w 0x2d4c0ea84bb0c4a 0xc144f080e9022e 0x1a5c05a84530902 0xabc0988d0c822f) (w 0x154435c8ce085e7 0x288c1c484fd11c2 0x6a414986410cf2 0xc140f187af003a)) (q (w 0x45c5e582f301fe 0x111c15780af0262 0x4c46c582eb087e 0x2be0b38131038a) (w 0x1d6c26680750da5 0x4c2258459066e 0x4c405780b6822f 0x7162648244815f))))))) (q (q (q (q (q (q (w 0x11220f1c017015e 0x78c3d787a10992 0x2bc2648653015e 0x78e00b86b70b66) (w 0x2f142ac82410255 0x13ec18683110702 0x78e0f18cec8257 0x2d40f3872d098d)) (q (w 0x48e09180688483 0x1ebc0f4808709ed 0x4e453086010f42 0x48c0f384c70a42) (w 0x1e9438c814b0292 0x160c0e580e907ee 0x1d540a384530d6a 0x112c05c84ca855f))) (q (q (w 0xa943028521080e 0x1eac3aa81470e32 0x2f2c24480330f42 0x1a400d800d055e) (w 0x2bc0f187b30f4a 0x37bc0b689d48173 0x1e920b6c489085e 0x1e0c5e587b3018a)) (q (w 0x1ecc15780b90476 0x1ad205cc1e3015e 0x18dc39440c58246 0x1a411188d904c6) (w 0x1c8c19f814d0b6a 0x20c2157c14d0e5e 0xbae01987ed0fba 0x2ddc39583ad02d9)))) (q (q (q (w 0x3145e58167126a 0x115c3ef40c5829a 0xabc01982eb018a 0x31605c81e3015e) (w 0x176c38b839b12f9 0xbae5f884fc855f 0xd0c19f80c5055d 0x2e60f180b9029a)) (q (w 0x31631f812b070d 0x1902157c8c91785 0xd8a179c8930daa 0x1dc12b433787ca) (w 0x151419b88b680ef 0xcde47a858c84af 0xd8a19fcae70395 0x72a1c0c54514c2))) (q (q (w 0xcfc0dc43bd94c2 0x48c3d241b987f2 0xf9622987b30836 0x33429d8263062d) (w 0x275c27040cd8a8a 0x1eb42958527115a 0x197c6eb8427019a 0x17d42fb83f71326)) (q (w 0xeb404581710d9e 0xcc3d083e51796 0x1a0c30140cd8f56 0x264c289852703a6) (w 0xc5e0b886cf0bea 0x7a46c480f713e1 0x2f2c3aa85210c02 0x2b4c29187b087f3))))) (q (q (q (q (w 0x1eb43d280690446 0xc5c040808707f2 0xeb406687af09f6 0x1eac3d083e51796) (w 0x3412040c0330f66 0x114c1de40cd877a 0x1a411184ba862f 0x19dc06683171b16)) (q (w 0x33622981710be2 0x34041c080a50769 0xcc22980cd0116 0xcf41c340cd82ce) (w 0xf046c543bd9092 0xef413186371a0a 0x5c42f8863f0cee 0x88c03443bd9796))) (q (q (w 0x98c1da832311b2 0x22c3f68d010c6e 0x59c01980cd077a 0x2bc0f180b90102) (w 0x1fb4091841a819b 0x4543ee8973076a 0x456019816708a6 0xdfa091c9731061)) (q (w 0x4545e581230fba 0x48e0b885f10cee 0xcc09189730fd1 0x17c449d80c48247) (w 0x18cc1a340c58bee 0xa7c1ac8217189e 0x3dc0818621037e 0xc3418880c502de)))) (q (q (q (w 0xed407182230ebe 0x1f943f0876104de 0x48c04587ed0fd2 0xcc16e81151796) (w 0x33404085b502ce 0x2060f180b9015e 0x17e4062c1630e5d 0xc5c5e580ff066e)) (q (w 0x20740f180b902e2 0x1e6c68287b30efe 0x1e32066c08b0102 0x1cb408387930462) (w 0x2f2c2fa866d0822 0x78c2f8863f0482 0x3fc1184115815e 0x4546998d0d1b16))) (q (q (w 0x19b431f82411796 0x78c05785f50be2 0x114c2048380822b 0x34340f380aa8247) (w 0x22c0b840ab898e 0x20405c80cd022a 0x133412b89ac819b 0x58e68287ed022b)) (q (w 0x27aa08ac115073d 0x746868293060a 0x58c1208bcb022a 0x41a08ac0af03c6) (w 0x3a435a8bcb0d62 0x5bc0b880750156 0x33408a863f0be2 0x20405c81e3015e)))))) (q (q (q (q (q (w 0x20c4138880a8157 0x1d941d38710819b 0x17ec0b780e901de 0x20c44058bc30d02) (w 0x1e945e187ae822b 0x19dc35a80e9066e 0x106a0b1c0b5060a 0x58c2f8816f01d2)) (q (w 0x45622980b5022a 0x1044055838b1015 0x2e40b785f10cee 0x8c40de882282c7) (w 0x17e419b42178912 0x58c10b87a50f1a 0x17d42f8866d0cee 0x4545e5810702de))) (q (q (w 0x20405c80af0822 0x31208ac0ab03c6 0x3592062c77f103a 0x314405416380ea) (w 0x1fb403e8bcb140a 0x1c02062c7b30f36 0x3a40778765074e 0x1f418287a1066e)) (q (w 0x41c19b4241816a 0x78c3c487a10a7a 0xe241638274853f 0x1ebc3028c15030e) (w 0x1e9c3aa87830476 0x17c431f85f510ba 0xc8e1e0878c84eb 0xd1e0b785f10cee)))) (q (q (q (w 0x9d41a38305066d 0x14840f180af02de 0xf2c2ea86da84eb 0x17ec0b8807500ee) (w 0x1e341e086810c8e 0x3dc3c1878f0ea2 0xa7c13a80fd01fe 0x45406282411796)) (q (w 0x2ac0f180810172 0xc144f58bca80ef 0x7468681e70526 0x20403b84c71a0a) (w 0x1de0f180af0172 0x72c2668a370259 0x2061ff807d0a8a 0x2ae1d3898f0395))) (q (q (w 0x2e60b781471281 0x3163ce814d0e35 0xc5c0b881891795 0x1edc06287c90116) (w 0x1dc3dd81e300ee 0x114c5c28270822b 0x1edc3e281e302ce 0xe344f6412d80ee)) (q (w 0x4b45e541898912 0x45406080c50312 0x1e743ac81e30f6e 0x1eec05787c10f92) (w 0xd430f40af80ee 0x1dc0f180af018b 0x281a03bc077016e 0x2be20e83a9143e))))) (q (q (q (q (w 0x1a9435380071635 0x100c03b40078912 0x4562ea83ca80ef 0x30c2096c55f116d) (w 0x93c200820f1506 0xca20c4c55f0a0e 0xe220f1c8f906da 0x4a43d0420f84f2)) (q (w 0x83e180820e8253 0x1c02043c08701f5 0x1ac03b40fb8886 0x300c12186368483) (w 0xff4707424392ea 0x310a13ac4530b02 0xff4706427987ee 0x62214fc4530b02))) (q (q (w 0x4b6283812d0986 0x11f20c4c54b1619 0xcde1d383178176 0x3bc5e585b30df6) (w 0x359a1a3c0e901fe 0x5c0948431081a 0x30142f88677097a 0xc5435b83470b66)) (q (w 0x362a1a3c39b062b 0xd0417443598016 0xd6426284e904c2 0xa240c8438d8b6a) (w 0x13143d78431071e 0x114c0f38271027e 0x10d45e5428986e6 0x19dc1c687a50512)))) (q (q (q (w 0x17dc2f888d30c2e 0xc54602808b0bea 0x7943094289868e 0x12c14580ce871b) (w 0x112c17d817f034e 0x27b44df8d610866 0x122452d81d516ee 0x79c5e583d10396)) (q (w 0x1f7c68084c502a6 0xc541a382890fda 0x33e035816706e6 0x34320bfc3730bba) (w 0x33c0bf87890222 0x276c3cb411186e6 0x24040888d0d02a6 0x5fc05a87890f1a))) (q (q (w 0x33e0358373019e 0x130a088c1bb0369 0x378c0888b59032a 0x2f2c34b844f0026) (w 0x44606780e901fe 0x2e20bfc6cb019d 0xffc1e080b990ee 0x1adc6c180170d7a)) (q (w 0x33c088817f1796 0x4461b985dd00d6 0x33c1b980a71a19 0x321436d417f8222) (w 0x2e2da800a836b 0xa262da80a706b1 0x1b72145c111019e 0x2ad403a80790bc2)))))))) (q (q (q (q (q (q (q (w 0x2f2c067828b089a 0x2c6c5417f82fe 0xdcc0f384c50017 0x1a02145c17f0222) (w 0x120425d84d716c6 0x114c4f080e90d2e 0xc5414587a4862b 0x1ac08880cf02fe)) (q (w 0xf0424480b8819f 0x2f2422240b987fe 0x18c06741118a12 0x4de09b880480c7) (w 0x18a20bfc0630511 0x3fc0b48343068a 0x17b2144c04915f6 0x5d63cc81750682))) (q (q (w 0x5d40458cfd0769 0x72c52d81d50512 0x2bec11e80ff02ce 0x13140bf80cf0092) (w 0x18e1b980630016 0x82088c4c50221 0xc4a010c0cf00c6 0x1f92031c26b04ce)) (q (w 0x5fe09c80cf9786 0x82a031c063111d 0x19dc0bf41b38366 0x5cc6da85f11046) (w 0x5fc04588b882ff 0x85a0bfc5210b06 0x209c3f2866d0cee 0x2ad46da85f50be2)))) (q (q (q (w 0xba427d86908417 0x1f9461387ed0366 0x82c045808507ae 0x2e4228420b82ce) (w 0x1ac0bf8bcb0416 0xe6c1a1814d028e 0x16cc0a8814f068a 0x187c1da414d8a42)) (q (w 0x200c6da814f80ea 0xd0c1a2839b029a 0xe6a0a6c5b302ce 0x2f0c61341518b66) (w 0x1f84031417f9b42 0x1fc1eb83410fca 0x5d4174808b010a 0x234c0b3817f00c7))) (q (q (w 0x19dc2fb86170bea 0x16cc03e816f0be2 0x30cc10b8c2682ff 0x19b4469816700c6) (w 0x19dc2fb86170bea 0x5d2031c16f0be2 0x209c61984e702c6 0x18c32980b90982)) (q (w 0x264c035817f1796 0x6ca031c16f0bea 0x138c042807f0532 0x2d94427817505d2) (w 0x18c2d98803100e 0x5bc2fa88d31326 0x14841b9814d02a2 0x18e03580210016))))) (q (q (q (q (w 0x19dc42285d5015d 0x2be00983ff0782 0x2bc3c4810713b5 0x2f2c4808d4d0db6) (w 0x1e5c3cd80b509f6 0x1ac03187930f1a 0x2c01083730b66 0x59c6da893480c7)) (q (w 0x12457d80ff0042 0x18c0b48373047a 0x1c9a083c3450686 0x187c38f414d8042) (w 0x76c0ba80750116 0x2bec07f8185029a 0x41c1b9823d0092 0x5d20a6c00b00c6))) (q (q (w 0x41c0a68b65029e 0x12457d823d01fe 0x59c1b9800b00c6 0x112c13d40638042) (w 0x41e30f898500ea 0x2960b380a50e89 0x30420a6c1470271 0xa1413f8d030ad2)) (q (w 0x53e2a282430c6e 0x18e031800b0b66 0xba417382b9018d 0x14602881db010a) (w 0x72c0d3804b1631 0x186c1d384551692 0x194c3d0812904e2 0x13ec3d284c9005a)))) (q (q (q (w 0x76c03587b30f5e 0x2f2c07480210f56 0x1e0c07786fb01fe 0x1bea0a8c06306e6) (w 0x3fc5e580ef0156 0x3a41b980630f06 0x342404f84de8157 0x54405587a10252)) (q (w 0x59c07480ff1796 0x1ebc03587b30f4a 0x1eac1b9878303b6 0x194a04fc02100c6) (w 0x51c1e740ab8992 0x2f2c27181390d2a 0x4a632980b90982 0x18bc0b7805102e5))) (q (q (w 0x2ac09441398bf6 0x76c03587b30f4a 0x31043d041298f56 0x13ec3d2809f0252) (w 0x1e0c03587b30f5e 0x8403187ab06e6 0x4e43408434813f 0x5c0f38bcb01fe)) (q (w 0x843d5809f098e 0x1ac1b980630f06 0x18c3d281670826 0x2f2c0a680a4813f) (w 0x1e941b9878301fe 0x29601080ab00c6 0x109c173859b097d 0x98c2fa856511a6)))))) (q (q (q (q (q (w 0x1b7403c8c6f02e6 0x4e427c86811272 0x2ac0ed80a50252 0xdcc3c180210f56) (w 0x18c03587b30f4a 0x1ac0e240a5813e 0x2f2c37d81450253 0x8407480ff01de)) (q (w 0x18c04f83730f06 0x88400282a0828b 0x234c305861d05d2 0xbfc18385f50b96) (w 0x23b46028895046a 0x4a40ed8d0918b6 0x59c05287a1028a 0x843d587550f4e))) (q (q (w 0x1ac3d983730f06 0x104c290809f00c6 0x1603187a502ce 0x11bc27e8ad502e5) (w 0x4e43398681089a 0x36243d987a50f56 0x79c5e580ff00d6 0x8400284c7002e)) (q (w 0x27e1b980630f06 0x1e8411881390ce5 0x1ecc3d287ab013e 0x79c5e580ff00d6) (w 0x8400284c7002e 0x104c1b980630f06 0x160b380630f4a 0x7d422c84c91549)))) (q (q (q (w 0x4c1ff89850c3e 0x13ec6a686d88043 0x2f2c3a580af0912 0x286403e87470102) (w 0x14683874f0d76 0x141ba874100d6 0x151451b89ac80c7 0x1aea04fc4cd0396)) (q (w 0x462052c00506ea 0x1a7c0f3411988aa 0x122416741299786 0x5160948bcb183e) (w 0x53635a810f1a49 0x1cdc39884fb0289 0x28643a383730e7a 0x5160028d8f0e96))) (q (q (w 0x76c0a2806b0e9d 0x1d040028a190e8e 0x341c1ba814f000a 0x18c00280a506ea) (w 0x2960028b1480c7 0x292031c37300c6 0x1435d40a586e6 0x53e1d682ce828b)) (q (w 0x25720a8c2b30ab5 0x13ec386416389f6 0x6ec543416781ae 0x5be0248afa82d3) (w 0x17c06881951799 0xfc4010815f0396 0x1bd427188450d4a 0x76c329895d0982))))) (q (q (q (q (w 0x1d2c27d816f0026 0x143a087470e9e 0x102c1cb402180c6 0x8fc0ed8bf710fe) (w 0x363c00389ef0ab2 0x1cc4010873d183e 0x5bc24485210e86 0x1d1c3a7874b09f6)) (q (w 0x18c0028741028a 0x8400a80628043 0x1439b800b00d6 0x1aec50c400b86ea) (w 0x1468380050016 0x12e2002c0a506ea 0x13ec2d186c11192 0x561e0801e8017))) (q (q (w 0x249a010c0050da1 0x14676405f8752 0x1ebc1ce87a080c7 0x18c18280050f4a) (w 0x9146c180ab0b66 0x2bc00f40a58992 0xbcc3ce40ab80fa 0x13ec00282dd0476)) (q (w 0x1562057c1db0f66 0xea449d8423084e 0x33844a9887f0d7e 0x1240b781a30f46) (w 0x13ec0ed826f015e 0x1ebc3d9879d0476 0x1dc16e87a50f56 0x34620880a5000a)))) (q (q (q (w 0x31605280050189 0x1914464807d0029 0x51618282dd1126 0x4c35180990c3d) (w 0x8405281450072 0xe9444c4099818a 0x2d94427826f138a 0xc1416e8099100e)) (q (w 0x359443f4099818a 0x65c27d81db012a 0x36ac18280050666 0x1a5204ac16f0912) (w 0x1c8c271835b0412 0x213c13786530982 0x254401880716ca 0x8416e83050132))) (q (q (w 0x244204ac0c501a2 0x139c1ad83a91af6 0x194c34a84c10e5e 0x8cc418826f0ffa) (w 0x31404a88271866 0x25616e800501a2 0x4a43dc8489029d 0x3043db84fb03b6)) (q (w 0x1d643e087bb0f8a 0x26616e80050f3a 0x2bc44783411475 0x18fc436826f03b6) (w 0x232406780c59126 0x25405288930c8a 0x26ec08f841a819f 0x34601c86a30f5e))))))) (q (q (q (q (q (q (w 0x208c0b388eb0455 0x1040d280b2823f 0x109c2198091023e 0x7c1d6814f10fe) (w 0xc14351822301a2 0x208c01c87770f5e 0x1063f482dd1b42 0x160c44b8255003d)) (q (w 0x1ebc0208157080a 0xc140108005019e 0xb7404a80a50132 0x200c06288068083) (w 0x29404c83050082 0x7a432b4041812a 0x18bc3308a4707b2 0x22434a86930816))) (q (q (w 0x2e0c011892700aa 0x1edc44084fb03b6 0x1f043dd87c50182 0x8e002879d0eb2) (w 0x364c02ac33b114d 0xeb4323862f0f42 0x76c670887f0d86 0x246244830509f6)) (q (w 0x36aa04cc0050665 0x5bc01180990122 0x148404a80410092 0x121424680648123) (w 0x3e408080830816 0xa442728bf710fe 0x1f7c427826f075a 0x1ffc401880716ca)))) (q (q (q (w 0x8c18280910ed2 0xb74020804902de 0x3b2011c0950a42 0x209c3f687b30ffa) (w 0x143e4883104de 0x254011880b0466 0xa0c27e4023800a 0x157c1c040418912)) (q (w 0xf02032c12308a6 0x2b6c34980919192 0x2043db8065003e 0x143e087c90f76) (w 0x90c26080a505ba 0x29404040958046 0x29403240b38046 0x2b6c3ef40cf8046))) (q (q (w 0x33c00f80411006 0x191442288c90166 0xb7439683050c7e 0x8c12184c10a8a) (w 0x1a5456d40cf812a 0x194131801f0ffa 0x209c04087ed0c6e 0xb7404a80cf0f66)) (q (w 0x8c12184c1014a 0x13bc1f9803c812b 0x22dc12b836303d6 0x18dc2af828702f6) (w 0x8c436f80e9006a 0x1a4c33086711606 0x1eec04087b715b6 0xb7400287c10f92))))) (q (q (q (q (w 0x13042a280a50042 0x5bc0be80230486 0xc842d04021812a 0x211432386b90706) (w 0x98c2a98adb0d2a 0x26431b830502de 0x13040b780050912 0x1541c140998486)) (q (w 0x1a5413186470c5e 0x2d943ef8adb0c6e 0x2cc04c87a51006 0x90c26082dd060a) (w 0x8404a816f0046 0x8600280950466 0x13ec44986470ad5 0x15624a8b8e8047))) (q (q (w 0xdf204ac2410e6d 0x1ac0104099800a 0x28140a381068043 0x2ce24180e4814b) (w 0x7c067c8cb0081 0x33e067872c81a3 0xffc25f8d41003d 0x338c3d082730782)) (q (w 0x191446487b30f4a 0x1e7411d87af1126 0x16cc002802105ba 0x3b6002824a81cb) (w 0xec2072c5b301ca 0xf0c32288c9081a 0x3443d980210e5a 0x8ec3d285450e5a)))) (q (q (q (w 0x16cc00282dd0f66 0x3b2031c06301ca 0x2cba031c0630b66 0x87c69086fb08e6) (w 0x1ad406980e9021e 0x140988a1905ba 0x1ecc0108063098a 0x21ec07081c081a3)) (q (w 0xec356855b167e 0x1e8427c8589084e 0x78467085a1097e 0x7c6c4885d1192) (w 0x224c06886410c8a 0x1e7411d87af0f4a 0xb7400281311432 0x8403184c50486))) (q (q (w 0x1ad406981ec81a3 0x328a069c4c50146 0x72c2ad8a5b0526 0x21c434085890c5e) (w 0x29c3db80c1037a 0x122426282430f8a 0x2864069801f0f76 0x8403180050262)) (q (w 0x18c05340e185ba 0xf9c59e40e58042 0x2cf2076c143008e 0x3a4085846f0752) (w 0x69465b877481f3 0x296c0ea80f901da 0x19dc47c866b0396 0x3943db81bd0d02)))))) (q (q (q (q (q (w 0x122407082fb16be 0x131412187c50f76 0x286406983d1003e 0xb7401080050262) (w 0xd0430840e180c6 0x3961378a3b0676 0x156a048c0910c59 0x229c149833b011e)) (q (w 0x3944038d810122 0x90c0e58a5b03aa 0x2864069801f098a 0x8403180050262) (w 0x38418280d105ba 0x1ecc27480e4811f 0x18c26282431062 0x34600287c90042))) (q (q (w 0xb7c1ec822d04bd 0x296c43688e103aa 0x29c29e81cb051a 0x20c4405826f01a2) (w 0x1ecc3e4877f103a 0x34c00f84dd011e 0x90c00281311432 0xb740108063098a)) (q (w 0x1ebc0f087a0811f 0xb8c16585a081a3 0x1a0433c862f10ba 0xbec07c80ec81a7) (w 0x64c33b80d30cd6 0x72c52d81d50972 0x4c450c80a70182 0xf44262824302fa)))) (q (q (q (w 0x122403182dd0042 0x23c0b780050f76 0x1ccc101803a81a7 0x1f2201dc4c5031a) (w 0x184a069c00501a6 0x50c16a89430402 0x2cf41d0862c81c3 0x41408582e7043e)) (q (w 0x28640ea80e101d2 0x23c0be80050262 0x18c26282430076 0x542070c2dd0042) (w 0x7240a181050436 0x28640708bff00da 0x23c0be80050262 0x18c26282430076))) (q (q (w 0xc140c982dd0042 0x8404783d1000a 0x1411980d300c6 0x110c62a4021811e) (w 0x18e06485ac8077 0x1ac010406d8886 0x23e00280948043 0xf6a007c00f08b5)) (q (w 0x7544b140958a82 0x386010839281a7 0x396414826f04a1 0x6a400986790299) (w 0x38435a80e919e6 0x1ac0108d05003a 0x2cfc108807a81db 0x26a42138d6f0dba))))) (q (q (q (q (w 0x3a427e80f301a2 0x6a4464801f1b12 0x1eac320864501da 0x8ec05787371126) (w 0x8416e80770f66 0x1e94002879d0f5e 0x338c62740af81c2 0x183c2a08cb881a3)) (q (w 0x2ba068c0d106aa 0x2be002824b00d6 0x34cc18281370189 0x2dc6828d310b6a) (w 0x1407080af0042 0x1ec0aa8ac0818b 0x26a46b78427071e 0x4c07480f309fa))) (q (q (w 0x191468081a91192 0x43407281e10c82 0xc1409b80ed003e 0x362c69885b51a0e) (w 0x1dc06280b71a0a 0x2bc01082dd000a 0x34439e407b81c2 0x2be39c87410e96)) (q (w 0x2da03dc06b00f5 0x341a05bc0050042 0x31600280770042 0x76c00f8091114d) (w 0xb742638d3303ce 0xa4c1c98d8b016e 0x2da048c021003a 0x254c2f040e184aa)))) (q (q (q (w 0x3962088021071e 0x7c072876d118d 0x1403b807b051e 0x24400e8d8b016e) (w 0x39616e80210726 0x3a4087819b1add 0x841c980c50d6a 0x1ee0c8807a818b)) (q (w 0xe2432288c90869 0x1ee05b807b04c6 0x1ec1c78199118d 0x2dc18280e50f42) (w 0x31416e801f026a 0xd6c0108d8b0122 0x4d4062801f01c2 0x2dc01082dd1b16))) (q (q (w 0x92203dc0211a0a 0x223a010c07b0042 0x9d203dc21904ca 0xa040e540918dd6) (w 0xbec3878c4703aa 0x24400f85070c6a 0x1ac010409185ba 0x1b6a05bc5dd0043)) (q (w 0x1e3405589011a9a 0x2d43cd84fb047a 0x1e5c3c980b70042 0x3432055c0330042) (w 0xcc05580c58042 0x8401987348157 0x202019c00500ee 0x2ac0108d0d0bba))))))))) (q (q (q (q (q (q (q (q (w 0x29a055c03306f6 0xcc1bd80ab016e 0x1ac019837b018a 0x29bc17a809a8067) (w 0x29e00983ff0396 0x175a055c41108ed 0x23a062c021000a 0x34c20b408f8b66)) (q (w 0x90439c40d384be 0x88c56840e1800a 0x10bc3a780e309f6 0x1d1c3a580330e7a) (w 0x1d0450c826f015e 0x26407082410e96 0x23e0198005011e 0x23c68380050481))) (q (q (w 0x2661bd80b6811f 0x8405a40b7811e 0x38605b808f06f6 0x1e4c0a780d11201) (w 0x1e0c3a8878917e2 0xcc01080050f0a 0xdec0708bcb016e 0x3443c440e3811e)) (q (w 0x23a072c0330042 0xdec04740c5818a 0x75419e878081db 0x21b43238733189e) (w 0x228c34084f91a1a 0x24043cd81bd01e2 0x843c1878917e2 0x3840718033016e)))) (q (q (q (w 0x38607680c504de 0x38406280b701c9 0x8406e808f06f6 0x840478b61011e) (w 0x1aec50c8d06811f 0x15640c18006816f 0x5bc3a08d8f04de 0x1cf439c8731011e)) (q (w 0x1d3c3a384fb0066 0x2862003c00500ee 0x341c04780050306 0xdec003800500ee) (w 0x49c010808f047a 0x23c11e800500ee 0x21f43a040078042 0x1ac0034033988a))) (q (q (w 0x23e27c82da800f 0x1d0403482231385 0x1aec683863704c6 0x8439a874f000e) (w 0x1cdc39c871306b6 0x2da034c00500ee 0x1ac034800500ee 0x1c3c0e8824e80d3)) (q (w 0x1a203bc507007e 0xdec03440998132 0x18dc13189c280d3 0x1c05a89011a1a) (w 0x1e1438b835b0f1a 0x2640108783000a 0xce4002c06b00d2 0x861b88004800f))))) (q (q (q (q (w 0x12034c2a70009 0x894002406b86ce 0x2de11480048133 0x12062c5770009) (w 0x56c00240dd82ba 0x38e1a9800481c3 0x12072c0070441 0xde400240ed86ee)) (q (w 0x3e61a7800481e7 0x12080c3510009 0xd2c00241058692 0x43615880048217) (w 0x1812087c3690009 0x164c002411f800e 0x49e2db80048247 0x12094c5d30009))) (q (q (w 0x2884002413197a2 0x14e0038052826b 0x1209bc6490009 0x1c31d41438d0e) (w 0x31e00380c6828b 0x120a6c2f90009 0x312c002413b8276 0x54670d8004829f)) (q (w 0x120aac00708c5 0x7c400241578856 0x576243800482b7 0x9da0afc4a50009) (w 0xbc0024167800e 0x5be4bc8004805f 0x120bac007033d 0x4cc002417b858a)))) (q (q (q (w 0x160c080048267 0x4e2028c00700a1 0x12240054007800e 0x1d1c3a78d8f045e) (w 0x134c3f6400b8e96 0x2404244874f104e 0x14f209cc01f033a 0x18bc6238175010e)) (q (w 0x12bc379417581fe 0x5fe123879682fb 0x20c2043c087039d 0x6063cb87c5030e) (w 0xe120c1c6690f19 0x3a44e5418591ce 0x6361828394830f 0xab20c9c4590e05))) (q (q (w 0x7c5ec829b1282 0x14740db419782de 0x4e40c1419988b6 0x67600f88d30cda) (w 0x4bc16c8cb90789 0x6dc0cc807116be 0x4be05b821502de 0x5be39c8d290f09)) (q (w 0x5bc1378b051125 0x2a44d682fb0752 0x187c0ca85d500ea 0x2e14440816e8153) (w 0x19b409c416f803e 0x24fc12e884f0c2a 0x240c09c419f84de 0x5bc0cf83b50716)))))) (q (q (q (q (q (w 0x35406d81970152 0x112c097801f08b6 0x150429984b5065a 0x42c10a86310396) (w 0xdbc38640a98042 0x72c2998199100e 0x1e5c01c88310c62 0x2dc08580a90e96)) (q (w 0x2e6c00740a9802e 0x3e30f80450136 0x3c2198b710591 0x318426486310a66) (w 0x8408580b70152 0x1f1415d831c801f 0x3c3a58da10dda 0x3e00b80a90042))) (q (q (w 0x1e0412e888f08d5 0x2924493409b84de 0x1bf400f8993074e 0x3a407780ff0c2a) (w 0x2e140ed88951982 0x1ce43e087c90f0a 0x22c1ea80cc8153 0xd5429e830501c6)) (q (w 0x21b431f8c4f1126 0x3362648b470136 0x382c4ac86af0255 0x1e6c3c48bf50732) (w 0x3343a8878f0f26 0x9bc2648b470a42 0x14b40ed836a819b 0x3343a387350e9e)))) (q (q (q (w 0x845a380a904de 0x602066c4c9001e 0x1443683550c7e 0x368401c83d704c2) (w 0x3c0108b47019a 0x10bc26f40cd8992 0xe9c23e87bb0752 0x23b437e801f01d2)) (q (w 0x1e140ed8da7044e 0x15c36640d589f6 0x344c5c7405b80b6 0xf8c1d381190a7e) (w 0x38c1d4816f021e 0x10bc22583d509be 0x3545af87bb04e2 0x1e145c287b703b6))) (q (q (w 0x2d1c39c87c10f92 0x36e264800f0042 0x309c0ed8ce31005 0x4be1828893138a) (w 0x7c07183d50835 0x244407480ff06aa 0x30cc3f68c5b0303 0x9bc2648b47025e)) (q (w 0x14f466787de832f 0xb412c808b003e 0x3c0108b47032e 0x36c13780cd0992) (w 0x15645f8878c832f 0xca427d86af0333 0x1e3c3c9879b17ea 0x13240078b47032e))))) (q (q (q (q (w 0x36c13780cd035e 0x14b40ed8022819b 0x3343a387350e9e 0x344a011c02101b6) (w 0x5ec00f853f04b6 0x2c4002818d0e1a 0x20c43e287e907ae 0x1d2c3cb8da10072)) (q (w 0x842648b470046 0x8469d8017001e 0x1405e82aa801f 0x8dc5a780528047) (w 0x3bc24886fc80a7 0x187c03a88950396 0x125205ec0170582 0x1bf4066c01f0a36))) (q (q (w 0x2e1444a80ef01fe 0x85404c8b8f017a 0x76c39c8017001e 0x2f601087850f82) (w 0x72c0878491171d 0x110c1698479000a 0x3bc07f86fd003e 0x15206dc78501d2)) (q (w 0x15d4071816f021e 0xbec46982e90526 0x36c60288ed0bea 0x76c05e8b470f6e) (w 0x132439c87c10f0a 0x15600b800f0042 0x187c17684a30e01 0x7c55a80750116)))) (q (q (q (w 0x224c0e582fb092a 0x186443685d90c7e 0x9bc0ed888f082a 0x72c2488708817b) (w 0xb0430f80750632 0x52c04340db802e 0x22b417e83610292 0x382c39385d912b2)) (q (w 0x26c3f286190116 0x2f43b7880d01b6 0x85404c84d503de 0x9bc00b800f0042) (w 0x604497408780aa 0x22c07d82ec817b 0x2f61378415017a 0x9bc70582e106b9))) (q (q (w 0x31cc34240db8116 0x7c16981cb0a3a 0x2d9207dc0170992 0x17c4461823706ae) (w 0x36c07d8ab501fe 0xc640f187090d5e 0x309c0ed808b101a 0x21c5a380bd035a)) (q (w 0x3c2cc80210992 0x21e02a826f002e 0xffc29b85b91361 0x3f40ff40bd802e) (w 0xd8424a81bf003e 0xbec15f814b0186 0x2564456835d0e2e 0x2f43c48bf51c16))))))) (q (q (q (q (q (q (w 0x85404c8b0d03de 0x9bc00b800f0992 0x1f643c7875100aa 0x53c58640bd810e) (w 0x72c2d6851701b7 0x2d1c3c48e0b05f6 0x105c5d38c4281f7 0x9c23e86590752)) (q (w 0x5ac31f80e900ae 0xbec13788931252 0x15e3a8801f092a 0x36c02b8d950f19) (w 0x2fd41cc866301f6 0x1f6405e8b470f12 0x21c3a8878f0f26 0x5c2d8800f0992))) (q (q (w 0xca043c05504de 0x261425a873d07ee 0x1bd424a8491003e 0x224c51481cb05f6) (w 0x186443686610c7e 0x85404c888f1716 0x1541378017001e 0xce04387350e8e)) (q (w 0x110c29c85b90b55 0x271417d83030dea 0x2f0c3a040bd8e6a 0x9bc44786191192) (w 0x15cc422896681b7 0x76c4498a3b0c7e 0x8e45a7816681f7 0xd5447c802282cf)))) (q (q (q (w 0x59c19782d70d5e 0xbf418087411b1e 0x7c60f80db01f6 0x2f401680830112) (w 0x76c0198b470e7a 0x1cc43a187470e6a 0x16c402a826f010e 0x8e00784c9002e)) (q (w 0x322400c83cd08b5 0x332019c2c107fe 0x2c444a870d01fe 0x339c01987e907ae) (w 0x85405b8099036e 0x36843cb874b001e 0x8c01c80210f8a 0x16ec22189b08067))) (q (q (w 0x5ec05885390e1a 0xcc5a380e30fd2 0x3c2648039056a 0x1f146d087970e96) (w 0x3e00b80210046 0x8e14b82fd05c5 0x3e0108d3b001d 0x25d42a2810b0c61)) (q (w 0x11da02ac4c90067 0x15400b40878116 0x109c13188d080ab 0x13546d683f7159e) (w 0x11dc46081cb042a 0x5c0a889750a8a 0x132400b8055010e 0x15401f803280ab))))) (q (q (q (q (w 0x1324007801702a2 0xce27c8496801f 0x155202ac2db0e12 0x16542a085af09f2) (w 0x1d44095879b0262 0x132043c2fb0f1e 0x843e0404d81ea 0xd742e6801e8113)) (q (w 0x1f9451b808b08ea 0x27c10a81cb095a 0x25d42a284251182 0x1abc02a40bd8e8e) (w 0x1f042a081e30632 0x208c40680210262 0x8545a3812e80ab 0x224c31f886d04ba))) (q (q (w 0x209c01087c1060a 0x1f9202ac82300aa 0x33603a808b0c3e 0x1d1c06680bd00a9) (w 0x208c137808880ab 0x15602a82630c6e 0x29841cf8c45003d 0x186443686610c7e)) (q (w 0xfdc256888f0042 0x27c10a81310396 0x5c4ba85451182 0x21b419387388113) (w 0x25d410a888f0042 0x5c0e680891c02 0x11f402f87c88113 0x1f1437e83a718aa)))) (q (q (q (w 0xedc4fd82c880bf 0xd942fc40bd87fe 0x1dfc41880bd19ca 0xbec1828499103a) (w 0x7c0e5805f0712 0x3bc07f89930c7e 0x8430a886d01d2 0x5c0ed825f125e)) (q (w 0x14f422182ec80bf 0x105438087df199e 0x7c01087e90f6e 0x1d4016808b0c3e) (w 0x76c00b84c900be 0x125c2a0808e80bf 0x28a411786f50262 0x1a940108739138a))) (q (q (w 0x76c12f886d0c7e 0x32e43a0408f8e96 0x3ec11781310a82 0x8439e8c1f0e72) (w 0x1d4016861f003e 0x22402f874b011e 0x1324007801700aa 0x22631b801680bf)) (q (w 0x17544d684db003d 0xcc37e408f820e 0x23c3db89a10cfa 0xce09885410f76) (w 0x16a05ec08f0f75 0x1edc05480e5011a 0x17f43068033017a 0x1d643de826b04ce)))))) (q (q (q (q (q (w 0x8463082b70f8a 0x2c401d870c8067 0x76c403808f0fd2 0x17fc03881b680b7) (w 0x2b41fa4071968e 0x13c35183bf007a 0xbbc24f804b05aa 0x2c4476870d01d2)) (q (w 0x7c0e580710fd2 0x146441882bb031a 0x205401c85cb00b6 0x9bc13482650eee) (w 0x7240f582b70066 0x84630805503b6 0x22c30f8b808067 0x224010803300ea))) (q (q (w 0x132400780170b62 0x1a72019c05f04c6 0x98c01980210c6e 0x1672019c01700be) (w 0x13e45f2885d1202 0x9743cd88b70c2a 0x16243e384ad17ea 0x27c10a813104c6)) (q (w 0x151431b8bdd1182 0x772025c06b12ea 0x1c5c061814b06c2 0x854456895906ba) (w 0x1e3202ac78f168e 0x16e09885411406 0x16c3cd84fb0331 0x271202dc7970f12)))) (q (q (q (w 0x16c02a8911010e 0x1e3c15b81e30d5e 0x187c5fa40558f2e 0x1543c2405b80ea) (w 0x1f642d880170042 0x9bc010878480bf 0x12c3cb805b00be 0xcc3c987350fb2)) (q (w 0xcb400784c9002e 0xce13e8470801f 0x2d1a025c4c90ded 0x14e202dc4c90202) (w 0x4bc17e8361012a 0x224c627826f042a 0x208c3e087270136 0x18fc2fb86171276))) (q (q (w 0x9bc2a6405f8be2 0x97c2ba816f08e2 0x6c402f81db0f32 0x132437b802100b6) (w 0x185c2fa866d01fe 0x51c00f8a050bee 0x1341554071801e 0x313c137820f0046)) (q (w 0x2e1461387e10ec2 0x1c4045808507ae 0x17c446986170c7e 0x7c50285f50bee) (w 0x1bdc010805b028e 0x310a011c4c9001e 0xff417684750752 0x3a41d3847a809b))))) (q (q (q (q (w 0xaec0588d610e1a 0xf8c4c540718f8a 0x9bc3e4875b01aa 0x2e0462183a900e2) (w 0x14fc1fb84b3009a 0x76c12f8261042a 0x185c32f836d00be 0x8c01681710bee)) (q (w 0x16c06e80e1028e 0x132400786f70042 0x1e040298c4e8047 0x155a026c26f041e) (w 0x109c2a0888f1122 0x2d1c6448537042a 0x36543a0405387fe 0x16c28e801e80b7))) (q (q (w 0xc0c33086f50396 0x76c12f89c50c32 0x1ce413780530e7a 0x1340b386c880b7) (w 0x186202fc26f0f02 0x1d046c7805f055e 0x307c07d830105fa 0x16c0168083003e)) (q (w 0x1d2c13780530e7a 0x38406e86f70cea 0x1d1c0ed80210e72 0x132401187310e86) (w 0x15a011c521001e 0x1e6c58683f7188a 0x1e24095814f0a7e 0x85431f8b47189e)))) (q (q (q (w 0x5ac2f886630d5e 0x5c419488ad00aa 0x1e3c3a885210992 0x1e5c13787930fb2) (w 0x2fd408a89b680a7 0x843c2805300ea 0x51c01187350096 0xa8c3ac400f801e)) (q (w 0x3c00b4023835e 0x13d42138a26801f 0xb9c27c81d5116e 0x12e18b80e903ae) (w 0x10639f80410e81 0x151439e84250096 0x18fc48a88e10c82 0x380439686451192))) (q (q (w 0x12e010873902ee 0x8439c83c30081 0xf845b740418a8a 0x2324020873d0096) (w 0x3804117872d0c8a 0x1ce40bb8545007e 0x10600780170042 0x13d2025c4810529)) (q (w 0x3a40eb84f90176 0x2324320804b062e 0x8439c88930c8a 0x1d046c784fc80a7) (w 0x2324029873f00ab 0x224c4e2864503aa 0x1043a5822f0e9e 0x1cf400780210e72)))))))) (q (q (q (q (q (w 0x21b448a80d280a7 0x224c210863f09f2 0x1b437a405784de 0x15c02dc2fb0606) (w 0x1cf402987411b1e 0x8439c80410e96 0x2d2c1974053801e 0x190c436893b04ba)) (q (w 0x8ba02fc26f0c7e 0x24f437a82fb00da 0x24c36c805f1452 0xf1c644896b084e) (w 0x1ce402983ff014e 0x1d2c00780170042 0x232402a40538082 0x8bc3a788930c8a))) (q (q (w 0x84016873f0e72 0x15602980410e96 0x16c0108cc30e71 0x1ce439e8055076a) (w 0x1043a5800f0042 0x2b64053404180a6 0x14c03a804100ab 0xc5a020c00f002e)) (q (w 0x185c0e34053884a 0x3a40b9805b8bee 0x24a202fc54500a6 0x16c55a40718e4a) (w 0x16e2a2805f003e 0x17e20280b70a75 0x5c020805b001d 0x16c1f08b7080b7)))) (q (q (q (w 0x16e00b8545001e 0x1c12041c3370e19 0x20c02b842f066e 0x189a041c0e901de) (w 0x21740eb85a107ba 0x17d4137856f052e 0x5cc0d889291396 0xcda041c4dd0106)) (q (w 0x24a4388808581d2 0x20c418826f0632 0x8dc0b383da8107 0x5a41ae88c3009e) (w 0xcdc64d811901d2 0x207419486af074e 0xbf44af826f0efe 0x20c15d83050602))) (q (q (w 0x20e010852109ba 0xc646d780850e01 0x840418b810a7a 0x3c00b804100b6) (w 0x167c24686268107 0x15bc14b88310b42 0x3fc5be89291126 0x17c431f85f510ba)) (q (w 0x10b44054085956a 0x9bc627835d046e 0x21467282bb060a 0x2ad40d885f10c7e) (w 0x1374041801f01fe 0x16c020800f0042 0x3bc19b86fc8107 0x1eea043c02101d2))))) (q (q (q (q (w 0x5cc2f886771786 0x1f143db8041010e 0x3c010808300b6 0x1eec06084fc810f) (w 0x7c55a85f10cee 0x8404187c9010e 0x1f7a041c05b0082 0x190407f80970912)) (q (w 0x14f40168389003e 0x22c5c28b810fda 0x16c02080210106 0x17e2a4805e8107) (w 0x2b7c64d8ce70d46 0x13d2043c03900de 0x4941e480370192 0xff418b8039010e))) (q (q (w 0x1b42168704806f 0x28a41ae82fb046e 0xdc1378893189e 0x5cc0d885f10c7e) (w 0xff4176831701d2 0x10400b802109ba 0x20c007859900b6 0x14258853a806f)) (q (w 0x5ec67380990a92 0xe4221803b15be 0x15d469a8b72800b 0x9bc002870d15e2) (w 0xd5c3824005803e 0x8dc03687010e1a 0xe241c3835d05f6 0x24ec31f80050632)))) (q (q (w 0x17d42fb85f10cda 0x7c07f8ab50362 0x10400b84dd006e 0x3c041859900b6) (w 0x164402f8b8e800b 0xde010806f15be 0xdc37e89a1005d 0xde01083fd062e)) (w 0x7c07f8c41005d 0x143db87c5006e 0x10400780170042 0x2c08300b6))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,15704932439),(2,62266395036628199508541454),(3,130870426294833414276374550),(4,8671010155020405497970),(5,41210936217151953296274312369671954462),(7,1035927980457484320),(8,98967590600839),(9,1695883),(10,12987471698275460718624),(11,1917043),(12,14161666199),(14,1917106),(15,14362787926),(16,193),(17,166042363494435),(18,14429339671),(19,124836680667673517824933919),(20,1121515066619011186),(22,14429347855),(25,7261949482789720653150695157325846),(26,1058451475145834560),(31,1121528809910419486),(32,6715326474797011173406),(34,14564319347),(36,1761313),(37,106393478724646226152914974),(38,435611610307816872533832689575387870806048),(40,767557282543071781576851505167),(41,1085496718316462230),(42,1058472919917904014),(43,571962453256084672179557629966),(45,72845381510081777429307424),(46,968358042658750560),(49,136904701575352),(50,74962293205222907535016050),(52,12148170866),(53,1548469),(54,136904701313177),(56,596758125725784600721032921102),(59,9187564043221750136862),(61,11142315362309909176365),(62,129207046365298),(64,1085496718249287794),(65,74961001694407378485043232),(66,2765619094799762831084305995314958920742854670),(72,93700938584176979836592159),(74,61149295034321960945753504327458455586),(78,132506990280849),(79,16175161551),(80,963870386419859607),(81,1058472920454586482),(82,708172734500528820218369409055),(83,1058472919917904006),(85,136905372819663),(87,616566682714219591016105902110),(89,33853797202363193859080249),(90,118209714733110),(91,15771984011),(92,581894384839842749094849404950),(95,708186330525489717430808944659),(96,8855365002463449587776),(98,98415552807026),(99,4206091864025759563782),(101,8892375605649107108009),(103,40047780603555444514679510182492823584),(104,75259838637619561412173856),(107,11437526317885521584153),(108,299607786041985620508739362830),(110,1269899),(111,136899600736370),(113,103366039781530),(114,1342130966025822218),(117,113647623771502378138214455),(118,183),(120,34155991763778153507987488),(121,159),(124,1466523),(129,1823976542863245327),(130,1548467),(131,581894386057327857961223323679),(132,8486470661086244921458),(134,12013690994),(135,1548461),(136,8892389116447519326322),(139,2687554252392562358713838972070910630933291030),(140,118761685459091),(141,32342455257716895141478406),(142,29319698144463384547164185),(143,27381350506),(144,2373319253934111589753369781477410),(145,13557194866),(147,136904365744242),(148,8338748052324194598966),(150,1121528813869736051),(152,16712040629),(153,131955824672880),(154,15772303499),(155,136903292002418),(156,6937198172229487595752624539574354),(157,15235260584),(159,63472184558449734371762190),(160,8892371093252044406898),(161,15168086130),(162,30225396227354094496661532),(166,128656686112915),(167,15772434605),(169,132506923622514),(170,103669853657478479409840153),(171,1917109),(172,963883580156223566),(173,124259243548786),(174,16375767154),(175,1917075),(176,1585399024256417824),(177,36574175471421784959795225),(178,299615645461887276137289482254),(180,9150666051473898553478),(181,19647110820264355939172366),(182,2454451365810391832186183173267483),(183,4665484109443462419885230689615904),(186,4828500659719883984879414827332607612526264351),(187,16174653495),(188,3800466176182080233497),(190,136904365531250),(191,7626800101776549271042559341690934),(193,767597784842121309665335066655),(194,215421214094086426219935694879),(195,45639015973513976258748430),(196,8892398096707329785910),(197,1400686012351053880),(199,436892599530545169),(200,132506654736529),(201,103915795406962),(202,15772360911),(205,70726624996401047004192790),(206,573076716628213814307845276819197048274975),(208,136904701575282),(212,127247965455200005283831830),(216,30238918754318),(218,69823140860624685496713232),(220,559612374037299512345994805362),(221,124804368777350),(225,97024819964834275916177430),(229,200),(232,1777873),(233,194621209395299),(238,31133529438102815655477258),(239,10847144912192706764806),(240,34155733468823776118898720),(241,130869909614858716278153230),(251,10588822941716185341966),(252,4784070647042639330752900292227786498428289034),(253,534848132199739252945754128520),(254,11437526309087280939033),(265,8523413693780991590568),(270,1020135434616293555064157765657),(279,9150449851754554531870),(280,103367622153040725921095702),(294,968389382498361479),(297,1121528264315601077),(312,63472774930821286742712334),(314,1121528812796493938),(316,1504313881274138655),(333,963870386419859479),(334,7748141471047520354335),(335,1121522765482541170),(338,15089589791726120427526),(340,136903560462450),(342,74962256289190369471234135),(349,9150666030035837517881),(350,5030631862445306798845111413702688),(353,130869909614851019696758801),(358,710640149700285549333606301718),(360,12986944724889504055321),(373,7140002453970639841746503871152160),(374,1121515068297052238),(376,8892371093803075444918),(379,1058472919313989746),(389,1121525514999611506),(391,124259243802738),(394,69823399115004331484774431),(395,127008090284182),(396,2398324453952106733582),(397,136903694557298),(398,292764764655050769),(399,1916979),(401,12987327549549998161952),(402,1020135437826175645975857856537),(404,1072086299564922604850210136078),(405,1121515066552057970),(408,247607654820326871444354056198),(415,114363101986951),(422,10551893424771143295001),(427,4594454426482128090202614164124268826668056608),(430,1771076599854733115406),(447,12987588758330063642656),(454,1040430481513177223),(456,8855477601807365169287),(458,26296202859673312393682958),(460,1072086300081508007804458500127),(465,594280738806936863871806922784),(467,14564384921),(469,3579060206902842753046),(471,71032915262005098922950770),(473,12027736546106405347334),(474,113260301647887),(480,1585333595798167584),(482,5030631862445306618670890688716832),(491,1080977170870697999),(493,61146921975065661993044060364001869858),(495,98968060395688),(502,119310904770702),(503,936857584748593167),(510,16711885015),(512,1085494517749325969),(515,1053957775351300234),(519,1116992773347090489),(525,14430126230),(530,16175161561),(539,1085481323139833991),(540,8892371094353368023154),(545,16711884953),(553,14430134386),(585,136903291977842),(590,15503843527),(597,1117010919181975702),(610,129208120270962),(611,15705358563),(614,16174948559),(630,4464621025926280642585),(633,1085466478256726161),(638,12987052816778589241376),(640,127008090284146),(642,963870386016215063),(647,129206173802666),(655,1062978720179241074),(660,1945621565987807264),(670,9150512907648506642489),(678,8855473096552094556231),(686,134154512908402),(687,16174948497),(694,968389930576674995),(701,136901546942578),(702,134704335839346),(703,124808731189362),(704,16712114290),(705,118211057238130),(707,1058473471284658290),(709,98967926169768),(712,7932964726946336424000),(724,1085496712611577990),(741,14315123789751604543522),(746,14027448465),(748,3514655),(752,127007485730958),(753,136904365719666),(754,118761685311602),(755,3449113),(759,134155586953330),(760,3383583),(761,114363102060679),(764,1116998272918749241),(765,3547423),(767,129207784562827),(771,136903694680178),(772,3186983),(773,3186987),(775,136905036890226),(777,98967590600871),(779,3481903),(785,124256962101362),(791,3547447),(795,16175161520),(815,3481935),(816,3514703),(821,3383639),(822,3449175),(824,3514711),(826,711649014735487006),(839,1121525515335155826),(843,127008090284239),(857,222109201236019),(858,14429634674),(869,127008023109747),(871,23879015370781403396653070),(873,1040445877024571527),(883,132506654990505),(885,136904701567183),(887,9187559539073642471538),(889,136904365981810),(899,1121528813870317737),(903,136904768684146),(914,16175161393),(921,1058473471284396146),(937,819735405792378934),(941,864771402066083904),(943,36574175471422335386845216),(945,927821796849270862),(946,118761685434482),(949,80273610948704),(952,596758433233301074223644999712),(958,8634044613675988369522),(960,1360149214235279398),(1004,119309226369078),(1015,515041091276025262817923924104),(1018,136905372311666),(1063,1117019159009239136),(1068,2941215),(1070,3449209),(1072,36574286196931570010882080),(1078,3383599),(1081,12986944725439260139551),(1087,36573843430029008950460454),(1088,8486466157489234174016),(1097,1441214007528063008),(1098,1549697656571709014030),(1107,11437526296992653131814),(1110,1771076599854733148174),(1121,19647258394216945615552526),(1124,3514721),(1129,3449143),(1135,136905372664015),(1136,3383607),(1137,36574286156372784414244886),(1138,1445722008624758840),(1140,2398324453952576544793),(1142,23878351220444054044270614),(1143,2810143),(1145,2547999),(1147,1292563332980850710),(1152,1117010367546597430),(1172,19647110820264355939139598),(1173,1466517),(1175,1771058585456223633422),(1181,3481969),(1184,61056435924611024069853206),(1186,126456253825191),(1195,9150639008432972570679),(1199,1116976274834137143),(1203,1612345298024710199),(1213,1445686270402904086),(1225,3449191),(1229,968389382498336903),(1236,12987016787981636993041),(1239,1585320400987095065),(1242,36572404367797585294180384),(1243,819734300642762767),(1244,118211594018951),(1253,16926990841650492131688462),(1257,65289410679054060817121415),(1258,29319698144468883111936022),(1261,34155733468823773904101398),(1262,29319698112917294823981070),(1265,7674777888648898789520),(1270,29319698112917294823981078),(1278,114363102478471),(1282,10551929453568162258970),(1292,1058472916629209118),(1297,11437373169657520209951),(1300,11806425149669825052697),(1309,34154552733074675485425696),(1320,176478126538784),(1325,127008761258150),(1336,289712427268365146958739079202),(1350,1121528814138753193),(1358,13097638680886774136866),(1359,6715326495144419672203),(1360,62871559003796005113151628),(1361,1044962122311327951),(1370,10551929453568162258958),(1381,1121528812326559913),(1392,15237406969485557424159),(1406,819717260024864822),(1414,819754099772031030),(1422,7637771781922016583734),(1432,98416425255046),(1434,8486470663288824971398),(1438,1040455772025569414),(1441,1040455773166624934),(1455,1116998272919207993),(1458,126456051793959),(1460,1040450824827379878),(1464,113260302041103),(1465,12617969311018801094687),(1470,26296202859679909463449614),(1474,927847086958313487),(1477,810742502202261534),(1490,1121530461996646552),(1502,65289927304997658451706002),(1511,1121528814205984944),(1516,136353804386393),(1519,1121528812259319953),(1528,8855364996965891448886),(1530,927841589400092687),(1531,13208337187767973437495),(1538,1288072926284996630),(1542,1053967120931905690),(1543,6715326496793754263686),(1551,8486430102296889712670),(1555,1035941176207327271),(1561,1117019163639873575),(1562,1085481323140030609),(1568,4169401053255070638102),(1575,1441214007528095776),(1581,2914801757321091604502),(1582,292764764185214993),(1584,131954281414705),(1588,34154552728568325870919702),(1594,11437274089914821189654),(1597,132505111232685),(1601,114363102445583),(1604,129206576603271),(1605,105563720712225),(1606,1121530463808970936),(1613,1040450275608043655),(1639,240186664156269352916145717279),(1640,1085494517749383337),(1645,13023883245184839188494),(1648,113643491624268673533354039),(1693,12886196257),(1702,4169432588351824986129),(1712,16926990787607296603275286),(1722,8486466127797655748697),(1736,12618009843414642122777),(1742,72543150100227313032167502),(1744,1080990366620844071),(1757,72846340893923491622494343),(1758,4665484102188652763256395961466894),(1759,4178567610929197779327296697794591),(1771,1504246261309030431),(1788,1860035030454681622),(1792,1085462078800461854),(1796,7084369463005371957271)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568399 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x31a431f857515c1 0x110c07f87011452 0xb4176801f0902 0x140458b8507ae) (w 0x104010805b0106 0x1541c88c88800b 0x5c016c0ab014e 0x3a017c005001e)) (q (w 0x1eea01bc0050d96 0xe601080ff0172 0x1f2201dc07500a9 0x1400b80210072) (w 0x10401b801f005e 0xac02281fa8073 0xbec4af80310126 0x137404280a700aa))) (q (q (w 0x8c01c802f000a 0x10455a85f70c2e 0x5c0108037003e 0x3c00b803b001e) (w 0x5c002809f000a 0x24a417d8062800b 0x8dc1ab878c8057 0x3014461835d0be2)) (q (w 0xca4357859909ba 0xbe3c7875104de 0x11f41d48afd1bad 0x198c3ec802f01d2) (w 0x843c2826f0652 0x15a017c78f0ea2 0x141403682fb15fa 0x1f64137802f0056)))) (q (q (q (w 0xae3c480210f0a 0x1e3429d83f7031d 0x2a34098858b0db6 0x1e5c2a28bcf025a) (w 0x5c3c48bf50056 0x3c00287350fb2 0xae0078017005a 0x5a4305804f01c9)) (q (w 0x8dc64d81190b96 0xd740f9840f061a 0x3a462d89291186 0xb61378521062e) (w 0x182c0ef800101c9 0xc3411b85cb0c12 0x24a4461835d03e6 0xbac3c6400198b6))) (q (q (w 0xca4340802d003e 0x1d443ec879704de 0x1e6c01087850f1e 0x1c94000402d8f12) (w 0x3a402940018a42 0x7a000c4dd0002 0xca4340879b0646 0xb4000863704c6)) (q (w 0x1d4439a878917ea 0x5c01087850f1e 0x14015879b001e 0xca434083228003) (w 0x1e3c3a8873504de 0xac3cd80210f0a 0x3c0008697003e 0x1e5a015c0050fb2))))) (q (q (q (q (w 0x400b802b013e 0x5c000803b000a 0xc240c54001801e 0x84a002c1fd091e) (w 0x3e5a18aa3040a 0x5e186835f0709 0x94a015c1e30d01 0x3b4000402d80d6)) (q (w 0xbe47283888003 0xc660288ef0461 0x38a000cd3b0001 0x8400040378a6a) (w 0x30424589d48003 0x1eec44086fd1c12 0x31d4380403988ca 0xeb4019403b984e))) (q (q (w 0x607980008067 0x10142bf850f01c5 0x5740dd80b7026a 0x10600085810616) (w 0x318449482fb1749 0x322c057858116e2 0x3740dd40458002 0x4185804101be)) (q (w 0x12d42bf80e28083 0x16042e0852f0a62 0x1bbc1f487ee809f 0x43c09d832b00e6) (w 0x72c021804f00d6 0x1be2006c00d0002 0x272c6de878d02f2 0x12046ce808b0087)))) (q (q (q (w 0x2e9417d83350636 0x7c14d80af0b02 0x124c14981371916 0x4347829f0002) (w 0x13c257800c809f 0xa6c01c80450082 0x1a3c185829f003e 0x38a006c0011916)) (q (w 0x1a409b8531095e 0xc6c09d83350b82 0xe618585810c0e 0x3b401c84250019) (w 0x64c01b400d8002 0x4d40928b3102b6 0x422985830d6a 0x1ad40ad8124806f))) (q (q (w 0x9c0254041898a 0x179408f80e90076 0x9bc00086b5016a 0x21b4464802311c2) (w 0xaf4449863f0c8a 0x148401b80278146 0x4cc645800d16be 0x114c59a40378002)) (q (w 0xdc0008041181e 0x14840008133004e 0x9e645800d16be 0x17ec0ba8bf502e5) (w 0x7541d4846f0ce6 0x131450c83af167a 0xe5201bc01f0002 0x1d2c1eb87971b42)))))) (q (q (q (q (q (w 0xaf415683c503c2 0x1fb2022cc8b16be 0x17ec35c8c050b46 0xea423786730cd6) (w 0x79439982f709f2 0xdc0a1814f0022 0x2f6402284c51432 0x4013801f0536)) (q (w 0x46645800d16be 0x102013c00100c9 0x9e00080270146 0x1edc37e81790f81) (w 0x1c2020c7390f76 0x40a940458116 0x1d3c0aa8d908097 0x1bd43a08735183e))) (q (q (w 0x1fb42af8770809f 0x13c62e80450dc6 0xa6c5ec804b0082 0x442a28027003e) (w 0x345af80011916 0x25428f400d81da 0x85411b82bf1276 0xd7446185f7035a)) (q (w 0x40458c0518b6 0x1e22008c26f09ba 0x17d2013c7010606 0x1edc3e48c050352) (w 0x1060008a190f0a 0x9bc41881a90f2d 0x22c60289290bea 0x70c44940458002)))) (q (q (q (w 0x1143f487890fda 0x1060008a190082 0x234c18180330e11 0x1e4a019c9930cda) (w 0xcc3c686f902f2 0x2d7a019cc050bea 0x15b41728bbd07fa 0x740ab815f0526)) (q (w 0x234c077800d0097 0x1e1439c834d0bea 0x7a027c6fd0f6e 0x19dc3dd804f135e) (w 0x1e1439c834d0be2 0x13e64586fd0f6e 0x34438283190f19 0x413a813304de))) (q (q (w 0x61c05a40538116 0x2d7c00e86b50526 0x156000808b00a6 0x1fb202bc31f18d1) (w 0x15c3f482750336 0x1f7c380878901de 0x1e5a02ac00100aa 0x2e9202dca231126)) (q (w 0x744668405f8b02 0xcd402d8707040e 0x7c000805f05f6 0x1be410e879a80b7) (w 0x60c0228a2310e6 0x19dc02d8b5f17b2 0x17c414988d30c7e 0x301400181570bea))))) (q (q (q (q (w 0x13cc0c8405b803e 0xc0ab86e30fd2 0x1e240138c5d00ae 0x7c14d805b0e02) (w 0x13c645800d00aa 0x1df40a68a9e80ab 0x23cc025405b8d6a 0x114c255404b980a)) (q (w 0x4006804b01d2 0x2d4645804f00a6 0x51c02d404b8002 0x309c01380ef1ac2) (w 0x402587010f12 0x1540278c8b001a 0xc14980428097 0xa6c00f808b0066))) (q (q (w 0x238403f81f88067 0x56401d83950c5a 0x1c043c48c27004e 0xa6c01987e10ec2) (w 0x3402a804b003e 0x16a013c04f1916 0x34000801d01f2 0x5dc0cd8e008067)) (q (w 0xcc14d80570e96 0x9c37a87410e6a 0x3b40068c8b009e 0xbec02f400d81e6) (w 0xc317829305ca 0x1bf43dd82d10d02 0x1e340128056804f 0x9602480010e0a)))) (q (q (q (w 0x17ca019c00100f9 0x12ac5de812503a2 0x408680ed0afe 0x10e019800c8077) (w 0x122c01a82cd0149 0x1ce437e87850f76 0x34076829b003e 0x65401c40358002)) (q (w 0xe6006800101da 0xee452d838d1679 0x1314311814f0396 0x20c2024c00101da) (w 0x2944449874b0172 0x2f6414d801f055a 0xf7c1e380088097 0x50c2ff814f018a))) (q (q (w 0x2600084c50092 0xd401c8b5f0095 0x10c006800901da 0x1f240ed8162806b) (w 0x1bf43c287c50f82 0x2fc08186b28073 0x1c24236845d1252 0x76c6ba802f0e8e)) (q (w 0x5fc17282e71866 0x19ac42e85e70046 0x19042f8886d11c2 0xa6c13788930c7e) (w 0x8e00f8b5f0072 0x1cd43a080cf0e9d 0x20401a402f8a8a 0xd6000800d0012))))))) (q (q (q (q (q (q (w 0x10e39c83150f75 0x10c4498a510049 0x2d7c34b84810266 0x1bac000800d01da) (w 0x17ba012c035001a 0xd401284c70b02 0x1b0c2d140438002 0x3bc00384fb0936)) (q (w 0x1e143dd87c10f92 0x3b45af87390dfa 0x3a417240498002 0x2d422988e10956) (w 0x224c00e863f0526 0x40768b5f0092 0xd409980250086 0xec00e40258002))) (q (q (w 0xd407686eb001e 0x26e4062400f801a 0x4c229830f0372 0x3c263815b099a) (w 0xd40068001004a 0xc6c5b484a6801f 0x3b402f83350402 0x3c000802d001a)) (q (w 0x66c3e44025806a 0x3b437e87850f76 0x108c44981608077 0x238403a88c90c7e) (w 0xb944e583c70c5a 0x40018293018a 0x13b43cd40438026 0x12637c87970f1a)))) (q (q (q (w 0x10c37a80570e95 0xa6c00f803b0092 0x3c0128b5f006a 0xe8a012c00d01da) (w 0xf424080931282 0x251419a820d0636 0x72c1dd82a9095a 0x1bcc009817d018a)) (q (w 0xa6c00f802d0bc6 0x9401a84c70142 0x3c000800d01da 0x11741638a70805b) (w 0x14132826916e6 0x23a40c2848f02aa 0x20543bb88311b42 0x8c3a587970e1a))) (q (q (w 0x940168b5f0072 0x4076800f003e 0xf7c2138aca800b 0x45c2498137004e) (w 0x3234076801f0f0a 0x400687f50b02 0x1d41d483ec8047 0x1764338817308de)) (q (w 0xcd2012c4810c5a 0x24436d8bdf02ae 0x160464680ed004a 0x3b400f802318ba) (w 0x323417d8481001a 0x237c03b80010b02 0x3b4007829b006a 0x8e00680050002))))) (q (q (q (q (w 0x1425482f10395 0x34076800f0046 0xcd42668aca8047 0x34076812700be) (w 0x131c002800f0002 0xe52012c0350046 0x4740ed83a91906 0x1bf43c287bb0f82)) (q (w 0x36ea013cb5f0e72 0x55c1ef80c50a2a 0xe00081770006 0x1dc461a81570311) (w 0x3174001879b0db6 0x35a001c01301da 0x1d1c3a7832511c2 0x9c00186f50e6a))) (q (q (w 0xa6c00f84cd0396 0x2d7c0118035000a 0x12a45ec800d01da 0xe6458025001e) (w 0xa002c4270369 0x272a001c02101e6 0x16ac20f82fb00ea 0x36149857d095a)) (q (w 0x3e61980b916c9 0x8e00080ed0d1d 0xc3c05181350189 0x9600084c508a6) (w 0x14f424480110f91 0x10401b82bb0bf2 0x4600f80011432 0x1e245f8816d13b9)))) (q (q (q (w 0x1e6c480879717ea 0xea400880ff0f1a 0x184c10281e50b0e 0x53c0a181cb14b6) (w 0x42628a190012 0x72a004c025003e 0x8c00480010222 0x1524307400981da)) (q (w 0xa418d832b0276 0xc2c22180030002 0x1d8a008c0030002 0x3a402e86751882) (w 0x201c137892e8047 0x1d043dd8b65076a 0x24a40458c26804b 0x21644b34027999e))) (q (q (w 0xf5c2a68823156a 0x112c13840298e96 0xb65c287b702de 0x74c11a82fd1539) (w 0x7dc44a8c5b11da 0x205401480ff156a 0xf5c3bb87e91b42 0xa6000874b0f8a)) (q (w 0x8a008c0ed0021 0x4d400187650bca 0x4241d3800108a6 0x2400180010266) (w 0xc146198c5a8047 0xb413780270a7a 0x9600f80ff004a 0xa4012800b0e81)))))) (q (q (q (q (q (w 0x242908023003e 0x59400f400b8022 0x1e4c5fa826f17e2 0x2d43cd87970f12) (w 0x400587850f1a 0x132005c0110012 0x358430b863f05fa 0x20c40a385f70be2)) (q (w 0x2943e4881d0efe 0x3fc29080b9020e 0xb1c03f80c68047 0x28ec6b088e30036) (w 0x213c3b58185072a 0x1eec2fc880b100e 0x4c07f800f0046 0x7c00083ff0246))) (q (q (w 0x12243af400f8066 0x1d043a3874b0e9e 0x27f2011c739045e 0x1d4c27d80f1084e) (w 0x1e6c48087970f26 0x8c00787850f1a 0x4c0918033003e 0x24000800b07fe)) (q (w 0x44c35a400b8022 0x114c08481350b52 0x1f02007c0030002 0x8e3db87c90062) (w 0x338401381210b41 0x209c182848901b2 0x217404581b10756 0x9607f8c050bea)))) (q (q (q (w 0x2fdc47680b308dd 0x10a401281db075a 0x264c09c844b027e 0x22c60285f50cda) (w 0x9a012c01f01fe 0x8c012853d0e4a 0x3c00f80ff0a9e 0x8e00480110016)) (q (w 0x17e45b288ed0fbd 0x3c00f80ff0046 0x8e00480110016 0x8c39c822f005d) (w 0x44005800f003e 0x27436d40238012 0x14a2012c26304da 0x1d442a280250732))) (q (q (w 0x1e343cd87890f1e 0x7c01187350f0a 0x2c0088009001e 0x26076800b013e) (w 0x592005c0511409 0x1e4c5fa826f17e2 0x1e343cd87970f12 0x1764005400f8f0a)) (q (w 0x430a861911a6 0xc14619400b81fe 0x8e494892f0023 0x682004cd3b0011) (w 0x9600180010886 0x3638783eb0019 0x3a407f86b5003d 0x149435783da804f))))) (q (q (q (q (w 0xd740f182fd046e 0x9bc07f8b7d1186 0xb64bd83888053 0xbb417d808b16f9) (w 0xa4c00184430af6 0xbe26380010bc6 0x31425183bb0019 0x400180130396)) (q (w 0x17bc013801f005e 0x42c085e30de6 0x360048025098e 0x4f401e8b1d0355) (w 0x274c1dd8047128a 0x72c00c81290946 0x43449587890026 0xc2f186f301a2))) (q (q (w 0x24263878d0f0a 0x1c3a017c7970002 0x40e584a30a22 0x34012802f0006) (w 0x274c17d8a3a801b 0x19d407381cb0946 0x4c149810d0032 0xc05785e30de6)) (q (w 0x2426381270e72 0x1d2c3a381db0002 0x640bb803e8033 0x360068735004a) (w 0x164414e80130f6d 0xc00086b508a6 0x10ec04986de8033 0x3fc50289ed059a)))) (q (q (q (w 0x19dc1d98df8804b 0xf4c15283c10caa 0x12243ac81cb0e36 0x4c3ad801b004a) (w 0x3fc24489db0f6e 0x13740af8019003e 0x663dd87c50f92 0xb406280130a79)) (q (w 0x9bc0748113053a 0x409986b508a6 0xa2012c2930006 0x14f440e877f0116) (w 0x9bc0168957060a 0xbe07f801d0526 0xbc3f482bb0089 0x1bc2017c0ff09ba))) (q (q (w 0x1d403c86d30baa 0xaec40e877f0052 0x10c0b48957060a 0x7c07f802f0026) (w 0xa4c0af84dd004a 0x9c0164025803a 0x9440385f904de 0x64000801d0526)) (q (w 0xbaa00cc009001a 0x9bc3c78bf50056 0x26a400240258f2e 0x17844db400589fa) (w 0x1434081e300ea 0x9bc3c7815f02d2 0x7c01280130f2e 0x24043cd8001016a)))))))) (q (q (q (q (q (q (w 0x1e140048001016a 0x1600c800d0f1a 0x50200cc26f0059 0x13d2012c001020a) (w 0x9e4606402993c6 0x75427a84f10752 0x17dc469865f05d2 0xae1498c050bea)) (q (w 0x36fa017c55f0801 0xac01786e70a7a 0x94013850b003e 0x55c14980f907be) (w 0x5dc0008009003a 0x16f421c85008057 0x422980250aba 0x14006802a804b))) (q (q (w 0x13cc63d8b0c8057 0x13f2019c02f0abe 0x1e2401ac43119b6 0x1424014403797ea) (w 0xdc0e584cd093a 0x55c01986db04da 0x2d400f8795003a 0x1e343c280050002)) (q (w 0x24015800d0f36 0xa647b8c04800b 0xae1498001004e 0x4c2c8899b0eb5) (w 0x1f040ed802b0f6e 0xae00084530006 0xa7429e8c271475 0xa400889ca8067)))) (q (q (q (w 0x16e42b340118116 0x98c27c855f0053 0x272c01688e316e2 0x4429e8c270fda) (w 0xc3c14985ef0b12 0x9c00484c70002 0x17e443040278002 0x4cc019884f1016)) (q (w 0x17bc2c48453004e 0x56c187802b0526 0x2400684c70002 0x9340624027800a) (w 0x114c18780270026 0x1426380030002 0x1c29440278012 0x1eec3e487c1000f))) (q (q (w 0x1f7a015c0ff0002 0x443f287ed000e 0x3fc000801d0526 0x5140a4811a800f) (w 0x1ec3c08a05189e 0x238400585d90c7e 0x8c18082fd0c5a 0x30cc1378a3b05d2)) (q (w 0x209c3bf882d1062 0x7414980ff103a 0x9bc464837e8017 0xc14511802d0c5a) (w 0x7414980ff0016 0xfbc13180228017 0x14541dd84370aca 0x5dc1ef84cd0396))))) (q (q (q (q (w 0x55c062801b0016 0x4c07f8001003a 0x9c00f802b000e 0x1e00680050012) (w 0x7c0ce86790781 0x18fc00b81dc8017 0x1c5c2f8826507f6 0x51c0b8816b0d9e)) (q (w 0x18455040118f1e 0x101c0e584b500ce 0x1b6c00884f3002f 0x112c09f84270862) (w 0x1e543c280030016 0x3dc00783ad17ea 0x1e6c3c687890062 0x7c0028793001a))) (q (q (w 0x55c0008007016a 0x2e004801d0526 0x1064132805903b9 0x17d432e81e302e2) (w 0xeb409c819d0ce6 0xfec1984011803e 0x5a00dc6cf115a 0x1b6c279801b028e)) (q (w 0x112c09f84270862 0x2c186811b0022 0x1e3c3a8800303b2 0x3c5fa87950f0a) (w 0xc407b80fd075a 0x343cd878d0f12 0x2d400f80050f26 0xa4c0ab8001000e)))) (q (q (q (w 0x1592001c009003a 0x1b6c27c84f30abe 0x1e6c3c2831d10fe 0x1e4c3c483ad1202) (w 0x2d400f800d001e 0x55c0008005000e 0x2e0018009003a 0x198427385270831)) (q (w 0x98430a86191326 0x2c188830d0236 0x1e543c2878f0006 0x3f41d68bf50012) (w 0x1e343c4803101ee 0x143c9800d0f36 0x400380b5003e 0x3c4213833e8007))) (q (q (w 0x353436d8b1d09f6 0x1e4c3cd878d09f6 0x3140af80b51202 0x2e0098001003a) (w 0x10dc36d82c30a51 0x31400587970396 0x1d440048005003a 0x1e6c3c687850f1e)) (q (w 0x1c05a801f001a 0xe00180130002 0x1ad43a580e90031 0x1639a8001004a) (w 0x1b645b8826d0069 0x1d2c0bb8b8b005e 0x1e244873d03c2 0x75442e80eb09e9)))))) (q (q (q (w 0x2e4498a3b0c82 0x2e2c284843d0195 0x2c3a581770396 0x1c0098675078e) (w 0xa4c39a8005003e 0x238c27c8028800b 0x17bc20d858901d2 0x157c00a800108a6)) (q (w 0x9b43a588c90db2 0x26d451d862d04c6 0x131c3a381db114e 0x55c0af8293000a) (w 0x243a48735003a 0x1d043a7822f0e72 0x34ec076800d0006 0x2101e6))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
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
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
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
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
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
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2085 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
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
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h23 h55 h59 h61 h95 h97 h109 h110 h112 h126
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u46 := (R u110 Z2329 110)
  have u106 := (R u126 (R u110 (R u109 Z2361 109) 110) 126)
  have u102 := (R u126 (R u110 (R u109 Z2363 109) 110) 126)
  have u78 := (R u126 (R u110 (R u109 Z2365 109) 110) 126)
  have u125 := (R u61 Z3124 61)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568399 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4134 u112 112),(R u1 Z8 1),(R u1 Z8 1)⟩,(R u82 Z998 82),(R u109 Z1893 109),Z3491⟩,⟨Z315,Z1224,Z2223,Z3764⟩,⟨Z532,Z1399,Z2670,Z3928⟩,⟨Z779,Z1617,(R (R Z2959 u123 123) u125 125),Z4014⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4153,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1048,(R (R Z2008 u111 111) u119 119),Z3560⟩,⟨(R Z351 u87 87),Z1260,Z2259,Z3817⟩,⟨Z557,Z1428,Z2700,(R Z3950 u78 78)⟩,⟨Z796,(R u34 Z1723 34),(R (R Z3094 u59 59) u64 64),Z4053⟩⟩,⟨⟨Z172,(R u18 Z1094 18),Z2047,Z3616⟩,⟨(R u1 Z414 1),(R u18 Z1302 18),Z2488,Z3863⟩,⟨Z615,(R u61 Z1465 61),Z2753,(R Z3972 u112 112)⟩,⟨(R u82 Z901 82),Z1782,(R (R u126 (R Z3225 u125 125) 126) u128 128),Z4073⟩⟩,⟨⟨(R u65 Z227 65),(R (R (R u23 Z1155 23) u31 31) u55 55),(R u34 Z2132 34),Z3686⟩,⟨(R u65 Z452 65),Z1349,(R (R Z2615 u55 55) u59 59),Z3904⟩,⟨Z677,Z1514,(R (R Z2907 u119 119) u128 128),Z3993⟩,⟨Z951,(R u98 Z1826 98),Z3403,Z4106⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4138 u112 112),(R u1 Z16 1),(R u1 Z16 1)⟩,(R u82 Z1008 82),(R u34 Z1906 34),Z3498⟩,⟨(R u23 Z319 23),Z1228,Z2229,Z3773⟩,⟨Z542,Z1404,Z2679,Z3934⟩,⟨Z783,(R (R Z1631 u31 31) u64 64),Z2965,Z4038⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4158,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1069,Z2013,Z3575⟩,⟨Z384,Z1271,(R (R Z2272 u106 106) u112 112),Z3829⟩,⟨Z561,Z1433,(R u61 Z2718 61),(R Z3956 u78 78)⟩,⟨(R (R Z826 u78 78) u112 112),Z1746,(R (R Z3119 u123 123) u128 128),Z4058⟩⟩,⟨⟨Z184,(R u82 Z1109 82),(R (R Z2063 u102 102) u112 112),Z3620⟩,⟨(R u1 Z424 1),(R u18 Z1308 18),(R Z2538 u97 97),Z3868⟩,⟨Z619,(R u95 Z1474 95),(R u126 Z2788 126),Z3976⟩,⟨(R u82 Z907 82),Z1792,Z3321,Z4077⟩⟩,⟨⟨(R u65 Z237 65),(R u23 Z1187 23),Z2179,Z3706⟩,⟨Z512,(R (R Z1367 u31 31) u59 59),Z2623,Z3912⟩,⟨Z726,(R u126 Z1535 126),Z2912,(R Z3999 u112 112)⟩,⟨(R Z964 u87 87),(R u98 Z1836 98),Z3437,Z4110⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4143,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1012 82),Z1958,Z3536⟩,⟨Z331,(R Z1233 u87 87),Z2235,Z3789⟩,⟨Z546,Z1412,Z2690,Z3938⟩,⟨Z787,(R u95 Z1640 95),Z2995,Z4043⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4163,(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z1075 u87 87),Z2020,Z3582⟩,⟨Z400,Z1280,(R u110 (R u109 Z2311 109) 110),Z3847⟩,⟨Z572,Z1439,Z2733,Z3961⟩,⟨(R u18 (R u1 Z838 1) 18),Z1768,(R u63 (R u61 Z3135 61) 63),Z4062⟩⟩,⟨⟨(R u1 Z205 1),(R u82 Z1119 82),(R Z2089 u45 45),Z3644⟩,⟨(R u65 Z437 65),(R u82 Z1323 82),(R u34 (R u18 Z2560 18) 34),Z3875⟩,⟨Z632,(R u95 Z1487 95),Z2878,Z3983⟩,⟨(R u82 Z914 82),(R Z1798 u97 97),Z3327,Z4087⟩⟩,⟨⟨(R (R (R Z295 u66 66) u78 78) u102 102),(R u23 Z1192 23),(R (R Z2196 u47 47) u59 59),Z3722⟩,⟨Z519,(R u95 Z1378 95),(R (R Z2642 u119 119) u123 123),Z3916⟩,⟨(R (R Z748 u31 31) u47 47),(R u127 (R u95 Z1583 95) 127),Z2922,Z4006⟩,⟨(R u18 Z971 18),(R u98 Z1840 98),Z3460,Z4116⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4147,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u23 Z1027 23),(R (R Z1984 u47 47) u55 55),Z3542⟩,⟨Z344,Z1247,Z2241,Z3799⟩,⟨Z551,Z1423,Z2695,(R Z3945 u78 78)⟩,⟨Z792,(R u34 (R u1 Z1666 1) 34),Z3071,Z4047⟩⟩,⟨⟨(R u65 Z129 65),(R u18 Z1083 18),Z2028,Z3601⟩,⟨Z404,(R u18 Z1290 18),(R (R (R Z2456 u46 46) u47 47) u64 64),Z3858⟩,⟨Z604,Z1447,(R (R Z2748 u119 119) u125 125),Z3966⟩,⟨(R u82 (R u65 Z864 65) 82),Z1778,(R u126 (R u110 Z3220 110) 126),Z4068⟩⟩,⟨⟨(R u1 Z212 1),(R u23 Z1141 23),(R u109 Z2109 109),Z3670⟩,⟨(R u65 Z446 65),(R u82 Z1331 82),(R u98 (R u82 Z2586 82) 98),Z3897⟩,⟨(R u109 Z660 109),Z1502,(R (R Z2884 u55 55) u64 64),Z3987⟩,⟨(R u23 Z924 23),(R u34 Z1810 34),Z3337,Z4097⟩⟩,⟨⟨(R u23 Z308 23),Z1200,(R (R Z2219 u111 111) u123 123),Z3760⟩,⟨Z528,(R Z1391 u123 123),Z2647,Z3923⟩,⟨(R u95 Z767 95),(R u127 (R u95 Z1595 95) 127),Z2946,Z4010⟩,⟨(R u18 Z982 18),Z1855,Z3465,Z4120⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4135 u112 112),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u82 Z999 82),Z1894,Z3493⟩,⟨(R u23 Z316 23),Z1225,Z2224,Z3765⟩,⟨Z534,Z1400,Z2671,Z3929⟩,⟨Z780,(R (R Z1628 u31 31) u64 64),(R (R Z2960 u123 123) u125 125),Z4034⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4154,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1057,(R (R Z2009 u111 111) u119 119),Z3561⟩,⟨(R Z352 u87 87),Z1265,Z2269,Z3823⟩,⟨Z558,Z1429,(R u61 Z2708 61),(R (R Z3952 u78 78) u112 112)⟩,⟨Z797,(R u34 (R Z1729 u2 2) 34),(R (R Z3096 u59 59) u64 64),Z4054⟩⟩,⟨⟨Z174,(R u82 Z1103 82),Z2056,Z3617⟩,⟨(R u1 Z417 1),(R u18 Z1303 18),Z2513,Z3864⟩,⟨Z616,(R u61 Z1466 61),(R Z2778 u62 62),Z3973⟩,⟨(R u82 Z902 82),Z1789,Z3317,Z4074⟩⟩,⟨⟨(R u65 Z231 65),Z1182,(R u34 Z2137 34),Z3688⟩,⟨Z455,(R (R Z1363 u31 31) u59 59),(R (R Z2616 u55 55) u59 59),Z3906⟩,⟨(R Z694 u46 46),(R Z1525 u62 62),(R (R Z2909 u119 119) u128 128),Z3994⟩,⟨Z952,(R u98 Z1827 98),Z3422,Z4107⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4139 u112 112),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1009 82),(R u34 Z1911 34),Z3517⟩,⟨(R u23 Z320 23),(R Z1229 u87 87),Z2230,Z3774⟩,⟨Z543,Z1406,Z2680,Z3935⟩,⟨Z784,(R u95 Z1633 95),Z2968,Z4039⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4159,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1070 u87 87),Z2014,Z3577⟩,⟨Z387,Z1273,(R (R Z2275 u106 106) u112 112),Z3830⟩,⟨Z563,Z1436,(R u61 Z2720 61),(R Z3957 u78 78)⟩,⟨(R (R Z827 u78 78) u112 112),Z1751,(R (R Z3120 u123 123) u128 128),Z4059⟩⟩,⟨⟨Z185,(R u82 Z1113 82),Z2064,Z3632⟩,⟨(R u1 Z426 1),(R u82 Z1316 82),(R Z2539 u97 97),Z3869⟩,⟨Z620,(R u95 Z1475 95),(R u126 Z2794 126),Z3977⟩,⟨(R u82 Z909 82),(R Z1794 u97 97),Z3323,Z4079⟩⟩,⟨⟨(R u65 Z238 65),(R u23 Z1189 23),(R (R Z2191 u47 47) u59 59),Z3716⟩,⟨Z513,(R u95 Z1368 95),Z2624,Z3913⟩,⟨Z729,(R u126 Z1539 126),(R u61 Z2917 61),(R Z4000 u112 112)⟩,⟨(R Z965 u87 87),(R u98 Z1837 98),Z3439,Z4111⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4144,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1021,(R (R Z1979 u47 47) u55 55),Z3538⟩,⟨Z333,Z1235,Z2236,Z3791⟩,⟨Z547,Z1413,Z2691,(R Z3940 u78 78)⟩,⟨Z789,Z1643,(R u126 Z2998 126),Z4044⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4165,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1076,Z2021,Z3589⟩,⟨Z401,Z1282,(R u109 Z2320 109),Z3848⟩,⟨Z588,Z1440,Z2736,Z3962⟩,⟨(R u18 (R u1 Z840 1) 18),Z1769,(R u63 (R u61 Z3137 61) 63),Z4063⟩⟩,⟨⟨(R u1 Z206 1),(R u82 Z1120 82),(R u109 Z2102 109),Z3649⟩,⟨(R u65 Z440 65),(R u82 Z1325 82),(R u34 (R u18 Z2561 18) 34),Z3881⟩,⟨(R Z643 u45 45),(R Z1498 u125 125),(R (R Z2880 u55 55) u64 64),Z3984⟩,⟨(R u82 (R Z916 u66 66) 82),Z1799,Z3328,Z4091⟩⟩,⟨⟨(R (R (R Z298 u66 66) u78 78) u102 102),Z1196,Z2211,Z3724⟩,⟨Z522,(R u95 Z1379 95),(R Z2644 u123 123),(R Z3918 u78 78)⟩,⟨(R (R Z749 u31 31) u47 47),(R u127 (R u95 Z1586 95) 127),(R u61 Z2930 61),Z4007⟩,⟨(R u18 Z972 18),(R u98 Z1841 98),Z3462,Z4117⟩⟩⟩,⟨⟨⟨⟨Z88,Z4148,Z88,Z88⟩,(R u23 Z1037 23),Z1997,Z3543⟩,⟨(R Z347 u87 87),Z1248,Z2242,Z3800⟩,⟨Z554,Z1424,Z2696,(R Z3946 u78 78)⟩,⟨Z793,(R u34 (R u1 Z1668 1) 34),Z3091,Z4048⟩⟩,⟨⟨(R u65 Z130 65),(R u18 Z1087 18),Z2031,Z3602⟩,⟨Z405,(R u18 Z1293 18),(R (R (R Z2458 u46 46) u47 47) u64 64),Z3860⟩,⟨Z612,(R u61 Z1454 61),(R (R Z2750 u119 119) u125 125),Z3967⟩,⟨(R u82 (R u65 Z866 65) 82),Z1779,(R u126 Z3221 126),(R Z4070 u112 112)⟩⟩,⟨⟨(R u1 Z213 1),(R (R (R u23 Z1151 23) u31 31) u55 55),(R (R Z2114 u97 97) u106 106),Z3680⟩,⟨(R u65 Z447 65),(R u82 Z1334 82),(R u98 (R u82 Z2587 82) 98),Z3901⟩,⟨(R u109 Z663 109),Z1503,Z2897,Z3988⟩,⟨(R u23 Z935 23),(R u34 Z1811 34),Z3339,Z4099⟩⟩,⟨⟨Z309,Z1202,(R Z2220 u123 123),Z3761⟩,⟨Z529,Z1394,Z2652,Z3924⟩,⟨(R Z772 u111 111),(R u127 (R u95 Z1598 95) 127),Z2947,Z4011⟩,⟨(R u18 Z983 18),Z1868,Z3467,Z4121⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4136 u112 112),(R u1 Z12 1),(R u1 Z12 1)⟩,(R u82 Z1000 82),(R u109 Z1898 109),Z3495⟩,⟨(R u23 Z317 23),Z1226,Z2226,Z3769⟩,⟨Z539,Z1401,Z2673,(R Z3931 u112 112)⟩,⟨Z781,(R (R Z1629 u31 31) u64 64),(R (R Z2961 u123 123) u125 125),Z4035⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4155,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1058,(R (R Z2010 u111 111) u119 119),Z3572⟩,⟨Z362,Z1267,(R (R Z2270 u106 106) u112 112),Z3826⟩,⟨Z559,Z1430,(R u61 Z2709 61),(R Z3954 u78 78)⟩,⟨Z808,(R u98 Z1737 98),Z3112,(R Z4056 u112 112)⟩⟩,⟨⟨Z175,(R u82 Z1107 82),(R (R Z2058 u102 102) u112 112),Z3618⟩,⟨(R u1 Z421 1),(R u18 Z1305 18),Z2525,Z3865⟩,⟨Z617,(R u61 Z1467 61),(R u126 Z2781 126),Z3974⟩,⟨(R u82 Z903 82),Z1790,Z3318,Z4075⟩⟩,⟨⟨(R u65 Z232 65),(R u23 Z1184 23),Z2170,Z3703⟩,⟨Z488,(R (R Z1364 u31 31) u59 59),(R (R Z2619 u55 55) u59 59),Z3907⟩,⟨(R Z695 u46 46),(R u126 Z1530 126),(R (R Z2910 u119 119) u128 128),Z3995⟩,⟨Z953,(R u98 Z1828 98),Z3428,Z4108⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4141,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1010 82),(R u34 Z1917 34),Z3521⟩,⟨Z328,(R Z1230 u87 87),Z2231,Z3784⟩,⟨Z544,Z1407,Z2681,Z3936⟩,⟨Z785,(R u95 Z1634 95),(R Z2990 u62 62),(R Z4041 u112 112)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4160,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1071 u87 87),Z2016,Z3578⟩,⟨Z388,Z1274,(R u110 (R u109 Z2307 109) 110),Z3831⟩,⟨Z564,Z1437,(R Z2723 u55 55),(R Z3958 u78 78)⟩,⟨(R u18 (R u1 Z833 1) 18),Z1763,(R (R Z3122 u123 123) u128 128),Z4060⟩⟩,⟨⟨Z187,(R u82 Z1114 82),Z2068,Z3639⟩,⟨Z429,(R u82 Z1319 82),(R u34 (R u18 Z2551 18) 34),Z3870⟩,⟨Z621,(R u95 Z1484 95),(R Z2802 u102 102),Z3978⟩,⟨(R u82 Z910 82),(R Z1795 u97 97),Z3324,Z4081⟩⟩,⟨⟨(R u65 Z239 65),(R u23 Z1190 23),(R (R Z2193 u47 47) u59 59),Z3719⟩,⟨Z517,Z1370,Z2636,Z3914⟩,⟨Z735,(R u126 Z1541 126),(R u61 Z2918 61),Z4004⟩,⟨(R Z966 u87 87),(R u98 Z1838 98),Z3445,Z4112⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4145,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1023,(R (R Z1982 u47 47) u55 55),Z3539⟩,⟨Z335,Z1236,Z2239,Z3792⟩,⟨Z548,Z1415,Z2692,(R Z3942 u78 78)⟩,⟨Z790,(R Z1658 u128 128),(R u126 Z3004 126),Z4045⟩⟩,⟨⟨(R u65 Z127 65),(R u18 Z1077 18),Z2025,Z3591⟩,⟨Z402,Z1285,(R (R (R u109 Z2328 109) u111 111) u125 125),Z3849⟩,⟨Z590,Z1441,Z2745,Z3964⟩,⟨(R u82 (R u65 Z859 65) 82),Z1770,(R u63 (R u61 Z3139 61) 63),Z4065⟩⟩,⟨⟨(R u1 Z207 1),Z1126,(R u109 Z2103 109),Z3651⟩,⟨(R u65 Z441 65),(R u82 Z1328 82),(R u98 (R u82 Z2577 82) 98),Z3895⟩,⟨(R u109 Z657 109),Z1500,(R (R Z2881 u55 55) u64 64),Z3985⟩,⟨Z917,(R u34 Z1800 34),Z3333,Z4093⟩⟩,⟨⟨Z300,Z1197,(R (R Z2217 u111 111) u123 123),Z3756⟩,⟨Z524,Z1381,(R (R Z2645 u119 119) u123 123),Z3919⟩,⟨(R (R Z750 u31 31) u47 47),(R u127 (R u95 Z1589 95) 127),(R u61 Z2931 61),Z4008⟩,⟨(R u18 Z973 18),Z1850,Z3463,Z4118⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4149,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u23 Z1038 23),(R (R Z2005 u111 111) u119 119),Z3553⟩,⟨(R Z349 u87 87),Z1251,Z2257,Z3801⟩,⟨Z555,Z1426,Z2697,(R Z3947 u78 78)⟩,⟨Z794,(R u34 (R u1 Z1669 1) 34),(R (R Z3092 u59 59) u64 64),Z4050⟩⟩,⟨⟨Z139,(R u18 Z1088 18),Z2043,Z3613⟩,⟨Z406,(R u18 Z1297 18),(R (R (R Z2459 u46 46) u47 47) u64 64),Z3861⟩,⟨Z613,(R u61 Z1456 61),(R Z2751 u125 125),Z3969⟩,⟨(R u18 Z894 18),Z1780,(R u126 (R u110 Z3222 110) 126),Z4071⟩⟩,⟨⟨(R u65 Z221 65),(R (R (R u23 Z1153 23) u31 31) u55 55),(R u34 Z2125 34),Z3683⟩,⟨(R u65 Z449 65),Z1341,Z2594,Z3902⟩,⟨(R u109 Z664 109),Z1508,Z2898,Z3989⟩,⟨(R u23 Z936 23),(R u34 Z1813 34),Z3351,Z4103⟩⟩,⟨⟨(R u23 Z310 23),Z1222,(R (R Z2221 u111 111) u123 123),Z3762⟩,⟨Z530,Z1395,Z2653,Z3925⟩,⟨Z777,(R u95 (R Z1600 u87 87) 95),Z2948,Z4012⟩,⟨(R u18 Z985 18),(R Z1877 u45 45),Z3488,Z4122⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z4137 u112 112),(R u1 Z14 1),(R u1 Z14 1)⟩,(R u82 Z1007 82),(R (R Z1901 u97 97) u102 102),Z3496⟩,⟨Z318,Z1227,Z2228,Z3771⟩,⟨Z541,Z1403,Z2678,Z3933⟩,⟨Z782,(R (R Z1630 u31 31) u64 64),(R (R Z2964 u123 123) u125 125),Z4036⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4156,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1059,Z2011,Z3574⟩,⟨Z378,Z1268,(R (R Z2271 u106 106) u112 112),Z3828⟩,⟨Z560,Z1432,(R u61 Z2717 61),(R Z3955 u78 78)⟩,⟨Z820,(R (R (R u98 (R (R Z1745 u66 66) u97 97) 98) u102 102) u106 106),(R (R Z3118 u123 123) u128 128),Z4057⟩⟩,⟨⟨Z176,(R u82 Z1108 82),(R (R Z2059 u102 102) u112 112),Z3619⟩,⟨(R u1 Z423 1),(R u18 Z1306 18),(R Z2537 u97 97),Z3866⟩,⟨Z618,(R Z1468 u31 31),Z2783,Z3975⟩,⟨(R u82 Z906 82),Z1791,Z3319,Z4076⟩⟩,⟨⟨(R u65 Z233 65),(R u23 Z1186 23),Z2174,Z3704⟩,⟨(R (R (R Z510 u66 66) u78 78) u106 106),(R (R Z1366 u31 31) u59 59),(R (R Z2620 u55 55) u59 59),(R Z3909 u112 112)⟩,⟨Z724,(R u126 Z1533 126),(R Z2911 u128 128),Z3996⟩,⟨Z963,(R u98 Z1829 98),Z3434,Z4109⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4142,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1011 82),(R u34 Z1918 34),Z3524⟩,⟨Z330,(R Z1232 u87 87),Z2233,Z3787⟩,⟨Z545,Z1411,Z2682,Z3937⟩,⟨Z786,(R u95 Z1637 95),(R u126 Z2992 126),Z4042⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4162,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1072 u87 87),Z2019,Z3579⟩,⟨Z396,Z1277,(R u110 (R u109 Z2309 109) 110),Z3832⟩,⟨Z565,Z1438,Z2732,(R Z3959 u78 78)⟩,⟨(R u18 (R u1 Z836 1) 18),Z1765,(R Z3123 u128 128),Z4061⟩⟩,⟨⟨Z194,(R u82 Z1115 82),(R Z2085 u45 45),Z3641⟩,⟨(R u65 Z434 65),(R u82 Z1322 82),(R u34 (R u18 Z2557 18) 34),Z3872⟩,⟨Z630,(R u95 Z1485 95),Z2859,Z3979⟩,⟨(R u82 Z912 82),(R Z1796 u97 97),Z3325,(R Z4085 u112 112)⟩⟩,⟨⟨Z276,(R u23 Z1191 23),(R (R Z2195 u47 47) u59 59),Z3721⟩,⟨Z518,(R u95 Z1372 95),(R (R Z2641 u119 119) u123 123),Z3915⟩,⟨(R (R Z747 u31 31) u47 47),(R Z1547 u78 78),(R u61 Z2919 61),Z4005⟩,⟨Z970,(R u98 Z1839 98),Z3452,(R Z4115 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4146,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u23 Z1025 23),(R (R Z1983 u47 47) u55 55),Z3540⟩,⟨Z341,Z1239,Z2240,Z3794⟩,⟨Z550,Z1418,Z2693,(R Z3944 u78 78)⟩,⟨Z791,(R u34 (R u1 Z1663 1) 34),(R Z3015 u106 106),Z4046⟩⟩,⟨⟨(R u65 Z128 65),(R u18 Z1081 18),Z2026,Z3596⟩,⟨Z403,Z1288,Z2453,Z3854⟩,⟨Z599,Z1442,(R (R Z2747 u119 119) u125 125),Z3965⟩,⟨(R u82 (R u65 Z862 65) 82),Z1777,(R (R u61 (R Z3149 u45 45) 61) u62 62),Z4067⟩⟩,⟨⟨(R u1 Z211 1),(R u23 Z1135 23),Z2106,Z3665⟩,⟨(R u65 Z443 65),(R u82 Z1329 82),(R u98 (R u82 Z2583 82) 98),(R Z3896 u78 78)⟩,⟨(R u109 Z659 109),Z1501,(R (R Z2883 u55 55) u64 64),Z3986⟩,⟨(R u23 Z922 23),(R u34 Z1802 34),Z3335,Z4095⟩⟩,⟨⟨Z302,Z1199,(R Z2218 u111 111),Z3758⟩,⟨Z525,(R u95 Z1384 95),(R (R Z2646 u119 119) u123 123),Z3921⟩,⟨(R u95 Z753 95),(R u127 (R u95 Z1592 95) 127),Z2932,Z4009⟩,⟨(R u18 Z981 18),Z1852,Z3464,Z4119⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4150,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u23 Z1039 23),(R Z2006 u111 111),Z3559⟩,⟨(R Z350 u87 87),Z1259,Z2258,Z3813⟩,⟨Z556,Z1427,Z2699,(R Z3949 u78 78)⟩,⟨Z795,(R u34 Z1720 34),(R (R Z3093 u59 59) u64 64),Z4051⟩⟩,⟨⟨(R Z165 u2 2),(R u18 Z1089 18),Z2044,Z3614⟩,⟨(R u1 Z411 1),(R u18 Z1299 18),(R (R Z2460 u47 47) u64 64),Z3862⟩,⟨Z614,(R u61 Z1457 61),(R (R Z2752 u119 119) u125 125),Z3970⟩,⟨(R u18 (R Z900 u2 2) 18),Z1781,(R u126 (R u110 Z3223 110) 126),Z4072⟩⟩,⟨⟨(R u65 Z226 65),(R (R (R u23 Z1154 23) u31 31) u55 55),(R u34 Z2131 34),Z3684⟩,⟨(R u65 Z450 65),Z1344,Z2604,Z3903⟩,⟨(R Z665 u78 78),Z1512,(R (R Z2906 u119 119) u128 128),Z3991⟩,⟨Z941,(R u34 Z1814 34),Z3395,(R Z4105 u112 112)⟩⟩,⟨⟨(R u23 Z314 23),Z1223,(R (R Z2222 u111 111) u123 123),Z3763⟩,⟨Z531,Z1398,Z2665,Z3926⟩,⟨Z778,Z1606,Z2958,Z4013⟩,⟨(R u82 Z997 82),(R u109 Z1892 109),Z3489,(R Z4133 u112 112)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
